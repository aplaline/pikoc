/* Cryptography over Mbed TLS (spec §13.2 `std/crypto`): hashes, HMAC, HKDF, PBKDF2, AEAD
 * (AES-GCM, ChaCha20-Poly1305), elliptic-curve keys, ECDSA and ECDH. See pikoc_crypto.h for
 * the calling convention. Operations (`op` = kind * 100 + algorithm):
 *
 *   1xx digest [data]                         hash algorithms: 1 SHA-1, 2 SHA-256,
 *   2xx hmac [key, data]                        3 SHA-384, 4 SHA-512, 5 SHA3-256,
 *   3xx hkdf [ikm, salt, info, length:u32]      6 SHA3-384, 7 SHA3-512, 8 SHA-224
 *   4xx pbkdf2 [password, salt, iterations:u32, length:u32]
 *   5xx AEAD seal [key, nonce, aad, plaintext] → ciphertext ‖ 16-byte tag
 *   6xx AEAD open [key, nonce, aad, ciphertext ‖ tag]   AEADs: 1 AES-GCM, 2 ChaCha20-Poly1305
 *   7xx generate a key pair → [private, public]     curves: 1 P-256, 2 P-384, 3 X25519
 *   8xx public key of [private] → public            (public keys: uncompressed points for
 *   9xx ECDSA sign [hash:u32, private, message] → r ‖ s    P-256/P-384, 32 bytes for X25519)
 *  10xx ECDSA verify [hash:u32, public, message, r ‖ s] → 1 byte (1 valid, 0 not)
 *  11xx ECDH [private, peer public] → shared secret
 *  12xx check [public]: fails unless it's a point on the curve (`importKey`, #28)
 *  15xx start a streaming hash → handle (8 bytes: the context's address; #69)
 *  1600 update [handle, data]
 *  1700 finish [handle] → digest (the context is freed)
 *  1800 free [handle] (a hash that's never finished)
 *  1900 RSA key pair [bits:u32, public exponent] → [pkcs8, spki]            (#69: RSA, key
 *  20xx RSA sign [hash:u32, salt:u32, pkcs8, message]: 1 PKCS#1 v1.5, 2 PSS    formats, AES-KW,
 *  21xx RSA verify [hash:u32, salt:u32, spki, message, signature] → 1 byte      Ed25519)
 *  2200 RSA-OAEP encrypt [hash:u32, label, spki, plaintext]
 *  2300 RSA-OAEP decrypt [hash:u32, label, pkcs8, ciphertext]
 *  24xx EC key (curve xx) to DER [private, public] → [pkcs8, spki]
 *  25xx DER to a key: 1 pkcs8, 2 spki [der] → [type:u32, curve or bits:u32, a, b]
 *  26xx AES-KW: 1 wrap, 2 unwrap [key-encryption key, data]
 *  27xx Ed25519: 1 public key of [seed], 2 sign [seed, message], 3 verify [public, message, sig]
 *  28xx RSA components: 1 of [pkcs8], 2 of [spki], 3 [n, e, d, p, q] → [pkcs8, spki], 4 [n, e]
 */
#define _POSIX_C_SOURCE 200809L /* clock_gettime (WASI) */
#include "pikoc_crypto.h"

#if defined(__wasi__)
#include <sys/random.h> /* getentropy */
#include <time.h>

#include "mbedtls/platform_time.h"

/* Mbed TLS's millisecond clock on WASI (MBEDTLS_PLATFORM_MS_TIME_ALT). */
mbedtls_ms_time_t mbedtls_ms_time(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (mbedtls_ms_time_t)t.tv_sec * 1000 + t.tv_nsec / 1000000;
}

/* Mbed TLS's entropy source on WASI (MBEDTLS_ENTROPY_HARDWARE_ALT). */
int mbedtls_hardware_poll(void *data, unsigned char *output, size_t len, size_t *olen) {
    (void)data;
    size_t n = len < 256 ? len : 256;
    if (getentropy(output, n) != 0) return -1;
    *olen = n;
    return 0;
}
#endif

#include <stdlib.h>
#include <string.h>

#include "mbedtls/chachapoly.h"
#include "mbedtls/ctr_drbg.h"
#include "mbedtls/ecdh.h"
#include "mbedtls/ecdsa.h"
#include "mbedtls/ecp.h"
#include "mbedtls/entropy.h"
#include "mbedtls/gcm.h"
#include "mbedtls/aes.h"
#include "mbedtls/hkdf.h"
#include "mbedtls/md.h"
#include "mbedtls/pkcs5.h"
#include "mbedtls/asn1write.h"
#include "mbedtls/nist_kw.h"
#include "mbedtls/oid.h"
#include "mbedtls/pk.h"
#include "mbedtls/rsa.h"

#include "ed25519.h"

#define MAX_FIELDS 8

typedef struct {
    const uint8_t *p;
    size_t n;
} Field;

/* Splits `in` into `want` fields; 0 when it doesn't hold exactly that many. */
static int fields(const uint8_t *in, size_t n, Field *f, int want) {
    size_t at = 0;
    for (int i = 0; i < want; i++) {
        if (n - at < 4) return 0;
        size_t len = (size_t)in[at] | (size_t)in[at + 1] << 8 | (size_t)in[at + 2] << 16 |
                     (size_t)in[at + 3] << 24;
        at += 4;
        if (n - at < len) return 0;
        f[i].p = in + at;
        f[i].n = len;
        at += len;
    }
    return at == n;
}

static uint32_t u32_of(Field f) {
    if (f.n != 4) return 0;
    return (uint32_t)f.p[0] | (uint32_t)f.p[1] << 8 | (uint32_t)f.p[2] << 16 |
           (uint32_t)f.p[3] << 24;
}

static mbedtls_md_type_t md_of(int64_t alg) {
    switch (alg) {
    case 1: return MBEDTLS_MD_SHA1;
    case 2: return MBEDTLS_MD_SHA256;
    case 3: return MBEDTLS_MD_SHA384;
    case 4: return MBEDTLS_MD_SHA512;
    case 5: return MBEDTLS_MD_SHA3_256;
    case 6: return MBEDTLS_MD_SHA3_384;
    case 7: return MBEDTLS_MD_SHA3_512;
    case 8: return MBEDTLS_MD_SHA224;
    default: return MBEDTLS_MD_NONE;
    }
}

static mbedtls_ecp_group_id curve_of(int64_t alg) {
    switch (alg) {
    case 1: return MBEDTLS_ECP_DP_SECP256R1;
    case 2: return MBEDTLS_ECP_DP_SECP384R1;
    case 3: return MBEDTLS_ECP_DP_CURVE25519;
    default: return MBEDTLS_ECP_DP_NONE;
    }
}

/* A random generator per thread (workers run on threads), seeded from the system. */
static _Thread_local mbedtls_ctr_drbg_context drbg;
static _Thread_local mbedtls_entropy_context entropy;
static _Thread_local int drbg_ready;

static mbedtls_ctr_drbg_context *rng(void) {
    if (!drbg_ready) {
        mbedtls_entropy_init(&entropy);
        mbedtls_ctr_drbg_init(&drbg);
        static const unsigned char pers[] = "pikoc";
        if (mbedtls_ctr_drbg_seed(&drbg, mbedtls_entropy_func, &entropy, pers, sizeof pers - 1)) {
            abort(); /* no randomness: nothing safe to fall back on */
        }
        drbg_ready = 1;
    }
    return &drbg;
}

/* A new output buffer of `n` bytes (at least one byte is allocated). */
static uint8_t *alloc(size_t n) {
    uint8_t *p = malloc(n ? n : 1);
    if (!p) abort();
    return p;
}

static void put_field(uint8_t *at, const uint8_t *p, size_t n) {
    at[0] = (uint8_t)n;
    at[1] = (uint8_t)(n >> 8);
    at[2] = (uint8_t)(n >> 16);
    at[3] = (uint8_t)(n >> 24);
    memcpy(at + 4, p, n);
}

void pikoc_crypto_free(void *p) { free(p); }

/* The public key of keypair `kp` as bytes. */
static int write_public(mbedtls_ecp_keypair *kp, uint8_t *buf, size_t cap, size_t *len) {
    return mbedtls_ecp_write_public_key(kp, MBEDTLS_ECP_PF_UNCOMPRESSED, len, buf, cap);
}

static int read_public(mbedtls_ecp_group_id id, mbedtls_ecp_keypair *kp, Field f) {
    if (mbedtls_ecp_group_load(&kp->MBEDTLS_PRIVATE(grp), id)) return -1;
    if (mbedtls_ecp_point_read_binary(&kp->MBEDTLS_PRIVATE(grp), &kp->MBEDTLS_PRIVATE(Q), f.p,
                                      f.n)) {
        return -1;
    }
    return mbedtls_ecp_check_pubkey(&kp->MBEDTLS_PRIVATE(grp), &kp->MBEDTLS_PRIVATE(Q)) ? -1 : 0;
}

/* ---- RSA and key formats (#69) ---- */

/* Output buffers of several fields: `count` fields of `ps[i]`, `ns[i]` bytes. */
static void put_fields(uint8_t **out, size_t *out_len, int count, const uint8_t *const *ps,
                       const size_t *ns) {
    size_t total = 0;
    for (int i = 0; i < count; i++) total += 4 + ns[i];
    uint8_t *o = alloc(total);
    size_t at = 0;
    for (int i = 0; i < count; i++) {
        put_field(o + at, ps[i], ns[i]);
        at += 4 + ns[i];
    }
    *out = o;
    *out_len = total;
}

static void put_bytes(uint8_t **out, size_t *out_len, const uint8_t *p, size_t n) {
    uint8_t *o = alloc(n);
    memcpy(o, p, n);
    *out = o;
    *out_len = n;
}

#define DER_CAP 8192

/* `inner` (a PKCS#1 RSAPrivateKey or a SEC1 ECPrivateKey, as Mbed TLS writes them) wrapped
 * as a PKCS#8 PrivateKeyInfo: what WebCrypto's "pkcs8" format is. Written backwards from
 * `buf + cap`; returns the length (the DER ends at `buf + cap`), or -1. */
static int pkcs8_wrap(const uint8_t *inner, size_t n, mbedtls_pk_type_t type,
                      mbedtls_ecp_group_id gid, uint8_t *buf, size_t cap) {
    unsigned char *p = buf + cap;
    size_t len = 0, alen = 0;
    int r;
#define ADD(total, x)                                                                          \
    do {                                                                                       \
        if ((r = (x)) < 0) return -1;                                                          \
        total += (size_t)r;                                                                    \
    } while (0)
    /* privateKey OCTET STRING */
    ADD(len, mbedtls_asn1_write_raw_buffer(&p, buf, inner, n));
    ADD(len, mbedtls_asn1_write_len(&p, buf, n));
    ADD(len, mbedtls_asn1_write_tag(&p, buf, MBEDTLS_ASN1_OCTET_STRING));
    /* privateKeyAlgorithm: rsaEncryption with NULL parameters, or ecPublicKey and the curve */
    if (type == MBEDTLS_PK_RSA) {
        ADD(alen, mbedtls_asn1_write_null(&p, buf));
        ADD(alen, mbedtls_asn1_write_oid(&p, buf, MBEDTLS_OID_PKCS1_RSA,
                                         MBEDTLS_OID_SIZE(MBEDTLS_OID_PKCS1_RSA)));
    } else {
        const char *oid;
        size_t olen;
        if (mbedtls_oid_get_oid_by_ec_grp(gid, &oid, &olen)) return -1;
        ADD(alen, mbedtls_asn1_write_oid(&p, buf, oid, olen));
        ADD(alen, mbedtls_asn1_write_oid(&p, buf, MBEDTLS_OID_EC_ALG_UNRESTRICTED,
                                         MBEDTLS_OID_SIZE(MBEDTLS_OID_EC_ALG_UNRESTRICTED)));
    }
    ADD(alen, mbedtls_asn1_write_len(&p, buf, alen));
    ADD(alen, mbedtls_asn1_write_tag(&p, buf, MBEDTLS_ASN1_CONSTRUCTED | MBEDTLS_ASN1_SEQUENCE));
    len += alen;
    /* version 0, then the PrivateKeyInfo SEQUENCE around it all */
    ADD(len, mbedtls_asn1_write_int(&p, buf, 0));
    ADD(len, mbedtls_asn1_write_len(&p, buf, len));
    ADD(len, mbedtls_asn1_write_tag(&p, buf, MBEDTLS_ASN1_CONSTRUCTED | MBEDTLS_ASN1_SEQUENCE));
#undef ADD
    return (int)len;
}

/* `pk`'s private key as PKCS#8 and its public key as SPKI, as two output fields. */
static int64_t put_pk_pair(mbedtls_pk_context *pk, mbedtls_ecp_group_id gid, uint8_t **out,
                           size_t *out_len) {
    uint8_t *inner = alloc(DER_CAP), *p8 = alloc(DER_CAP), *spki = alloc(DER_CAP);
    int64_t result = 0;
    int ilen = mbedtls_pk_write_key_der(pk, inner, DER_CAP);
    int plen = ilen > 0 ? pkcs8_wrap(inner + DER_CAP - ilen, (size_t)ilen, mbedtls_pk_get_type(pk),
                                     gid, p8, DER_CAP)
                        : -1;
    int slen = mbedtls_pk_write_pubkey_der(pk, spki, DER_CAP);
    if (ilen <= 0 || plen <= 0 || slen <= 0) {
        result = -3;
    } else {
        const uint8_t *ps[2] = {p8 + DER_CAP - plen, spki + DER_CAP - slen};
        size_t ns[2] = {(size_t)plen, (size_t)slen};
        put_fields(out, out_len, 2, ps, ns);
    }
    mbedtls_platform_zeroize(inner, DER_CAP);
    mbedtls_platform_zeroize(p8, DER_CAP);
    free(inner);
    free(p8);
    free(spki);
    return result;
}

/* Parses a PKCS#8 private key (`private`) or an SPKI public key into `pk`. */
static int parse_pk(mbedtls_pk_context *pk, int private, Field der) {
    if (private) {
        return mbedtls_pk_parse_key(pk, der.p, der.n, NULL, 0, mbedtls_ctr_drbg_random, rng());
    }
    return mbedtls_pk_parse_public_key(pk, der.p, der.n);
}

/* An RSA key in `der` (PKCS#8 or SPKI), ready for `padding` with `md`. */
static mbedtls_rsa_context *rsa_of(mbedtls_pk_context *pk, int private, Field der, int padding,
                                   mbedtls_md_type_t md) {
    if (parse_pk(pk, private, der) || mbedtls_pk_get_type(pk) != MBEDTLS_PK_RSA) return NULL;
    mbedtls_rsa_context *rsa = mbedtls_pk_rsa(*pk);
    if (mbedtls_rsa_set_padding(rsa, padding, md)) return NULL;
    return rsa;
}

/* A big-endian unsigned integer's bytes, without leading zeros (at least one byte). */
static size_t mpi_bytes(const mbedtls_mpi *x, uint8_t *buf, size_t cap) {
    size_t n = mbedtls_mpi_size(x);
    if (n == 0) n = 1;
    if (n > cap || mbedtls_mpi_write_binary(x, buf, n)) return 0;
    return n;
}

int64_t pikoc_crypto_op(int64_t op, const uint8_t *in, size_t n, uint8_t **out, size_t *out_len) {
    Field f[MAX_FIELDS];
    int64_t kind = op / 100, alg = op % 100;
    *out = NULL;
    *out_len = 0;
    switch (kind) {
    case 1:
    case 2: {
        const mbedtls_md_info_t *md = mbedtls_md_info_from_type(md_of(alg));
        if (!md || !fields(in, n, f, kind == 1 ? 1 : 2)) return -1;
        size_t len = mbedtls_md_get_size(md);
        uint8_t *o = alloc(len);
        int r = kind == 1 ? mbedtls_md(md, f[0].p, f[0].n, o)
                          : mbedtls_md_hmac(md, f[0].p, f[0].n, f[1].p, f[1].n, o);
        if (r) {
            free(o);
            return -3;
        }
        *out = o;
        *out_len = len;
        return 0;
    }
    case 3: {
        const mbedtls_md_info_t *md = mbedtls_md_info_from_type(md_of(alg));
        if (!md || !fields(in, n, f, 4)) return -1;
        size_t len = u32_of(f[3]);
        if (len == 0 || len > 255 * mbedtls_md_get_size(md)) return -1;
        uint8_t *o = alloc(len);
        if (mbedtls_hkdf(md, f[1].p, f[1].n, f[0].p, f[0].n, f[2].p, f[2].n, o, len)) {
            free(o);
            return -3;
        }
        *out = o;
        *out_len = len;
        return 0;
    }
    case 4: {
        mbedtls_md_type_t md = md_of(alg);
        if (md == MBEDTLS_MD_NONE || !fields(in, n, f, 4)) return -1;
        uint32_t iters = u32_of(f[2]), len = u32_of(f[3]);
        if (iters == 0 || len == 0) return -1;
        uint8_t *o = alloc(len);
        if (mbedtls_pkcs5_pbkdf2_hmac_ext(md, f[0].p, f[0].n, f[1].p, f[1].n, iters, len, o)) {
            free(o);
            return -3;
        }
        *out = o;
        *out_len = len;
        return 0;
    }
    case 5:
    case 6: {
        if (!fields(in, n, f, 4)) return -1;
        Field key = f[0], nonce = f[1], aad = f[2], data = f[3];
        int seal = kind == 5;
        if (!seal && data.n < 16) return -2;
        size_t len = seal ? data.n + 16 : data.n - 16;
        uint8_t *o = alloc(len);
        int r;
        if (alg == 1) {
            if (key.n != 16 && key.n != 24 && key.n != 32) {
                free(o);
                return -1;
            }
            if (nonce.n == 0) {
                free(o);
                return -1;
            }
            mbedtls_gcm_context g;
            mbedtls_gcm_init(&g);
            r = mbedtls_gcm_setkey(&g, MBEDTLS_CIPHER_ID_AES, key.p, (unsigned)(key.n * 8));
            if (!r) {
                r = seal ? mbedtls_gcm_crypt_and_tag(&g, MBEDTLS_GCM_ENCRYPT, data.n, nonce.p,
                                                     nonce.n, aad.p, aad.n, data.p, o, 16,
                                                     o + data.n)
                         : mbedtls_gcm_auth_decrypt(&g, len, nonce.p, nonce.n, aad.p, aad.n,
                                                    data.p + len, 16, data.p, o);
                if (r == MBEDTLS_ERR_GCM_AUTH_FAILED) r = -2;
            }
            mbedtls_gcm_free(&g);
        } else if (alg == 2) {
            if (key.n != 32 || nonce.n != 12) {
                free(o);
                return -1;
            }
            mbedtls_chachapoly_context c;
            mbedtls_chachapoly_init(&c);
            r = mbedtls_chachapoly_setkey(&c, key.p);
            if (!r) {
                r = seal ? mbedtls_chachapoly_encrypt_and_tag(&c, data.n, nonce.p, aad.p, aad.n,
                                                              data.p, o, o + data.n)
                         : mbedtls_chachapoly_auth_decrypt(&c, len, nonce.p, aad.p, aad.n,
                                                           data.p + len, data.p, o);
                if (r == MBEDTLS_ERR_CHACHAPOLY_AUTH_FAILED) r = -2;
            }
            mbedtls_chachapoly_free(&c);
        } else {
            free(o);
            return -1;
        }
        if (r) {
            free(o);
            return r == -2 ? -2 : -3;
        }
        *out = o;
        *out_len = len;
        return 0;
    }
    case 7:
    case 8: {
        mbedtls_ecp_group_id id = curve_of(alg);
        if (id == MBEDTLS_ECP_DP_NONE) return -1;
        mbedtls_ecp_keypair kp;
        mbedtls_ecp_keypair_init(&kp);
        int r;
        if (kind == 7) {
            r = mbedtls_ecp_gen_key(id, &kp, mbedtls_ctr_drbg_random, rng());
        } else {
            if (!fields(in, n, f, 1)) {
                mbedtls_ecp_keypair_free(&kp);
                return -1;
            }
            r = mbedtls_ecp_read_key(id, &kp, f[0].p, f[0].n);
            if (!r) {
                r = mbedtls_ecp_keypair_calc_public(&kp, mbedtls_ctr_drbg_random, rng());
            }
        }
        uint8_t priv[MBEDTLS_ECP_MAX_BYTES], pub[2 * MBEDTLS_ECP_MAX_BYTES + 1];
        size_t plen = 0, qlen = 0;
        if (!r) r = mbedtls_ecp_write_key_ext(&kp, &plen, priv, sizeof priv);
        if (!r) r = write_public(&kp, pub, sizeof pub, &qlen);
        mbedtls_ecp_keypair_free(&kp);
        if (r) return kind == 8 ? -1 : -3;
        if (kind == 8) {
            uint8_t *o = alloc(qlen);
            memcpy(o, pub, qlen);
            *out = o;
            *out_len = qlen;
            return 0;
        }
        uint8_t *o = alloc(8 + plen + qlen);
        put_field(o, priv, plen);
        put_field(o + 4 + plen, pub, qlen);
        *out = o;
        *out_len = 8 + plen + qlen;
        return 0;
    }
    case 9:
    case 10: {
        mbedtls_ecp_group_id id = curve_of(alg);
        int sign = kind == 9;
        if ((id != MBEDTLS_ECP_DP_SECP256R1 && id != MBEDTLS_ECP_DP_SECP384R1) ||
            !fields(in, n, f, sign ? 3 : 4)) {
            return -1;
        }
        const mbedtls_md_info_t *md = mbedtls_md_info_from_type(md_of(u32_of(f[0])));
        if (!md) return -1;
        uint8_t hash[MBEDTLS_MD_MAX_SIZE];
        if (mbedtls_md(md, f[2].p, f[2].n, hash)) return -3;
        size_t hlen = mbedtls_md_get_size(md);
        mbedtls_ecp_keypair kp;
        mbedtls_ecp_keypair_init(&kp);
        mbedtls_mpi r, s;
        mbedtls_mpi_init(&r);
        mbedtls_mpi_init(&s);
        int64_t result = 0;
        size_t clen = id == MBEDTLS_ECP_DP_SECP256R1 ? 32 : 48;
        if (sign) {
            if (mbedtls_ecp_read_key(id, &kp, f[1].p, f[1].n) ||
                mbedtls_ecdsa_sign_det_ext(&kp.MBEDTLS_PRIVATE(grp), &r, &s,
                                           &kp.MBEDTLS_PRIVATE(d), hash, hlen,
                                           mbedtls_md_get_type(md), mbedtls_ctr_drbg_random,
                                           rng())) {
                result = -1;
            } else {
                uint8_t *o = alloc(2 * clen);
                if (mbedtls_mpi_write_binary(&r, o, clen) ||
                    mbedtls_mpi_write_binary(&s, o + clen, clen)) {
                    free(o);
                    result = -3;
                } else {
                    *out = o;
                    *out_len = 2 * clen;
                }
            }
        } else {
            int valid = 0;
            if (read_public(id, &kp, f[1]) == 0 && f[3].n == 2 * clen &&
                mbedtls_mpi_read_binary(&r, f[3].p, clen) == 0 &&
                mbedtls_mpi_read_binary(&s, f[3].p + clen, clen) == 0) {
                valid = mbedtls_ecdsa_verify(&kp.MBEDTLS_PRIVATE(grp), hash, hlen,
                                             &kp.MBEDTLS_PRIVATE(Q), &r, &s) == 0;
            }
            uint8_t *o = alloc(1);
            o[0] = (uint8_t)valid;
            *out = o;
            *out_len = 1;
        }
        mbedtls_mpi_free(&r);
        mbedtls_mpi_free(&s);
        mbedtls_ecp_keypair_free(&kp);
        return result;
    }
    case 11: {
        mbedtls_ecp_group_id id = curve_of(alg);
        if (id == MBEDTLS_ECP_DP_NONE || !fields(in, n, f, 2)) return -1;
        mbedtls_ecp_keypair mine, peer;
        mbedtls_ecp_keypair_init(&mine);
        mbedtls_ecp_keypair_init(&peer);
        mbedtls_mpi z;
        mbedtls_mpi_init(&z);
        int64_t result = 0;
        if (mbedtls_ecp_read_key(id, &mine, f[0].p, f[0].n) || read_public(id, &peer, f[1]) ||
            mbedtls_ecdh_compute_shared(&mine.MBEDTLS_PRIVATE(grp), &z, &peer.MBEDTLS_PRIVATE(Q),
                                        &mine.MBEDTLS_PRIVATE(d), mbedtls_ctr_drbg_random,
                                        rng())) {
            result = -1;
        } else {
            size_t len = (mine.MBEDTLS_PRIVATE(grp).pbits + 7) / 8;
            uint8_t *o = alloc(len);
            int r = id == MBEDTLS_ECP_DP_CURVE25519 ? mbedtls_mpi_write_binary_le(&z, o, len)
                                                    : mbedtls_mpi_write_binary(&z, o, len);
            if (r) {
                free(o);
                result = -3;
            } else {
                *out = o;
                *out_len = len;
            }
        }
        mbedtls_mpi_free(&z);
        mbedtls_ecp_keypair_free(&mine);
        mbedtls_ecp_keypair_free(&peer);
        return result;
    }
    case 12: {
        mbedtls_ecp_group_id id = curve_of(alg);
        if (id == MBEDTLS_ECP_DP_NONE || !fields(in, n, f, 1)) return -1;
        mbedtls_ecp_keypair kp;
        mbedtls_ecp_keypair_init(&kp);
        int64_t result = read_public(id, &kp, f[0]) == 0 ? 0 : -1;
        mbedtls_ecp_keypair_free(&kp);
        if (result == 0) {
            *out = alloc(1);
            *out_len = 0;
        }
        return result;
    }
    case 13: {
        /* AES-CBC (#69): alg 1 encrypt, 2 decrypt; fields key, iv (16 bytes), data. PKCS#7
         * padding, as WebCrypto. -2 for a decryption whose padding is wrong. */
        if (!fields(in, n, f, 3)) return -1;
        Field key = f[0], iv = f[1], data = f[2];
        if ((key.n != 16 && key.n != 24 && key.n != 32) || iv.n != 16) return -1;
        int enc = alg == 1;
        if (!enc && (data.n == 0 || data.n % 16 != 0)) return -2;
        size_t len = enc ? (data.n / 16 + 1) * 16 : data.n;
        uint8_t *buf = alloc(len);
        memcpy(buf, data.p, data.n);
        if (enc) {
            uint8_t pad = (uint8_t)(len - data.n);
            memset(buf + data.n, pad, pad);
        }
        uint8_t ivc[16];
        memcpy(ivc, iv.p, 16);
        mbedtls_aes_context a;
        mbedtls_aes_init(&a);
        int r = enc ? mbedtls_aes_setkey_enc(&a, key.p, (unsigned)(key.n * 8))
                    : mbedtls_aes_setkey_dec(&a, key.p, (unsigned)(key.n * 8));
        uint8_t *o = alloc(len);
        if (!r) r = mbedtls_aes_crypt_cbc(&a, enc ? MBEDTLS_AES_ENCRYPT : MBEDTLS_AES_DECRYPT, len,
                                          ivc, buf, o);
        mbedtls_aes_free(&a);
        free(buf);
        if (r) {
            free(o);
            return -3;
        }
        if (!enc) {
            uint8_t pad = o[len - 1];
            int ok = pad >= 1 && pad <= 16;
            for (size_t i = 0; ok && i < pad; i++) ok = o[len - 1 - i] == pad;
            if (!ok) {
                free(o);
                return -2;
            }
            len -= pad;
        }
        *out = o;
        *out_len = len;
        return 0;
    }
    case 14: {
        /* AES-CTR (#69): fields key, counter block (16 bytes), the counter's bit length (u32,
         * little-endian, 1..128: only those rightmost bits count up, wrapping), data. Encryption and
         * decryption are the same. */
        if (!fields(in, n, f, 4)) return -1;
        Field key = f[0], ctr = f[1], bits = f[2], data = f[3];
        if ((key.n != 16 && key.n != 24 && key.n != 32) || ctr.n != 16 || bits.n != 4) return -1;
        uint32_t nbits = u32_of(bits);
        if (nbits < 1 || nbits > 128) return -1;
        mbedtls_aes_context a;
        mbedtls_aes_init(&a);
        if (mbedtls_aes_setkey_enc(&a, key.p, (unsigned)(key.n * 8))) {
            mbedtls_aes_free(&a);
            return -3;
        }
        uint8_t block[16], stream[16];
        memcpy(block, ctr.p, 16);
        uint8_t *o = alloc(data.n ? data.n : 1);
        for (size_t at = 0; at < data.n; at += 16) {
            mbedtls_aes_crypt_ecb(&a, MBEDTLS_AES_ENCRYPT, block, stream);
            size_t k = data.n - at < 16 ? data.n - at : 16;
            for (size_t i = 0; i < k; i++) o[at + i] = data.p[at + i] ^ stream[i];
            /* The low `nbits` bits of the block count up, mod 2^nbits. */
            uint32_t left = nbits;
            for (int i = 15; i >= 0 && left > 0; i--) {
                uint32_t take = left >= 8 ? 8 : left;
                uint8_t mask = (uint8_t)((1u << take) - 1);
                uint8_t low = (uint8_t)((block[i] & mask) + 1) & mask;
                block[i] = (uint8_t)((block[i] & ~mask) | low);
                left -= take;
                if (low != 0) break; /* no carry out of this byte's counted bits */
            }
        }
        mbedtls_aes_free(&a);
        *out = o;
        *out_len = data.n;
        return 0;
    }
    case 15: {
        const mbedtls_md_info_t *md = mbedtls_md_info_from_type(md_of(alg));
        if (!md) return -1;
        mbedtls_md_context_t *ctx = malloc(sizeof *ctx);
        if (!ctx) return -3;
        mbedtls_md_init(ctx);
        if (mbedtls_md_setup(ctx, md, 0) || mbedtls_md_starts(ctx)) {
            mbedtls_md_free(ctx);
            free(ctx);
            return -3;
        }
        uint64_t h = (uint64_t)(uintptr_t)ctx;
        uint8_t *o = alloc(8);
        memcpy(o, &h, 8);
        *out = o;
        *out_len = 8;
        return 0;
    }
    case 16:
    case 17:
    case 18: {
        if (!fields(in, n, f, kind == 16 ? 2 : 1) || f[0].n != 8) return -1;
        uint64_t h;
        memcpy(&h, f[0].p, 8);
        mbedtls_md_context_t *ctx = (mbedtls_md_context_t *)(uintptr_t)h;
        if (kind == 16 || kind == 18) {
            /* (No output, but a buffer all the same: callers wrap what they get.) */
            if (kind == 16 && mbedtls_md_update(ctx, f[1].p, f[1].n)) return -3;
            if (kind == 18) {
                mbedtls_md_free(ctx);
                free(ctx);
            }
            *out = alloc(1);
            *out_len = 0;
            return 0;
        }
        if (kind == 17) {
            size_t len = mbedtls_md_get_size(mbedtls_md_info_from_ctx(ctx));
            uint8_t *o = alloc(len);
            int r = mbedtls_md_finish(ctx, o);
            mbedtls_md_free(ctx);
            free(ctx);
            if (r) {
                free(o);
                return -3;
            }
            *out = o;
            *out_len = len;
            return 0;
        }
        return -1;
    }
    case 19: { /* RSA key pair: [modulus bits:u32, public exponent (big-endian)] → [pkcs8, spki] */
        if (!fields(in, n, f, 2) || f[1].n == 0 || f[1].n > 4) return -1;
        uint32_t bits = u32_of(f[0]);
        int e = 0;
        for (size_t i = 0; i < f[1].n; i++) e = e << 8 | f[1].p[i];
        if (bits < 1024 || bits > 8192 || bits % 8 || e < 3 || e % 2 == 0) return -1;
        mbedtls_pk_context pk;
        mbedtls_pk_init(&pk);
        int64_t result = -3;
        if (mbedtls_pk_setup(&pk, mbedtls_pk_info_from_type(MBEDTLS_PK_RSA)) == 0 &&
            mbedtls_rsa_gen_key(mbedtls_pk_rsa(pk), mbedtls_ctr_drbg_random, rng(), bits, e) ==
                0) {
            result = put_pk_pair(&pk, MBEDTLS_ECP_DP_NONE, out, out_len);
        }
        mbedtls_pk_free(&pk);
        return result;
    }
    case 20:   /* RSA sign: alg 1 PKCS#1 v1.5, 2 PSS; [hash:u32, salt length:u32, pkcs8, message] */
    case 21: { /* RSA verify: the same with [hash, salt length, spki, message, signature] → 1 byte */
        int sign = kind == 20, pss = alg == 2;
        if ((alg != 1 && alg != 2) || !fields(in, n, f, sign ? 4 : 5)) return -1;
        mbedtls_md_type_t md = md_of(u32_of(f[0]));
        const mbedtls_md_info_t *info = mbedtls_md_info_from_type(md);
        if (!info) return -1;
        uint8_t hash[MBEDTLS_MD_MAX_SIZE];
        if (mbedtls_md(info, f[3].p, f[3].n, hash)) return -3;
        unsigned hlen = mbedtls_md_get_size(info);
        int salt = (int)u32_of(f[1]);
        mbedtls_pk_context pk;
        mbedtls_pk_init(&pk);
        mbedtls_rsa_context *rsa = rsa_of(&pk, sign, f[2], pss ? MBEDTLS_RSA_PKCS_V21 : MBEDTLS_RSA_PKCS_V15,
                                          pss ? md : MBEDTLS_MD_NONE);
        int64_t result = 0;
        if (!rsa) {
            result = -1;
        } else if (sign) {
            size_t klen = mbedtls_rsa_get_len(rsa);
            uint8_t *o = alloc(klen);
            int r = pss ? mbedtls_rsa_rsassa_pss_sign_ext(rsa, mbedtls_ctr_drbg_random, rng(), md,
                                                          hlen, hash, salt, o)
                        : mbedtls_rsa_pkcs1_sign(rsa, mbedtls_ctr_drbg_random, rng(), md, hlen,
                                                 hash, o);
            if (r) {
                free(o);
                result = -3;
            } else {
                *out = o;
                *out_len = klen;
            }
        } else {
            int valid = f[4].n == mbedtls_rsa_get_len(rsa) &&
                        (pss ? mbedtls_rsa_rsassa_pss_verify_ext(rsa, md, hlen, hash, md, salt,
                                                                 f[4].p)
                             : mbedtls_rsa_pkcs1_verify(rsa, md, hlen, hash, f[4].p)) == 0;
            uint8_t v = (uint8_t)valid;
            put_bytes(out, out_len, &v, 1);
        }
        mbedtls_pk_free(&pk);
        return result;
    }
    case 22:   /* RSA-OAEP encrypt: [hash:u32, label, spki, plaintext] → ciphertext */
    case 23: { /* RSA-OAEP decrypt: [hash:u32, label, pkcs8, ciphertext] → plaintext (-2: fails) */
        int enc = kind == 22;
        if (!fields(in, n, f, 4)) return -1;
        mbedtls_md_type_t md = md_of(u32_of(f[0]));
        if (!mbedtls_md_info_from_type(md)) return -1;
        mbedtls_pk_context pk;
        mbedtls_pk_init(&pk);
        mbedtls_rsa_context *rsa = rsa_of(&pk, !enc, f[2], MBEDTLS_RSA_PKCS_V21, md);
        int64_t result = 0;
        if (!rsa) {
            result = -1;
        } else {
            size_t klen = mbedtls_rsa_get_len(rsa);
            uint8_t *o = alloc(klen);
            size_t olen = klen;
            int r = enc ? mbedtls_rsa_rsaes_oaep_encrypt(rsa, mbedtls_ctr_drbg_random, rng(),
                                                         f[1].p, f[1].n, f[3].n, f[3].p, o)
                        : (f[3].n == klen
                               ? mbedtls_rsa_rsaes_oaep_decrypt(rsa, mbedtls_ctr_drbg_random,
                                                                rng(), f[1].p, f[1].n, &olen,
                                                                f[3].p, o, klen)
                               : -1);
            if (r) {
                free(o);
                result = enc ? -1 : -2;
            } else {
                *out = o;
                *out_len = olen;
            }
        }
        mbedtls_pk_free(&pk);
        return result;
    }
    case 24: { /* EC key to DER: alg = curve; [private, public] → [pkcs8, spki] */
        mbedtls_ecp_group_id id = curve_of(alg);
        if ((id != MBEDTLS_ECP_DP_SECP256R1 && id != MBEDTLS_ECP_DP_SECP384R1) ||
            !fields(in, n, f, 2)) {
            return -1;
        }
        mbedtls_pk_context pk;
        mbedtls_pk_init(&pk);
        int64_t result = -1;
        if (mbedtls_pk_setup(&pk, mbedtls_pk_info_from_type(MBEDTLS_PK_ECKEY)) == 0) {
            mbedtls_ecp_keypair *kp = mbedtls_pk_ec(pk);
            if (mbedtls_ecp_read_key(id, kp, f[0].p, f[0].n) == 0 &&
                mbedtls_ecp_point_read_binary(&kp->MBEDTLS_PRIVATE(grp), &kp->MBEDTLS_PRIVATE(Q),
                                              f[1].p, f[1].n) == 0 &&
                mbedtls_ecp_check_pub_priv(kp, kp, mbedtls_ctr_drbg_random, rng()) == 0) {
                result = put_pk_pair(&pk, id, out, out_len);
            }
        }
        mbedtls_pk_free(&pk);
        return result;
    }
    case 25: { /* DER to a key: alg 1 pkcs8, 2 spki; [der] → [type (1 RSA, 2 EC):u32, curve or
                * modulus bits:u32, a, b]: EC private and public bytes (no private from SPKI);
                * RSA pkcs8 (empty from SPKI) and spki */
        int private = alg == 1;
        if ((alg != 1 && alg != 2) || !fields(in, n, f, 1)) return -1;
        mbedtls_pk_context pk;
        mbedtls_pk_init(&pk);
        int64_t result = -1;
        if (parse_pk(&pk, private, f[0]) == 0) {
            uint8_t ty[4] = {0}, info[4] = {0};
            if (mbedtls_pk_get_type(&pk) == MBEDTLS_PK_RSA) {
                ty[0] = 1;
                uint32_t bits = (uint32_t)mbedtls_pk_get_bitlen(&pk);
                info[0] = (uint8_t)bits;
                info[1] = (uint8_t)(bits >> 8);
                uint8_t *pair = NULL;
                size_t plen = 0;
                if (private) {
                    if (put_pk_pair(&pk, MBEDTLS_ECP_DP_NONE, &pair, &plen) == 0) {
                        Field g[2];
                        if (fields(pair, plen, g, 2)) {
                            const uint8_t *ps[4] = {ty, info, g[0].p, g[1].p};
                            size_t ns[4] = {4, 4, g[0].n, g[1].n};
                            put_fields(out, out_len, 4, ps, ns);
                            result = 0;
                        }
                        mbedtls_platform_zeroize(pair, plen);
                        free(pair);
                    }
                } else {
                    uint8_t *spki = alloc(DER_CAP);
                    int slen = mbedtls_pk_write_pubkey_der(&pk, spki, DER_CAP);
                    if (slen > 0) {
                        const uint8_t *ps[4] = {ty, info, spki, spki + DER_CAP - slen};
                        size_t ns[4] = {4, 4, 0, (size_t)slen};
                        put_fields(out, out_len, 4, ps, ns);
                        result = 0;
                    }
                    free(spki);
                }
            } else if (mbedtls_pk_get_type(&pk) == MBEDTLS_PK_ECKEY) {
                mbedtls_ecp_keypair *kp = mbedtls_pk_ec(pk);
                mbedtls_ecp_group_id id = kp->MBEDTLS_PRIVATE(grp).id;
                int curve = id == MBEDTLS_ECP_DP_SECP256R1 ? 1 : id == MBEDTLS_ECP_DP_SECP384R1 ? 2 : 0;
                if (curve) {
                    ty[0] = 2;
                    info[0] = (uint8_t)curve;
                    uint8_t d[66], q[1 + 2 * 66];
                    size_t dlen = 0, qlen = 0;
                    if (private) {
                        size_t clen = id == MBEDTLS_ECP_DP_SECP256R1 ? 32 : 48;
                        if (mbedtls_ecp_write_key_ext(kp, &dlen, d, clen) != 0 || dlen != clen) {
                            dlen = 0;
                        }
                        /* (A PKCS#8 key may leave its public key out: computed.) */
                        if (mbedtls_ecp_is_zero(&kp->MBEDTLS_PRIVATE(Q))) {
                            mbedtls_ecp_mul(&kp->MBEDTLS_PRIVATE(grp), &kp->MBEDTLS_PRIVATE(Q),
                                            &kp->MBEDTLS_PRIVATE(d), &kp->MBEDTLS_PRIVATE(grp).G,
                                            mbedtls_ctr_drbg_random, rng());
                        }
                    }
                    if ((!private || dlen) && write_public(kp, q, sizeof q, &qlen) == 0) {
                        const uint8_t *ps[4] = {ty, info, d, q};
                        size_t ns[4] = {4, 4, dlen, qlen};
                        put_fields(out, out_len, 4, ps, ns);
                        result = 0;
                    }
                    mbedtls_platform_zeroize(d, sizeof d);
                }
            }
        }
        mbedtls_pk_free(&pk);
        return result;
    }
    case 26: { /* AES-KW (RFC 3394): alg 1 wrap, 2 unwrap; [key-encryption key, data] (-2: fails) */
        int wrap = alg == 1;
        if ((alg != 1 && alg != 2) || !fields(in, n, f, 2)) return -1;
        if (f[0].n != 16 && f[0].n != 24 && f[0].n != 32) return -1;
        if (f[1].n < (wrap ? 16 : 24) || f[1].n % 8) return -1;
        mbedtls_nist_kw_context kw;
        mbedtls_nist_kw_init(&kw);
        size_t cap = f[1].n + 8, olen = 0;
        uint8_t *o = alloc(cap);
        int r = mbedtls_nist_kw_setkey(&kw, MBEDTLS_CIPHER_ID_AES, f[0].p, (unsigned)f[0].n * 8, wrap);
        if (r == 0) {
            r = wrap ? mbedtls_nist_kw_wrap(&kw, MBEDTLS_KW_MODE_KW, f[1].p, f[1].n, o, &olen, cap)
                     : mbedtls_nist_kw_unwrap(&kw, MBEDTLS_KW_MODE_KW, f[1].p, f[1].n, o, &olen, cap);
        }
        mbedtls_nist_kw_free(&kw);
        if (r) {
            free(o);
            return wrap ? -3 : -2;
        }
        *out = o;
        *out_len = olen;
        return 0;
    }
    case 27: { /* Ed25519: alg 1 public key of [seed] → 32 bytes; 2 sign [seed, message] →
                * 64 bytes; 3 verify [public, message, signature] → 1 byte */
        uint8_t pub[32], priv[64];
        if (alg == 1 || alg == 2) {
            if (!fields(in, n, f, alg == 1 ? 1 : 2) || f[0].n != 32) return -1;
            ed25519_create_keypair(pub, priv, f[0].p);
            if (alg == 1) {
                put_bytes(out, out_len, pub, 32);
            } else {
                uint8_t sig[64];
                ed25519_sign(sig, f[1].p, f[1].n, pub, priv);
                put_bytes(out, out_len, sig, 64);
            }
            mbedtls_platform_zeroize(priv, sizeof priv);
            return 0;
        }
        if (alg != 3 || !fields(in, n, f, 3) || f[0].n != 32) return -1;
        /* The signature's S must be below the group's order L (RFC 8032 §5.1.7), which the
         * library doesn't check: S + L would be a second signature of the same message. */
        static const uint8_t L[32] = {0xed, 0xd3, 0xf5, 0x5c, 0x1a, 0x63, 0x12, 0x58,
                                      0xd6, 0x9c, 0xf7, 0xa2, 0xde, 0xf9, 0xde, 0x14,
                                      0,    0,    0,    0,    0,    0,    0,    0,
                                      0,    0,    0,    0,    0,    0,    0,    0x10};
        int below = 0;
        for (int i = 31; f[2].n == 64 && i >= 0; i--) {
            if (f[2].p[32 + i] == L[i]) continue;
            below = f[2].p[32 + i] < L[i];
            break;
        }
        uint8_t v = (uint8_t)(below && ed25519_verify(f[2].p, f[1].p, f[1].n, f[0].p));
        put_bytes(out, out_len, &v, 1);
        return 0;
    }
    case 28: { /* RSA components (JWK): alg 1 of [pkcs8] → [n, e, d, p, q, dp, dq, qi]; 2 of
                * [spki] → [n, e]; 3 [n, e, d, p, q] → [pkcs8, spki]; 4 [n, e] → spki */
        mbedtls_pk_context pk;
        mbedtls_pk_init(&pk);
        int64_t result = -1;
        if (alg == 1 || alg == 2) {
            if (fields(in, n, f, 1) && parse_pk(&pk, alg == 1, f[0]) == 0 &&
                mbedtls_pk_get_type(&pk) == MBEDTLS_PK_RSA) {
                mbedtls_rsa_context *rsa = mbedtls_pk_rsa(pk);
                mbedtls_mpi v[8];
                for (int i = 0; i < 8; i++) mbedtls_mpi_init(&v[i]);
                /* n, p, q, d, e, then dp, dq, qi */
                int r = mbedtls_rsa_export(rsa, &v[0], alg == 1 ? &v[3] : NULL,
                                           alg == 1 ? &v[4] : NULL, alg == 1 ? &v[2] : NULL,
                                           &v[1]);
                if (r == 0 && alg == 1) {
                    r = mbedtls_rsa_export_crt(rsa, &v[5], &v[6], &v[7]);
                }
                if (r == 0) {
                    int count = alg == 1 ? 8 : 2;
                    uint8_t *buf = alloc(8 * 1024);
                    const uint8_t *ps[8];
                    size_t ns[8];
                    size_t at = 0;
                    for (int i = 0; i < count; i++) {
                        ns[i] = mpi_bytes(&v[i], buf + at, 1024);
                        ps[i] = buf + at;
                        at += 1024;
                    }
                    put_fields(out, out_len, count, ps, ns);
                    mbedtls_platform_zeroize(buf, 8 * 1024);
                    free(buf);
                    result = 0;
                }
                for (int i = 0; i < 8; i++) mbedtls_mpi_free(&v[i]);
            }
        } else if (alg == 3 || alg == 4) {
            int private = alg == 3;
            if (fields(in, n, f, private ? 5 : 2) &&
                mbedtls_pk_setup(&pk, mbedtls_pk_info_from_type(MBEDTLS_PK_RSA)) == 0) {
                mbedtls_rsa_context *rsa = mbedtls_pk_rsa(pk);
                int r = private ? mbedtls_rsa_import_raw(rsa, f[0].p, f[0].n, f[3].p, f[3].n,
                                                         f[4].p, f[4].n, f[2].p, f[2].n, f[1].p,
                                                         f[1].n)
                                : mbedtls_rsa_import_raw(rsa, f[0].p, f[0].n, NULL, 0, NULL, 0,
                                                         NULL, 0, f[1].p, f[1].n);
                if (r == 0 && mbedtls_rsa_complete(rsa) == 0 &&
                    (private ? mbedtls_rsa_check_privkey(rsa) : mbedtls_rsa_check_pubkey(rsa)) ==
                        0) {
                    if (private) {
                        result = put_pk_pair(&pk, MBEDTLS_ECP_DP_NONE, out, out_len);
                    } else {
                        uint8_t *spki = alloc(DER_CAP);
                        int slen = mbedtls_pk_write_pubkey_der(&pk, spki, DER_CAP);
                        if (slen > 0) {
                            put_bytes(out, out_len, spki + DER_CAP - slen, (size_t)slen);
                            result = 0;
                        }
                        free(spki);
                    }
                }
            }
        }
        mbedtls_pk_free(&pk);
        return result;
    }
    default: return -1;
    }
}
