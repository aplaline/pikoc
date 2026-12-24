/* Structs that pikoc would lay out differently (tests/fail/ffi/struct_layouts). */
struct __attribute__((packed)) Packed {
    char a;
    int b;
};
struct Aligned {
    _Alignas(16) int a;
    int b;
};
#pragma pack(push, 1)
typedef struct {
    char a;
    int b;
} Unnamed;
#pragma pack(pop)
struct Holder {
    struct Packed p;
};
struct Plain {
    char a;
    int b;
};
