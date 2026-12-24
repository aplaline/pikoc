import init from "./weak_timer.js";

const out = [];
const app = await init({ stdout: (b) => out.push(new TextDecoder().decode(b)) });
console.log("exit", await app.done);
process.stdout.write(out.join(""));
out.length = 0;
// (The page goes on.)
await new Promise((r) => setTimeout(r, 1000));
process.stdout.write(out.join(""));
