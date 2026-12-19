"""Check the counter's implementation against PARI's decomposition, primes 1000 < p < 20000, every field."""
import cypari2, json, subprocess
pari = cypari2.Pari(); pari.allocatemem(4*10**9); g = lambda s: pari(s)
F = json.load(open("fields2.json")); allok = True
def args(f, X, out):
    return ["./race8g", str(f["d1"]), str(f["d2"]), str(f["k"]), f["den"]] + f["theta_num"] + [str(X), f"tab{f['id']}.txt", out]
for f in F:
    g(f"Kf = nfinit({f['poly']})"); qs = f["quadratic_subfields"]
    tab = {int(a): int(b) for a, b in (ln.split() for ln in open(f"tab{f['id']}.txt"))}
    def cls(p):
        if p in tab: return tab[p]
        fd = int(g(f"idealprimedec(Kf, {p})[1].f"))
        if fd == 1: return 0
        if fd == 2: return 1
        return 2 if int(g(f"kronecker({qs[0]},{p})")) == 1 else 3 if int(g(f"kronecker({qs[1]},{p})")) == 1 else 4
    out = subprocess.run(args(f, 20000, "dump"), capture_output=True, text=True).stdout.split("\n")
    fast = {int(a): int(b) for a, b in (ln.split() for ln in out if ln)}
    bad = sum(fast[p] != cls(p) for p in fast)
    allok &= bad == 0
    print(f"field {f['id']:2d}: {len(fast)} primes, {bad} mismatches", flush=True)
print("ALL AGREE" if allok else "MISMATCH")
