"""PARI tables: class of every prime < 1000 (from idealprimedec), and PARI classes for 1000 < l < 20000
to validate the fast classifier. Uses only the field, not any L-function."""
import cypari2, json, subprocess
pari = cypari2.Pari(); pari.allocatemem(2*10**9)
F = json.load(open("fields.json")); allok = True
for f in F:
    pari(f"K = nfinit({f['poly']})")
    p, q = f["p"], f["q"]
    def cls(l):
        if l in [d[0] for d in f["disc"]]: return -1
        dec = pari(f"idealprimedec(K, {l})"); fd = int(dec[0].pr_get_f()) if hasattr(dec[0],'pr_get_f') else int(pari(f"idealprimedec(K,{l})[1].f"))
        if fd == 1: return 0
        if fd == 2: return 1
        return 2 if int(pari(f"kronecker({p},{l})")) == 1 else 3 if int(pari(f"kronecker({q},{l})")) == 1 else 4
    with open(f"tab{f['id']}.txt", "w") as t:
        for l in pari("primes([2, 999])"):
            t.write(f"{int(l)} {cls(int(l))}\n")
    ref = {int(l): cls(int(l)) for l in pari("primes([1000, 20000])")}
    out = subprocess.run(["./race8", str(p), str(q), str(f["r"]), "20000", f"tab{f['id']}.txt", "dump"],
                         capture_output=True, text=True).stdout.split("\n")
    fast = {int(a): int(b) for a, b in (ln.split() for ln in out if ln)}
    bad = sum(fast[l] != ref[l] for l in ref)
    allok &= bad == 0
    print(f"field {f['id']:2d}: classifier vs PARI on {len(ref)} primes: {bad} mismatches")
print("ALL CLASSIFIERS AGREE" if allok else "MISMATCH")
