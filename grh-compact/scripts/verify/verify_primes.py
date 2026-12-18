"""Independent recount: classify every prime p <= 10^7 by PARI's decomposition of p in L, then compare
with the fast counter (Tonelli-Shanks classifier) run to the same bound."""
import cypari2, subprocess, csv, time
pari = cypari2.Pari(); pari.allocatemem(2*10**9)
pari("K = nfinit(x^8 - 205*x^6 + 13940*x^4 - 378225*x^2 + 3404025)")
X = 10**7; t = time.time()
cnt = [0]*5
for p in pari(f"primes([2, {X}])"):
    p = int(p)
    if p in (5, 41): continue
    f = int(pari(f"idealprimedec(K, {p})[1].f"))          # residue degree = order of Frobenius
    if f == 1: c = 0
    elif f == 2: c = 1
    else: c = 2 if int(pari(f"kronecker(5,{p})")) == 1 else 3 if int(pari(f"kronecker(41,{p})")) == 1 else 4
    cnt[c] += 1
print(f"PARI decomposition, p <= 1e7: {cnt}  ({time.time()-t:.0f}s)")
subprocess.run(["/home/claude/q8/race", str(X), "fast_1e7.csv"], check=True)
last = list(csv.reader(open("fast_1e7.csv")))[-1]
fast = [int(v) for v in last[6:11]]
print(f"fast counter,          p <= 1e7: {fast}")
print("PASS identical class counts" if fast == cnt else "FAIL counts differ")
