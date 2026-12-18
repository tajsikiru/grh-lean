import csv, math
rows = [list(map(float, r)) for r in list(csv.reader(open('/home/claude/q8/race_1e10.csv')))[1:]]
ok = True
def check(name, cond, detail=""):
    global ok; ok &= bool(cond); print(("PASS " if cond else "FAIL ") + name + (f"   [{detail}]" if detail else ""))
last = rows[-1]
total = int(sum(last[6:11])) + 2            # + the ramified primes 5 and 41
check("total primes up to 1e10 = pi(1e10) = 455052511", total == 455052511, str(total))
size = [1, 1, 2, 2, 2]
def E(r, C): return (r[1 + C] - size[C] / 8 * sum(r[1:6])) / math.sqrt(r[0])
def Ep(r, C): return math.log(r[0]) / math.sqrt(r[0]) * (8 / size[C] * r[6 + C] - sum(r[6:11]))
def logmean(f, C, lo, hi):
    # trapezoid in log x (checkpoints are log-spaced; this does not assume it)
    pts = [(math.log(r[0]), f(r, C)) for r in rows if lo <= r[0] <= hi]
    num = sum((b[0] - a[0]) * (a[1] + b[1]) / 2 for a, b in zip(pts, pts[1:]))
    return num / (pts[-1][0] - pts[0][0])
m = [logmean(E, C, 1e4, 1e10) for C in range(5)]
check("weighted-count log-means 1e4..1e10 = -0.529, +0.502, +0.013, +0.022, -0.008",
      all(abs(a - b) < 0.0015 for a, b in zip(m, [-0.529, 0.502, 0.013, 0.022, -0.008])), str([round(v, 4) for v in m]))
mp = [logmean(Ep, C, 1e4, 1e10) for C in range(5)]
check("prime-count log-means = -6.11, -1.20, +1.22, +1.26, +1.17",
      all(abs(a - b) < 0.006 for a, b in zip(mp, [-6.11, -1.20, 1.22, 1.26, 1.17])), str([round(v, 3) for v in mp]))
a = logmean(Ep, 0, 1e4, 1e7); b = logmean(Ep, 0, 1e7, 1e10)
check("identity class: -6.8 on 1e4..1e7, -5.4 on 1e7..1e10", abs(a + 6.8) < 0.05 and abs(b + 5.4) < 0.05, f"{a:.3f}, {b:.3f}")
sel = [r for r in rows if r[0] >= 1e4]
pts = [(math.log(r[0]), 1.0 if E(r, 1) > E(r, 0) else 0.0) for r in sel]
share = sum((q[0] - p[0]) * (p[1] + q[1]) / 2 for p, q in zip(pts, pts[1:])) / (pts[-1][0] - pts[0][0])
check("log-share of x where weighted {-1} exceeds {1} = 88%", abs(share - 0.8845) < 0.005, f"{share:.4f}")
print("ALL PASS" if ok else "SOME CHECKS FAILED")
