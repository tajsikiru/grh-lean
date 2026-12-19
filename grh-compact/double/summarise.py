"""Summary of the bounded search for a double central zero."""
import re, json
R = []
for k in (0, 1):
    for line in open(f"scan{k}.txt"):
        m = re.match(r"(\d+) (\d+) (\d+) (\[.*?\]) (\d+) (\[.*?\]) (\d+) (.+)$", line.strip())
        D, l, c, inf, N, ch, o, v = m.groups()
        R.append({"D": int(D), "l": int(l), "modulus": int(c), "inf": inf, "conductor": int(N), "chi": ch,
                  "ord": int(o), "L_half": float(v.replace(" ", ""))})
R.sort(key=lambda r: abs(r["L_half"]))
Ds = sorted({r["D"] for r in R})
print(f"{len(R)} characters with root number +1, over {len(Ds)} fields Q(sqrt D), D from {Ds[0]} to {Ds[-1]}")
print("order of vanishing > 0:", sum(r["ord"] > 0 for r in R))
for t in (1e-2, 1e-3, 1e-4): print(f"|L(1/2)| < {t:g}:", sum(abs(r['L_half']) < t for r in R))
for r in R[:6]: print(f"  {r['L_half']:.4e}  D={r['D']} cond={r['conductor']} modulus={r['modulus']} inf={r['inf']} chi={r['chi']}")
json.dump({"n": len(R), "D_min": Ds[0], "D_max": Ds[-1], "n_D": len(Ds), "smallest": R[:10]}, open("summary.json", "w"), indent=1)
