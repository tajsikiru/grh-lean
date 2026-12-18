"""Stage 2: predictions from prime counts alone (rule fixed in PROTOCOL.md)."""
import csv, math, json
F = json.load(open("fields.json")); preds = []
for f in F:
    rows = [list(map(float, r)) for r in list(csv.reader(open(f"race_{f['id']}.csv")))[1:]]
    def E(r, C): return (r[1 + C] - sum(r[1:6]) / 8) / math.sqrt(r[0])
    pts = [(math.log(r[0]), E(r, 1) - E(r, 0)) for r in rows if 1e4 <= r[0] <= 1e9]
    D = sum((b[0] - a[0]) * (a[1] + b[1]) / 2 for a, b in zip(pts, pts[1:])) / (pts[-1][0] - pts[0][0])
    zero = D > 0.5
    m = (2 * round((D - 1) / 2) + 1) if zero else 0
    preds.append({"id": f["id"], "p": f["p"], "q": f["q"], "r": f["r"], "D": round(D, 4),
                  "prediction": "central zero" if zero else "no central zero", "m_est": m,
                  "control": f["id"] == 1})
    print(f"field {f['id']:2d} (p,q,r)=({f['p']},{f['q']},{f['r']:+d})  D = {D:+.3f}  ->  {preds[-1]['prediction']}"
          + (f", m = {m}" if zero else "") + ("   [control]" if f["id"] == 1 else ""))
json.dump(preds, open("predictions.json", "w"), indent=1)
