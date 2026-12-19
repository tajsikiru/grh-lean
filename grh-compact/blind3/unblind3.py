"""Stage 3 of the third test: truth from PARI, prediction B from the zeros, and the score."""
import cypari2, json, math, cmath, time
pari = cypari2.Pari(); pari.allocatemem(6*10**9); pari.set_real_precision(30)
F = json.load(open("fields3.json")); P = {x["id"]: x for x in json.load(open("predictions3.json"))}
U1, U2 = math.log(1e4), math.log(1e9); out = []
def wmean(gm): return (cmath.exp(1j*gm*U2) - cmath.exp(1j*gm*U1)) / (1j*gm*(U2-U1))
for f in F:
    t = time.time()
    pari(f"K = nfinit({f['poly']}); G = galoisinit(K); T = galoischartable(G);"
         f"j2 = select(j -> T[1][1,j]==2, [1..#T[1]])[1]; L = lfunartin(K, G, T[1][,j2], T[2])")
    W = int(round(float(pari("real(lfunrootres(L)[3])")))); N = int(pari("lfunparams(L)[1]"))
    o = int(pari("lfunorderzero(L)"))
    zs = [float(z) for z in pari("lfunzeros(L, [0, 40])")]
    Dz = sum(1.0 if abs(gm) < 1e-9 else (wmean(gm) / complex(0.5, gm)).real for gm in zs)
    low = min([z for z in zs if z > 1e-9], default=float('nan'))
    pr = P[f["id"]]; hitA = (o > 0) == (pr["prediction"] == "central zero"); hitB = abs(pr["Dbar"] - Dz) < 0.05
    out.append({"id": f["id"], "D": f["D"], "conductor": N, "W": W, "ord": o, "Dbar": pr["Dbar"], "D_zeros": round(Dz, 4),
                "gamma1": low, "n_zeros": len(zs), "A": hitA, "B": hitB})
    print(f"field {f['id']:2d} D={f['D']:3d} cond {N:>10d} W={W:+d} ord={o}  D̄={pr['Dbar']:+.3f}  zeros: {Dz:+.3f}  "
          f"γ1={low:.3f}  A {'✓' if hitA else '✗'}  B {'✓' if hitB else '✗'}  ({time.time()-t:.0f}s)", flush=True)
json.dump(out, open("truth3.json", "w"), indent=1)
import numpy as np
a = np.array([x["Dbar"] for x in out]); b = np.array([x["D_zeros"] for x in out])
print(f"\nPrediction A: {sum(x['A'] for x in out)} / 24 correct")
print(f"Prediction B: {sum(x['B'] for x in out)} / 24 within 0.05; correlation {np.corrcoef(a,b)[0,1]:.5f}, "
      f"mean |diff| {np.abs(a-b).mean():.4f}, max {np.abs(a-b).max():.4f}")
print("root numbers:", {w: sum(x['W'] == w for x in out) for w in (-1, 1)})
r = a - b
T2 = json.load(open("../blind2/truth2.json")); r2 = np.mean([x["Dbar"] - x["D_zeros"] for x in T2])
C1 = -0.016 <= r.mean() <= -0.006; C2 = int((r < 0).sum()) >= 22; C3 = abs((r2 - r.mean()) - 0.0193) <= 0.005
print(f"Prediction C1: mean residual {r.mean():+.4f} (sd {r.std(ddof=1):.4f}) in [-0.016,-0.006]: {C1}")
print(f"Prediction C2: {int((r<0).sum())} / 24 negative (need 22): {C2}")
print(f"Prediction C3: test-2 mean minus this mean = {r2 - r.mean():.4f} (predicted 0.0193 +- 0.005): {C3}")
