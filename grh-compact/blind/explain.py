"""Post-unblinding analysis: predict each field's D from the actual zeros of L(s, chi).
By the explicit formula, D(x) = (1/2) * sum_rho x^{i gamma}/rho (rho = 1/2 + i gamma over zeros of L(s,chi);
the quadratic characters cancel). We take the logarithmic mean over 1e4..1e9 analytically:
mean of e^{i g u} over u in [U1,U2] = (e^{i g U2} - e^{i g U1}) / (i g (U2-U1)), and = 1 at g = 0."""
import cypari2, json, math, cmath
pari = cypari2.Pari(); pari.allocatemem(4*10**9); pari.set_real_precision(30)
F = json.load(open("fields.json")); P = {x["id"]: x for x in json.load(open("predictions.json"))}
U1, U2 = math.log(1e4), math.log(1e9); res = []
for f in F:
    pari(f"K = nfinit({f['poly']}); G = galoisinit(K); T = galoischartable(G);"
         f"j2 = select(j -> T[1][1,j]==2, [1..#T[1]])[1]; L = lfunartin(K, G, T[1][,j2], T[2])")
    Tmax = 40
    zs = [float(z) for z in pari(f"lfunzeros(L, [0, {Tmax}])")]   # includes 0 for a central zero
    def mean(g):
        if abs(g) < 1e-12: return 1.0
        return (cmath.exp(1j * g * U2) - cmath.exp(1j * g * U1)) / (1j * g * (U2 - U1))
    D = 0.0
    for gam in zs:
        if abs(gam) < 1e-9:
            D += 0.5 * 2 * 1.0                     # central zero: (1/2) * 1/(1/2)
        else:                                      # pair 1/2 ± i gamma
            D += 0.5 * 2 * (mean(gam) / complex(0.5, gam)).real
    low = [g for g in zs if g > 1e-9][:1]
    res.append((f["id"], P[f["id"]]["D"], D, low[0] if low else None, len(zs)))
    print(f"field {f['id']:2d}: measured D = {P[f['id']]['D']:+.3f}   from zeros (|gamma| <= {Tmax}): {D:+.3f}   "
          f"lowest non-central gamma = {low[0] if low else float('nan'):.4f}   ({len(zs)} zeros)", flush=True)
json.dump(res, open("explain.json", "w"))
import numpy as np
a = np.array([r[1] for r in res]); b = np.array([r[2] for r in res])
print(f"\ncorrelation measured vs zero-predicted D: {np.corrcoef(a, b)[0,1]:.3f};  mean |difference| {np.abs(a-b).mean():.3f}")
