"""Prediction of D1 = E({-1}) - E({1}) and D2 = E({x^±2}) - E({x^±6}) for the Q32 field,
(a) asymptotically from the central zeros alone and (b) over the window 1e4..X from all zeros up to height T."""
import cypari2, cmath, math, json, sys
pari = cypari2.Pari(); pari.allocatemem(3*10**9); pari.set_real_precision(30)
pari('read("search2.gp")')
pari("K = bnfinit(y^2 - 6, 1); res = solvechars(K, 6, 1488, [0,0], 16); bnr = res[1]; ch = res[2][1]")
X = float(sys.argv[1]); T = float(sys.argv[2]); U1, U2 = math.log(1e4), math.log(X)
chi = lambda k, r: 2 * math.cos(2 * math.pi * k * r / 16)        # Ind psi^k at the rotation x^r
coef = {}
for k in (1, 3, 5, 7):
    c1 = (1/32) * (chi(k, 8) - chi(k, 0))                          # |C| = 1 for {1}, {-1}
    c2 = (2/32) * (chi(k, 2) - chi(k, 6))                          # |C| = 2 for {x^±2}, {x^±6}
    coef[k] = (c1, c2)
def wmean(gm):
    return 1.0 if abs(gm) < 1e-12 else (cmath.exp(1j*gm*U2) - cmath.exp(1j*gm*U1)) / (1j*gm*(U2-U1))
asym = [0.0, 0.0]; win = [0.0, 0.0]; info = {}
for k in (1, 3, 5, 7):
    pari(f"L = lfuncreate([bnr, {k}*ch])")
    zs = [float(z) for z in pari(f"lfunzeros(L, [0, {T}])")]
    m = sum(1 for z in zs if abs(z) < 1e-9)
    S = 0.0
    for gm in zs:
        S += (2.0 if abs(gm) < 1e-9 else 2 * (wmean(gm) / complex(0.5, gm)).real)   # sum_rho x^{i g}/rho, both ±g
    for i in range(2):
        asym[i] += -coef[k][i] * 2 * m
        win[i] += -coef[k][i] * S
    info[k] = {"central_order": m, "n_zeros": len(zs), "lowest": min([z for z in zs if z > 1e-9], default=None)}
    print(f"psi^{k}: central order {m}, {len(zs)} zeros up to {T}, lowest non-central {info[k]['lowest']:.4f}", flush=True)
print(f"asymptotic prediction (central zeros only): D1 = {asym[0]:+.4f}, D2 = {asym[1]:+.4f}")
print(f"window 1e4..{X:.0e} prediction (all zeros up to {T}): D1 = {win[0]:+.4f}, D2 = {win[1]:+.4f}")
json.dump({"asym": asym, "window": win, "info": info}, open(f"pred32_{int(X)}.json", "w"))
