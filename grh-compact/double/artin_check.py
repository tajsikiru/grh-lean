"""Pin a scanned character by its class field (a polynomial, independent of PARI's choice of generators), then
recompute L(1/2) from the Artin L-function of that field at two precisions."""
import cypari2, sys
pari = cypari2.Pari(); pari.allocatemem(4*10**9); pari.set_real_precision(57)
D, c, inf, N0 = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
pari('read("search2.gp")')
for attempt in range(6):
    pari(f"K = bnfinit(y^2 - {D}, 1); res = solvechars(K, {D}, {c}, {inf}, 4); bnr = res[1]")
    hit = [i for i in range(1, int(pari('#res[2]')) + 1)
           if int(pari(f"lfunparams(lfuncreate([bnr, res[2][{i}]]))[1]")) == N0]
    vals = [(i, float(pari(f"real(lfun(lfuncreate([bnr, res[2][{i}]]), 1/2))"))) for i in hit]
    cand = [t for t in vals if 1e-12 < abs(t[1]) < 1e-3]; best = cand[0] if cand else None
    print("Hecke characters with this conductor:", [(i, f"{v:.4e}") for i, v in vals], flush=True)
    if best: break
pari(f"F = polredbest(bnrclassfield(bnr, charker(bnr.cyc, res[2][{best[0]}]), 2))")
print("field:", pari("F"), " Galois", pari("galoisidentify(galoisinit(nfinit(F)))"), " real roots", pari("polsturm(F)"))
for prec in (57, 76):
    pari.set_real_precision(prec)
    pari("Kf = nfinit(F); G = galoisinit(Kf); T = galoischartable(G); j2 = select(j -> T[1][1,j]==2, [1..#T[1]])[1];"
         "L = lfunartin(Kf, G, T[1][,j2], T[2]); Li = lfuninit(L, [1/2, 0, 1])")
    print(f"Artin, {prec} digits: conductor {pari('lfunparams(L)[1]')}, feq {pari('lfuncheckfeq(Li)')}, W {pari('lfunrootres(L)[3]')}")
    print("  L(1/2) =", pari("lfun(Li, 1/2)"), "\n  zeros in [0, 0.01]:", pari("lfunzeros(Li, [0, 0.01])"), " ord", pari("lfunorderzero(Li)"), flush=True)
