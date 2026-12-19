"""Recheck a small central value at two precisions, with the functional-equation check and the zeros nearest 1/2."""
import cypari2, sys
pari = cypari2.Pari(); pari.allocatemem(3*10**9)
D, c, inf, ch = sys.argv[1:5]
pari('read("search2.gp")')
for prec in (38, 57):
    pari.set_real_precision(prec)
    pari(f"K = bnfinit(y^2 - {D}, 1); bnr = bnrinit(K, [{c}, {inf}], 1); L = lfuncreate([bnr, {ch}]); Li = lfuninit(L, [1/2, 0, 1])")
    print(prec, "N =", pari("lfunparams(L)[1]"), "feq", pari("lfuncheckfeq(Li)"), "W", pari("lfunrootres(L)[3]"),
          "\n  L(1/2) =", pari("lfun(Li, 1/2)"), " L''(1/2) =", pari("lfun(Li, 1/2, 2)"),
          "\n  zeros [0,0.05]:", pari("lfunzeros(Li, [0, 0.05])"), " ord", pari("lfunorderzero(Li)"), flush=True)
