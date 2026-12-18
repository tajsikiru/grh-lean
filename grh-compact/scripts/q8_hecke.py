import cypari2
pari = cypari2.Pari(); pari.allocatemem(2*10**9); pari.set_real_precision(38)
gp = lambda s: pari(s)
gp("P = x^8 - 205*x^6 + 13940*x^4 - 378225*x^2 + 3404025")
for D in (5, 41, 205):
    gp(f"Kb = bnfinit(y^2 - {D}, 1)")
    gp("Q = nffactor(Kb, P)[1,1]")
    gp("R = rnfconductor(Kb, Q)")
    gp("bnr = bnrinit(Kb, R[1], 1); H = R[3]")
    print(f"Q(sqrt{D}): conductor norm {gp('idealnorm(Kb, R[1][1])')}, arch {gp('R[1][2]')}, "
          f"cyc {gp('bnr.cyc')}, H {gp('H')}")
    gp("chars = bnrchar(bnr, H)")
    for k in range(1, int(gp("#chars"))+1):
        o = gp(f"charorder(bnr, chars[{k}])")
        if int(o) == 1: continue
        gp(f"Lh = lfuncreate([bnr, chars[{k}]])")
        print(f"   char {gp(f'chars[{k}]')} order {o}: L(1/2) = {gp('lfun(Lh, 1/2)')}, "
              f"ord_1/2 = {gp('lfunorderzero(Lh)')}, conductor {gp('lfunparams(Lh)[1]')}")
