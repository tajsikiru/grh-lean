"""Fields 3 and 10 of the third test: is the zero near 1/2 a genuine pair off the centre, or a double central zero?"""
import cypari2, json
pari = cypari2.Pari(); pari.allocatemem(6*10**9)
F = {f["id"]: f for f in json.load(open("fields3.json"))}
for fid in (3, 10):
    for prec in (38, 57):
        pari.set_real_precision(prec)
        pari(f"K = nfinit({F[fid]['poly']}); G = galoisinit(K); T = galoischartable(G);"
             f"j2 = select(j -> T[1][1,j]==2, [1..#T[1]])[1]; L = lfunartin(K, G, T[1][,j2], T[2]); Li = lfuninit(L, [1/2, 0, 1])")
        print(f"field {fid} prec {prec}: feq check {pari('lfuncheckfeq(Li)')}, W = {pari('lfunrootres(L)[3]')}")
        print("   L(1/2) =", pari("lfun(Li, 1/2)"), "  L''(1/2) =", pari("lfun(Li, 1/2, 2)"))
        print("   zeros in [0, 0.05]:", pari("lfunzeros(Li, [0, 0.05])"), " ord =", pari("lfunorderzero(Li)"))
