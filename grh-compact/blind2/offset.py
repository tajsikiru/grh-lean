import cypari2, json, math, cmath
pari = cypari2.Pari(); pari.allocatemem(6*10**9); pari.set_real_precision(30)
F = {f["id"]: f for f in json.load(open("fields2.json"))}; T = {t["id"]: t for t in json.load(open("truth2.json"))}
U1, U2 = math.log(1e4), math.log(1e9)
def wmean(gm): return (cmath.exp(1j*gm*U2) - cmath.exp(1j*gm*U1)) / (1j*gm*(U2-U1))
for i in (1, 8, 3, 12):
    f = F[i]
    pari(f"K = nfinit({f['poly']}); G = galoisinit(K); T = galoischartable(G);"
         f"j2 = select(j -> T[1][1,j]==2, [1..#T[1]])[1]; L = lfunartin(K, G, T[1][,j2], T[2])")
    zs = [float(z) for z in pari("lfunzeros(L, [0, 120])")]
    def Dz(H): return sum(1.0 if abs(g) < 1e-9 else (wmean(g)/complex(0.5, g)).real for g in zs if g <= H)
    print(f"field {i:2d}: measured {T[i]['Dbar']:+.4f} | zeros to 40: {Dz(40):+.4f}  to 80: {Dz(80):+.4f}  to 120: {Dz(120):+.4f}", flush=True)
