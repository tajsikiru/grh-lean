import cypari2, itertools, cmath, math
pari = cypari2.Pari(); pari.allocatemem(4*10**9); pari.set_real_precision(38)
pari('read("search2.gp")'); g = lambda s: pari(s)
g("K = bnfinit(y^2 - 3, 1); res = solvechars(K, 3, 372, [0,0], 8); bnr = res[1]; ch = res[2][1]")
g("F16 = polredbest(bnrclassfield(bnr, charker(bnr.cyc, ch), 2)); Nf = nfinit([F16, 10^5]); Ga = galoisinit(Nf)")
print("Q16 candidate: degree", g("poldegree(F16)"), " group id", g("galoisidentify(Ga)"), " (SmallGroup(16,9) = Q16)")
print("conductor ideal:", g("idealfactor(K, bnrconductor(bnr, ch)[1])"))
for j in range(8):
    g(f"L = lfuncreate([bnr, {j}*ch])")
    o = int(g("lfunorderzero(L)")); W = int(round(float(g("real(lfunrootres(L)[3])"))))
    print(f"  ch^{j} ({'odd' if j%2 else 'even'}): W={W:+d} ord={o} conductor={int(g('lfunparams(L)[1]'))}")
# mu values of the Odù of C16 on the Q32 zero pattern n_j = 1 for j in {3,5,11,13}
N = 16; z = cmath.exp(2j*math.pi/N); n = [1 if j in (3,5,11,13) else 0 for j in range(N)]
pairs = [(h, h+8) for h in range(8)]
mus, smus = [], []
for bits in itertools.product([0,1], repeat=8):
    A = [p[b] for p, b in zip(pairs, bits)]
    if 0 not in A: continue
    mu = sum(abs(sum(z**(-j*a) for a in A))**2 * n[j] for j in range(N)) / N
    mus.append(mu)
    if all(((8 - a) % 16) in A for a in A if a != 0): smus.append(mu)
print(f"Q32 pattern: mu over the 128 Odù containing 1: min {min(mus):.4f}, max {max(mus):.4f}; "
      f"over the 16 symmetric Odù: min {min(smus):.4f}, max {max(smus):.4f}")
# residues on Q32
chi = lambda k, r: 2*math.cos(2*math.pi*k*r/16)
for r in range(9):
    R = -(chi(3, r) + chi(5, r)) / 32
    print(f"  R(x^{r}) = {R:+.5f}")
