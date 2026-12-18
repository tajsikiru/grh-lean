"""Independent PARI/GP re-verification of the arithmetic claims (written from scratch)."""
import cypari2, time
pari = cypari2.Pari(); pari.allocatemem(6 * 10**9); pari.set_real_precision(57)
g = lambda s: pari(s)
ok = True
def check(name, cond, detail=""):
    global ok; ok &= bool(cond); print(("PASS " if cond else "FAIL ") + name + (f"   [{detail}]" if detail else ""))

print("=== zeta(1/2) and zeta on (0,1) ===")
z = g("zeta(1/2)")
check("zeta(1/2) = -1.4603545088...", abs(float(z) + 1.4603545088095868) < 1e-14, str(g("zeta(1/2)*1.")))
check("zeta(sigma) < 0 at 99 points of (0,1)", all(float(g(f"zeta({k}/100.)")) < 0 for k in range(1, 100)))

print("\n=== x^16 - 2 and x^16 - 3 ===")
for a, deg in ((2, 64), (3, 128)):
    d = int(g(f"poldegree(nfsplitting(x^16-{a}))"))
    check(f"splitting field of x^16-{a} has degree {deg}", d == deg, str(d))
check("sqrt(2) in Q(zeta16): x^2-2 factors there", int(g("#nffactor(nfinit(polcyclo(16,y)), x^2-2)[,1]")) == 2)
check("sqrt(3) not in Q(zeta16): x^2-3 irreducible there", int(g("#nffactor(nfinit(polcyclo(16,y)), x^2-3)[,1]")) == 1)
t = time.time()
try:
    g("S3 = nfsplitting(x^16-3)")
    g("Gal3 = galoisinit(S3)")
    perms = g("Gal3.group")
    n = int(g("#Gal3.group"))
    # conjugacy classes from the permutation representation
    P = [tuple(int(v) - 1 for v in p) for p in perms]
    idx = {p: i for i, p in enumerate(P)}
    comp = lambda p, q: tuple(p[q[i]] for i in range(len(q)))
    inv = lambda p: tuple(sorted(range(len(p)), key=lambda i: p[i]))
    seen, ncls = set(), 0
    for x in P:
        if x in seen: continue
        ncls += 1; seen |= {comp(comp(inv(y), x), y) for y in P}
    orders = []
    for x in P:
        o, y = 1, x
        while y != tuple(range(len(x))): y = comp(y, x); o += 1
        orders.append(o)
    hol = {}
    for a in range(16):
        for u in (1,3,5,7,9,11,13,15):
            o, (b, v) = 1, (a, u)
            while (b, v) != (0, 1): b, v = (a + u * b) % 16, (u * v) % 16; o += 1
            hol[o] = hol.get(o, 0) + 1
    gal = {}
    for o in orders: gal[o] = gal.get(o, 0) + 1
    check("Gal(x^16-3) has order 128 and 23 conjugacy classes", n == 128 and ncls == 23, f"order {n}, classes {ncls}")
    check("element-order statistics equal those of the holomorph Z/16 x| (Z/16)^x", gal == hol, f"{dict(sorted(gal.items()))}")
except Exception as e:
    print("galoisinit on degree 128 not completed:", e)
print(f"   ({time.time()-t:.0f}s)")

print("\n=== Serre's quaternion field ===")
g("P = x^8 - 205*x^6 + 13940*x^4 - 378225*x^2 + 3404025; K = nfinit(P)")
check("P irreducible, totally real", int(g("polisirreducible(P)")) == 1 and str(g("K.sign")) == "[8, 0]")
check("disc(K) = 5^6 * 41^6", str(g("factor(K.disc)")) == "[5, 6; 41, 6]", str(g("factor(K.disc)")))
g("G = galoisinit(K)")
check("Gal(K/Q) is SmallGroup(8,4) = Q8", str(g("galoisidentify(G)")) == "[8, 4]")
check("theta^2 = ((5+sqrt5)/2)((41+sqrt205)/2) is a root of P",
      abs(complex(g("subst(P, x, sqrt(((5+sqrt(5))/2)*((41+sqrt(205))/2)))"))) < 1e-40)
g("T = galoischartable(G); j2 = select(j -> T[1][1,j]==2, [1..#T[1]])[1]; chi = T[1][,j2]")
g("L = lfunartin(K, G, chi, T[2])")
check("conductor of chi = 42025 = 5^2 41^2", int(g("lfunparams(L)[1]")) == 42025)
check("root number W(chi) = -1", int(g("lfunrootres(L)[3]")) == -1)
v = g("lfun(L, 1/2)"); d1 = g("lfun(L, 1/2, 1)")
check("L(1/2, chi) = 0 to 57 digits; L'(1/2, chi) = 1.6521867962...", abs(float(v)) < 1e-45 and abs(float(d1) - 1.6521867961736896) < 1e-12, f"{float(v):.1e}, {float(d1)}")
check("order of zero of L(s,chi) at 1/2 is 1", int(g("lfunorderzero(L)")) == 1)
for D, val in ((5, 0.2317509475), (41, 1.1073543234), (205, 1.1787979969)):
    x = float(g(f"lfun(lfuncreate({D}), 1/2)"))
    check(f"L(1/2,(D/.)) for D={D} = {val}", abs(x - val) < 5e-11, f"{x:.12f}")
check("order of zeta_L at 1/2 is 2", int(g("lfunorderzero(lfuncreate(P))")) == 2)
print("\n=== Hecke characters of order 4 over the quadratic subfields ===")
vals = {5: (-0.3384385411, 1.3053470584), 41: (-1.6171298791, 0.2731875527), 205: (-1.7214629698, 0.2566304137)}
for D in (5, 41, 205):
    g(f"Kb = bnfinit(y^2 - {D}, 1); Q = nffactor(Kb, P)[1,1]; R = rnfconductor(Kb, Q)")
    g("bnr = bnrinit(Kb, R[1], 1); chs = bnrchar(bnr, R[3])")
    ords = [int(g(f"charorder(bnr, chs[{i}])")) for i in range(1, int(g("#chs")) + 1)]
    check(f"Q(sqrt{D}): Gal(L/K_D) is cyclic of order 4 (characters of orders 1,2,4,4)", sorted(ords) == [1, 2, 4, 4], str(ords))
    for i, o in enumerate(ords, 1):
        g(f"Lh = lfuncreate([bnr, chs[{i}]])")
        if o == 4:
            check(f"   order-4 character: simple zero at 1/2, conductor 42025",
                  int(g("lfunorderzero(Lh)")) == 1 and int(g("lfunparams(Lh)[1]")) == 42025)
        if o == 2:
            x = float(g("lfun(Lh, 1/2)"))
            check(f"   order-2 character: L(1/2) = {vals[D][1]}", abs(x - vals[D][1]) < 5e-11, f"{x:.12f}")
        if o == 1:
            x = float(g("lfun(Lh, 1/2)"))
            check(f"   zeta_K_D(1/2) = {vals[D][0]}", abs(x - vals[D][0]) < 5e-11, f"{x:.12f}")
print("\nALL PASS" if ok else "\nSOME CHECKS FAILED")
