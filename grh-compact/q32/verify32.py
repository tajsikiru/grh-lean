import cypari2, time
pari = cypari2.Pari(); pari.allocatemem(6*10**9); pari.set_real_precision(38)
pari('read("search2.gp")')
g = lambda s: pari(s)
ok = True
def check(name, c, d=""):
    global ok; ok &= bool(c); print(("PASS " if c else "FAIL ") + name + (f"   [{d}]" if d else ""), flush=True)
g("K = bnfinit(y^2 - 6, 1); res = solvechars(K, 6, 1488, [0,0], 16); bnr = res[1]; ch = res[2][1]")
print("ray class group", g("bnr.cyc"), " character =", g("ch"))
check("ch has order 16", int(g("charorder(bnr, ch)")) == 16)
# anti-invariance and symplecticity on all primes up to 5000 (beyond the 12 used to solve)
bad_a = int(g("my(b=0); forprime(p=2,5000, if(1488%p==0 || kronecker(24,p)!=1, next); my(P=idealprimedec(K,p)); if(frac(chareval(bnr,ch,P[1])+chareval(bnr,ch,P[2]))!=0, b++)); b"))
bad_s = int(g("my(b=0); forprime(p=2,5000, if(1488%p==0 || kronecker(24,p)!=-1, next); if(chareval(bnr,ch,idealhnf(K,p))!=1/2, b++)); b"))
check("anti-invariant: ch(P) ch(P') = 1 for every split p < 5000", bad_a == 0, f"{bad_a} failures")
check("symplectic: ch(p O_K) = -1 for every inert p < 5000", bad_s == 0, f"{bad_s} failures")
# the field: class field of ch, Galois group over Q
t = time.time()
try:
    g("Hsub = charker(bnr.cyc, ch); Pol = bnrclassfield(bnr, Hsub, 2); Pol = polredbest(Pol)")
    deg = int(g("poldegree(Pol)"))
    g("Nf = nfinit([Pol, 10^6]); Gal = galoisinit(Nf)")
    gid = str(g("galoisidentify(Gal)"))
    check("class field of ch has degree 32 over Q", deg == 32, str(deg))
    check("its Galois group is SmallGroup(32,20) = generalised quaternion Q32", gid == "[32, 20]", gid)
except Exception as e:
    print("field construction:", e)
print(f"   ({time.time()-t:.0f}s)")
# Hecke orders on all 16 characters of the cyclic layer: ch^j, j = 0..15
print("Hecke L-functions of ch^j over K = Q(sqrt 6) at s = 1/2:")
odd_ok, even_ok = True, True
for j in range(16):
    g(f"L = lfuncreate([bnr, {j}*ch])")
    o = int(g("lfunorderzero(L)")); W = int(round(float(g("real(lfunrootres(L)[3])"))))
    val = float(g("real(lfun(L, 1/2))")) if o == 0 else 0.0
    print(f"   j={j:2d}  {'odd ' if j%2 else 'even'}  W={W:+d}  ord={o}" + (f"  L(1/2)={val:+.8f}" if o == 0 else ""), flush=True)
    if j % 2: odd_ok &= (o == 1 and W == -1)
    else: even_ok &= (o == 0)
check("all 8 odd characters: root number -1 and a simple zero at 1/2", odd_ok)
check("all 8 even characters: no zero at 1/2", even_ok)
print("ALL PASS" if ok else "SOME CHECKS FAILED")
