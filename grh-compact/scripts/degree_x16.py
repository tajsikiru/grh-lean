import cypari2
pari=cypari2.Pari(); pari.allocatemem(4*10**9)
for a in (2,3):
    # degree of Q(zeta16, a^(1/16)) = 8 * degree of x^16 - a over Q(zeta16)
    pari("K = nfinit(polcyclo(16,y))")
    fac = pari(f"nffactor(K, x^16 - {a})[,1]")
    degs = [int(pari.poldegree(f)) for f in fac]
    print(f"x^16-{a}: factors over Q(zeta16) of degrees {degs} -> splitting field degree {8*max(degs)}")
    print("   via nfsplitting:", pari(f"poldegree(nfsplitting(x^16 - {a}))"))
