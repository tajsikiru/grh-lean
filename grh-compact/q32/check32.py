import cypari2
pari = cypari2.Pari(); pari.allocatemem(6*10**9)
pari('read("search2.gp")'); pari('read("race32.gp")')
pari("K = bnfinit(y^2 - 6, 1); res = solvechars(K, 6, 1488, [0,0], 16); bnr = res[1]; ch = res[2][1]")
pari("Hsub = charker(bnr.cyc, ch); F32 = polredbest(bnrclassfield(bnr, Hsub, 2)); Nf = nfinit([F32, 10^5])")
bad = 0; n = 0
for p in pari("primes([5, 6000])"):
    p = int(p)
    if 1488 % p == 0: continue
    t = pari(f"ptype(K, bnr, ch, {p})"); typ, k = int(t[0]), int(t[1])
    f = int(pari(f"idealprimedec(Nf, {p})[1].f"))
    expect = 16 // __import__('math').gcd(k, 16) if typ == 1 else 4
    n += 1
    if f != expect: bad += 1; print("mismatch", p, typ, k, f)
print(f"checked {n} primes: {bad} mismatches between the order of Frob (from the character) and the residue degree in the Q32 field")
