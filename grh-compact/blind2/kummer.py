"""For each field: biquadratic subfield B = Q(sqrt d1, sqrt d2), and theta in B with L = B(sqrt theta).
theta is written as N(t)/den, t = sqrt d2 + k sqrt d1 the generator of B. Also the PARI class of every
prime below 1000 and of every prime dividing disc(F) or den (from idealprimedec). No L-functions."""
import cypari2, json
pari = cypari2.Pari(); pari.allocatemem(4*10**9); g = lambda s: pari(s)
F = json.load(open("fields2.json"))
for f in F:
    d1, d2 = f["quadratic_subfields"][0], f["quadratic_subfields"][1]
    g(f"F = {f['poly']}; C = polcompositum(x^2 - {d1}, x^2 - {d2}, 1)[1]; R = subst(C[1], x, y); k = C[4]")
    g("nB = nfinit(R); fac = nffactor(nB, F)[,1]; q = fac[1]")
    assert int(g("poldegree(q)")) == 2 and int(g("#fac")) == 4
    g("a = polcoeff(q, 1); b = polcoeff(q, 0); th = lift(a^2 - 4*b); den = denominator(content(th)); num = th * den")
    coeffs = [str(g(f"polcoeff(num, {i}, y)")) for i in range(4)]
    f.update({"d1": d1, "d2": d2, "k": int(g("k")), "den": str(g("den")), "theta_num": coeffs})
    g("Kf = nfinit(F)")
    special = set(int(p) for p in g("primes([2, 999])"))
    special |= set(int(p) for p in g("factor(poldisc(F))[,1]"))
    special |= set(int(p) for p in g("factor(den)[,1]")) if int(g("den")) > 1 else set()
    qs = f["quadratic_subfields"]
    def cls(p):
        if int(g(f"valuation(nfdisc(F), {p})")) > 0: return -1
        fd = int(g(f"idealprimedec(Kf, {p})[1].f"))
        if fd == 1: return 0
        if fd == 2: return 1
        return 2 if int(g(f"kronecker({qs[0]},{p})")) == 1 else 3 if int(g(f"kronecker({qs[1]},{p})")) == 1 else 4
    with open(f"tab{f['id']}.txt", "w") as t:
        for p in sorted(special): t.write(f"{p} {cls(p)}\n")
    f["n_special"] = len(special); f["max_special"] = max(special)
    print(f["id"], "d1,d2,k =", d1, d2, f["k"], " den digits", len(f["den"]), " theta digits", max(len(c) for c in coeffs),
          " special primes", len(special), " max", max(special), flush=True)
json.dump(F, open("fields2.json", "w"), indent=1)
