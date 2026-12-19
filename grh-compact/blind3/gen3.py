"""Third blind test, stage 1: 24 totally imaginary quaternion fields from new, independent base fields.
Each field is the class field of an order-4 ray class character psi of a real quadratic field K = Q(sqrt D)
that is anti-invariant and symplectic; distinct D, distinct biquadratic subfields.
NO L-function, root number or L-value is computed here."""
import cypari2, json, time
pari = cypari2.Pari(); pari.allocatemem(4*10**9)
pari('read("search2.gp")'); g = lambda s: pari(s)
old = {(5, 41, 205), (17, 53, 901)}
F2 = json.load(open("../blind2/fields2.json"))
used_D = {f["D"] for f in F2}
old |= {tuple(sorted(abs(q) for q in f["quadratic_subfields"])) for f in F2}
fields, seen, t0 = [], set(), time.time()
for D in [d for d in range(2, 600) if int(g(f"issquarefree({d})")) and d not in used_D]:
    if len(fields) >= 24: break
    g(f"K = bnfinit(y^2 - {D}, 1)"); dk = int(g(f"abs(quaddisc({D}))"))
    done = False
    for l in [int(v) for v in g("primes([3, 200])")]:
        if done: break
        if (l + 1) % 4 or int(g(f"kronecker({D}, {l})")) != -1 or dk % l == 0: continue
        for c in (l * dk, 2 * l * dk):
            if done: break
            for inf in ("[1,1]",):
                try:
                    res = g(f"solvechars(K, {D}, {c}, {inf}, 4)")
                except Exception:
                    continue
                if len(res) == 0 or len(res[1]) == 0: continue
                g(f"res = solvechars(K, {D}, {c}, {inf}, 4); bnr = res[1]; ch = res[2][1]")
                try:
                    g("F = polredbest(bnrclassfield(bnr, charker(bnr.cyc, ch), 2))")
                except Exception:
                    continue
                if int(g("poldegree(F)")) != 8: continue
                if str(g("galoisidentify(galoisinit(nfinit(F)))")) != "[8, 4]": continue
                quads = sorted(int(g(f"core(poldisc(nfsubfields(F, 2)[{i}][1]))")) for i in (1, 2, 3))
                key = tuple(abs(q) for q in quads)
                if key in seen or tuple(sorted(key)) in old: continue
                if int(g("polsturm(F)")) != 0: continue
                seen.add(key)
                fields.append({"id": len(fields) + 1, "D": D, "modulus": c, "inf": inf,
                               "chi": [int(v) for v in g("ch")], "poly": str(g("F")),
                               "quadratic_subfields": quads, "real_roots": int(g("polsturm(F)"))})
                print(fields[-1]["id"], D, c, inf, quads, fields[-1]["real_roots"], f"{time.time()-t0:.0f}s", flush=True)
                done = True
                break
json.dump(fields, open("fields3.json", "w"), indent=1)
print(len(fields), "fields")
