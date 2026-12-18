"""Stage 1 (blind): build quaternion fields L = K(sqrt(r*theta)), K = Q(sqrt p, sqrt q),
theta = (p + sqrt p)(q + sqrt(pq)). Record ONLY defining data. No root numbers, no L-values."""
import cypari2, json
pari = cypari2.Pari(); pari.allocatemem(2*10**9)
pairs = [(5, 41), (5, 29), (13, 17), (5, 61), (13, 29), (17, 53)]
rs = [1, -1, 2, -2, 3, -3, 6, -6, 7, -7, 11, -11]
out, seen = [], set()
for p, q in pairs:
    for r in rs:
        # minimal polynomial of sqrt(r * theta) over Q
        pol = pari(f"my(t = {r}*(x + {p})*(y + {q})); "
                   f"polredabs(polresultant(polresultant(z^2 - (({r})*(a + {p})*(b + {q})), a^2 - {p}, a), "
                   f"b^2 - {p*q}, b))")
        pol = pari(f"polredabs(subst({pol}, z, x))") if 'z' in str(pol) else pol
        if int(pari.poldegree(pol)) != 8 or not int(pari.polisirreducible(pol)): continue
        try:
            G = pari.galoisinit(pari.nfinit(pol)); gid = str(pari.galoisidentify(G))
        except Exception:
            continue
        if gid != "[8, 4]": continue
        key = str(pol)
        if key in seen: continue
        seen.add(key)
        disc = [[int(f[0]), int(f[1])] for f in pari(f"factor(nfdisc({pol}))~")]
        out.append({"id": len(out) + 1, "p": p, "q": q, "r": r, "poly": key, "disc": disc,
                    "real_roots": int(pari(f"polsturm({pol})"))})
print(len(out), "Q8 fields")
for f in out: print(f["id"], f["p"], f["q"], f["r"], f["real_roots"], f["disc"])
json.dump(out, open("fields.json", "w"), indent=1)
