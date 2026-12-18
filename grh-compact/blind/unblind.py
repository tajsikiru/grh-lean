"""Stage 3: truth from PARI, then score."""
import cypari2, json
pari = cypari2.Pari(); pari.allocatemem(4*10**9); pari.set_real_precision(38)
F = json.load(open("fields.json")); P = {x["id"]: x for x in json.load(open("predictions.json"))}
truth = []
for f in F:
    pari(f"K = nfinit({f['poly']}); G = galoisinit(K); T = galoischartable(G);"
         f"j2 = select(j -> T[1][1,j]==2, [1..#T[1]])[1]; L = lfunartin(K, G, T[1][,j2], T[2])")
    W = int(round(float(pari("real(lfunrootres(L)[3])"))))
    N = int(pari("lfunparams(L)[1]"))
    o = int(pari("lfunorderzero(L)"))
    quad = [float(pari(f"lfun(lfuncreate({d}), 1/2)")) for d in (f['p'], f['q'], f['p']*f['q'])]
    truth.append({"id": f["id"], "W": W, "conductor": N, "ord": o, "quadratic_L_half": quad})
    pr = P[f["id"]]
    hit = (o > 0) == (pr["prediction"] == "central zero")
    print(f"field {f['id']:2d} ({f['p']},{f['q']},{f['r']:+3d}) cond {N:>12d}  W={W:+d}  ord={o}   D={pr['D']:+.3f}  "
          f"pred: {pr['prediction']:<16s} {'CORRECT' if hit else 'WRONG'}{'  [control]' if pr['control'] else ''}", flush=True)
json.dump(truth, open("truth.json", "w"), indent=1)
sc = [(t["ord"] > 0) == (P[t["id"]]["prediction"] == "central zero") for t in truth if not P[t["id"]]["control"]]
print(f"\nSCORE (excluding control): {sum(sc)} / {len(sc)} correct")
