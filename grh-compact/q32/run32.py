import cypari2, sys, time, json
pari = cypari2.Pari(); pari.allocatemem(4*10**9)
pari('read("search2.gp")'); pari('read("race32.gp")')
pari("K = bnfinit(y^2 - 6, 1); res = solvechars(K, 6, 1488, [0,0], 16); bnr = res[1]; ch = res[2][1]")
X = int(sys.argv[1]); t = time.time()
out = pari(f"race32(K, bnr, ch, {X}, 600)")
rows = [[float(v) for v in r] for r in out]
json.dump(rows, open(f"race32_{X}.json", "w"))
print(f"X = {X}: done in {time.time()-t:.0f}s; last row {rows[-1]}")
