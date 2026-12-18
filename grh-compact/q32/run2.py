import cypari2, sys
pari = cypari2.Pari(); pari.allocatemem(4*10**9); pari.set_real_precision(38)
pari('read("search2.gp")')
print("found:", pari(f"run2({sys.argv[1]}, {sys.argv[2]}, {sys.argv[3]}, {sys.argv[4]})"))
