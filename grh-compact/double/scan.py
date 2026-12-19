import cypari2, sys
pari = cypari2.Pari(); pari.allocatemem(3*10**9); pari.set_real_precision(38)
pari('read("scan.gp")')
k = int(sys.argv[1]); pari(f'scan({2+k}, 3000, 2, 300, 2000000000, "scan{k}.txt")')
