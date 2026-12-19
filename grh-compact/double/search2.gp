\\ Characters psi of the ray class group of K = Q(sqrt D), modulus c (rational) x inf (sigma-stable), with
\\   psi(g + sigma g) = 0 for all classes g   (anti-invariant)
\\   psi(l O_K) = 1/2 for inert primes l       (symplectic: psi restricted to Q is omega_K)
\\ found by solving the conditions with bnrchar, then filtered by order ORD.
solvechars(K, D, c, inf, ORD) = {
  my(bnr = iferr(bnrinit(K, [c, inf], 1), E, 0)); if(bnr == 0, return([]));
  my(cyc = bnr.cyc, r = #cyc, sig = -y, G = List(), V = List());
  if(r == 0 || cyc[1] % ORD, return([]));
  for(i = 1, r, my(gi = bnr.gen[i], s = bnrisprincipal(bnr, nfgaloisapply(K, sig, gi), 0));
    my(col = vectorv(r, j, (j == i)) + s); listput(G, col); listput(V, 0));
  my(k = 0);
  forprime(l = 3, 2000, if(c % l == 0 || kronecker(D, l) != -1, next);
    listput(G, bnrisprincipal(bnr, idealhnf(K, l), 0)); listput(V, 1/2); k++; if(k >= 12, break));
  my(chs = iferr(bnrchar(bnr, Mat(Vec(G)), Vec(V)), E, []));
  [bnr, select(v -> charorder(bnr, v) == ORD, chs)] };
run2(ORD, WANT, Dmax, lmax) = {
  my(found = 0, seen = Map());
  forsquarefree(D = 2, Dmax, my(Dv = D[1]); if(!issquarefree(Dv), next);
    my(K = bnfinit(y^2 - Dv, 1), dk = abs(quaddisc(Dv)));
    forprime(l = 3, lmax, if((l + 1) % ORD != 0 || kronecker(Dv, l) != -1 || dk % l == 0, next);
      foreach([l * dk, 2 * l * dk], c,
        foreach([[0,0], [1,1]], inf,
          my(res = solvechars(K, Dv, c, inf, ORD)); if(#res == 0 || #res[2] == 0, next);
          my(bnr = res[1], v = res[2][1], L = lfuncreate([bnr, v]), N = lfunparams(L)[1]);
          if(mapisdefined(seen, [Dv, N]), next); mapput(seen, [Dv, N], 1);
          my(W = round(real(lfunrootres(L)[3])));
          printf("D=%d l=%d c=%d inf=%s  #chars=%d  conductor=%d  W=%d", Dv, l, c, inf, #res[2], N, W);
          if(W == -1, printf("  ord_1/2=%d  L'(1/2)=%.10f", lfunorderzero(L), real(lfun(L, 1/2, 1))); found++);
          print();
          if(found >= WANT, return(found))))));
  found };
