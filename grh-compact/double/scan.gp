\\ Bounded search for a double central zero: quaternion (order-4, anti-invariant, symplectic) characters psi
\\ of real quadratic fields; for each L(s, psi) = L(s, Ind psi) with root number +1, record L(1/2).
read("search2.gp");
scan(Dlo, Dhi, step, lmax, Nmax, fname) = {
  my(seen = Map());
  forstep(Dv = Dlo, Dhi, step, if(!issquarefree(Dv), next);
    my(K = bnfinit(y^2 - Dv, 1), dk = abs(quaddisc(Dv)));
    forprime(l = 3, lmax, if((l + 1) % 4 != 0 || kronecker(Dv, l) != -1 || dk % l == 0, next);
      foreach([l * dk, 2 * l * dk], c, foreach([[0,0], [1,1]], inf,
        my(res = iferr(solvechars(K, Dv, c, inf, 4), E, [])); if(#res == 0 || #res[2] == 0, next);
        my(bnr = res[1]);
        foreach(res[2], v,
          my(L = iferr(lfuncreate([bnr, v]), E, 0)); if(L == 0, next);
          my(N = lfunparams(L)[1]); if(N > Nmax || mapisdefined(seen, [Dv, N]), next); mapput(seen, [Dv, N], 1);
          my(W = iferr(round(real(lfunrootres(L)[3])), E, 0)); if(W != 1, next);
          my(Li = lfuninit(L, [1/2, 0, 1]), v0 = real(lfun(Li, 1/2)), o = lfunorderzero(Li));
          write(fname, Dv, " ", l, " ", c, " ", inf, " ", N, " ", v, " ", o, " ", v0)))))) };
