\\ weighted prime counts by Frobenius class in the Q32 field, classes tracked: {1}, {-1}, {x^+-2}, {x^+-6}, all
rotidx(r) = r = r % 16; if(r == 0, 1, r == 8, 2, r == 2 || r == 14, 3, r == 6 || r == 10, 4, 0);
ptype(K, bnr, ch, p) = {
  if(1488 % p == 0, return([-1, 0]));                     \\ ramified or dividing the modulus: skip
  if(kronecker(24, p) == 1, return([1, round(16 * chareval(bnr, ch, idealprimedec(K, p)[1]))]));
  [0, 0] };                                                \\ inert
race32(K, bnr, ch, X, NCHK) = {
  my(chk = vector(NCHK, i, 10.^3 * (X / 10.^3)^((i - 1) / (NCHK - 1))), S = vector(5), out = vector(NCHK), ic = 1,
     small = List());
  forprime(p = 2, X,
    while(ic <= NCHK && chk[ic] < p, out[ic] = S; ic++);
    my(t = ptype(K, bnr, ch, p)); if(t[1] < 0, next);
    my(lp = log(p)); S[5] += lp;
    if(t[1] == 1, my(j = rotidx(t[2])); if(j, S[j] += lp));
    if(p^2 <= X, listput(small, [p, t])));
  while(ic <= NCHK, out[ic] = S; ic++);
  \\ prime powers p^m, m >= 2, added per checkpoint
  for(i = 1, NCHK, my(x = chk[i], T = out[i]);
    for(s = 1, #small, my(p = small[s][1], t = small[s][2], lp = log(p), m = 2, q = p^2);
      if(q > x, break);
      while(q <= x,
        T[5] += lp;
        my(j = if(t[1] == 1, rotidx(t[2] * m), if(m % 2 == 0, rotidx(8 * (m / 2)), 0)));
        if(j, T[j] += lp); m++; q *= p));
    out[i] = concat([x], T));
  out };
