# Blind test: reading central zeros of quaternion fields from their primes

Registered 18 December 2026 (Africa/Lagos), before any prime is counted and before any root number
or L-value of these fields is computed.

**Fields.** The 24 quaternion fields in `fields.json`: L = K(sqrt(r·θ)), K = Q(sqrt p, sqrt q),
θ = (p + sqrt p)(q + sqrt(pq)), (p, q) ∈ {(5, 41), (17, 53)}, r ∈ {±1, ±2, ±3, ±6, ±7, ±11}; each verified
by PARI to have Galois group Q8 (SmallGroup(8,4)). Field 1 is Serre's field, whose answer is already
known; it is a control and is excluded from the score.

**Data.** For each field, every prime p ≤ 10^9 is classified by its Frobenius class with `race8.c`
(validated against PARI's prime decomposition for all primes below 20000 in every field).

**Statistic.** E(x;C) = (ψ(x;C) − ψ(x)/8)/√x, ψ the weighted prime-power count.
D = logarithmic mean over 10^4 ≤ x ≤ 10^9 of E(x;{−1}) − E(x;{1}).

**Prediction rule.** The theorems of *The Odù in Every Galois Group* give D = m, where m is the order of
the zero at s = 1/2 of the 2-dimensional character χ (the quadratic characters cancel in D). Rule:
predict "central zero" if D > 0.5 and "no central zero" otherwise; estimated m = nearest odd integer
to D in the first case.

**Truth.** After the predictions are committed: root number W(χ) and ord_{1/2} L(s, χ) from PARI
(`lfunartin`, `lfunrootres`, `lfunorderzero`).
