# Second blind test: central zeros from primes, in 24 independent quaternion fields

Registered 19 December 2026 (Africa/Lagos), before any prime of these fields above 2×10^4 is counted and
before any root number, L-value or zero of these fields is computed.

**Fields.** The 24 quaternion fields in `fields2.json`. Each is the class field of an order-4 ray class
character ψ of a different real quadratic field Q(sqrt D), D ∈ {2, 3, 6, 10, 11, 14, 19, 21, 22, 26, 30, 33,
34, 35, 38, 42, 43, 46, 51, 57, 58, 59, 62, 66}, chosen anti-invariant and symplectic so that the field has
Galois group Q8 (verified by PARI, SmallGroup(8,4)). Every field has a different biquadratic subfield,
and none shares one with the fields of the first test. All 24 are test fields; there is no control.
All 24 happen to be totally real.

**Why a second test.** In the first test the 24 fields came from two families, and within each family the
root number did not vary, so as a yes-or-no test it had about two independent cases. Here every field
has its own base field.

**Data.** Every prime p ≤ 10^9 in every field, classified by Frobenius class with `race8g.c`, which writes
L = B(sqrt θ) over the biquadratic subfield B; the implementation was checked against PARI's prime
decomposition for all primes below 2×10^4 in every field (`validate2.py`).

**Statistic.** As in the first test: E(x;C) = (ψ(x;C) − ψ(x)/8)/√x, and D̄ = the logarithmic mean of
E(x;{−1}) − E(x;{1}) over 10^4 ≤ x ≤ 10^9.

**Prediction A (yes or no).** Central zero of L(s, χ), χ the 2-dimensional character, if D̄ > 0.5; none
otherwise. This is the rule of the first test, unchanged.

**Prediction B (quantitative).** For every field, D̄ agrees with the value predicted from the zeros of
L(s, χ) up to height 40 (computed after unblinding, as in the first test) to within 0.05.

**Shape rule considered and not adopted.** A rule using the drift of D(x) across the range was calibrated
on the first test's 24 fields (the training set). It did not separate the near-central zero of that test's
field 13 (drift −1.06) from genuine central zeros (drift between −2.25 and +5.42), so it was not adopted.

**Truth.** After the predictions are committed: root number and ord_{1/2} L(s, χ) from PARI
(`lfunartin`, `lfunrootres`, `lfunorderzero`), and the zeros up to height 40 (`lfunzeros`).
