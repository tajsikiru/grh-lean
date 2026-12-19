# Third blind test: totally imaginary fields, and the trivial zero as a prediction

Registered 19 December 2026 (Africa/Lagos), before any prime of these fields above 2×10^4 is counted and
before any root number, L-value or zero of these fields is computed.

**Fields.** The 24 quaternion fields in `fields3.json` (`gen3.py`). Each is the class field of an order-4
ray class character ψ of a different real quadratic field Q(sqrt D), D ∈ {67, 69, 74, 77, 78, 82, 83, 86, 93,
102, 105, 106, 110, 114, 115, 118, 122, 123, 129, 130, 131, 133, 134, 138}, none used in the earlier tests,
chosen anti-invariant and symplectic so that the Galois group is Q8 (verified by PARI, SmallGroup(8,4)),
with modulus including both infinite places, and kept only if the field is totally imaginary. Every field
has a different biquadratic subfield, none shared with the fields of the first two tests. All 24 are test
fields; there is no control.

**Why a third test.** In the second test all fields were totally real. The small residual D̄ − D̄(zeros)
was explained after unblinding by the double trivial zero of L(s, χ) at s = 0, present only for totally
real fields, which adds log(x)/√x to D(x), logarithmic mean 0.0193 over the range. Here that explanation
is a prediction made in advance: totally imaginary fields have no such zero.

**Data, statistic.** As in the second test: every prime p ≤ 10^9, classified with `race8g.c` (checked against
PARI's prime decomposition for all primes below 2×10^4 in every field, `validate3.py`, 0 mismatches), and
D̄ = the logarithmic mean of E(x;{−1}) − E(x;{1}) over 10^4 ≤ x ≤ 10^9.

**Prediction A (yes or no).** Central zero if D̄ > 0.5, none otherwise (the rule of both earlier tests).

**Prediction B (quantitative).** For every field, D̄ agrees within 0.05 with the value predicted from the
zeros of L(s, χ) up to height 40 (computed after unblinding).

**Prediction C (the trivial zero).** With r = D̄ − D̄(zeros) for each field:
  C1. the mean of r over the 24 fields lies between −0.016 and −0.006 (the totally imaginary fields of
      the first test gave −0.0108, sd 0.0031);
  C2. at least 22 of the 24 values of r are negative;
  C3. the mean of r lies below the mean of the second test (+0.0106, 24 totally real fields) by
      0.0193 ± 0.005.
If C fails, the trivial-zero explanation of the residual is wrong or incomplete, and the paper says so.

**Truth.** After the predictions are committed: root number and ord_{1/2} L(s, χ) from PARI, and the zeros
up to height 40.
