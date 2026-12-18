# Results (computed after the predictions were committed)

**Score.** 22 of the 23 non-control fields were called correctly from their primes alone.
The (5, 41) family: all 11 fields have root number −1 and a simple zero at 1/2; all called correctly.
The (17, 53) family: all 12 have root number +1 and no zero at 1/2; 11 called correctly.
The control (Serre's field) was also called correctly.

**The miss and the values D ≈ −1 (analysis after unblinding).** By the explicit formula,
D(x) = ½ Σ_ρ x^{iγ}/ρ over the zeros ρ = ½ + iγ of L(s, χ). Taking the logarithmic mean of this over
10^4 ≤ x ≤ 10^9, with the zeros of L(s, χ) up to height 40 computed by PARI, reproduces the measured D
of every field: correlation 1.000, mean absolute difference 0.010. Field 13 has a zero at height
γ = 0.079, which over this range is indistinguishable from a central zero; the fields with D ≈ −1 have
their lowest zero at γ ≈ 0.22–0.26, whose oscillation averages to about −1 over the window.
The prime counts therefore carry the zeros of L(s, χ) quantitatively, not only the central one;
the registered rule (threshold 0.5 on D) is too coarse when a zero lies very close to 1/2.
