# Results of the third test (computed after the predictions were committed)

**Root numbers.** 12 fields have root number −1 and a simple zero at 1/2; 12 have root number +1 and no
central zero.

**Prediction A (yes or no): 18 of 24.** Five misses are false positives from zeros close to the centre:
fields 3 (γ1 = 0.0094), 10 (0.0041), 11 (0.093), 14 (0.090) and 20 (0.089). Fields 3 and 10 are near-double
zeros: L(1/2) = 0.00155 and 0.00107 (stable from 38 to 57 digits, `nearzero.py`), with a pair of zeros at
±γ1; the primes read them as about two zeros at the centre (D̄ = 1.90 and 2.24; from the zeros 1.92 and
2.25). One miss is a false negative: field 18 has a simple central zero, but D̄ = 0.22 because its other low
zeros contribute −0.76; the zeros predict +0.24. The threshold rule, not the primes, fails there.

**Prediction B (quantitative): 24 of 24** within 0.05: correlation 1.00000 (to five places), mean absolute
difference 0.0123, largest 0.0160.

**Prediction C (the trivial zero): all three parts hold.**
- C1: mean residual −0.0123 (sd 0.0018), inside the registered interval [−0.016, −0.006].
- C2: 24 of 24 residuals negative (registered: at least 22).
- C3: the second test's mean (+0.0106) minus this one is 0.0229; registered 0.0193 ± 0.005.
The trivial zero at s = 0 of totally real fields explains the residual's sign difference, as predicted.
The common residual of about −0.01 remains unmodelled.
