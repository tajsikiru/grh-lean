# Bounded search for a double central zero (not a blind test)

`scan.gp` / `scan.py`: for one hour on two cores (19 December 2026, 10:52–11:52 WAT), every order-4,
anti-invariant, symplectic ray class character ψ of Q(sqrt D) found by `solvechars` (moduli l·d_K and
2l·d_K, l ≤ 300 inert with l ≡ 3 mod 4, both choices at infinity), conductor ≤ 2×10^9; for each with root
number +1, L(1/2, ψ) and its order of vanishing at 38 digits. `summarise.py` → `summary.json`.

**Result.** 893 characters with root number +1, over 492 real quadratic fields (D from 2 to 2158). None
vanishes at 1/2. 31 have |L(1/2)| < 10^-2, 7 below 10^-3, 3 below 10^-4. The smallest:

| D | conductor | L(1/2) | lowest zero |
|---|---|---|---|
| 1094 | 689377536 | 1.1314×10^-6 | ±0.00020 |
| 10 | 403206400 | 1.1721×10^-5 | ±0.00089 |
| 187 | 438651136 | 3.5381×10^-5 | |

The first was rechecked from its class field (a Q8 field, totally real) with the Artin L-function at 57 and
76 digits (`artin_check.py`): root number +1, functional equation to 10^-271, L(1/2) = 1.13140842008×10^-6
at both precisions. The second agreed at 38 and 57 digits (`check.py`). These are near-double zeros: a pair
of zeros at ±γ with γ ≈ sqrt(2 L(1/2)/L''(1/2)).

Note: a character's exponent vector depends on the generators that `bnfinit` chooses, which may differ
between runs; `artin_check.py` therefore identifies the character by its conductor and value and then works
from the field's polynomial.
