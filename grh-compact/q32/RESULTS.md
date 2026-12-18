# A cyclic layer of order 16 with a central zero (the case of the 256 Odù)

**The field.** K = Q(sqrt 6). The ray class character ψ of order 16 found by `search2.gp`
(modulus 1488, conductor 𝔭₂⁸·𝔭₃·31) is anti-invariant under conjugation and has ψ(pO_K) = −1 for every
inert p (checked for all p < 5000), so it induces symplectic representations. Its class field L has degree
32 over Q and Galois group SmallGroup(32,20), the generalised quaternion group Q32 (`field32.py`).
The ramification at 2 is wild.

**The zeros.** Over K, the Hecke L-functions of ψ^j at s = 1/2 (`verify32.py`):
ψ³, ψ⁵, ψ¹¹, ψ¹³ have root number −1 and a simple zero; ψ, ψ⁷, ψ⁹, ψ¹⁵ have root number +1 and no zero;
the eight even powers do not vanish. (Fröhlich's theorem that all symplectic characters of a generalised
quaternion field share one root number assumes tame ramification; here it is wild.)

**The primes.** All primes up to 10^8 classified by their Frobenius class (`race32.gp`; the order of each
Frobenius checked against the residue degree in L for all 780 primes below 6000). With
D1 = E({−1}) − E({1}) and D2 = E({x^±2}) − E({x^±6}), logarithmic means over 10^4..10^8:

| | D1 | D2 |
|---|---|---|
| measured | −0.0817 | +1.5801 |
| predicted from the zeros of L(ψ^k), k = 1, 3, 5, 7, up to height 30 | −0.0923 | +1.5862 |
| predicted without the central zeros | −0.592 | +0.879 |
| long-run value from the central zeros alone | +0.500 | +0.707 |

The low zeros of L(ψ) and L(ψ⁷) (heights 0.276 and 0.305) dominate this window; the central zeros add
+0.5 and +0.707, in the classes {−1} and {x^±2} where the theorems place the excess.
