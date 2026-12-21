# This fork: the Odù as selector (branch `odu-selection`)

This branch is the work of **Tajudeen Humble Sikiru** (Ahmadu Bello University, Zaria; UEIR
Quantum Lab, Abuja). It builds on the compact edition of the proof by Luke Sernau and colleagues,
described in the original README below.

## Papers

**The Odù–Riemann series** (Zenodo, all by T. H. Sikiru, 2026):

1. *The Prime-Weighted Odù Hypercube and the Zeros of the Riemann Zeta Function* (19 November 2026). https://doi.org/10.5281/zenodo.24376990
2. *The Odù Mirror and the Prime Numbers: Where Losslessness Must Come From* (22 November 2026). https://doi.org/10.5281/zenodo.24464482
3. *The Odù and the Riemann Hypothesis: A Map and a Test Bed* (7 December 2026). https://doi.org/10.5281/zenodo.24948085
4. *Where the Primes Are Chosen: The Alpöge–Claude Proof of the Riemann Hypothesis Read Through Its Selector* (7 December 2026; version 2, 9 December 2026). https://doi.org/10.5281/zenodo.24957384
5. *One Sign, Two Proofs: The Odù Where the Alpöge–Claude and OpenAI Proofs Choose Their Primes* (17 December 2026). https://doi.org/10.5281/zenodo.25345111
6. *The Odù in Every Galois Group: The Balance Behind the Choice of Primes in the Extended Riemann Hypothesis* (18 December 2026). https://doi.org/10.5281/zenodo.25395280
7. *Reading Central Zeros from the Primes: Three Pre-Registered Blind Tests in Seventy-Two Quaternion Fields* (December 2026). https://doi.org/10.5281/zenodo.25448583 — record in [`grh-compact/blind/`](grh-compact/blind/), [`blind2/`](grh-compact/blind2/), [`blind3/`](grh-compact/blind3/) and [`double/`](grh-compact/double/).

**Other work by the author** (Zenodo):

- *One Order, Two Worlds: Testing the Ifá Pipeline as a World Model* (26 November 2026). https://doi.org/10.5281/zenodo.24569681
- *Subcube Conductance as a Divider Fraction* (November 2026). https://doi.org/10.5281/zenodo.24340821
- *Morphogenetic Stability and Triad Basin Structure in Binary Conflict Spaces*. https://doi.org/10.5281/zenodo.19139695
- *Classical Shadows of Quantum Stabilizer Codes*. https://doi.org/10.5281/zenodo.19163837

A summary of the whole Odù–Riemann research, with every result, its Lean name and its scope, is in
[`Odu_RH_Knowledge_File.md`](Odu_RH_Knowledge_File.md).

## What this branch changes

The branch changes the proof in three ways:

1. **The selection modulus is separated from the field level.** The parameters carry three
   moduli, `N₀` (field level), `Q` (where thick places are −1) and `R` (selection), and the
   arguments about thick places need only `Q = 48` (times a power of 3).
2. **One residue class is replaced by any balanced set of classes.** The volume argument then
   bounds a prime sum over the set, and Landau's step gives a weighted relation among the zeros.
3. **An Odù at modulus 816 is an admissible selector.** With no hypothesis beyond Lean's three
   standard axioms, an Odù with its mirror partner, or a single symmetric Odù, excludes zeros in
   Re s > 1/2 for every L-function modulo 816 whose 17-part is principal or odd.

The analytic core of the proof (Theorems A, B and C) is the work of Levent Alpöge with Claude. Their
proof selects its primes by a fixed rule. This branch shows that the rule is separable at exactly five
points, that it is not forced (any of the Odù of Ifá can take its place and the proof still compiles),
and why such a rule works: the fixed selector is one member of a structured family, the Odù. The
L-functions reached were already covered by the original proof; what is new is the structure of the
selection. This is not a new proof of the Riemann Hypothesis. A summary of the whole research, with every
result, its Lean name and its scope, is in [`Odu_RH_Knowledge_File.md`](Odu_RH_Knowledge_File.md).

**Files added** (in `grh-compact/src/New/`): `Data/Balance.lean`, `Endgame/PrimeErrorSet.lean`,
`Selection816.lean`, `OduCriterion.lean`, `Odu816.lean`, `OduCertFree.lean`,
`OduSymExample.lean`, `OduGaloisTrace.lean`, `OduRotation.lean`, `OduExcess.lean`, `OduGeneral.lean`, `OduArtin.lean`, `OduModel.lean`.
**Files changed:** `Data/Different.lean`, `Data/AdmissibleData.lean`, `Data/DataExist.lean`,
`Data/Magnitudes.lean`, `Columns/JetExponentBound.lean`, `Curve/DepthPairs.lean`,
`Selmer/ThickSpacing.lean`, `Endgame/ShortAndEnough.lean`, `Main.lean`,
`scripts/PrintAxioms.lean`. All other files are as in the original.

**Main theorems:** `Odu816.entireL_ne_zero_of_odu_pair`, `Odu816.entireL_ne_zero_of_symOdu`,
`Odu816.exists_isSymOdu`, and `Odu816.entireL_ne_zero_of_odu_trace` (added after the papers:
through the Galois trace over ℚ(ζ₁₆), every Odù containing 1 alone gives the same conclusion,
with the real-segment certificate as a hypothesis), and `Odu816.entireL_ne_zero_of_odu_rotations`
(also added after the papers: an Odù together with its own rotations u⁻¹S_A, u ∈ S_A, gives the
same conclusion with no certificate, through the weights |c_A(ξ)|²). 

**Where the excess of primes lies** (`OduExcess.lean`, added 16 December 2026). OpenAI's proof of
the extended Riemann hypothesis (December 2026) turns a zero off the line into an excess of primes
in one Frobenius class, chosen existentially. For K = ℚ(ζ_N) a Frobenius class is a residue class,
and this file records the residue algebra of their explicit formula for a set of residues A. The
Odù's difference weight W_A has Fourier coefficients |c_A(χ)|², so it carries a deficit −μ_A ≤ 0
(`OduExcess.residue_diffWeight`). The complementary counting weight |A| − W_A then carries the
matching excess +μ_A whenever the principal order vanishes, as at a real point of the strip
(`OduExcess.residue_compWeight`). The excess is strict as soon as a character with a zero has
c_A(χ) ≠ 0 (`OduExcess.spectralMass_pos`). For an Odù at modulus 816 that holds for every
character whose 17-part is odd or principal (`Odu816.odu_excess`). A weighted pigeonhole on the residues then names one class: some residue class a ≠ 1,
lying where W_A(a) < |A|, has residue of positive real part (`OduExcess.exists_class_excess`,
`Odu816.odu_excess_class`). That is the class with r_C(ρ) > 0 that their proof chooses
existentially. For an Odù this class is only known to be a ≠ 1, because the stabiliser of S_A
is trivial. For the 16 symmetric Odù, whose weights all have Re c_B(χ) ≥ 0, the eight hours of S_B
carry a net deficit, and the excess class can be found outside them
(`OduExcess.exists_class_outside`, `Odu816.symOdu_excess_outside`). These results are the subject of T. H. Sikiru, *One Sign, Two Proofs: The Odù Where the Alpöge–Claude and OpenAI Proofs Choose Their Primes*, Zenodo, 2026, https://doi.org/10.5281/zenodo.25345111. The orders of the L-functions
enter as an arbitrary function, so this is a statement about the structure of the argument, not
about any particular zero.

**The Odù in every Galois group** (`OduGeneral.lean`, added 18 December 2026). The balance above,
for an arbitrary finite group G and an abelian subgroup H embedded by an injective ι : H →* G: the
weight induced from the difference set of A ⊆ H carries −μ_A, its complement carries +μ_A, and some
x ≠ 1 of positive complement weight has positive residue (`OduGeneral.general_excess`). For H cyclic
of order 2^k, every Odù A ∋ 1 has c_A(ψ) ≠ 0 on each odd character, by a trace of 2^(k−1)
(`coeff_ne_zero_of_counts`, `injective_of_odd_cyclic`), so the excess is strict
(`general_odu_excess`); for a symmetric Odù the excess lies in a conjugacy class not contained in it
(`general_symOdu_outside`). The two analytic identities (residues sum to zero; Frobenius reciprocity
with the Artin formalism) are hypotheses there. Paper: T. H. Sikiru, *The Odù in Every Galois Group: The Balance Behind the Choice of Primes in the Extended Riemann Hypothesis*, Zenodo, 2026, https://doi.org/10.5281/zenodo.25395280.

**The two identities, proved** (`OduArtin.lean`, added 18 December 2026). The residue density is
defined by OpenAI's formula (3.6) from the characters of representations V_i of G (`FDRep ℂ G`), and
both identities are proved: Fourier inversion on H from Mathlib's character orthogonality
(`fourier_inversion`), Frobenius reciprocity for characters (`frobenius`), the induction identity
(`sum_ind_mul_residueDensity`) and the vanishing sum of residues (`sum_residueDensity`). The only
hypotheses left are two statements about orders of L-functions, which Mathlib cannot yet express:
∑_i ⟨χ_i, 1⟩ n_i = ord ζ(ρ) = 0, and ∑_i ⟨χ_i, Ind ψ⟩ n_i = n_ψ ∈ ℕ (a Hecke L-function). The final
statements are `rep_odu_excess` and `rep_symOdu_outside`.

**The hypotheses are consistent** (`OduModel.lean`). A concrete model (G = H cyclic of order 2, the sign
character carrying one zero) satisfies every hypothesis of `OduArtin.artin_odu_excess` at once, with both
L-function statements verified by computation, and the theorem is applied to it
(`OduModel.hypotheses_hold`, `OduModel.model_excess`), so none of the statements is vacuous.

Run `scripts/PrintAxioms.lean` to see that each depends only on
`propext`, `Classical.choice` and `Quot.sound`.

**Papers:**
- T. H. Sikiru, *Where the Primes Are Chosen: The Alpöge–Claude Proof of the Riemann Hypothesis
  Read Through Its Selector*, Zenodo, 2026. https://doi.org/10.5281/zenodo.24957384
- T. H. Sikiru, *The Odù and the Riemann Hypothesis: A Map and a Test Bed*, Zenodo, 2026.
  https://doi.org/10.5281/zenodo.24948085

Both papers cite commit `d1b9d9a` of this branch. The Lean code was written with Claude
(Anthropic) used as a tool, which is why the commits list Claude as author.
The original code and this fork are under the Apache License 2.0 (see `LICENSE`).

---

*Original README of the compact edition follows.*

# GRH for Dirichlet L-functions, in Lean 4

Research artifact. Not maintained and not accepting contributions.

A Lean 4 proof of the Riemann Hypothesis and of the Generalized Riemann
Hypothesis for Dirichlet L-functions, built on Mathlib and using only the
axioms `propext`, `Classical.choice` and `Quot.sound`.

The proof is based on Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf).
This repository is a shorter version, produced in collaboration with my
colleagues at Anthropic, and Claude.

## Two editions

- `grh/`: readable edition, about 300,000 lines. Start at `grh/GUIDE.md`.
- `grh-compact/`: the same five theorems, about 76,000 lines.

Each folder is its own Lake project with its own README.

## Build

Needs Lean v4.35.0 and Mathlib at commit 56a00585. In either folder:

    lake exe cache get
    lake build
    lake env lean scripts/PrintAxioms.lean

A build takes one to two hours on 12 cores with 24 GB of memory (about
85 minutes more if the Mathlib cache is missing).

## Status

The proof has passed machine checks only, listed in each folder's README.
No mathematician has read it through, and no paper comes with it.

## License

Apache 2.0, Copyright 2026 Anthropic, PBC. See `LICENSE`, and `NOTICE` and
`ATTRIBUTION.md` in each folder.
