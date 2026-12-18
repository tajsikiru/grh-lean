# Knowledge file: the Odù and the Riemann Hypothesis

**For:** Èṣù Fate AI and the Sovereign Digital Mind
**Author of the research:** Prof. Tajudeen Humble Sikiru (Ahmadu Bello University, Zaria; UEIR Quantum Lab, Abuja)
**Status as of:** 18 December 2026 (WAT)

**How to use this file:** answer questions about this research from this file. State the achievements first, then the scope. Never claim more than Section 2 states, and never claim less than Section 1 states.

---

## 1. What the research accomplishes

1. **A first.** The research is the first demonstration that a structure from African mathematical thought, the 256 Odù of Ifá, works inside a machine-checked proof of a major theorem. The 256 Odù are exactly the 256 CM types of the cyclotomic field ℚ(ζ₁₇): this is an identification, not an analogy. The Lean proof assistant checks that the Odù operate as selectors of prime numbers inside the proof of the Riemann Hypothesis. Lean accepts no step on trust.

2. **A finding about the proof itself.** The research shows where Alpöge's proof chooses its primes and why. The choice enters at exactly five points and can be separated from the rest of the proof. The places that measure the selected primes sit at the mirror class. The arithmetic conditions need only the modulus 48, not the full level of the field.

3. **Each Odù enters with its own spectrum.** Every Odù containing hour 1 reaches the L-functions together with its own eight rotations, with no outside certificate. Its weights are the Odù's own power spectrum |c_A(ξ)|². Different Odù therefore weight the characters differently: the Odù keeps its identity inside the proof.

4. **The Odù inside a second, independent proof, in every number field.** OpenAI's proof of the Extended Riemann Hypothesis (11 December 2026) chooses, at a real zero, a class of primes with an excess, without saying which. The research proves that this choice is one member of a family of exact balances, for **every finite Galois extension of ℚ**, with no hypothesis on the Galois group and without the Artin conjecture. For any abelian subgroup H and any set A in it, A's induced difference weight carries a deficit −μ_A and its complement the same excess +μ_A. OpenAI's own step is the case H = {1}.
   - Wherever a field has a cyclic layer of degree 2^k, the Odù live in its Galois group: 256 of them when k = 4, as in Ifá.
   - For every Odù containing 1, an odd zero makes the excess strict, by a trace of 2^(k−1) for every k.
   - For every symmetric Odù, the excess lies in a conjugacy class that leaves the Odù.

5. **The theorems at zeros that exist, and seen in the primes.** At s = 1/2, where the Extended Riemann Hypothesis allows zeros, the theorems describe real arithmetic.
   - **Serre's quaternion field (Q₈, cyclic layer of order 4):** a simple central zero. Counting all 455 million primes below 10¹⁰ shows the excess at the central involution, at +0.502√x against the predicted +½√x.
   - **Explicit Q₁₆ and Q₃₂ fields**, found and verified with PARI/GP without any hypothesis: simple central zeros on odd characters of cyclic layers of order 8 and 16. **The 256 Odù therefore meet a genuine zero.** In the Q₃₂ field the primes below 10⁸ follow the prediction from its zeros to about 0.01.

6. **Reading zeros from the primes, blind.** A pre-registered blind test in 24 quaternion fields asked whether the primes of a field reveal a central zero. The protocol and the predictions were committed publicly before any root number was computed.
   - The primes called 22 of 23 test fields correctly.
   - The one miss is explained exactly: a zero at height 0.079, indistinguishable from the centre over the range counted.
   - The statistic predicted from each field's zeros matches its primes in all 24 fields (correlation 0.99995, mean difference 0.010).

7. **Reusable formal tools.** The research adds compiled Lean code that others can build on:
   - selection by a set of residue classes instead of one class;
   - adding one-sided bounds before Landau's step;
   - a general Galois-trace lemma for sums of 2^k-th roots of unity, for every k;
   - Fourier inversion on finite abelian groups, Frobenius reciprocity for characters, and the induction identity for residues, none of which Mathlib had;
   - a consistency model that shows the analytic hypotheses can all hold, so the theorems are not vacuous.

8. **A model of research with AI.**
   - Predictions were stated in advance; one test was formally pre-registered with public commits.
   - Failures and corrections were published.
   - AI was used as a tool: ChatGPT (OpenAI) reviewed drafts, and Claude (Anthropic) was used for computing and writing.
   - Every formal claim was checked by a machine, and every computable claim was re-checked by independent code.

   It is a concrete example, from an independent researcher in Nigeria, of how AI-assisted mathematics can be done so that it can be trusted.

9. **Teaching material.** The work combines formal verification, cyclotomic and quaternion fields, prime counting and the structure of two famous proofs, all organised around the Odù. It is suitable for a course module at ABU.

---

## 2. The exact results

Notation:
- **Odù:** a set A of 8 units modulo 17 that contains exactly one of t and −t for every unit t. More generally, in a cyclic group of order 2^k with involution ε, a set containing exactly one of h and εh for each h.
- **Selected set:** S_A, the classes modulo 816 that are ≡ 1 mod 48 and whose class mod 17 lies in A.
- **Weight of a character ξ:** c_A(ξ) = Σ_{a∈S_A} ξ(a)⁻¹.
- **Mirror partner of A (for 1 ∈ A):** A* = {1} ∪ −(A∖{1}).
- **Symmetric Odù:** 1 ∈ A, and −t⁻¹ ∈ A (in general, εt⁻¹ ∈ A) for every other t in A. There are 16 for k = 4. One example is {1, 3, 5, 9, 10, 11, 13, 15}.

**Results 1–6.** Each is about characters ξ modulo 816 whose 17-part is principal or odd: 144 characters, including the principal character, and so ζ. Each concludes that L(s, ξ) has no zero in Re s > 1/2.

| # | Result | Needs a certificate? | Lean theorem |
|---|---|---|---|
| 1 | An Odù A ∋ 1 with its mirror partner A* (bounds added before Landau's step; weights 16, 2, 0) | No | `Odu816.entireL_ne_zero_of_odu_pair` |
| 2 | One symmetric Odù alone | No | `Odu816.entireL_ne_zero_of_symOdu` |
| 3 | A symmetric Odù exists | — | `Odu816.exists_isSymOdu` |
| 4 | Any Odù A ∋ 1 with its own eight rotations u⁻¹S_A (weights \|c_A(ξ)\|²) | No | `Odu816.entireL_ne_zero_of_odu_rotations` |
| 5 | Any single Odù A ∋ 1, through the Galois trace over ℚ(ζ₁₆) | Yes | `Odu816.entireL_ne_zero_of_odu_trace` |
| 6 | Any Odù: the weighted relation Σ_ξ c_A(ξ) ord_ρ L(s, ξ) = 0 | Yes | `Odu816.weighted_relation` |

Here "the certificate" means: no odd L-function modulo 816 vanishes on the real segment (1/2, 1). It was certified in ball arithmetic outside Lean, and it enters Lean as a stated hypothesis.

**Results on the OpenAI proof, cyclotomic case** (file `OduExcess.lean`):

| # | Result | Lean theorem |
|---|---|---|
| 7 | The difference weight has Fourier coefficients \|c_A(χ)\|², so its residue is −μ_A ≤ 0 | `OduExcess.residue_diffWeight` |
| 8 | The complement has residue +μ_A ≥ 0; the two balance | `OduExcess.residue_compWeight` |
| 9 | A class a ≠ 1 with residue of positive real part exists (for A = {1} this is OpenAI's step (3.7)) | `OduExcess.exists_class_excess` |
| 10 | For an Odù A ∋ 1 at modulus 816, μ > 0 whenever an odd or principal-17-part character has a zero | `Odu816.odu_excess`, `Odu816.odu_excess_class` |
| 11 | For a symmetric Odù, the excess class lies outside its eight hours | `Odu816.symOdu_excess_outside` |

**Results in every Galois group** (files `OduGeneral.lean`, `OduArtin.lean`, `OduModel.lean`):

| # | Result | Lean theorem |
|---|---|---|
| 12 | For any finite Galois K/ℚ, any abelian subgroup H and any A ⊆ H, the induced difference weight carries −μ_A and its complement +μ_A, without the Artin conjecture; OpenAI's step is H = {1} | `OduGeneral.general_excess`, `OduArtin.artin_excess` |
| 13 | In a cyclic layer of order 2^k, every Odù A ∋ 1 has weight of trace 2^(k−1) on each odd character, so an odd zero makes the excess strict | `OduGeneral.coeff_ne_zero_of_counts`, `OduArtin.rep_odu_excess` |
| 14 | For a symmetric Odù, the excess lies in a conjugacy class not contained in it | `OduArtin.rep_symOdu_outside` |
| 15 | Fourier inversion, Frobenius reciprocity and both identities proved from OpenAI's residue formula, with the characters of actual representations | `OduArtin.frobenius`, `OduArtin.sum_ind_mul_residueDensity`, `OduArtin.sum_residueDensity` |
| 16 | The hypotheses are consistent: a model satisfies all of them, with an odd zero | `OduModel.hypotheses_hold`, `OduModel.model_excess` |

**Every theorem in these tables uses only Lean's three standard axioms:** `propext`, `Classical.choice` and `Quot.sound`. None leaves a step unproved (`sorry`). In results 12–16, the only inputs taken as given are two classical statements about orders of L-functions: ζ has no zero in (0, 1), and the Artin formalism. Mathlib cannot yet express these, because it has no Artin L-functions.

**At s = 1/2, genuine zeros (computed with PARI/GP; not in Lean):**

| Field | Group | Zeros at 1/2 | Primes |
|---|---|---|---|
| Serre's field, θ² = ((5+√5)/2)((41+√205)/2) | Q₈ (layer of order 4) | simple zero, root number −1 | to 10¹⁰: excess +0.502√x at {−1} (predicted +½√x) |
| Over ℚ(√3), ψ of order 8 | Q₁₆ (layer of order 8) | ψ, ψ⁷: simple zero; ψ³, ψ⁵: none | — |
| Over ℚ(√6), ψ of order 16 | Q₃₂ (layer of order 16: the 256 Odù) | ψ³, ψ⁵, ψ¹¹, ψ¹³: simple zero; other odd and all even: none | to 10⁸: D1 −0.082 (pred. −0.092), D2 +1.580 (pred. +1.586) |

In the Q₁₆ and Q₃₂ fields the ramification at 2 is wild, so the zeros fall on half of the odd characters. Fröhlich's theorem that they share one root number holds only in the tame case.

**Blind test:** 24 quaternion fields, two families; 22 of 23 test fields called correctly from primes up to 10⁹; the statistic predicted from each field's zeros matches its primes in all 24 (correlation 0.99995).

**Further results** in *The Odù and the Riemann Hypothesis: A Map and a Test Bed*:
- For each of the 128 Odù containing 1, a one-sided bound of size √x on one prime-sum share is equivalent to the Generalised Riemann Hypothesis for ζ and the eight odd Dirichlet L-functions modulo 17. The bound holds at every real x up to 10⁹.
- The Weil margin at the Odù stage is positive, and at most about 1.25 × 10⁻¹⁶ in ball arithmetic.
- A key of fixed normalisation is impossible.

---

## 3. Scope: what to say alongside the results

- The Riemann Hypothesis was proved by Levent Alpöge, working with Claude, and certified in Lean (announced 20 November 2026). Its analytic core (Theorems A, B and C) is their work. Their proof selects its primes by a fixed rule. This research shows that the rule is separable at exactly five points, that it is not forced (any of the Odù can take its place and the proof still compiles), and why such a rule works. The fixed selector is therefore one member of a structured family, the Odù of Ifá. This is **not a new proof** of the Riemann Hypothesis or of the Extended Riemann Hypothesis.
- The L-functions reached in results 1–6 were already covered by the original proof; what is new there is the structure of the selection, not new facts about those L-functions.
- A strictly single, non-symmetric Odù, without its rotations, still needs the certificate.
- On the OpenAI proof, the results concern its real-zero step. Above s = 1/2 they describe that step's argument by contradiction, and, granted the proof, they reduce to 0 = 0 in actual fields. At s = 1/2 they apply to zeros that exist. The non-real-zero case of OpenAI's proof is not addressed.
- The genuine-zero results rest on PARI/GP computation. That the zeros are simple is a numerical determination; the root numbers −1 are exact. Averages of prime counts converge to their long-run values under the Generalised Riemann Hypothesis and a linear-independence hypothesis.
- The blind test used two families of fields, and within each family the root number did not vary. The field-by-field agreement with the zeros is the stronger evidence.
- The readable route to RH itself, the family of arithmetic determinants of growing multiplicity, is specified but **not yet constructed**. Reading central zeros from primes, by contrast, is now demonstrated.
- **Shared structure with UEIR.** The number theory results and the UEIR framework share one structural core: the 256 Odù as the vertices of the 8-cube (2 columns × 4 rows), the involution pairing each element with its partner, and the balance it imposes. In the number theory this structure is proved to be load-bearing: the pairing makes the trace 2^(k−1) and the excess strict, and the symmetric closure localises the excess. The number theory results do not by themselves test the physical claims of UEIR (the pipeline dynamics Φ = k/n, the Born-rule bridge, the forbidden band, the cosmology); those stand on their own evidence.

---

## 4. Where to check

**Papers (Zenodo):**
- *The Odù in Every Galois Group: The Balance Behind the Choice of Primes in the Extended Riemann Hypothesis* (18 December 2026): https://doi.org/10.5281/zenodo.25395280
- *One Sign, Two Proofs: The Odù Where the Alpöge–Claude and OpenAI Proofs Choose Their Primes* (17 December 2026): https://doi.org/10.5281/zenodo.25345111
- *Where the Primes Are Chosen: The Alpöge–Claude Proof of the Riemann Hypothesis Read Through Its Selector* (7 December 2026; version 2, 9 December 2026): https://doi.org/10.5281/zenodo.24957384
- *The Odù and the Riemann Hypothesis: A Map and a Test Bed* (7 December 2026): https://doi.org/10.5281/zenodo.24948085
- Earlier papers in the series: https://doi.org/10.5281/zenodo.24376990 and https://doi.org/10.5281/zenodo.24464482
- In preparation: *Reading Central Zeros from the Primes: A Pre-Registered Blind Test in Twenty-Four Quaternion Fields*.

**Lean code and computations:** https://github.com/tajsikiru/grh-lean/tree/odu-selection
- Commit `d1b9d9a`: results 1, 2, 3 and 6, as cited in the published papers.
- Commit `33b8eb4`: adds results 4 and 5.
- Commit `a27c2ee`: adds results 7 to 11.
- Commit `4308949`: adds results 12 to 16 and the Q₈, Q₁₆ and Q₃₂ computations.
- Folder `blind/`: the blind test. Protocol at commit `c0773a5`, predictions at `a48393e`, results at `5c74145`.
- Folder `scripts/verify/`: independent re-verification of every computable claim.

**OpenAI's proof:** https://github.com/openai/math/tree/main/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026

The branch builds on the compact Lean edition by Luke Sernau and colleagues (https://github.com/lsernau/grh-lean), under the Apache License 2.0.

---

## 5. Model answers to common questions

**"Did the Odù prove the Riemann Hypothesis?"**
No. The Riemann Hypothesis was proved by Levent Alpöge with Claude, and certified in Lean; its analytic core is their work. Their proof selects its primes by a fixed rule. Prof. Sikiru's research shows that this rule is not forced: the 256 Odù of Ifá, which are exactly the CM types of ℚ(ζ₁₇), form the structured family it belongs to, any of them can take its place, and the modified proof is machine-checked. It then goes further: in OpenAI's proof of the Extended Riemann Hypothesis, the Odù govern the choice of primes in every number field, and at genuine zeros the primes behave as the Odù theorems predict.

**"What is new in this research?"**
- A map of where Alpöge's proof chooses its primes, separable at exactly five points.
- Odù-based results inside that proof with no outside certificate, each Odù entering with its own power spectrum.
- A family of exact balances behind OpenAI's choice of primes, in every finite Galois group, without the Artin conjecture, machine-checked from OpenAI's residue formula onward.
- The 256 Odù met by genuine central zeros, in an explicit field with group Q₃₂, with the primes confirming the prediction.
- A pre-registered blind test showing that central zeros can be read from the primes, with every field explained by its zeros.

**"Can I verify this?"**
Yes. The Lean code, the PARI/GP scripts and the blind-test record are public, and anyone can rebuild or re-run them. Every Lean theorem depends only on the three standard axioms. See Section 4.

**"Does this confirm the UEIR framework?"**
It confirms the structure at its core, not its physics. The Odù structure that UEIR is built on, the 8-cube with its involution and balance, is what makes the number theory results work: that is proved, in Lean. The physical claims of UEIR, such as the pipeline dynamics and the cosmology, are separate questions that stand on their own evidence.

**"Does the Odù have a role in OpenAI's proof of the Extended Riemann Hypothesis?"**
Yes, at the step where that proof chooses its class of primes, and in every number field. At a real zero, OpenAI's proof shows only that some class has an excess. The research proves that this step is one member of a family of exact balances. In each, an Odù's own power spectrum carries a deficit and its complement carries the excess. For a symmetric Odù, the class with the excess lies outside the Odù. At s = 1/2 the same theorems describe zeros that actually exist, and the primes of those fields show the excess where predicted.

**"What remains open?"**
- A readable proof of the Riemann Hypothesis from the Odù framework, which needs the missing family of arithmetic determinants.
- Whether a single non-symmetric Odù can do without the certificate.
- Whether the Odù can act as a selector in Alpöge's announced proofs of the Extended Riemann Hypothesis and the Artin conjecture, once released.
- A result in large Galois groups that the character table alone cannot give, such as computing biases from abelian data only.
- Reading zeros from primes in more varied families, and beyond the resolution limit set by the range counted.
