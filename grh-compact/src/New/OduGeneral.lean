import New.OduExcess

/-! The Odù in every Galois group.

`OduExcess.lean` treats the cyclotomic fields, where a Frobenius class is a single residue. Here the
same balance is proved for an arbitrary finite Galois group G. OpenAI's proof reduces a Frobenius
class of G, by Deuring's method, to a cyclic subgroup, where the L-functions are Hecke L-functions.
We work with any finite abelian group H mapped injectively into G by ι (in the application, a cyclic
or abelian subgroup), its characters ψ, and orders n_ψ ≥ 0 (orders of Hecke L-functions, which are
entire, so no Artin conjecture is needed).

* Part 1: for any set A ⊆ H, the difference weight W_A has Fourier coefficients |c_A(ψ)|², so its
  residue is −μ_A ≤ 0 (`residue_diffWeight`).
* Part 2: the Odù in any finite abelian group with an involution ε: on even characters an Odù's
  weight is half the full sum (`two_mul_coeff_of_even`); a symmetric Odù has weights of real part 1
  on every odd character and ≥ 0 everywhere (`re_coeff_of_odd_sym`, `re_coeff_nonneg_sym`); when the
  characters take values of order dividing 2^k, the weight is nonzero as soon as the classes where
  ψ = 1 and ψ = −1 are unequally represented (`coeff_ne_zero_of_counts`, the trace argument for every
  2^k); and in a cyclic group of order 2^k every odd character is faithful
  (`injective_of_odd_cyclic`), so an Odù ∋ 1 has a nonzero weight on it.
* Part 3: induction to G. The induced weight never exceeds |G|·c/|H| and equals |G|·w(1)/|H| at the
  identity (`ind_le`, `ind_one`), so the complement is a non-negative class weight vanishing at the
  identity, and a weighted pigeonhole over G finds a non-identity element with positive residue
  (`exists_pos_of_weighted`).
* Part 4: the combined statements (`general_excess`, `general_odu_excess`, `general_excess_outside`,
  `general_symOdu_outside`).

The analytic input (the explicit formula, Artin's formalism and Frobenius reciprocity, which identify
the G-level residue of an induced weight with the H-level one) enters as hypotheses on a residue
density R : G → ℝ, exactly as the orders enter `OduExcess.lean` as an arbitrary function. -/

open Complex Finset Polynomial

set_option maxRecDepth 20000
set_option linter.unusedSectionVars false

namespace OduGeneral

/-! ### Part 1: the balance on a finite abelian group -/
section Abelian
variable {H : Type*} [CommGroup H] [Fintype H] [DecidableEq H]

lemma char_pow_card (ψ : H →* ℂ) (h : H) : ψ h ^ Fintype.card H = 1 := by
  rw [← map_pow, pow_card_eq_one, map_one]

lemma norm_char (ψ : H →* ℂ) (h : H) : ‖ψ h‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (char_pow_card ψ h) Fintype.card_ne_zero

lemma char_inv (ψ : H →* ℂ) (h : H) : ψ h⁻¹ = (starRingEnd ℂ) (ψ h) := by
  have hmul : ψ h * ψ h⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [eq_inv_of_mul_eq_one_right hmul, inv_def, normSq_eq_norm_sq, norm_char]
  simp

lemma char_apply_eq_conj_inv (ψ : H →* ℂ) (h : H) : ψ h = (starRingEnd ℂ) (ψ h⁻¹) := by
  have := char_inv ψ h⁻¹
  rwa [inv_inv] at this

/-- The weight c_A(ψ) = ∑_{a ∈ A} ψ(a⁻¹). -/
noncomputable def coeff (A : Finset H) (ψ : H →* ℂ) : ℂ := ∑ a ∈ A, ψ a⁻¹

/-- The Fourier coefficient Ŵ(ψ) = ∑_h W(h) ψ(h⁻¹). -/
noncomputable def fourier (w : H → ℂ) (ψ : H →* ℂ) : ℂ := ∑ h, w h * ψ h⁻¹

/-- The difference weight W_A(h) = #{(u, v) ∈ A × A : u⁻¹ v = h}. -/
noncomputable def diffWeight (A : Finset H) (h : H) : ℕ :=
  #((A ×ˢ A).filter fun p ↦ p.1⁻¹ * p.2 = h)

/-- The residue of a weight on H: −(1/|H|) ∑_ψ Ŵ(ψ) n_ψ, over a finite set X of characters
containing those with n_ψ ≠ 0. -/
noncomputable def residue (X : Finset (H →* ℂ)) (w : H → ℂ) (n : (H →* ℂ) → ℕ) : ℂ :=
  -((Fintype.card H : ℂ))⁻¹ * ∑ ψ ∈ X, fourier w ψ * (n ψ : ℂ)

/-- The spectral mass μ_A = (1/|H|) ∑_ψ |c_A(ψ)|² n_ψ. -/
noncomputable def spectralMass (X : Finset (H →* ℂ)) (A : Finset H) (n : (H →* ℂ) → ℕ) : ℝ :=
  ((Fintype.card H : ℝ))⁻¹ * ∑ ψ ∈ X, normSq (coeff A ψ) * (n ψ : ℝ)

lemma fourier_diffWeight (A : Finset H) (ψ : H →* ℂ) :
    fourier (fun h ↦ (diffWeight A h : ℂ)) ψ = (normSq (coeff A ψ) : ℂ) := by
  have h1 : fourier (fun h ↦ (diffWeight A h : ℂ)) ψ =
      ∑ p ∈ A ×ˢ A, ψ ((p.1⁻¹ * p.2)⁻¹) := by
    simp only [fourier]
    refine Eq.trans ?_ (sum_fiberwise' (A ×ˢ A) (fun p ↦ p.1⁻¹ * p.2) (fun a ↦ ψ a⁻¹))
    refine sum_congr rfl fun a _ ↦ ?_
    simp only [diffWeight, sum_const, nsmul_eq_mul]
  rw [h1, sum_product, normSq_eq_conj_mul_self, coeff, map_sum, sum_mul]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  dsimp only
  rw [mul_inv_rev, inv_inv, map_mul, ← char_apply_eq_conj_inv, mul_comm]

lemma diffWeight_le (A : Finset H) (h : H) : diffWeight A h ≤ #A := by
  rw [diffWeight]
  refine card_le_card_of_injOn Prod.fst (by
    intro p hp
    exact (mem_product.1 (mem_filter.1 hp).1).1) ?_
  intro p hp q hq e
  have hp2 := (mem_filter.1 hp).2
  have hq2 := (mem_filter.1 hq).2
  refine Prod.ext e ?_
  calc p.2 = p.1 * h := by rw [← hp2, mul_inv_cancel_left]
    _ = q.1 * h := by rw [e]
    _ = q.2 := by rw [← hq2, mul_inv_cancel_left]

lemma card_le_diffWeight_one (A : Finset H) : #A ≤ diffWeight A 1 := by
  rw [diffWeight]
  refine card_le_card_of_injOn (fun u ↦ (u, u)) (by
    intro u hu
    exact mem_filter.2 ⟨mem_product.2 ⟨hu, hu⟩, inv_mul_cancel u⟩) ?_
  intro u _ v _ e
  exact congrArg Prod.fst e

lemma diffWeight_one (A : Finset H) : diffWeight A 1 = #A :=
  le_antisymm (diffWeight_le A 1) (card_le_diffWeight_one A)

lemma spectralMass_nonneg (X : Finset (H →* ℂ)) (A : Finset H) (n : (H →* ℂ) → ℕ) :
    0 ≤ spectralMass X A n :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (sum_nonneg fun _ _ ↦ mul_nonneg (normSq_nonneg _) (Nat.cast_nonneg _))

/-- The deficit: the difference weight carries the residue −μ_A ≤ 0. -/
theorem residue_diffWeight (X : Finset (H →* ℂ)) (A : Finset H) (n : (H →* ℂ) → ℕ) :
    residue X (fun h ↦ (diffWeight A h : ℂ)) n = -(spectralMass X A n : ℂ) := by
  simp only [residue, fourier_diffWeight, spectralMass]
  push_cast
  try ring

/-- The deficit is strict once a character with a zero has c_A(ψ) ≠ 0. -/
theorem spectralMass_pos (X : Finset (H →* ℂ)) (A : Finset H) (n : (H →* ℂ) → ℕ)
    (h : ∃ ψ ∈ X, n ψ ≠ 0 ∧ coeff A ψ ≠ 0) : 0 < spectralMass X A n := by
  obtain ⟨ψ, hψX, hn, hc⟩ := h
  have hφ : (0 : ℝ) < ((Fintype.card H : ℝ))⁻¹ :=
    inv_pos.2 (by exact_mod_cast Fintype.card_pos)
  refine mul_pos hφ (sum_pos' (fun _ _ ↦ mul_nonneg (normSq_nonneg _) (Nat.cast_nonneg _))
    ⟨ψ, hψX, mul_pos (normSq_pos.2 hc) ?_⟩)
  exact_mod_cast Nat.pos_of_ne_zero hn

lemma fourier_indicator (S : Finset H) (ψ : H →* ℂ) :
    fourier (fun h ↦ if h ∈ S then (1 : ℂ) else 0) ψ = coeff S ψ := by
  simp only [fourier, coeff, ite_mul, one_mul, zero_mul]
  exact sum_ite_mem_eq S (fun h ↦ ψ h⁻¹)

/-- The classes of S carry −(1/|H|) ∑_ψ c_S(ψ) n_ψ. -/
lemma residue_indicator (X : Finset (H →* ℂ)) (S : Finset H) (n : (H →* ℂ) → ℕ) :
    residue X (fun h ↦ if h ∈ S then (1 : ℂ) else 0) n =
      -((Fintype.card H : ℂ))⁻¹ * ∑ ψ ∈ X, coeff S ψ * (n ψ : ℂ) := by
  simp only [residue, fourier_indicator]

/-- Orthogonality: a non-trivial character sums to zero. -/
lemma sum_char_inv_eq_zero {ψ : H →* ℂ} (hψ : ψ ≠ 1) : ∑ h, ψ h⁻¹ = 0 := by
  obtain ⟨b, hb⟩ : ∃ b, ψ b ≠ 1 := by
    by_contra hc
    push_neg at hc
    exact hψ (MonoidHom.ext fun h ↦ by simpa using hc h)
  refine eq_zero_of_mul_eq_self_left hb ?_
  calc ψ b * ∑ h, ψ h⁻¹ = ∑ h, ψ ((h * b⁻¹)⁻¹) := by
        rw [mul_sum]
        refine sum_congr rfl fun h _ ↦ ?_
        rw [mul_inv_rev, inv_inv, map_mul]
    _ = ∑ h, ψ h⁻¹ := Equiv.sum_comp (Equiv.mulRight b⁻¹) (fun h ↦ ψ h⁻¹)

end Abelian

/-! ### Part 2: the Odù in a finite abelian group with an involution -/
section Odu
variable {H : Type*} [CommGroup H] [Fintype H] [DecidableEq H] (ε : H)

/-- An Odù: exactly one of h and εh, for every h. -/
def IsOdu (A : Finset H) : Prop := ∀ h, h ∈ A ↔ ε * h ∉ A

/-- A symmetric Odù: it contains 1 and is closed under a ↦ ε a⁻¹ away from 1. -/
def IsSymOdu (A : Finset H) : Prop :=
  IsOdu ε A ∧ 1 ∈ A ∧ ∀ a ∈ A, a ≠ 1 → ε * a⁻¹ ∈ A

variable {ε}

lemma compl_eq_image {A : Finset H} (hA : IsOdu ε A) (hε : ε * ε = 1) :
    Aᶜ = A.image (ε * ·) := by
  ext h
  simp only [mem_compl, mem_image]
  constructor
  · intro hh
    refine ⟨ε * h, ?_, by rw [← mul_assoc, hε, one_mul]⟩
    by_contra hεh
    exact hh ((hA h).2 hεh)
  · rintro ⟨a, ha, rfl⟩
    exact (hA a).1 ha

/-- On an even character an Odù's weight is half the full sum. -/
lemma two_mul_coeff_of_even {A : Finset H} (hA : IsOdu ε A) (hε : ε * ε = 1)
    (ψ : H →* ℂ) (hψ : ψ ε = 1) : 2 * coeff A ψ = ∑ h, ψ h⁻¹ := by
  have hεinv : ε⁻¹ = ε := inv_eq_of_mul_eq_one_right hε
  have this : ∀ a ∈ A, ψ (ε * a)⁻¹ = ψ a⁻¹ := fun a _ ↦ by
    rw [mul_inv_rev, map_mul, hεinv, hψ, mul_one]
  rw [← sum_add_sum_compl A (fun h ↦ ψ h⁻¹), compl_eq_image hA hε,
    sum_image (by intro a _ b _ e; exact mul_left_cancel e), coeff, two_mul]
  congr 1
  exact (sum_congr rfl this).symm

lemma char_eps_cases (hε : ε * ε = 1) (ψ : H →* ℂ) : ψ ε = 1 ∨ ψ ε = -1 := by
  have : ψ ε * ψ ε = 1 := by rw [← map_mul, hε, map_one]
  exact mul_self_eq_one_iff.1 this

/-- A symmetric Odù has weight of real part exactly 1 on every odd character. -/
theorem re_coeff_of_odd_sym {S : Finset H} (hS : IsSymOdu ε S) (hε : ε * ε = 1)
    (ψ : H →* ℂ) (hψ : ψ ε = -1) : (coeff S ψ).re = 1 := by
  obtain ⟨hO, h1, hsym⟩ := hS
  have hεinv : ε⁻¹ = ε := inv_eq_of_mul_eq_one_right hε
  have hεS : ε ∉ S := by
    have := (hO 1).1 h1
    rwa [mul_one] at this
  have hneg : ∀ a : H, (ψ (ε * a⁻¹)⁻¹).re = -(ψ a⁻¹).re := fun a ↦ by
    have e : ψ (ε * a⁻¹)⁻¹ = -ψ a := by
      rw [mul_inv_rev, inv_inv, map_mul, hεinv, hψ, mul_neg_one]
    rw [e, neg_re, char_apply_eq_conj_inv ψ a, conj_re]
  rw [coeff, ← add_sum_erase _ _ h1, add_re, inv_one, map_one, one_re, add_eq_left, re_sum]
  refine sum_involution (fun a _ ↦ ε * a⁻¹) ?_ ?_ ?_ ?_
  · intro a _
    show (ψ a⁻¹).re + (ψ (ε * a⁻¹)⁻¹).re = 0
    rw [hneg a, add_neg_cancel]
  · intro a _ hf hg
    apply hf
    have hg' : ε * a⁻¹ = a := hg
    have := hneg a
    rw [hg'] at this
    show (ψ a⁻¹).re = 0
    linarith
  · intro a ha
    obtain ⟨ha1, haS⟩ := mem_erase.1 ha
    refine mem_erase.2 ⟨fun e ↦ hεS ?_, hsym a haS ha1⟩
    rw [mul_inv_eq_one.1 e]
    exact haS
  · intro a _
    show ε * (ε * a⁻¹)⁻¹ = a
    rw [mul_inv_rev, inv_inv, hεinv, mul_comm a ε, ← mul_assoc, hε, one_mul]

/-- A symmetric Odù's weights never have negative real part. -/
theorem re_coeff_nonneg_sym {S : Finset H} (hS : IsSymOdu ε S) (hε : ε * ε = 1)
    (ψ : H →* ℂ) : 0 ≤ (coeff S ψ).re := by
  rcases char_eps_cases hε ψ with h | h
  · have e := two_mul_coeff_of_even hS.1 hε ψ h
    by_cases h1 : ψ = 1
    · subst h1
      have : coeff S (1 : H →* ℂ) = (#S : ℂ) := by simp [coeff]
      rw [this]
      simp
    · rw [sum_char_inv_eq_zero h1, mul_eq_zero] at e
      rcases e with e | e
      · norm_num at e
      · rw [e, zero_re]
  · rw [re_coeff_of_odd_sym hS hε ψ h]
    norm_num

/-- The sum over the odd powers: 2^(k-1) at w = 1, −2^(k-1) at w = −1, and 0 at every other
2^k-th root of unity. -/
lemma odd_pow_sum (k : ℕ) (hk : 1 ≤ k) (w : ℂ) (hw : w ^ (2 ^ k) = 1) :
    ∑ j ∈ range (2 ^ (k - 1)), w ^ (2 * j + 1) =
      (2 ^ (k - 1) : ℂ) * ((if w = 1 then 1 else 0) - (if w = -1 then 1 else 0)) := by
  have hpow : ∀ j, w ^ (2 * j + 1) = w * (w ^ 2) ^ j := fun j ↦ by
    rw [← pow_mul, pow_succ, mul_comm]
  simp_rw [hpow, ← mul_sum]
  by_cases h1 : w = 1
  · subst h1
    simp [show (1 : ℂ) ≠ -1 by norm_num] <;> ring
  by_cases h2 : w = -1
  · subst h2
    simp [show (-1 : ℂ) ≠ 1 by norm_num] <;> ring
  have hw2 : w ^ 2 ≠ 1 := by
    intro e
    rw [sq] at e
    rcases mul_self_eq_one_iff.1 e with e | e
    · exact h1 e
    · exact h2 e
  have e2 : 2 * 2 ^ (k - 1) = 2 ^ k := by
    rw [← pow_succ']
    congr 1
    omega
  rw [geom_sum_eq hw2, ← pow_mul, e2, hw, sub_self, zero_div, mul_zero, if_neg h1, if_neg h2]
  ring

/-- The trace argument for every 2^k. If the values of ψ have order dividing 2^k and the elements
of A where ψ(a⁻¹) = 1 and where ψ(a⁻¹) = −1 are unequally many, then c_A(ψ) ≠ 0: summing the
weights of all the Galois conjugates of ψ leaves 2^(k-1) times the difference of the two counts. -/
theorem coeff_ne_zero_of_counts (k : ℕ) (hk : 1 ≤ k) (A : Finset H) (ψ : H →* ℂ)
    (hψ : ∀ h, ψ h ^ (2 ^ k) = 1)
    (hc : #(A.filter fun a ↦ ψ a⁻¹ = 1) ≠ #(A.filter fun a ↦ ψ a⁻¹ = -1)) :
    coeff A ψ ≠ 0 := by
  intro h0
  have hpos : 0 < 2 ^ k := by positivity
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ (2 ^ k) :=
    ⟨_, Complex.isPrimitiveRoot_exp (2 ^ k) hpos.ne'⟩
  have ex : ∀ a : H, ∃ e : ℕ, ζ ^ e = ψ a⁻¹ := fun a ↦ by
    obtain ⟨e, -, he⟩ := hζ.eq_pow_of_pow_eq_one (hψ a⁻¹)
    exact ⟨e, he⟩
  choose e he using ex
  let P : ℚ[X] := ∑ a ∈ A, X ^ e a
  have hP : ∀ x : ℂ, aeval x P = ∑ a ∈ A, x ^ e a := fun x ↦ by
    simp only [P, map_sum, aeval_X_pow]
  have hdvd : cyclotomic (2 ^ k) ℚ ∣ P := by
    rw [cyclotomic_eq_minpoly_rat hζ hpos]
    refine minpoly.dvd ℚ ζ ?_
    rw [hP]
    simpa only [he, coeff] using h0
  have hj : ∀ j ∈ range (2 ^ (k - 1)), ∑ a ∈ A, (ψ a⁻¹) ^ (2 * j + 1) = 0 := by
    intro j _
    have hcop : Nat.Coprime (2 * j + 1) (2 ^ k) :=
      (Nat.coprime_comm.1 ((Nat.prime_two.coprime_iff_not_dvd).2 (by omega))).pow_right k
    have hμ : IsPrimitiveRoot (ζ ^ (2 * j + 1)) (2 ^ k) := hζ.pow_of_coprime _ hcop
    have hroot : aeval (ζ ^ (2 * j + 1)) (cyclotomic (2 ^ k) ℚ) = 0 := by
      have := (isRoot_cyclotomic_iff_charZero (R := ℂ) hpos).2 hμ
      rwa [IsRoot.def, ← map_cyclotomic (2 ^ k) (algebraMap ℚ ℂ), eval_map, ← aeval_def] at this
    have := aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hroot
    rw [hP] at this
    refine Eq.trans (sum_congr rfl fun a _ ↦ ?_) this
    rw [← he, ← pow_mul, ← pow_mul, mul_comm]
  have hsum : ∑ a ∈ A, ∑ j ∈ range (2 ^ (k - 1)), (ψ a⁻¹) ^ (2 * j + 1) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero hj
  rw [sum_congr rfl fun a _ ↦ odd_pow_sum k hk (ψ a⁻¹) (hψ a⁻¹), ← mul_sum, sum_sub_distrib,
    sum_boole, sum_boole, mul_eq_zero] at hsum
  rcases hsum with h | h
  · exact absurd h (pow_ne_zero _ two_ne_zero)
  · exact hc (by exact_mod_cast sub_eq_zero.1 h)

/-- A faithful odd character: the weight of any A ∋ 1 avoiding ε is nonzero. -/
theorem coeff_ne_zero_of_faithful (k : ℕ) (hk : 1 ≤ k) {A : Finset H} (ψ : H →* ℂ)
    (hψ : ∀ h, ψ h ^ (2 ^ k) = 1) (hinj : Function.Injective ψ) (hε : ε * ε = 1)
    (hψε : ψ ε = -1) (h1 : 1 ∈ A) (hεA : ε ∉ A) : coeff A ψ ≠ 0 := by
  refine coeff_ne_zero_of_counts k hk A ψ hψ ?_
  have e1 : A.filter (fun a ↦ ψ a⁻¹ = 1) = {1} := by
    refine eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨h1, by simp⟩, fun a ha ↦ ?_⟩
    have := hinj ((mem_filter.1 ha).2.trans (map_one ψ).symm)
    exact inv_eq_one.1 this
  have e2 : A.filter (fun a ↦ ψ a⁻¹ = -1) = ∅ := by
    refine filter_eq_empty_iff.2 ?_
    intro a ha e
    refine hεA ?_
    have h' : a⁻¹ = ε := hinj (e.trans hψε.symm)
    have : a = ε := by rw [← inv_inv a, h', inv_eq_of_mul_eq_one_right hε]
    exact this ▸ ha
  rw [e1, e2]
  simp

/-- In a cyclic group of order 2^k, with ε its element of order 2, every odd character is
faithful. -/
theorem injective_of_odd_cyclic [IsCyclic H] (k : ℕ) (hcard : Fintype.card H = 2 ^ k)
    (hε : ε * ε = 1) (hε1 : ε ≠ 1) (ψ : H →* ℂ) (hψε : ψ ε = -1) : Function.Injective ψ := by
  have hker : ∀ x, ψ x = 1 → x = 1 := by
    intro x hx
    by_contra hx1
    have hdvd : orderOf x ∣ 2 ^ k := by rw [← hcard]; exact orderOf_dvd_card
    obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact hx1 (orderOf_eq_one_iff.1 (by simpa using hm))
    set y := x ^ (2 ^ (m - 1)) with hy
    have hy1 : y ≠ 1 := pow_ne_one_of_lt_orderOf (by positivity)
      (by rw [hm]; exact Nat.pow_lt_pow_right (by norm_num) (by omega))
    have hyy : y ^ 2 = 1 := by
      have e : 2 ^ (m - 1) * 2 = 2 ^ m := by
        rw [← pow_succ]
        congr 1
        omega
      rw [hy, ← pow_mul, e, ← hm, pow_orderOf_eq_one]
    have hψy : ψ y = 1 := by rw [hy, map_pow, hx, one_pow]
    have hyε : y ≠ ε := fun e ↦ by
      rw [e, hψε] at hψy
      norm_num at hψy
    have hsub : ({1, ε, y} : Finset H) ⊆ univ.filter (fun a ↦ a ^ 2 = 1) := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · simp
      · simp [sq, hε]
      · simp [hyy]
    have h3 : ({1, ε, y} : Finset H).card = 3 :=
      card_eq_three.2 ⟨1, ε, y, hε1.symm, hy1.symm, hyε.symm, rfl⟩
    have := (card_le_card hsub).trans (IsCyclic.card_pow_eq_one_le (α := H) (n := 2) two_pos)
    omega
  intro a b hab
  have : ψ (a * b⁻¹) = 1 := by rw [map_mul, hab, ← map_mul, mul_inv_cancel, map_one]
  exact mul_inv_eq_one.1 (hker _ this)

end Odu

/-! ### Part 3: induction to G, and the weighted pigeonhole -/
section Induced
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable {H : Type*} [CommGroup H] [Fintype H] [DecidableEq H] (ι : H →* G)

/-- The induced weight on G: Ind w (x) = (1/|H|) ∑_{y ∈ G} w(h), where ι h = y⁻¹ x y. -/
noncomputable def ind (w : H → ℝ) (x : G) : ℝ :=
  ((Fintype.card H : ℝ))⁻¹ * ∑ y : G, ∑ h : H, if ι h = y⁻¹ * x * y then w h else 0

variable {ι}

lemma inner_le (hι : Function.Injective ι) {w : H → ℝ} {c : ℝ} (hw : ∀ h, 0 ≤ w h ∧ w h ≤ c)
    (hc : 0 ≤ c) (z : G) : (∑ h : H, if ι h = z then w h else 0) ≤ c := by
  by_cases hz : ∃ h0, ι h0 = z
  · obtain ⟨h0, rfl⟩ := hz
    rw [Fintype.sum_eq_single h0 (fun h hne ↦ if_neg (fun e ↦ hne (hι e))), if_pos rfl]
    exact (hw h0).2
  · rw [sum_eq_zero fun h _ ↦ if_neg (fun e ↦ hz ⟨h, e⟩)]
    exact hc

lemma inner_nonneg {w : H → ℝ} (hw : ∀ h, 0 ≤ w h) (z : G) :
    0 ≤ (∑ h : H, if ι h = z then w h else 0) :=
  sum_nonneg fun h _ ↦ by split_ifs <;> simp [hw h]

/-- The induced weight never exceeds |G|·c/|H|. -/
lemma ind_le (hι : Function.Injective ι) {w : H → ℝ} {c : ℝ} (hw : ∀ h, 0 ≤ w h ∧ w h ≤ c)
    (hc : 0 ≤ c) (x : G) :
    ind ι w x ≤ ((Fintype.card H : ℝ))⁻¹ * ((Fintype.card G : ℝ) * c) := by
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
  calc ∑ y : G, (∑ h : H, if ι h = y⁻¹ * x * y then w h else 0) ≤ ∑ _y : G, c :=
        sum_le_sum fun y _ ↦ inner_le hι hw hc _
    _ = (Fintype.card G : ℝ) * c := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- At the identity the induced weight is |G|·w(1)/|H|. -/
lemma ind_one (hι : Function.Injective ι) (w : H → ℝ) :
    ind ι w 1 = ((Fintype.card H : ℝ))⁻¹ * ((Fintype.card G : ℝ) * w 1) := by
  have hy : ∀ y : G, (∑ h : H, if ι h = y⁻¹ * 1 * y then w h else 0) = w 1 := by
    intro y
    rw [mul_one, inv_mul_cancel, Fintype.sum_eq_single 1 (fun h hne ↦ if_neg (fun e ↦
      hne (hι (e.trans (map_one ι).symm)))), if_pos (map_one ι)]
  rw [ind, sum_congr rfl fun y _ ↦ hy y, sum_const, card_univ, nsmul_eq_mul]

/-- If every conjugate of x lies in ι(S), the induced indicator of S is |G|/|H| at x. -/
lemma ind_indicator_full (hι : Function.Injective ι) (S : Finset H) (x : G)
    (hx : ∀ y : G, ∃ h ∈ S, ι h = y⁻¹ * x * y) :
    ind ι (fun h ↦ if h ∈ S then (1 : ℝ) else 0) x =
      ((Fintype.card H : ℝ))⁻¹ * ((Fintype.card G : ℝ) * 1) := by
  have hy : ∀ y : G, (∑ h : H, if ι h = y⁻¹ * x * y then (if h ∈ S then (1 : ℝ) else 0) else 0) = 1 := by
    intro y
    obtain ⟨h0, h0S, e0⟩ := hx y
    rw [Fintype.sum_eq_single h0 (fun h hne ↦ if_neg (fun e ↦ hne (hι (e.trans e0.symm)))),
      if_pos e0, if_pos h0S]
  rw [ind, sum_congr rfl fun y _ ↦ hy y, sum_const, card_univ, nsmul_eq_mul]

/-- The weighted pigeonhole: a non-negative weight vanishing at the identity whose residues sum to
something positive puts positive residue on some non-identity element. -/
theorem exists_pos_of_weighted (F R : G → ℝ) (hF : ∀ x, 0 ≤ F x) (hF1 : F 1 = 0)
    (hpos : 0 < ∑ x, F x * R x) : ∃ x, x ≠ 1 ∧ 0 < F x ∧ 0 < R x := by
  by_contra hc
  push_neg at hc
  have : ∑ x, F x * R x ≤ 0 := sum_nonpos fun x _ ↦ by
    by_cases hx : x = 1
    · rw [hx, hF1, zero_mul]
    · rcases (hF x).lt_or_eq with h | h
      · exact mul_nonpos_iff.2 (Or.inl ⟨hF x, hc x hx h⟩)
      · rw [← h, zero_mul]
  linarith

end Induced

/-! ### Part 4: the general statements -/
section General
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable {H : Type*} [CommGroup H] [Fintype H] [DecidableEq H] {ι : H →* G}

/-- The complement weight on G: |G|·|A|/|H| minus the induced difference weight. -/
noncomputable def compWeight (ι : H →* G) (A : Finset H) (x : G) : ℝ :=
  ((Fintype.card H : ℝ))⁻¹ * ((Fintype.card G : ℝ) * #A) - ind ι (fun h ↦ (diffWeight A h : ℝ)) x

lemma compWeight_nonneg (hι : Function.Injective ι) (A : Finset H) (x : G) :
    0 ≤ compWeight ι A x := by
  rw [compWeight, sub_nonneg]
  exact ind_le hι (fun h ↦ ⟨Nat.cast_nonneg _, by exact_mod_cast diffWeight_le A h⟩)
    (Nat.cast_nonneg _) x

lemma compWeight_one (hι : Function.Injective ι) (A : Finset H) : compWeight ι A 1 = 0 := by
  simp only [compWeight, ind_one hι, diffWeight_one, sub_self]

/-- The general balance and class. Let R : G → ℝ be the residue density at a real point of the strip
(R x is the residue r_C of the class of x), so that the constant weight has residue zero, and let the
induced difference weight of A carry the residue −μ_A of its Hecke characters (Artin's formalism and
Frobenius reciprocity). Then the complement weight carries +μ_A, and when μ_A > 0 some element
x ≠ 1 of positive complement weight has positive residue. -/
theorem general_excess (hι : Function.Injective ι) (A : Finset H) (X : Finset (H →* ℂ))
    (n : (H →* ℂ) → ℕ) (R : G → ℝ) (hR0 : ∑ x, R x = 0)
    (hind : ∑ x, ind ι (fun h ↦ (diffWeight A h : ℝ)) x * R x = -spectralMass X A n)
    (hμ : 0 < spectralMass X A n) :
    ∑ x, compWeight ι A x * R x = spectralMass X A n ∧
      ∃ x, x ≠ 1 ∧ 0 < compWeight ι A x ∧ 0 < R x := by
  have hsum : ∑ x, compWeight ι A x * R x = spectralMass X A n := by
    simp only [compWeight, sub_mul, sum_sub_distrib, ← mul_sum, hR0, mul_zero, hind, zero_sub,
      neg_neg]
  exact ⟨hsum, exists_pos_of_weighted _ R (compWeight_nonneg hι A) (compWeight_one hι A)
    (by rw [hsum]; exact hμ)⟩

/-- The Odù in every Galois group. Let H be cyclic of order 2^k with involution ε, embedded in G,
and A ∋ 1 an Odù in H. If one odd character ψ ∈ X of H (ψ(ε) = −1) has a zero (n_ψ ≠ 0), the
deficit is strict and some element x ≠ 1 of G of positive complement weight carries positive
residue. -/
theorem general_odu_excess [IsCyclic H] (hι : Function.Injective ι) (k : ℕ) (hk : 1 ≤ k)
    (hcard : Fintype.card H = 2 ^ k) {ε : H} (hε : ε * ε = 1) (hε1 : ε ≠ 1)
    {A : Finset H} (hA : IsOdu ε A) (h1 : 1 ∈ A) (X : Finset (H →* ℂ)) (n : (H →* ℂ) → ℕ)
    (hodd : ∃ ψ ∈ X, n ψ ≠ 0 ∧ ψ ε = -1) (R : G → ℝ) (hR0 : ∑ x, R x = 0)
    (hind : ∑ x, ind ι (fun h ↦ (diffWeight A h : ℝ)) x * R x = -spectralMass X A n) :
    0 < spectralMass X A n ∧ ∃ x, x ≠ 1 ∧ 0 < compWeight ι A x ∧ 0 < R x := by
  obtain ⟨ψ, hψX, hn, hψε⟩ := hodd
  have hεA : ε ∉ A := by
    have := (hA 1).1 h1
    rwa [mul_one] at this
  have hψ : ∀ h, ψ h ^ (2 ^ k) = 1 := fun h ↦ by rw [← hcard]; exact char_pow_card ψ h
  have hc : coeff A ψ ≠ 0 := coeff_ne_zero_of_faithful k hk ψ hψ
    (injective_of_odd_cyclic k hcard hε hε1 ψ hψε) hε hψε h1 hεA
  have hμ := spectralMass_pos X A n ⟨ψ, hψX, hn, hc⟩
  exact ⟨hμ, (general_excess hι A X n R hR0 hind hμ).2⟩

/-- Where the excess lies, in general. If every weight of S ⊆ H has non-negative real part, the
induced indicator of S carries residue ≤ 0; when it is strictly negative, some element x of G with
positive residue has a conjugate outside ι(S): its class is not contained in S. -/
theorem general_excess_outside (hι : Function.Injective ι) (S : Finset H) (X : Finset (H →* ℂ))
    (n : (H →* ℂ) → ℕ) (R : G → ℝ) (hR0 : ∑ x, R x = 0)
    (hind : ∑ x, ind ι (fun h ↦ if h ∈ S then (1 : ℝ) else 0) x * R x =
      -((Fintype.card H : ℝ))⁻¹ * ∑ ψ ∈ X, (coeff S ψ).re * (n ψ : ℝ))
    (hstrict : 0 < ∑ ψ ∈ X, (coeff S ψ).re * (n ψ : ℝ)) :
    ∃ x, 0 < R x ∧ ∃ y : G, ∀ h ∈ S, ι h ≠ y⁻¹ * x * y := by
  set c := ((Fintype.card H : ℝ))⁻¹ * ((Fintype.card G : ℝ) * 1)
  let F : G → ℝ := fun x ↦ c - ind ι (fun h ↦ if h ∈ S then (1 : ℝ) else 0) x
  have hF : ∀ x, 0 ≤ F x := fun x ↦ sub_nonneg.2 (ind_le hι (fun h ↦ by
    split_ifs <;> norm_num) zero_le_one x)
  have hsum : ∑ x, F x * R x = ((Fintype.card H : ℝ))⁻¹ * ∑ ψ ∈ X, (coeff S ψ).re * (n ψ : ℝ) := by
    simp only [F, sub_mul, sum_sub_distrib, ← mul_sum, hR0, mul_zero, hind, zero_sub, neg_mul,
      neg_neg]
  have hpos : 0 < ∑ x, F x * R x := by
    rw [hsum]
    exact mul_pos (inv_pos.2 (by exact_mod_cast Fintype.card_pos)) hstrict
  by_contra hc
  push_neg at hc
  have : ∑ x, F x * R x ≤ 0 := sum_nonpos fun x _ ↦ by
    rcases le_or_gt (R x) 0 with hR | hR
    · exact mul_nonpos_iff.2 (Or.inl ⟨hF x, hR⟩)
    · have hfull : ∀ y : G, ∃ h ∈ S, ι h = y⁻¹ * x * y := hc x hR
      have : F x = 0 := by
        simp only [F, ind_indicator_full hι S x hfull, c, sub_self]
      rw [this, zero_mul]
  linarith

/-- For a symmetric Odù S in a cyclic H of order 2^k: if an odd character of H has a zero, the
excess lies in a class of G not contained in S. -/
theorem general_symOdu_outside (hι : Function.Injective ι) {ε : H} (hε : ε * ε = 1)
    {S : Finset H} (hS : IsSymOdu ε S) (X : Finset (H →* ℂ)) (n : (H →* ℂ) → ℕ)
    (hodd : ∃ ψ ∈ X, n ψ ≠ 0 ∧ ψ ε = -1) (R : G → ℝ) (hR0 : ∑ x, R x = 0)
    (hind : ∑ x, ind ι (fun h ↦ if h ∈ S then (1 : ℝ) else 0) x * R x =
      -((Fintype.card H : ℝ))⁻¹ * ∑ ψ ∈ X, (coeff S ψ).re * (n ψ : ℝ)) :
    ∃ x, 0 < R x ∧ ∃ y : G, ∀ h ∈ S, ι h ≠ y⁻¹ * x * y := by
  refine general_excess_outside hι S X n R hR0 hind ?_
  obtain ⟨ψ, hψX, hn, hψε⟩ := hodd
  refine sum_pos' (fun φ _ ↦ mul_nonneg (re_coeff_nonneg_sym hS hε φ) (Nat.cast_nonneg _))
    ⟨ψ, hψX, ?_⟩
  rw [re_coeff_of_odd_sym hS hε ψ hψε, one_mul]
  exact_mod_cast Nat.pos_of_ne_zero hn

end General

end OduGeneral
