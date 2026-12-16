import New.OduRotation

/-! Where the excess of primes must lie: the Odù in the residue algebra of the explicit formula.

In the proof of the extended Riemann hypothesis released by OpenAI (December 2026, section
"A persistent excess of primes"), a zero ρ of ζ_K off the critical line is turned into an excess of
primes in one Frobenius class. A class weight W receives, in the explicit formula, the residue

  r_W(ρ) = -(1/d) ∑_χ Ŵ(χ) n_χ,

where n_χ ≥ 0 is the order of L(s, χ) at ρ. At a real zero the classes' residues sum to zero and the
identity class has residue −m/d, so some class must carry an excess; the proof chooses one
existentially.

For K = ℚ(ζ_N) a Frobenius class is a residue class a mod N, and Ŵ(χ) = ∑_a W(a) χ(a⁻¹). This file
records what a set A of residues says in that algebra:

* the difference weight W_A(a) = #{(u, v) ∈ A² : u⁻¹v = a} has Ŵ_A(χ) = |c_A(χ)|², so its residue
  is −μ_A ≤ 0, where μ_A = (1/φ(N)) ∑_χ |c_A(χ)|² n_χ: a deficit (`residue_diffWeight`);
* the complementary weight |A| − W_A is a natural-number weight (`compWeight_eq_natCast`), and when
  the principal order vanishes, as at a real point of the strip, its residue is +μ_A ≥ 0: an excess
  (`residue_compWeight`);
* the excess is strict as soon as one character with n_χ > 0 has c_A(χ) ≠ 0 (`spectralMass_pos`).

For an Odù at modulus 816 the last condition holds for every character whose 17-part is odd or
principal (`Odu816.odu_excess`). The orders enter as an arbitrary function n; nothing about
L-functions is assumed. -/

open Complex Finset

set_option maxRecDepth 20000
set_option linter.unusedSectionVars false

namespace OduExcess

variable {N : ℕ} [NeZero N]

/-- The Fourier coefficient Ŵ(χ) = ∑_a W(a) χ(a⁻¹) of a weight on the units modulo N. -/
noncomputable def fourier (W : (ZMod N)ˣ → ℂ) (χ : DirichletCharacter ℂ N) : ℂ :=
  ∑ a, W a * χ ↑(a⁻¹)

/-- The residue of a class weight at a point where L(s, χ) has order n χ. -/
noncomputable def residue (W : (ZMod N)ˣ → ℂ) (n : DirichletCharacter ℂ N → ℕ) : ℂ :=
  -((Nat.totient N : ℂ))⁻¹ * ∑ χ, fourier W χ * (n χ : ℂ)

/-- c_A(χ) = ∑_{v ∈ A} χ(v⁻¹). -/
noncomputable def coeff (A : Finset (ZMod N)ˣ) (χ : DirichletCharacter ℂ N) : ℂ :=
  ∑ v ∈ A, χ ↑(v⁻¹)

/-- The difference weight W_A(a) = #{(u, v) ∈ A × A : u⁻¹ v = a}. -/
noncomputable def diffWeight (A : Finset (ZMod N)ˣ) (a : (ZMod N)ˣ) : ℕ :=
  #((A ×ˢ A).filter fun p ↦ p.1⁻¹ * p.2 = a)

/-- The complementary weight |A| − W_A. -/
noncomputable def compWeight (A : Finset (ZMod N)ˣ) (a : (ZMod N)ˣ) : ℂ :=
  (#A : ℂ) - diffWeight A a

/-- The spectral mass μ_A = (1/φ(N)) ∑_χ |c_A(χ)|² n_χ. -/
noncomputable def spectralMass (A : Finset (ZMod N)ˣ) (n : DirichletCharacter ℂ N → ℕ) : ℝ :=
  ((Nat.totient N : ℝ))⁻¹ * ∑ χ, normSq (coeff A χ) * (n χ : ℝ)

lemma apply_eq_conj_inv (χ : DirichletCharacter ℂ N) (u : (ZMod N)ˣ) :
    χ u = (starRingEnd ℂ) (χ ↑(u⁻¹)) := by
  have hn : ‖χ ↑(u⁻¹)‖ = 1 := χ.unit_norm_eq_one u⁻¹
  have hmul : χ ↑(u⁻¹) * χ u = 1 := by
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  rw [eq_inv_of_mul_eq_one_right hmul, inv_def, normSq_eq_norm_sq, hn]
  simp

/-- The difference weight has the Odù's power spectrum as its Fourier coefficients. -/
lemma fourier_diffWeight (A : Finset (ZMod N)ˣ) (χ : DirichletCharacter ℂ N) :
    fourier (fun a ↦ (diffWeight A a : ℂ)) χ = (normSq (coeff A χ) : ℂ) := by
  have h1 : fourier (fun a ↦ (diffWeight A a : ℂ)) χ =
      ∑ p ∈ A ×ˢ A, χ ↑((p.1⁻¹ * p.2)⁻¹) := by
    simp only [fourier]
    refine Eq.trans ?_ (sum_fiberwise' (A ×ˢ A) (fun p ↦ p.1⁻¹ * p.2) (fun a ↦ χ ↑(a⁻¹)))
    refine sum_congr rfl fun a _ ↦ ?_
    simp only [diffWeight, sum_const, nsmul_eq_mul]
  rw [h1, sum_product, normSq_eq_conj_mul_self, coeff, map_sum, sum_mul]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  dsimp only
  rw [mul_inv_rev, inv_inv, Units.val_mul, map_mul, ← apply_eq_conj_inv, mul_comm]

/-- W_A(a) ≤ |A|: a pair (u, v) with u⁻¹v = a is fixed by u. -/
lemma diffWeight_le (A : Finset (ZMod N)ˣ) (a : (ZMod N)ˣ) : diffWeight A a ≤ #A := by
  rw [diffWeight]
  refine card_le_card_of_injOn Prod.fst (by
    intro p hp
    exact (mem_product.1 (mem_filter.1 hp).1).1) ?_
  intro p hp q hq h
  have hp2 := (mem_filter.1 hp).2
  have hq2 := (mem_filter.1 hq).2
  refine Prod.ext h ?_
  calc p.2 = p.1 * a := by rw [← hp2, mul_inv_cancel_left]
    _ = q.1 * a := by rw [h]
    _ = q.2 := by rw [← hq2, mul_inv_cancel_left]

/-- The complementary weight is a genuine counting weight. -/
lemma compWeight_eq_natCast (A : Finset (ZMod N)ˣ) (a : (ZMod N)ˣ) :
    compWeight A a = ((#A - diffWeight A a : ℕ) : ℂ) := by
  rw [compWeight, Nat.cast_sub (diffWeight_le A a)]

/-- Orthogonality over the units: a non-principal character sums to zero. -/
lemma sum_units_inv_eq_zero {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    ∑ a : (ZMod N)ˣ, χ ↑(a⁻¹) = 0 := by
  obtain ⟨b, hb⟩ := MulChar.ne_one_iff.1 hχ
  refine eq_zero_of_mul_eq_self_left hb ?_
  calc χ ↑b * ∑ a : (ZMod N)ˣ, χ ↑(a⁻¹) = ∑ a : (ZMod N)ˣ, χ ↑((a * b⁻¹)⁻¹) := by
        rw [mul_sum]
        refine sum_congr rfl fun a _ ↦ ?_
        rw [mul_inv_rev, inv_inv, Units.val_mul, map_mul]
    _ = ∑ a : (ZMod N)ˣ, χ ↑(a⁻¹) := Equiv.sum_comp (Equiv.mulRight (b⁻¹ : (ZMod N)ˣ)) (fun a : (ZMod N)ˣ ↦ χ ↑(a⁻¹))

lemma fourier_const_of_ne_one (c : ℂ) {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    fourier (fun _ ↦ c) χ = 0 := by
  simp only [fourier]
  rw [← mul_sum, sum_units_inv_eq_zero hχ, mul_zero]

/-- A constant weight is seen only by the principal character. -/
lemma sum_fourier_const_mul (c : ℂ) (n : DirichletCharacter ℂ N → ℕ) (hn : n 1 = 0) :
    ∑ χ, fourier (fun _ ↦ c) χ * (n χ : ℂ) = 0 := by
  refine sum_eq_zero fun χ _ ↦ ?_
  by_cases h : χ = 1
  · rw [h, hn, Nat.cast_zero, mul_zero]
  · rw [fourier_const_of_ne_one c h, zero_mul]

lemma fourier_compWeight (A : Finset (ZMod N)ˣ) (χ : DirichletCharacter ℂ N) :
    fourier (compWeight A) χ = fourier (fun _ ↦ (#A : ℂ)) χ - (normSq (coeff A χ) : ℂ) := by
  rw [← fourier_diffWeight]
  simp only [fourier, compWeight, sub_mul, sum_sub_distrib]

lemma spectralMass_nonneg (A : Finset (ZMod N)ˣ) (n : DirichletCharacter ℂ N → ℕ) :
    0 ≤ spectralMass A n :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (sum_nonneg fun _ _ ↦ mul_nonneg (normSq_nonneg _) (Nat.cast_nonneg _))

/-- The deficit: the difference weight of A has residue −μ_A ≤ 0. -/
theorem residue_diffWeight (A : Finset (ZMod N)ˣ) (n : DirichletCharacter ℂ N → ℕ) :
    residue (fun a ↦ (diffWeight A a : ℂ)) n = -(spectralMass A n : ℂ) := by
  simp only [residue, fourier_diffWeight, spectralMass]
  push_cast
  try ring

/-- The excess: when the principal order vanishes, the complementary weight |A| − W_A has
residue +μ_A ≥ 0. -/
theorem residue_compWeight (A : Finset (ZMod N)ˣ) (n : DirichletCharacter ℂ N → ℕ)
    (hn : n 1 = 0) : residue (compWeight A) n = (spectralMass A n : ℂ) := by
  simp only [residue, fourier_compWeight, sub_mul, sum_sub_distrib,
    sum_fourier_const_mul _ n hn, zero_sub, spectralMass]
  push_cast
  try ring

/-- Deficit and excess balance. -/
theorem residue_diffWeight_add_compWeight (A : Finset (ZMod N)ˣ)
    (n : DirichletCharacter ℂ N → ℕ) (hn : n 1 = 0) :
    residue (fun a ↦ (diffWeight A a : ℂ)) n + residue (compWeight A) n = 0 := by
  rw [residue_diffWeight, residue_compWeight A n hn, neg_add_cancel]

/-- The excess is strict once one character with a zero has c_A(χ) ≠ 0. -/
theorem spectralMass_pos (A : Finset (ZMod N)ˣ) (n : DirichletCharacter ℂ N → ℕ)
    (h : ∃ χ, n χ ≠ 0 ∧ coeff A χ ≠ 0) : 0 < spectralMass A n := by
  obtain ⟨χ, hn, hc⟩ := h
  have hφ : (0 : ℝ) < ((Nat.totient N : ℝ))⁻¹ :=
    inv_pos.2 (by exact_mod_cast Nat.totient_pos.2 (NeZero.pos N))
  refine mul_pos hφ (sum_pos' (fun _ _ ↦ mul_nonneg (normSq_nonneg _) (Nat.cast_nonneg _))
    ⟨χ, mem_univ _, mul_pos (normSq_pos.2 hc) ?_⟩)
  exact_mod_cast Nat.pos_of_ne_zero hn

/-- The residue of the single class a: OpenAI's r_C(ρ) for C = {a}. -/
lemma fourier_single (a : (ZMod N)ˣ) (χ : DirichletCharacter ℂ N) :
    fourier (fun b ↦ if b = a then (1 : ℂ) else 0) χ = χ ↑(a⁻¹) := by
  simp [fourier]

/-- The residue is linear in the weight: r_W = ∑_a W(a) r_{a}. -/
lemma residue_eq_sum (W : (ZMod N)ˣ → ℂ) (n : DirichletCharacter ℂ N → ℕ) :
    residue W n = ∑ a, W a * residue (fun b ↦ if b = a then (1 : ℂ) else 0) n := by
  simp only [residue, fourier_single]
  simp only [fourier, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun χ _ ↦ by ring

/-- The identity class is covered |A| times: W_A(1) ≥ |A|. -/
lemma card_le_diffWeight_one (A : Finset (ZMod N)ˣ) : #A ≤ diffWeight A 1 := by
  rw [diffWeight]
  refine card_le_card_of_injOn (fun u ↦ (u, u)) (by
    intro u hu
    exact mem_filter.2 ⟨mem_product.2 ⟨hu, hu⟩, inv_mul_cancel u⟩) ?_
  intro u _ v _ h
  exact congrArg Prod.fst h

/-- The class. If the spectral mass is positive and the principal order vanishes, some single
residue class a ≠ 1 with W_A(a) < |A| has residue of positive real part. This is the class with
r_C(ρ) > 0 that OpenAI's proof chooses existentially; here it is located off the Odù's difference
set, where the complementary weight lives. -/
theorem exists_class_excess (A : Finset (ZMod N)ˣ) (n : DirichletCharacter ℂ N → ℕ)
    (hn : n 1 = 0) (hpos : 0 < spectralMass A n) :
    ∃ a, a ≠ 1 ∧ diffWeight A a < #A ∧
      0 < (residue (fun b ↦ if b = a then (1 : ℂ) else 0) n).re := by
  by_contra hc
  have h : ∀ a, diffWeight A a < #A →
      (residue (fun b ↦ if b = a then (1 : ℂ) else 0) n).re ≤ 0 := by
    intro a ha
    by_contra hr
    refine hc ⟨a, ?_, ha, lt_of_not_ge hr⟩
    rintro rfl
    exact absurd (card_le_diffWeight_one A) (not_le.2 ha)
  have e := congrArg re (residue_compWeight A n hn)
  rw [ofReal_re, residue_eq_sum, re_sum] at e
  have hs : ∑ a, (compWeight A a * residue (fun b ↦ if b = a then (1 : ℂ) else 0) n).re ≤ 0 := by
    refine sum_nonpos fun a _ ↦ ?_
    rw [compWeight_eq_natCast]
    simp only [mul_re, natCast_re, natCast_im, zero_mul, mul_zero, sub_zero]
    rcases lt_or_eq_of_le (diffWeight_le A a) with hlt | heq
    · exact mul_nonpos_iff.2 (Or.inl ⟨Nat.cast_nonneg _, h a hlt⟩)
    · rw [heq, Nat.sub_self, Nat.cast_zero, zero_mul]
  linarith

/-- The Fourier coefficient of the indicator of S is c_S. -/
lemma fourier_indicator (S : Finset (ZMod N)ˣ) (χ : DirichletCharacter ℂ N) :
    fourier (fun b ↦ if b ∈ S then (1 : ℂ) else 0) χ = coeff S χ := by
  simp only [fourier, coeff, ite_mul, one_mul, zero_mul]
  exact sum_ite_mem_eq S (fun b ↦ χ ↑(b⁻¹))

/-- The classes outside S together carry residue (1/φ(N)) ∑_χ c_S(χ) n_χ. -/
lemma residue_compl_indicator (S : Finset (ZMod N)ˣ) (n : DirichletCharacter ℂ N → ℕ)
    (hn : n 1 = 0) : residue (fun b ↦ 1 - if b ∈ S then (1 : ℂ) else 0) n =
      ((((Nat.totient N : ℝ))⁻¹ : ℝ) : ℂ) * ∑ χ, coeff S χ * (n χ : ℂ) := by
  have hf : ∀ χ, fourier (fun b ↦ 1 - if b ∈ S then (1 : ℂ) else 0) χ =
      fourier (fun _ ↦ (1 : ℂ)) χ - coeff S χ := by
    intro χ
    rw [← fourier_indicator]
    simp only [fourier, sub_mul, sum_sub_distrib]
  simp only [residue, hf, sub_mul, sum_sub_distrib, sum_fourier_const_mul _ n hn, zero_sub]
  push_cast
  ring

/-- Localisation. If every c_S(χ) has non-negative real part, the classes of S carry a net
deficit, and a class with residue of positive real part can be found outside S, as soon as one
character with a zero has Re c_S(χ) > 0. -/
theorem exists_class_outside (S : Finset (ZMod N)ˣ) (n : DirichletCharacter ℂ N → ℕ)
    (hn : n 1 = 0) (hre : ∀ χ, 0 ≤ (coeff S χ).re)
    (hs : ∃ χ, n χ ≠ 0 ∧ 0 < (coeff S χ).re) :
    ∃ a, a ∉ S ∧ 0 < (residue (fun b ↦ if b = a then (1 : ℂ) else 0) n).re := by
  by_contra hc
  push_neg at hc
  have hpos : 0 < (residue (fun b ↦ 1 - if b ∈ S then (1 : ℂ) else 0) n).re := by
    rw [residue_compl_indicator S n hn, re_ofReal_mul, re_sum]
    obtain ⟨χ, hnχ, hcχ⟩ := hs
    refine mul_pos (inv_pos.2 (by exact_mod_cast Nat.totient_pos.2 (NeZero.pos N)))
      (sum_pos' (fun η _ ↦ ?_) ⟨χ, mem_univ _, ?_⟩)
    · simp only [mul_re, natCast_re, natCast_im, mul_zero, sub_zero]
      exact mul_nonneg (hre η) (Nat.cast_nonneg _)
    · simp only [mul_re, natCast_re, natCast_im, mul_zero, sub_zero]
      exact mul_pos hcχ (by exact_mod_cast Nat.pos_of_ne_zero hnχ)
  have hle : (residue (fun b ↦ 1 - if b ∈ S then (1 : ℂ) else 0) n).re ≤ 0 := by
    rw [residue_eq_sum, re_sum]
    refine sum_nonpos fun a _ ↦ ?_
    by_cases ha : a ∈ S
    · simp [ha]
    · simp only [ha, ↓reduceIte, sub_zero, one_mul]
      exact hc a ha
  linarith

end OduExcess

namespace Odu816

open OduExcess

/-- The Odù names where the excess lies. Let A ∋ 1 be an Odù and suppose that, at some point,
L-functions modulo 816 have orders n with the principal order zero (as at a real point of the
strip), and that some character whose 17-part is odd or principal has a positive order. Then the
complementary weight |S_A| − W_{S_A} has strictly positive residue μ, and the Odù's own difference
weight has residue −μ. -/
theorem odu_excess {A : Finset (ZMod 17)ˣ} (hA : IsOdu A) (h1 : 1 ∈ A)
    (n : DirichletCharacter ℂ 816 → ℕ) (hn1 : n 1 = 0)
    (h : ∃ ξ : DirichletCharacter ℂ 816, n ξ ≠ 0 ∧ (ξ s₀ = -1 ∨ ∀ s ∈ K, ξ s = 1)) :
    residue (compWeight (oduSet A)) n = (spectralMass (oduSet A) n : ℂ) ∧
      residue (fun a ↦ (diffWeight (oduSet A) a : ℂ)) n = -(spectralMass (oduSet A) n : ℂ) ∧
      0 < spectralMass (oduSet A) n := by
  refine ⟨residue_compWeight _ n hn1, residue_diffWeight _ n, spectralMass_pos _ n ?_⟩
  obtain ⟨ξ, hn, hξ⟩ := h
  refine ⟨ξ, hn, ?_⟩
  show ∑ s ∈ oduSet A, ξ ↑(s⁻¹) ≠ 0
  rcases hξ with h | hall
  · exact coeff_ne_zero_of_odd hA h1 ξ h
  · have h0 : ξ s₀ = 1 := hall _ s₀_mem_K
    have e := two_mul_coeff_of_even hA ξ h0
    have hc : ∑ s ∈ oduSet A, ξ ↑(s⁻¹) = cK ξ / 2 := by rw [← e]; ring
    rw [hc, cK_of_trivial ξ hall]
    have hK : (#K : ℂ) ≠ 0 := by exact_mod_cast (card_pos.2 ⟨1, one_mem_K⟩).ne'
    exact div_ne_zero hK two_ne_zero

/-- The Odù names the class. Under the hypotheses of `odu_excess`, some residue class a ≠ 1
modulo 816, lying where the Odù's difference weight is below |S_A|, has residue of positive real
part: a class of the kind OpenAI's proof needs, located by the Odù. -/
theorem odu_excess_class {A : Finset (ZMod 17)ˣ} (hA : IsOdu A) (h1 : 1 ∈ A)
    (n : DirichletCharacter ℂ 816 → ℕ) (hn1 : n 1 = 0)
    (h : ∃ ξ : DirichletCharacter ℂ 816, n ξ ≠ 0 ∧ (ξ s₀ = -1 ∨ ∀ s ∈ K, ξ s = 1)) :
    ∃ a : (ZMod 816)ˣ, a ≠ 1 ∧ diffWeight (oduSet A) a < #(oduSet A) ∧
      0 < (residue (fun b ↦ if b = a then (1 : ℂ) else 0) n).re :=
  exists_class_excess _ n hn1 (odu_excess hA h1 n hn1 h).2.2

/-- For a symmetric Odù B the excess lies outside its own hours: under the hypotheses of
`odu_excess`, some class a ∉ S_B has residue of positive real part. -/
theorem symOdu_excess_outside {A : Finset (ZMod 17)ˣ} (hA : IsSymOdu A)
    (n : DirichletCharacter ℂ 816 → ℕ) (hn1 : n 1 = 0)
    (h : ∃ ξ : DirichletCharacter ℂ 816, n ξ ≠ 0 ∧ (ξ s₀ = -1 ∨ ∀ s ∈ K, ξ s = 1)) :
    ∃ a : (ZMod 816)ˣ, a ∉ oduSet A ∧
      0 < (residue (fun b ↦ if b = a then (1 : ℂ) else 0) n).re := by
  refine exists_class_outside (oduSet A) n hn1 (fun χ ↦ re_coeff_nonneg hA χ) ?_
  obtain ⟨ξ, hn, hξ⟩ := h
  refine ⟨ξ, hn, ?_⟩
  show 0 < (∑ s ∈ oduSet A, ξ ↑(s⁻¹)).re
  rcases hξ with h | hall
  · rw [re_coeff_of_odd hA ξ h]
    norm_num
  · have h0 : ξ s₀ = 1 := hall _ s₀_mem_K
    have e := two_mul_coeff_of_even hA.1 ξ h0
    have hc : ∑ s ∈ oduSet A, ξ ↑(s⁻¹) = cK ξ / 2 := by rw [← e]; ring
    rw [hc, cK_of_trivial ξ hall]
    have hK : (0 : ℝ) < #K := by exact_mod_cast card_pos.2 ⟨1, one_mem_K⟩
    rw [show (#K : ℂ) / 2 = (((#K : ℝ) / 2 : ℝ) : ℂ) by simp, ofReal_re]
    exact div_pos hK two_pos

end Odu816
