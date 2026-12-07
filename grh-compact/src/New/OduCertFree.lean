import New.Odu816

/-! The Odù selection at modulus 816 without the real-segment certificate.

Two observations, due to a review of the papers built on this branch, remove the certificate.

First, the one-sided bounds of an Odù A ∋ 1 and of its mirror partner A* can be added before
Landau's step. The sum is a prime sum whose Mellin transform has residues weighted by
c_A(ξ) + c_{A*}(ξ) = c_K(ξ) + 1 − ξ(577), real and non-negative, so Landau's step needs no sign
condition on the real segment.

Second, call an Odù A symmetric if 1 ∈ A and −t⁻¹ ∈ A for every t ∈ A other than 1. For an odd
character ψ modulo 17 the map t ↦ −t⁻¹ changes the sign of Re ψ(t)⁻¹, so the classes of A other
than 1 cancel in Re c_A(ψ), and Re c_A(ψ) = 1. Even characters give c_A real and non-negative. So
every weight of a symmetric Odù has non-negative real part, Landau's step needs no certificate, and
the real part of the single weighted relation gives non-vanishing for every character modulo 816
whose 17-part is principal or odd. There are 16 symmetric Odù.

This file: Landau's step for the sum of two set prime sums; the pair and the symmetric Odù without
the certificate. -/

open Complex Filter Nat Real Set Topology DirichletCharacter Finset MeasureTheory

set_option maxRecDepth 20000

/-- Polar functions add, with their residues. -/
lemma IsPolar.add {E E' : ℝ → ℝ} {r r' : ℂ → ℂ} (h : IsPolar E r) (h' : IsPolar E' r') :
    IsPolar (fun v ↦ E v + E' v) (fun s ↦ r s + r' s) := by
  obtain ⟨m, C, Φ, M, hC, e, A, T⟩ := h
  obtain ⟨m', C', Φ', M', hC', e', A', T'⟩ := h'
  refine ⟨m.add m', C + C', fun s ↦ Φ s + Φ' s, fun x ↦ (M x).add (M' x), fun v hv ↦ ?_,
    fun s hs ↦ ?_, ?_, fun ρ hρ ↦ ?_⟩
  · calc |E v + E' v| ≤ |E v| + |E' v| := abs_add_le _ _
      _ ≤ C * v.exp + C' * v.exp := add_le_add (hC v hv) (hC' v hv)
      _ = (C + C') * v.exp := by ring
  · rw [e s hs, e' s hs, ← integral_add (integrableOn_laplace_of_abs_le m hC hs)
      (integrableOn_laplace_of_abs_le m' hC' hs)]
    congr 1
    funext v
    push_cast
    ring
  · have e2 : (fun s : ℂ ↦ (s - 1) * (Φ s + Φ' s)) =
        (fun s ↦ (s - 1) * Φ s) + (fun s ↦ (s - 1) * Φ' s) := by
      funext s
      simp [mul_add]
    rw [e2]
    exact A.add A'
  · have := (T ρ hρ).add (T' ρ hρ)
    simpa [mul_add] using this

/-- Landau's step for the sum of two set prime sums: if R_{M,S} + R_{M,S'} ≤ x^{β−1} for large x
for every prime d ≡ a mod M', and no L̃(s, ξ) whose combined weight c_S(ξ) + c_{S'}(ξ) has negative
real part vanishes on (β, 1), then ∑_ξ (c_S(ξ) + c_{S'}(ξ)) ord_ρ L̃(ξ) = 0 for Re ρ > β. -/
lemma sum_coeffSet_pair_mul_order_eq_zero {M M' : ℕ} [NeZero M] [NeZero M'] (hM : M ∣ M')
    {S S' : Finset (ZMod M)} (hS : ∀ a ∈ S, IsUnit a) (hS' : ∀ a ∈ S', IsUnit a) {a : ZMod M'}
    {β : ℝ} (hβ : 1 / 2 < β) (ha : IsUnit a)
    (hreal : ∀ ξ : DirichletCharacter ℂ M, (coeffSet M S ξ + coeffSet M S' ξ).re < 0 →
      ∀ x : ℝ, β < x → x < 1 → entireL ξ x ≠ 0)
    (h : ∀ d : Primes, d = a → (d.1 % 8 = 7 ∧ M'.Coprime d) ∧
      ∀ᶠ x in atTop, primeErrorSet d M S x + primeErrorSet d M S' x ≤ x ^ (β - 1))
    {ρ : ℂ} (hρ : β < ρ.re) :
    ∑ ξ : DirichletCharacter ℂ M, (coeffSet M S ξ + coeffSet M S' ξ) *
      (analyticOrderNatAt (entireL ξ) ρ : ℂ) = 0 := by
  -- nothing vanishes in Re s ≥ 1
  by_cases h1 : 1 ≤ ρ.re
  · exact sum_eq_zero fun ξ _ ↦ by
      rw [analyticOrderNatAt_entireL_eq_zero ξ (entireL_ne_zero ξ h1)]; simp
  push_neg at h1
  -- an auxiliary prime d ≡ a mod M' with no zero of a twist in the region
  obtain ⟨d, e, hZ'⟩ := exists_entireL_quadTwist_ne_zero |ρ.im| hβ ha (by grind)
  have hco : d.1 % 8 = 7 ∧ M.Coprime d := ⟨(h d e).1.1, (h d e).1.2.coprime_dvd_left hM⟩
  have hZ : ∀ (ξ : DirichletCharacter ℂ M) (s : ℂ), β ≤ s.re → |s.im| ≤ |ρ.im| →
      analyticOrderNatAt (entireL (quadTwist ξ d)) s = 0 := fun ξ s h1 h2 ↦
    analyticOrderNatAt_entireL_eq_zero _ (entireL_quadTwist_ne_zero_of_changeLevel hM ξ d
      (h d e).1.1 (h d e).1.2 s (hZ' (ξ.changeLevel hM) s h1 h2))
  -- the sum of the two prime sums is polar, with the combined weights
  have hP : IsPolar (fun v ↦ primeErrorSet d M S v.exp + primeErrorSet d M S' v.exp)
      (fun s ↦ (∑ ξ, (coeffSet M S ξ + coeffSet M S' ξ) *
        ((analyticOrderNatAt (@entireL M _ ξ) s : ℂ) -
          analyticOrderNatAt (entireL (quadTwist ξ d)) s)) / φ M / (s * (1 - s))) := by
    have := (isPolar_primeErrorSet hS hco.1 hco.2).add (isPolar_primeErrorSet hS' hco.1 hco.2)
    convert this using 1
    funext s
    beta_reduce
    rw [← add_div, ← add_div, ← sum_add_distrib]
    congr 2
    refine sum_congr rfl fun ξ _ ↦ ?_
    ring
  -- the residues on the real axis have non-negative real part
  have hr : ∀ x : ℝ, β < x → 0 ≤ ((∑ ξ, (coeffSet M S ξ + coeffSet M S' ξ) *
      ((analyticOrderNatAt (@entireL M _ ξ) (x : ℂ) : ℂ) -
        analyticOrderNatAt (entireL (quadTwist ξ d)) (x : ℂ))) / φ M / ((x : ℂ) * (1 - x))).re := by
    intro x hx
    have tw : ∀ ξ : DirichletCharacter ℂ M, analyticOrderNatAt (entireL (quadTwist ξ d)) (x : ℂ) = 0 :=
      fun ξ ↦ hZ ξ x (by simpa using hx.le) (by simp)
    simp only [tw, Nat.cast_zero, sub_zero]
    rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · have hpos : (0 : ℝ) < φ M * (x * (1 - x)) := by
        have : (0 : ℝ) < φ M := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos M)
        have : (0 : ℝ) < x * (1 - x) := by nlinarith
        positivity
      have key : (∑ ξ, (coeffSet M S ξ + coeffSet M S' ξ) *
          (analyticOrderNatAt (@entireL M _ ξ) (x : ℂ) : ℂ)) / φ M /
          ((x : ℂ) * (1 - x)) = (∑ ξ, (coeffSet M S ξ + coeffSet M S' ξ) *
          (analyticOrderNatAt (@entireL M _ ξ) (x : ℂ) : ℂ)) *
          (((φ M * (x * (1 - x)))⁻¹ : ℝ) : ℂ) := by
        push_cast
        rw [div_div, div_eq_mul_inv]
      rw [key, re_mul_ofReal, re_sum]
      refine mul_nonneg (sum_nonneg fun ξ _ ↦ ?_) (inv_nonneg.2 hpos.le)
      by_cases hc : (coeffSet M S ξ + coeffSet M S' ξ).re < 0
      · rw [analyticOrderNatAt_entireL_eq_zero ξ (hreal ξ hc x hx hx1)]
        simp
      · simp only [mul_re, natCast_re, natCast_im, mul_zero, sub_zero]
        exact mul_nonneg (not_lt.1 hc) (Nat.cast_nonneg _)
    · simp
    · have : ∀ ξ : DirichletCharacter ℂ M, analyticOrderNatAt (entireL ξ) (x : ℂ) = 0 := fun ξ ↦
        analyticOrderNatAt_entireL_eq_zero ξ (entireL_ne_zero ξ (by simpa using hx1.le))
      simp [this]
  -- Landau: the residue at ρ vanishes
  have L := hP.landau (by linarith) hr
    (.mono (tendsto_exp_atTop.eventually (h d e).2) fun v hv ↦ by
      rwa [← Real.exp_mul, mul_comm] at hv) hρ
  have tw : ∀ ξ : DirichletCharacter ℂ M, analyticOrderNatAt (entireL (quadTwist ξ d)) ρ = 0 :=
    fun ξ ↦ hZ ξ ρ hρ.le le_rfl
  simp only [tw, Nat.cast_zero, sub_zero] at L
  have h0 : ρ ≠ 0 := fun h ↦ by rw [h, zero_re] at hρ; linarith
  have h1' : 1 - ρ ≠ 0 := fun h ↦ by
    have := congrArg re h; rw [sub_re, one_re, zero_re] at this; linarith
  have hφ : (φ M : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 (NeZero.pos M)).ne'
  rw [div_div, div_eq_zero_iff] at L
  exact L.resolve_right (mul_ne_zero hφ (mul_ne_zero h0 h1'))

namespace Odu816

/-- The one-sided bound for the selected set of any Odù at 816, for every auxiliary prime
d ≡ 157079 mod 314160. -/
lemma oneSided (A : Finset (ZMod 17)ˣ) {ε : ℝ} (hε : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∀ d : Nat.Primes, (d : ZMod 314160) = 157079 → (d.1 % 8 = 7 ∧ (314160).Coprime d) ∧
      ∀ᶠ x in atTop, primeErrorSet d 816 ((oduSet A).map ⟨Units.val, Units.val_injective⟩) x ≤
        x ^ (8 * ε + 2⁻¹ - 1) := by
  intro d h
  have hm : d.1 % 314160 = 157079 := by
    have := (ZMod.natCast_eq_natCast_iff' d.1 157079 314160).1 (by simpa using h)
    simpa using this
  let P : Parameters := ⟨314160, d, ⟨17, by norm_num⟩, d.2, by omega, 48, ⟨6545, by norm_num⟩,
    by omega, by decide, 816, ⟨17, by norm_num⟩, ⟨385, by norm_num⟩, oduSet A,
    fun s hs ↦ mem_K.1 (mem_filter.1 hs).1⟩
  exact ⟨⟨by omega, by rw [Nat.Coprime, Nat.gcd_rec, hm]; norm_num⟩,
    eventually_primeError_le_rpow P hε⟩

lemma isUnit_157079 : IsUnit (157079 : ZMod 314160) := .of_mul_eq_one 157079 (by
  have := (ZMod.natCast_eq_natCast_iff' (157079 * 157079) 1 314160).2 (by norm_num)
  push_cast at this
  exact this)

lemma isUnit_of_mem_map (A : Finset (ZMod 17)ˣ) :
    ∀ a ∈ (oduSet A).map ⟨Units.val, Units.val_injective⟩, IsUnit a :=
  fun a ha ↦ by obtain ⟨u, -, rfl⟩ := mem_map.1 ha; exact u.isUnit

/-- The weighted relation of a single selected set whose weights all have non-negative real
part; no certificate is needed. -/
theorem weighted_relation_of_nonneg (A : Finset (ZMod 17)ˣ)
    (hnn : ∀ ξ : DirichletCharacter ℂ 816, 0 ≤ (∑ s ∈ oduSet A, ξ ↑(s⁻¹)).re)
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    ∑ ξ : DirichletCharacter ℂ 816, (∑ s ∈ oduSet A, ξ ↑(s⁻¹)) *
      (analyticOrderNatAt (entireL ξ) ρ : ℂ) = 0 := by
  set ε := (ρ.re ⊓ 1 - 2⁻¹) / 51
  have := sum_coeffSet_mul_order_eq_zero (M := 816) (M' := 314160) ⟨385, by norm_num⟩
    (S := (oduSet A).map ⟨Units.val, Units.val_injective⟩) (isUnit_of_mem_map A) (a := 157079)
    (β := 8 * ε + 2⁻¹) (by grind) isUnit_157079
    (fun ξ hc ↦ absurd hc (not_lt.2 (by rw [coeffSet_map]; exact hnn ξ)))
    (oneSided A (by grind)) (ρ := ρ) (by grind)
  simpa [coeffSet_map] using this

/-- The combined relation of an Odù A ∋ 1 and its mirror partner, without the certificate: the
two one-sided bounds are added before Landau's step. -/
theorem pair_relation {A : Finset (ZMod 17)ˣ} (hA : IsOdu A) (h1 : 1 ∈ A) {ρ : ℂ}
    (hρ : 1 / 2 < ρ.re) :
    ∑ η : DirichletCharacter ℂ 816, (cK η + 1 - η s₀) *
      (analyticOrderNatAt (entireL η) ρ : ℂ) = 0 := by
  set ε := (ρ.re ⊓ 1 - 2⁻¹) / 51
  have hε : 0 < ε := by grind
  have hε' : 0 < ε / 6 ∧ ε < 1 / 100 := by grind
  -- the weights of the pair are real and non-negative
  have Wre : ∀ η : DirichletCharacter ℂ 816, 0 ≤ (cK η + 1 - η s₀).re := by
    intro η
    rcases cK_eq_zero_or η with h0 | hall
    · rcases ξ_s₀ η with h | h <;> simp [h0, h] <;> norm_num
    · rw [cK_of_trivial η hall, hall _ s₀_mem_K]
      simp
  -- the sum of the two one-sided bounds
  have hsum : ∀ d : Nat.Primes, (d : ZMod 314160) = 157079 →
      (d.1 % 8 = 7 ∧ (314160).Coprime d) ∧ ∀ᶠ x in atTop,
        primeErrorSet d 816 ((oduSet A).map ⟨Units.val, Units.val_injective⟩) x +
        primeErrorSet d 816 ((oduSet (partner A)).map ⟨Units.val, Units.val_injective⟩) x ≤
          x ^ (9 * ε + 2⁻¹ - 1) := by
    intro d h
    obtain ⟨c, b1⟩ := oneSided A hε' d h
    obtain ⟨-, b2⟩ := oneSided (partner A) hε' d h
    refine ⟨c, ?_⟩
    filter_upwards [b1, b2, (tendsto_rpow_atTop hε).eventually_ge_atTop 2, eventually_gt_atTop 0]
      with x u v w hx
    calc _ ≤ x ^ (8 * ε + 2⁻¹ - 1) + x ^ (8 * ε + 2⁻¹ - 1) := add_le_add u v
      _ = 2 * x ^ (8 * ε + 2⁻¹ - 1) := by ring
      _ ≤ x ^ ε * x ^ (8 * ε + 2⁻¹ - 1) :=
        mul_le_mul_of_nonneg_right w (rpow_nonneg hx.le _)
      _ = x ^ (9 * ε + 2⁻¹ - 1) := by rw [← rpow_add hx]; congr 1; ring
  have := sum_coeffSet_pair_mul_order_eq_zero (M := 816) (M' := 314160) ⟨385, by norm_num⟩
    (S := (oduSet A).map ⟨Units.val, Units.val_injective⟩)
    (S' := (oduSet (partner A)).map ⟨Units.val, Units.val_injective⟩)
    (isUnit_of_mem_map A) (isUnit_of_mem_map (partner A)) (a := 157079)
    (β := 9 * ε + 2⁻¹) (by linarith) isUnit_157079
    (fun ξ hc ↦ absurd hc (not_lt.2 (by rw [coeffSet_map, coeffSet_map, coeff_pair hA h1]; exact Wre ξ)))
    hsum (ρ := ρ) (by grind)
  rw [← this]
  refine sum_congr rfl fun η _ ↦ ?_
  rw [coeffSet_map, coeffSet_map, coeff_pair hA h1]

/-- No L-function modulo 816 whose 17-part is principal or odd vanishes in Re s > 1/2, from any
Odù A ∋ 1 and its mirror partner, with no certificate. -/
theorem entireL_ne_zero_of_odu_pair {A : Finset (ZMod 17)ˣ} (hA : IsOdu A) (h1 : 1 ∈ A)
    (ξ : DirichletCharacter ℂ 816) (hξ : ξ s₀ = -1 ∨ ∀ s ∈ K, ξ s = 1) {ρ : ℂ}
    (hρ : 1 / 2 < ρ.re) : entireL ξ ρ ≠ 0 := by
  have hsum := pair_relation hA h1 hρ
  have Wre : ∀ η : DirichletCharacter ℂ 816, 0 ≤ (cK η + 1 - η s₀).re := by
    intro η
    rcases cK_eq_zero_or η with h0 | hall
    · rcases ξ_s₀ η with h | h <;> simp [h0, h] <;> norm_num
    · rw [cK_of_trivial η hall, hall _ s₀_mem_K]
      simp
  have Wpos : 0 < (cK ξ + 1 - ξ s₀).re := by
    rcases hξ with h | hall
    · rcases cK_eq_zero_or ξ with h0 | hall'
      · simp [h0, h] <;> norm_num
      · have := hall' _ s₀_mem_K
        rw [h] at this
        norm_num at this
    · rw [cK_of_trivial ξ hall, hall _ s₀_mem_K]
      simpa using card_pos.2 ⟨1, one_mem_K⟩
  have key := congrArg re hsum
  rw [re_sum, zero_re] at key
  have terms : ∀ η ∈ (univ : Finset (DirichletCharacter ℂ 816)),
      0 ≤ ((cK η + 1 - η s₀) * (analyticOrderNatAt (entireL η) ρ : ℂ)).re := by
    intro η _
    rw [mul_re, natCast_re, natCast_im, mul_zero, sub_zero]
    exact mul_nonneg (Wre η) (Nat.cast_nonneg _)
  have hξ0 := (sum_eq_zero_iff_of_nonneg terms).1 key ξ (mem_univ _)
  rw [mul_re, natCast_re, natCast_im, mul_zero, sub_zero] at hξ0
  have hord : analyticOrderNatAt (entireL ξ) ρ = 0 := by
    have := (mul_eq_zero.1 hξ0).resolve_left Wpos.ne'
    exact_mod_cast this
  exact (tendsto_sub_mul_logDeriv_entireL ξ).1.1 hord

/-! Symmetric Odù. -/

/-- A symmetric Odù: an Odù containing 1, with −t⁻¹ ∈ A for every t ∈ A other than 1. -/
def IsSymOdu (A : Finset (ZMod 17)ˣ) : Prop := IsOdu A ∧ 1 ∈ A ∧ ∀ t ∈ A, t ≠ 1 → -t⁻¹ ∈ A

/-- Re ξ(u⁻¹) = Re ξ(u) for a unit u, as |ξ(u)| = 1. -/
lemma re_apply_inv (ξ : DirichletCharacter ℂ 816) (u : (ZMod 816)ˣ) :
    (ξ ↑(u⁻¹)).re = (ξ u).re := by
  have hn : ‖ξ u‖ = 1 := ξ.unit_norm_eq_one u
  have hmul : ξ ↑(u⁻¹) * ξ u = 1 := by
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  rw [eq_inv_of_mul_eq_one_left hmul, inv_re, normSq_eq_norm_sq, hn]
  simp

/-- For an odd 17-part (ξ(577) = −1), a symmetric Odù has Re c_A(ξ) = 1: the classes other than 1
cancel in pairs s, s₀ s⁻¹. -/
lemma re_coeff_of_odd {A : Finset (ZMod 17)ˣ} (hA : IsSymOdu A) (ξ : DirichletCharacter ℂ 816)
    (h : ξ s₀ = -1) : (∑ s ∈ oduSet A, ξ ↑(s⁻¹)).re = 1 := by
  obtain ⟨hO, h1, hsym⟩ := hA
  have h1K : (1 : (ZMod 816)ˣ) ∈ oduSet A := mem_filter.2 ⟨one_mem_K, by simpa using h1⟩
  rw [← add_sum_erase _ _ h1K, add_re, re_sum]
  have e1 : (ξ ↑((1 : (ZMod 816)ˣ)⁻¹)).re = 1 := by simp
  rw [e1, add_eq_left]
  have hf : ∀ s : (ZMod 816)ˣ, (ξ ↑(s⁻¹)).re + (ξ ↑((s₀ * s⁻¹)⁻¹)).re = 0 := by
    intro s
    rw [re_apply_inv ξ (s₀ * s⁻¹), Units.val_mul, map_mul, h, neg_one_mul, neg_re]
    ring
  refine sum_involution (fun s _ ↦ s₀ * s⁻¹) (fun s _ ↦ hf s) ?_ ?_ ?_
  · intro s _ hne heq
    apply hne
    have := hf s
    rw [heq] at this
    linarith
  · intro s hs
    obtain ⟨hs1, hs⟩ := mem_erase.1 hs
    obtain ⟨hsK, hsA⟩ := mem_filter.1 hs
    have ht1 : ZMod.unitsMap d17 s ≠ 1 := fun e ↦ hs1 (eq_one_of_mem_K hsK e)
    have himg : ZMod.unitsMap d17 (s₀ * s⁻¹) = -(ZMod.unitsMap d17 s)⁻¹ := by
      rw [map_mul, map_inv, unitsMap17_s₀, neg_one_mul]
    refine mem_erase.2 ⟨fun e ↦ ?_, mem_filter.2 ⟨mul_mem_K s₀_mem_K (inv_mem_K hsK), ?_⟩⟩
    · have hs0 : s = s₀ := by
        have := congrArg (· * s) e
        simpa using this.symm
      rw [hs0, unitsMap17_s₀] at hsA
      exact neg_one_notMem hO h1 hsA
    · rw [himg]
      exact hsym _ hsA ht1
  · intro s _
    rw [mul_inv_rev, inv_inv, mul_comm s, ← mul_assoc, mul_inv_cancel, one_mul]

/-- For an even 17-part (ξ(577) = 1), every Odù has a real non-negative weight c_K(ξ)/2. -/
lemma re_coeff_nonneg_of_even {A : Finset (ZMod 17)ˣ} (hA : IsOdu A) (ξ : DirichletCharacter ℂ 816)
    (h : ξ s₀ = 1) : 0 ≤ (∑ s ∈ oduSet A, ξ ↑(s⁻¹)).re := by
  have e := two_mul_coeff_of_even hA ξ h
  have : ∑ s ∈ oduSet A, ξ ↑(s⁻¹) = cK ξ / 2 := by rw [← e]; ring
  rw [this]
  rcases cK_eq_zero_or ξ with h0 | hall
  · simp [h0]
  · rw [cK_of_trivial ξ hall]
    have hre : ((#K : ℂ) / 2).re = (#K : ℝ) / 2 := by simp
    rw [hre]
    positivity

/-- A symmetric Odù weights every character modulo 816 with non-negative real part. -/
lemma re_coeff_nonneg {A : Finset (ZMod 17)ˣ} (hA : IsSymOdu A) (ξ : DirichletCharacter ℂ 816) :
    0 ≤ (∑ s ∈ oduSet A, ξ ↑(s⁻¹)).re := by
  rcases ξ_s₀ ξ with h | h
  · exact re_coeff_nonneg_of_even hA.1 ξ h
  · rw [re_coeff_of_odd hA ξ h]; norm_num

/-- A single symmetric Odù, with no certificate and no partner: no L-function modulo 816 whose
17-part is principal or odd vanishes in Re s > 1/2. -/
theorem entireL_ne_zero_of_symOdu {A : Finset (ZMod 17)ˣ} (hA : IsSymOdu A)
    (ξ : DirichletCharacter ℂ 816) (hξ : ξ s₀ = -1 ∨ ∀ s ∈ K, ξ s = 1) {ρ : ℂ}
    (hρ : 1 / 2 < ρ.re) : entireL ξ ρ ≠ 0 := by
  have R := weighted_relation_of_nonneg A (re_coeff_nonneg hA) hρ
  have Wpos : 0 < (∑ s ∈ oduSet A, ξ ↑(s⁻¹)).re := by
    rcases hξ with h | hall
    · rw [re_coeff_of_odd hA ξ h]; norm_num
    · have h0 : ξ s₀ = 1 := hall _ s₀_mem_K
      have e := two_mul_coeff_of_even hA.1 ξ h0
      have : ∑ s ∈ oduSet A, ξ ↑(s⁻¹) = cK ξ / 2 := by rw [← e]; ring
      rw [this, cK_of_trivial ξ hall]
      have hK : (0 : ℝ) < #K := by exact_mod_cast card_pos.2 ⟨1, one_mem_K⟩
      have hre : ((#K : ℂ) / 2).re = (#K : ℝ) / 2 := by simp
      rw [hre]
      linarith
  have key := congrArg re R
  rw [re_sum, zero_re] at key
  have terms : ∀ η ∈ (univ : Finset (DirichletCharacter ℂ 816)),
      0 ≤ ((∑ s ∈ oduSet A, η ↑(s⁻¹)) * (analyticOrderNatAt (entireL η) ρ : ℂ)).re := by
    intro η _
    rw [mul_re, natCast_re, natCast_im, mul_zero, sub_zero]
    exact mul_nonneg (re_coeff_nonneg hA η) (Nat.cast_nonneg _)
  have hξ0 := (sum_eq_zero_iff_of_nonneg terms).1 key ξ (mem_univ _)
  rw [mul_re, natCast_re, natCast_im, mul_zero, sub_zero] at hξ0
  have hord : analyticOrderNatAt (entireL ξ) ρ = 0 := by
    have := (mul_eq_zero.1 hξ0).resolve_left Wpos.ne'
    exact_mod_cast this
  exact (tendsto_sub_mul_logDeriv_entireL ξ).1.1 hord

end Odu816
