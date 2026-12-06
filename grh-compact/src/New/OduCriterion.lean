import New.Selection816
import New.Endgame.PrimeErrorSet

/-! The one-sided criterion for a set of classes. For a set S of unit classes modulo M (an Odù gives
one), a one-sided bound R_{M,S}(x) ≤ x^{β−1} for the prime sum over S, with the auxiliary prime d in
a finer class modulo M', forces the weighted vanishing ∑_ξ c_S(ξ) ord_ρ L̃(ξ) = 0 at every ρ with
Re ρ > β. Landau's step needs the residues on the real axis to have non-negative real part: the
weights c_S(ξ) are complex, so the L-functions whose weight has negative real part must have no real
zero in (β, 1). That is the hypothesis `hreal`; at modulus 816 it is the certified statement that
the L-functions L(s, ψ'ψ₁₇), ψ₁₇ odd, have no zero on the real segment.

This file: Landau's step for a set of classes, with the real-segment hypothesis explicit. -/

open Complex Filter Nat Real Set Topology DirichletCharacter Finset

lemma analyticOrderNatAt_entireL_eq_zero {M : ℕ} [NeZero M] (ξ : DirichletCharacter ℂ M) {s : ℂ}
    (h : entireL ξ s ≠ 0) : analyticOrderNatAt (entireL ξ) s = 0 :=
  (tendsto_sub_mul_logDeriv_entireL ξ).1.2 h

/-- One-sided criterion for a set S of unit classes mod M, with the auxiliary prime d in a unit
class a mod M', M ∣ M'. If every L̃(s, ξ) whose weight c_S(ξ) has negative real part has no zero on
the real segment (β, 1), and R_{M,S}(x) ≤ x^{β−1} for large x for every prime d ≡ a mod M', then
∑_ξ c_S(ξ) ord_ρ L̃(ξ) = 0 for every ρ with Re ρ > β. -/
lemma sum_coeffSet_mul_order_eq_zero {M M' : ℕ} [NeZero M] [NeZero M'] (hM : M ∣ M')
    {S : Finset (ZMod M)} (hS : ∀ a ∈ S, IsUnit a) {a : ZMod M'} {β : ℝ} (hβ : 1 / 2 < β)
    (ha : IsUnit a)
    (hreal : ∀ ξ : DirichletCharacter ℂ M, (coeffSet M S ξ).re < 0 → ∀ x : ℝ, β < x → x < 1 →
      entireL ξ x ≠ 0)
    (h : ∀ d : Primes, d = a → (d.1 % 8 = 7 ∧ M'.Coprime d) ∧
      ∀ᶠ x in atTop, primeErrorSet d M S x ≤ x ^ (β - 1)) {ρ : ℂ} (hρ : β < ρ.re) :
    ∑ ξ : DirichletCharacter ℂ M, coeffSet M S ξ * (analyticOrderNatAt (entireL ξ) ρ : ℂ) = 0 := by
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
  -- the residues on the real axis have non-negative real part
  have hr : ∀ x : ℝ, β < x → 0 ≤ ((∑ ξ, coeffSet M S ξ *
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
      have key : (∑ ξ, coeffSet M S ξ * (analyticOrderNatAt (@entireL M _ ξ) (x : ℂ) : ℂ)) / φ M /
          ((x : ℂ) * (1 - x)) = (∑ ξ, coeffSet M S ξ * (analyticOrderNatAt (@entireL M _ ξ) (x : ℂ) :
          ℂ)) * (((φ M * (x * (1 - x)))⁻¹ : ℝ) : ℂ) := by
        push_cast
        rw [div_div, div_eq_mul_inv]
      rw [key, re_mul_ofReal, re_sum]
      refine mul_nonneg (sum_nonneg fun ξ _ ↦ ?_) (inv_nonneg.2 hpos.le)
      by_cases hc : (coeffSet M S ξ).re < 0
      · rw [analyticOrderNatAt_entireL_eq_zero ξ (hreal ξ hc x hx hx1)]
        simp
      · simp only [mul_re, natCast_re, natCast_im, mul_zero, sub_zero]
        exact mul_nonneg (not_lt.1 hc) (Nat.cast_nonneg _)
    · simp
    · have : ∀ ξ : DirichletCharacter ℂ M, analyticOrderNatAt (entireL ξ) (x : ℂ) = 0 := fun ξ ↦
        analyticOrderNatAt_entireL_eq_zero ξ (entireL_ne_zero ξ (by simpa using hx1.le))
      simp [this]
  -- Landau: the residue at ρ vanishes
  have L := (isPolar_primeErrorSet hS hco.1 hco.2).landau (by linarith) hr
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
