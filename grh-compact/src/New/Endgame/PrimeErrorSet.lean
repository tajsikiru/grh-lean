import New.Endgame.PrimeError

/-! The remainder for a set of residue classes. For a set S of unit classes modulo M, the weighted
count of primes ν with ν mod M in S, not split in ℚ(√−d), has a Mellin transform with poles at the
zeros of the L-functions L(s, ξ) and L(s, ξ·(·/d)), ξ mod M, each with the weight
c_S(ξ) = ∑_{a ∈ S} ξ(a)⁻¹. For S = {1} this is `primeError`. An Odù gives such a set.

This file: weighted non-split prime sums over a set of classes; their polar expansion. -/

noncomputable section

open ArithmeticFunction DirichletCharacter Complex Finset Filter MeasureTheory Nat Real vonMangoldt

variable (d : ℕ) [Fact d.Prime] (M : ℕ) (S : Finset (ZMod M))

/-- The weight Λ(ν)(1 − (ν/d)) if ν mod M lies in S, and 0 otherwise. -/
def lambdaSet (ν : ℕ) : ℝ := (if (ν : ZMod M) ∈ S then vonMangoldt ν else 0) * (1 - chiK d ν)

/-- The sum y^{−r} ∑_{1≤ν≤y} λ_S(ν) ν^{r−1}, with λ_S = `lambdaSet`. -/
def lambdaSetSum (r : ℕ) (y : ℝ) := (∑ k ∈ Icc 1 ⌊y⌋₊, lambdaSet d M S k / k * k ^ r) / y ^ r

/-- The weight c_S(ξ) = ∑_{a ∈ S} ξ(a)⁻¹ of the character ξ. -/
def coeffSet (ξ : DirichletCharacter ℂ M) : ℂ := ∑ a ∈ S, ξ a⁻¹

/-- φ(M)⁻¹(∑_ξ c_S(ξ)(L̃′/L̃(s, ξ·(·/d)) − L̃′/L̃(s, ξ)) − #S). -/
def logDerivMeanSet [NeZero M] (s : ℂ) :=
  (∑ ξ, coeffSet M S ξ * (logDeriv (entireL (quadTwist ξ d)) s - logDeriv (@entireL M _ ξ) s) -
    #S) / φ M

/-- The remainder R_{M,S}(x) = ∑_{ν≤x} λ_S(ν)(1/ν − 1/x) − #S log x/φ(M) − Re
`logDerivMeanSet`(1). -/
def primeErrorSet [NeZero M] (x : ℝ) := lambdaSetSum d M S 0 x - lambdaSetSum d M S 1 x -
  #S * x.log / φ M - (logDerivMeanSet d M S 1).re

lemma lambdaSet_nonneg_and_abs_le (ν : ℕ) : 0 ≤ lambdaSet d M S ν ∧ |lambdaSet d M S ν| ≤ 2 * ν := by
  simp [lambdaSet, chiK, quadraticCharFun, sub_ite]
  grind [vonMangoldt_nonneg, vonMangoldt_le_log, Real.log_le_self]

lemma abs_lambdaSetSum_exp_le (r : ℕ) (v : ℝ) : |lambdaSetSum d M S r (rexp v)| ≤ 2 * rexp v := by
  grw [lambdaSetSum, abs_div, abs_sum_le_sum_abs, sum_le_card_nsmul _ _ (2 * v.exp ^ r)] <;> simp
    +contextual [abs_div, le_floor_iff, exp_nonneg, mul_le_mul, div_le_of_le_mul₀, field,
    lambdaSet_nonneg_and_abs_le, pow_le_pow_left₀, floor_le]

/-- On units, the set weight is the character expansion with weights c_S. -/
lemma lambdaSet_eq_sum [NeZero M] (hS : ∀ a ∈ S, IsUnit a) (n : ℕ) :
    ((if (n : ZMod M) ∈ S then vonMangoldt n else 0 : ℝ) : ℂ) =
      (M.totient : ℂ)⁻¹ * ∑ ξ : DirichletCharacter ℂ M, coeffSet M S ξ * ξ n * vonMangoldt n := by
  have e : ((if (n : ZMod M) ∈ S then vonMangoldt n else 0 : ℝ) : ℂ) = ∑ a ∈ S, (residueClass a n : ℂ) := by
    rw [← ofReal_sum]
    congr 1
    simp only [residueClass, Set.indicator, Set.mem_ofPred_eq]
    simp
  rw [e, sum_congr rfl fun a ha ↦ residueClass_apply (hS a ha) n, ← mul_sum, sum_comm]
  simp only [coeffSet, sum_mul]

/-- The set weight in the form used by the L-series of the prime sum. -/
lemma lambdaSet_eq_sum' [NeZero M] (hS : ∀ a ∈ S, IsUnit a) (n : ℕ) :
    (lambdaSet d M S n : ℂ) = (∑ ξ : DirichletCharacter ℂ M, coeffSet M S ξ *
      (ξ n * vonMangoldt n - ξ n * legendreSym d n * vonMangoldt n)) / φ M := by
  rw [lambdaSet, ofReal_mul, lambdaSet_eq_sum M S hS, chiK_eq_legendreSym, div_eq_inv_mul, mul_assoc]
  congr 1
  rw [sum_mul]
  refine sum_congr rfl fun ξ _ ↦ ?_
  push_cast
  ring

/-- The principal character has weight #S. -/
lemma coeffSet_one [NeZero M] (hS : ∀ a ∈ S, IsUnit a) : coeffSet M S 1 = #S := by
  have : ∀ a ∈ S, (1 : DirichletCharacter ℂ M) a⁻¹ = 1 := fun a ha ↦ by
    obtain ⟨u, rfl⟩ := hS a ha
    rw [ZMod.inv_coe_unit]
    exact MulChar.one_apply (Units.isUnit _)
  rw [coeffSet, sum_congr rfl this, sum_const, nsmul_eq_mul, mul_one]

variable {d M S} [NeZero M]

/-- For d ≡ 7 mod 8 prime to M and S a set of units mod M, v ↦ R_{M,S}(e^v) is polar (`IsPolar`)
with residue at s equal to ∑_ξ c_S(ξ)(ord_s L̃(ξ) − ord_s L̃(ξ(·/d))) / (φ(M) s(1 − s)), ξ over the
characters mod M, L̃ = `entireL`, c_S = `coeffSet`. -/
lemma isPolar_primeErrorSet (hS : ∀ a ∈ S, IsUnit a) (hd : d % 8 = 7) (h : M.Coprime d) :
    IsPolar (primeErrorSet d M S ·.exp) fun s ↦ (∑ ξ, coeffSet M S ξ *
      (analyticOrderNatAt (@entireL M _ ξ) s - analyticOrderNatAt (entireL (quadTwist ξ d)) s : ℂ)) /
      φ M / (s * (1 - s)) := by
  let κ := (logDerivMeanSet d M S 1).re
  have A : AnalyticOnNhd ℂ (fun s ↦ logDerivMeanSet d M S s / s - κ) {s | 1 ≤ s.re} := fun _ _ ↦ by
    fun_prop (disch := grind [entireL_ne_zero, zero_re]) [logDerivMeanSet, logDeriv]
  refine ⟨by fun_prop [primeErrorSet, lambdaSetSum], |κ| + 4 + #S, fun s ↦
    (logDerivMeanSet d M S s / s - κ) / (s - 1), fun _ ↦ by fun_prop [logDerivMeanSet],
    fun v a ↦ (abs_sub ..).trans ?_, ?q,
  -- real on `(2, ∞)`, hence at `1`
  have := @ext _ 0 (by simp [κ]) ((A.mono (by aesop)
    ).im_ofReal.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ici (by simp) (.mono
    (lt_mem_nhds (lt_add_one _)) fun x u ↦ congr(im $((div_eq_iff (by aesop)).1 (?q x u))).trans
    (by norm_cast)) (le_refl (1 : ℝ)))
  ⟨?B, fun ρ _ ↦ have I := (@continuousWithinAt_id _ _ {ρ}ᶜ ρ).sub_const
    if e : 1 = ρ then e ▸ .trans_eq (tendsto_inf_left (?B 1 (by simp)).continuousAt) (by simp) else
    by
    have hsum : ∀ x : ℂ, ∑ ξ, coeffSet M S ξ * ((x - ρ) * logDeriv (entireL (@quadTwist M ξ d _)) x -
        (x - ρ) * logDeriv (@entireL M _ ξ) x) = (x - ρ) * ∑ ξ, coeffSet M S ξ *
        (logDeriv (entireL (@quadTwist M ξ d _)) x - logDeriv (@entireL M _ ξ) x) := fun x ↦ by
      rw [mul_sum]; exact sum_congr rfl fun ξ _ ↦ by ring
    have hneg : ∑ ξ, coeffSet M S ξ * ((analyticOrderNatAt (@entireL M _ ξ) ρ : ℂ) -
        analyticOrderNatAt (entireL (@quadTwist M ξ d _)) ρ) = -∑ ξ, coeffSet M S ξ *
        ((analyticOrderNatAt (entireL (@quadTwist M ξ d _)) ρ : ℂ) -
        analyticOrderNatAt (@entireL M _ ξ) ρ) := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun ξ _ ↦ by ring
    convert ((((((tendsto_finsetSum ⊤ fun ξ _ ↦ ((tendsto_sub_mul_logDeriv_entireL (@quadTwist M ξ
      d _)).2.sub (tendsto_sub_mul_logDeriv_entireL ξ).2).const_mul (coeffSet M S ξ)).sub
      ((I ρ).mul_const (#S : ℂ))).div_const (φ M)).div (I 0) ?_).sub ((I ρ).mul_const ↑κ)).div
      (I 1) ?_) using 2 <;> simp [logDerivMeanSet, hsum] <;> grind [zero_re]⟩⟩
  · -- |R(e^v)| ≤ (|κ| + 4 + #S) e^v
    have h0 := abs_le.1 (abs_lambdaSetSum_exp_le d M S 0 v)
    have h1 := abs_le.1 (abs_lambdaSetSum_exp_le d M S 1 v)
    have e1 : 1 ≤ rexp v := Real.one_le_exp a
    have hv : v ≤ rexp v := by linarith [add_one_le_exp v]
    have hφ : (1 : ℝ) ≤ φ M := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos M)
    have hS0 : (0 : ℝ) ≤ #S := by positivity
    have q1 : 0 ≤ (#S : ℝ) * v / φ M := by positivity
    have q2 : (#S : ℝ) * v / φ M ≤ #S * rexp v := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hv hS0,
        mul_le_mul_of_nonneg_left hφ (mul_nonneg hS0 (exp_pos v).le)]
    simp only [κ, Real.log_exp]
    have hA : |lambdaSetSum d M S 0 (rexp v) - lambdaSetSum d M S 1 (rexp v) - #S * v / φ M| ≤
        4 * rexp v + #S * rexp v := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [mul_le_mul_of_nonneg_left e1 (abs_nonneg (logDerivMeanSet d M S 1).re)]
  intro s u
  have L := @laplace_pow (s - 1) (by simp [u.trans'])
  have e r : (s + r - 1) * ∫ v in _, lambdaSetSum d M S r (rexp v) * (v - s * v).exp = _ := .trans
    (by
    congr 1; convert integral_comp_exp_Ioi _ 0 <;> simp [lambdaSetSum, field, cpow_add, cpow_neg,
      le_of_lt,
    Complex.exp_sub, cpow_def _ s, Complex.log_exp, mul_comm s, pi_pos]) ((@LSeries_eq_mul_integral'
    _ (1 + r) (by bound) _ (by simp; bound) (.of_bound 2 (.mono (Ioi_mem_atTop 0) fun n _ ↦ by
    simpa [lambdaSetSum, *, div_le_iff₀, abs_div, rpow_add, field, lambdaSet_nonneg_and_abs_le,
      Real.exp_log, abs_of_nonneg] using abs_lambdaSetSum_exp_le d M S r (.log n)))).symm.trans
    (((LSeriesHasSum.sum (S := ⊤) fun ξ _ ↦ ((@LSeriesHasSum_mul_vonMangoldt M ξ _ s
    (by bound)).sub (LSeriesHasSum_mul_vonMangoldt (quadTwist ξ d) (by bound))).smul
    (coeffSet M S ξ)).div_const (φ M)).congr_fun
    fun n ↦ by by_cases n = 0 <;> simp [*, cpow_sub, field, cpow_add, lambdaSet_eq_sum' d M S hS,
    mod_cast (quadTwist_apply · d n), ← sum_mul, mul_sum, smul_eq_mul]).tsum_eq)
  obtain := L 0, L 1, Integrable.of_integral_ne_zero ((L 0).trans_ne (by aesop)),
    Integrable.of_integral_ne_zero ((L 1).trans_ne (by aesop)),
    fun r ↦ integrableOn_laplace_of_abs_le
    (by fun_prop [lambdaSetSum]) (fun v _ ↦ abs_lambdaSetSum_exp_le d M S r _) u
  simp [primeErrorSet, κ, IntegrableOn, sub_mul, div_eq_inv_mul, logDerivMeanSet, mul_assoc,
    quadTwist_ne_one _ d (by lia) h, mul_add, mul_sub, mul_ite, mul_zero, sum_add_distrib,
    sum_sub_distrib, coeffSet_one M S hS] at *
  simp (disch := fun_prop) [integral_sub, *]
  linear_combination (norm := field (disch := grind [zero_re, one_re])) e 1 / s - e 0 / (s - 1)
  grind [ofReal_one]


/-- For 0 < z ≤ A, `primeErrorSet d M S z` in terms of the sum ∑_{ν ≤ A} λ_S(ν)(A/ν − A/z)⁺. -/
lemma primeErrorSet_eq_sum (A : ℕ) {z : ℝ} (u : 0 < z) (h : z ≤ A) : primeErrorSet d M S z =
    ∑ ν ∈ Icc 1 A, lambdaSet d M S ν * (A / ν - A / z)⁺ / A - #S * z.log / φ M -
      re (logDerivMeanSet d M S 1) := by
  have := u.trans_le h
  simp [primeErrorSet, lambdaSetSum, sum_div, ← sum_sub_distrib]; apply sum_congr_of_eq_on_inter <;>
    simp +contextual [le_floor_iff u.le, field] <;> rify <;> grind

/-- For S = {1} the set remainder is `primeError`. -/
@[simp] lemma primeErrorSet_singleton_one (x : ℝ) : primeErrorSet d M {1} x = primeError d M x := by
  simp [primeErrorSet, primeError, lambdaSetSum, lambdaSum, lambdaSet, lambdaClass, logDerivMeanSet,
    logDerivMean, coeffSet, residueClass, Set.indicator]

end
