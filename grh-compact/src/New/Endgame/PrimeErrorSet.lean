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

end
