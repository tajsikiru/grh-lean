import New.Main

/-! The selection modulus Q = 816 = 48·17, separated from N₀ = 314160 = 18480·17 = 816·385.

The one-sided criterion (`entireL_ne_zero_of_primeError_le`) takes the auxiliary prime d in a unit
class modulo the same M as the prime sum R_M. When the prime sum is taken modulo Q and d must lie in
a class modulo N₀ (which fixes the field and the splitting of d), the auxiliary prime is chosen in
the finer class modulo M' = N₀, and the non-vanishing of the twists passes from characters modulo
M' to characters modulo M by change of level.

This file: one-sided criterion with the auxiliary prime in a finer class; the case Q = 816. -/

open Complex Filter Nat Real Set Topology DirichletCharacter Parameters

/-- If the twist of the level change of ξ to M' by (·/d) does not vanish at s, neither does the
twist of ξ. -/
lemma entireL_quadTwist_ne_zero_of_changeLevel {M M' : ℕ} [NeZero M] [NeZero M'] (f : M ∣ M')
    (ξ : DirichletCharacter ℂ M) (d : ℕ) [Fact d.Prime] (hd : d % 8 = 7) (co : M'.Coprime d)
    (s : ℂ) (h : entireL (quadTwist (ξ.changeLevel f) d) s ≠ 0) :
    entireL (quadTwist ξ d) s ≠ 0 := by
  have h1 := quadTwist_ne_one ξ d (by omega) (co.coprime_dvd_left f)
  have h2 := quadTwist_ne_one (ξ.changeLevel f) d (by omega) co
  have e : quadTwist (ξ.changeLevel f) d = (quadTwist ξ d).changeLevel (by gcongr) := by
    simp [quadTwist, ← changeLevel_trans]
  rw [entireL, if_neg h2, e, LFunction_changeLevel _ _ (Or.inl h1)] at h
  rw [entireL, if_neg h1]
  exact left_ne_zero_of_mul h

/-- One-sided criterion with the auxiliary prime in a finer class: let M ∣ M', β > 1/2 and a a unit
mod M' such that every prime d ≡ a mod M' is ≡ 7 mod 8, prime to M', with R_M(x) ≤ x^{β−1} for
large x (`primeError`). Then `entireL` χ has no zero in Re s > β for any χ mod M. -/
lemma entireL_ne_zero_of_primeError_le_of_dvd {M M'} [NeZero M] [NeZero M'] (hM : M ∣ M')
    {a : ZMod M'} {β} (hβ : 1 / 2 < β) (ha : IsUnit a) (h : ∀ d : Primes, d = a →
    (d.1 % 8 = 7 ∧ M'.Coprime d) ∧ ∀ᶠ x in atTop, primeError d M x ≤ x ^ (β - 1)) ρ
    (hρ : β < ρ.re) (χ : DirichletCharacter ℂ M) : entireL χ ρ ≠ 0 := by
  let ⟨d, e, hZ'⟩ := exists_entireL_quadTwist_ne_zero |ρ.im| hβ ha (by grind)
  have hZ : ∀ (ξ : DirichletCharacter ℂ M) s, β ≤ re s → |im s| ≤ |ρ.im| →
      entireL (quadTwist ξ d) s ≠ 0 := fun ξ s h1 h2 ↦
    entireL_quadTwist_ne_zero_of_changeLevel hM ξ d (h d e).1.1 (h d e).1.2 s
      (hZ' (ξ.changeLevel hM) s h1 h2)
  have hco : d.1 % 8 = 7 ∧ M.Coprime d := ⟨(h d e).1.1, (h d e).1.2.coprime_dvd_left hM⟩
  use by_cases (entireL_ne_zero χ) (flip ?_ ((hco.elim isPolar_primeError).landau (by bound)
    (le_total · 1 |>.rec ?_ ?_) (.mono (tendsto_exp_atTop (h d e).2) (by simp [exp_mul, mul_comm]))
    hρ)) <;> simp +contextual (maxDischargeDepth := 3) [le_of_lt, div_re,
    (tendsto_sub_mul_logDeriv_entireL _).1.2, *, normSq, entireL_ne_zero, (hβ.trans hρ).trans',
    ← cast_sum, tendsto_sub_mul_logDeriv_entireL, ne_of_apply_ne re, ne_of_gt]; bound

/-- No Dirichlet L-function modulo 816 = 48·17 vanishes in Re s > 1/2 (`entireL`, so the pole of
the principal character is removed), proved through the selection modulus Q = 816 with
N₀ = 314160 = 816·385: the prime sum is taken modulo 816, while N₀ fixes the cyclotomic level and
the class d ≡ N₀/2 − 1 of the auxiliary prime. -/
lemma New.entireL_ne_zero_816 (χ : DirichletCharacter ℂ 816) {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireL χ ρ ≠ 0 := by
  -- `51` gives `ε < 1 / 100` and `8 ε + 1 / 2 < re ρ`
  set ε := (ρ.re ⊓ 1 - 2⁻¹) / 51
  refine entireL_ne_zero_of_primeError_le_of_dvd (M' := 314160) ⟨385, by norm_num⟩
    (a := 157079) (β := 8 * ε + 2⁻¹) (by grind) (.of_mul_eq_one 157079 (by
      have := (ZMod.natCast_eq_natCast_iff' (157079 * 157079) 1 314160).2 (by norm_num)
      push_cast at this
      exact this))
    (fun d h ↦ ?_) ρ (by grind) χ
  have hm : d.1 % 314160 = 157079 := by
    have := (ZMod.natCast_eq_natCast_iff' d.1 157079 314160).1 (by simpa using h)
    simpa using this
  let P : Parameters := ⟨314160, d, ⟨17, by norm_num⟩, d.2, by omega, 816, ⟨385, by norm_num⟩,
    by omega, by decide, 816, dvd_rfl, ⟨385, by norm_num⟩, {1}, by simp⟩
  have hS : P.Sval = {1} := by simp [Parameters.Sval, P]
  exact ⟨⟨by omega, by rw [Nat.Coprime, Nat.gcd_rec, hm]; norm_num⟩,
    by simpa [hS] using eventually_primeError_le_rpow P (by grind)⟩
