import New.OduSymExample

/-! The Galois-trace step: one Odù is enough, for every Odù containing 1.

The weighted relation of a single Odù A ∋ 1 at modulus 816 reads ∑_ξ c_A(ξ) m_ξ = 0, with
c_A(ξ) = ∑_{s ∈ oduSet A} ξ(s)⁻¹ and m_ξ the order of zero at ρ. Every value ξ(s) is a 16th root
of unity, so the relation says that an integer polynomial vanishes at a primitive 16th root of
unity ζ. The 16th cyclotomic polynomial is the minimal polynomial of ζ over ℚ, so the polynomial
also vanishes at ζ^k for every odd k: the relation holds with each value raised to the power k.
Adding over the eight odd k gives ∑_ξ Tr(c_A(ξ)) m_ξ = 0, where Tr(c_A(ξ)) is 8 for odd ξ (only
the class 1 survives, by faithfulness on the classes ≡ 1 mod 48), and is a sum of real
non-negative weights for even ξ, positive when ξ is trivial on those classes. So every order
vanishes for the characters whose 17-part is principal or odd.

This removes the mirror partner from `Odu816.entireL_ne_zero_of_odu`; like that theorem, it uses
the real-segment certificate, through the weighted relation. -/

open Complex Finset Polynomial

set_option maxRecDepth 20000

namespace Odu816

/-! Arithmetic of the units modulo 816. -/

open Calc in
lemma pow16_mod48 : ∀ x : ZMod 48, Nat.Coprime x.val 48 → x ^ 16 = 1 := by decide

open Calc in
lemma pow16_mod17 : ∀ x : ZMod 17, x ≠ 0 → x ^ 16 = 1 := by decide

open Calc in
lemma sq_eq_one_mod17 : ∀ x : ZMod 17, x ^ 2 = 1 → x = 1 ∨ x = -1 := by decide

open Calc in
lemma pow_eq_neg_one_mod17 : ∀ x : ZMod 17, x ≠ 0 → x ≠ 1 →
    x = -1 ∨ x ^ 2 = -1 ∨ x ^ 4 = -1 ∨ x ^ 8 = -1 := by decide

/-- Every unit modulo 816 has order dividing 16. -/
lemma units_pow16 (u : (ZMod 816)ˣ) : u ^ 16 = 1 := by
  haveI : Fact (1 < 17) := ⟨by norm_num⟩
  apply units_eq
  · rw [map_pow, map_one]
    ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact pow16_mod48 _ (ZMod.val_coe_unit_coprime _)
  · rw [map_pow, map_one]
    ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact pow16_mod17 _ (Units.ne_zero _)

lemma apply_pow16 (η : DirichletCharacter ℂ 816) (u : (ZMod 816)ˣ) : (η u) ^ 16 = 1 := by
  rw [← map_pow, ← Units.val_pow_eq_pow_val, units_pow16, Units.val_one, map_one]

lemma pow_mem_K {s : (ZMod 816)ˣ} (hs : s ∈ K) (n : ℕ) : s ^ n ∈ K := by
  induction n with
  | zero => simpa using one_mem_K
  | succ n ih => rw [pow_succ]; exact mul_mem_K ih hs

/-- An odd character is faithful on the classes ≡ 1 mod 48: it takes the value 1 only at 1. -/
lemma apply_ne_one_of_odd (η : DirichletCharacter ℂ 816) (h : η s₀ = -1) {t : (ZMod 816)ˣ}
    (ht : t ∈ K) (h1 : t ≠ 1) : η t ≠ 1 := by
  haveI : Fact (1 < 17) := ⟨by norm_num⟩
  intro he
  have hx0 : ((ZMod.unitsMap d17 t : (ZMod 17)ˣ) : ZMod 17) ≠ 0 := Units.ne_zero _
  have hx1 : ((ZMod.unitsMap d17 t : (ZMod 17)ˣ) : ZMod 17) ≠ 1 := fun e ↦
    h1 (eq_one_of_mem_K ht (Units.ext (by rw [e, Units.val_one])))
  have key : ∀ m : ℕ, ((ZMod.unitsMap d17 t : (ZMod 17)ˣ) : ZMod 17) ^ m = -1 → False := by
    intro m hm
    have hts : t ^ m = s₀ := eq_s₀_of_mem_K (pow_mem_K ht m)
      (Units.ext (by rw [map_pow, Units.val_pow_eq_pow_val, hm, Units.val_neg, Units.val_one]))
    have := congrArg (fun u : (ZMod 816)ˣ ↦ η u) hts
    simp only [Units.val_pow_eq_pow_val, map_pow, he, one_pow, h] at this
    norm_num at this
  rcases pow_eq_neg_one_mod17 _ hx0 hx1 with e | e | e | e
  · exact key 1 (by simpa using e)
  · exact key 2 e
  · exact key 4 e
  · exact key 8 e

/-- An odd character takes the value −1 on the classes ≡ 1 mod 48 only at s₀. -/
lemma apply_ne_neg_one_of_odd (η : DirichletCharacter ℂ 816) (h : η s₀ = -1)
    {t : (ZMod 816)ˣ} (ht : t ∈ K) (h1 : t ≠ 1) (h2 : t ≠ s₀) : η t ≠ -1 := by
  intro he
  have ht2 : t ^ 2 ≠ 1 := by
    intro e
    have := congrArg (fun u : (ZMod 816)ˣ ↦ ((ZMod.unitsMap d17 u : (ZMod 17)ˣ) : ZMod 17)) e
    simp only [map_pow, Units.val_pow_eq_pow_val, map_one, Units.val_one] at this
    rcases sq_eq_one_mod17 _ this with e1 | e1
    · exact h1 (eq_one_of_mem_K ht (Units.ext (by rw [e1, Units.val_one])))
    · exact h2 (eq_s₀_of_mem_K ht (Units.ext (by rw [e1, Units.val_neg, Units.val_one])))
  apply apply_ne_one_of_odd η h (pow_mem_K ht 2) ht2
  rw [Units.val_pow_eq_pow_val, map_pow, he]
  norm_num

/-- For a 16th root of unity w other than ±1, the sum of its odd powers w^k, k < 16, is 0. -/
lemma odd_pow_sum_eq_zero {w : ℂ} (hw : w ^ 16 = 1) (h1 : w ≠ 1) (h2 : w ≠ -1) :
    ∑ j ∈ range 8, w ^ (2 * j + 1) = 0 := by
  have hsq : w ^ 2 ≠ 1 := by
    intro e
    rcases mul_self_eq_one_iff.1 (show w * w = 1 by rw [← sq]; exact e) with e | e
    exacts [h1 e, h2 e]
  have hs : ∑ j ∈ range 8, w ^ (2 * j + 1) = (∑ j ∈ range 8, (w ^ 2) ^ j) * w := by
    rw [sum_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hs, geom_sum_eq hsq, ← pow_mul, show 2 * 8 = 16 by norm_num, hw]
  simp

/-- The Galois-trace step, in general: if a sum of 16th roots of unity, weighted by natural
numbers, vanishes, then so does the same sum with every root replaced by its trace
∑_{k odd < 16} w^k. -/
lemma galois_trace {ι σ : Type*} [Fintype ι] (S : Finset σ) (w : ι → σ → ℂ)
    (hw : ∀ i s, w i s ^ 16 = 1) (m : ι → ℕ)
    (h : ∑ i, (∑ s ∈ S, w i s) * (m i : ℂ) = 0) :
    ∑ i, (∑ s ∈ S, ∑ j ∈ range 8, w i s ^ (2 * j + 1)) * (m i : ℂ) = 0 := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ 16 :=
    ⟨_, Complex.isPrimitiveRoot_exp 16 (by norm_num)⟩
  have ex : ∀ i s, ∃ e : ℕ, ζ ^ e = w i s := fun i s ↦ by
    obtain ⟨e, -, he⟩ := hζ.eq_pow_of_pow_eq_one (hw i s)
    exact ⟨e, he⟩
  choose e he using ex
  let P : ℚ[X] := ∑ i, C (m i : ℚ) * ∑ s ∈ S, X ^ e i s
  have hP : ∀ x : ℂ, aeval x P = ∑ i, (∑ s ∈ S, x ^ e i s) * (m i : ℂ) := by
    intro x
    simp only [P, map_sum, map_mul, aeval_C, aeval_X_pow, map_natCast]
    exact sum_congr rfl fun i _ ↦ mul_comm _ _
  have h0 : aeval ζ P = 0 := by
    rw [hP]
    simpa only [he] using h
  have hdvd : cyclotomic 16 ℚ ∣ P := by
    rw [cyclotomic_eq_minpoly_rat hζ (by norm_num)]
    exact minpoly.dvd ℚ ζ h0
  have hk : ∀ j ∈ range 8, ∑ i, (∑ s ∈ S, w i s ^ (2 * j + 1)) * (m i : ℂ) = 0 := by
    intro j hj
    have hj8 : j < 8 := mem_range.1 hj
    have hcop : Nat.Coprime (2 * j + 1) 16 := by interval_cases j <;> decide
    have hμ : IsPrimitiveRoot (ζ ^ (2 * j + 1)) 16 := hζ.pow_of_coprime _ hcop
    have hroot : aeval (ζ ^ (2 * j + 1)) (cyclotomic 16 ℚ) = 0 := by
      have := (isRoot_cyclotomic_iff (R := ℂ)).2 hμ
      rwa [IsRoot.def, ← map_cyclotomic 16 (algebraMap ℚ ℂ), eval_map, ← aeval_def] at this
    have := aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hroot
    rw [hP] at this
    have hconj : ∀ i s, w i s ^ (2 * j + 1) = (ζ ^ (2 * j + 1)) ^ e i s := fun i s ↦ by
      rw [← he, ← pow_mul, ← pow_mul, mul_comm]
    simp only [hconj]
    exact this
  have hswap : ∀ i, (∑ s ∈ S, ∑ j ∈ range 8, w i s ^ (2 * j + 1)) * (m i : ℂ) =
      ∑ j ∈ range 8, (∑ s ∈ S, w i s ^ (2 * j + 1)) * (m i : ℂ) := fun i ↦ by
    rw [sum_comm, sum_mul]
  rw [sum_congr rfl fun i _ ↦ hswap i, sum_comm]
  exact sum_eq_zero hk

/-- The trace of an Odù's weight, as a sum of the weights of the conjugate characters. -/
lemma trace_eq_sum_pow (A : Finset (ZMod 17)ˣ) (η : DirichletCharacter ℂ 816) :
    ∑ s ∈ oduSet A, ∑ j ∈ range 8, η ↑(s⁻¹) ^ (2 * j + 1) =
      ∑ j ∈ range 8, ∑ s ∈ oduSet A, (η ^ (2 * j + 1)) ↑(s⁻¹) := by
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun s _ ↦ ?_
  rw [MulChar.pow_apply' η (by omega)]

/-- For an odd 17-part, the trace of the weight of an Odù A ∋ 1 is 8: only the class 1 survives. -/
lemma trace_of_odd {A : Finset (ZMod 17)ˣ} (hA : IsOdu A) (h1 : 1 ∈ A)
    (η : DirichletCharacter ℂ 816) (h : η s₀ = -1) :
    ∑ s ∈ oduSet A, ∑ j ∈ range 8, η ↑(s⁻¹) ^ (2 * j + 1) = 8 := by
  have h1K : (1 : (ZMod 816)ˣ) ∈ oduSet A := mem_filter.2 ⟨one_mem_K, by simpa using h1⟩
  rw [← add_sum_erase _ _ h1K]
  have e1 : ∑ j ∈ range 8, η ↑((1 : (ZMod 816)ˣ)⁻¹) ^ (2 * j + 1) = 8 := by simp
  rw [e1, add_eq_left]
  refine sum_eq_zero fun s hs ↦ ?_
  obtain ⟨hs1, hs⟩ := mem_erase.1 hs
  obtain ⟨hsK, hsA⟩ := mem_filter.1 hs
  have htK := inv_mem_K hsK
  have ht1 : s⁻¹ ≠ 1 := fun e ↦ hs1 (inv_eq_one.1 e)
  have ht2 : s⁻¹ ≠ s₀ := fun e ↦ by
    have hs0 : s = s₀ := by rw [← inv_inv s, e, s₀_inv]
    rw [hs0, unitsMap17_s₀] at hsA
    exact neg_one_notMem hA h1 hsA
  exact odd_pow_sum_eq_zero (apply_pow16 η _) (apply_ne_one_of_odd η h htK ht1)
    (apply_ne_neg_one_of_odd η h htK ht1 ht2)

/-- A single Odù A ∋ 1, under the real-segment certificate: no L-function modulo 816 whose 17-part
is principal or odd vanishes in Re s > 1/2. The mirror partner is not needed: the Galois
conjugates of the weighted relation of A take its place. -/
theorem entireL_ne_zero_of_odu_trace {A : Finset (ZMod 17)ˣ} (hA : IsOdu A) (h1 : 1 ∈ A)
    (cert : ∀ ξ : DirichletCharacter ℂ 816, ξ s₀ = -1 → ∀ x : ℝ, 1 / 2 < x → x < 1 →
      entireL ξ x ≠ 0)
    (ξ : DirichletCharacter ℂ 816) (hξ : ξ s₀ = -1 ∨ ∀ s ∈ K, ξ s = 1) {ρ : ℂ}
    (hρ : 1 / 2 < ρ.re) : entireL ξ ρ ≠ 0 := by
  have hw : ∀ (η : DirichletCharacter ℂ 816) (s : (ZMod 816)ˣ), (η ↑(s⁻¹)) ^ 16 = 1 :=
    fun η s ↦ apply_pow16 η s⁻¹
  have G : ∑ η : DirichletCharacter ℂ 816,
      (∑ s ∈ oduSet A, ∑ j ∈ range 8, η ↑(s⁻¹) ^ (2 * j + 1)) *
        (analyticOrderNatAt (entireL η) ρ : ℂ) = 0 :=
    galois_trace (ι := DirichletCharacter ℂ 816) (oduSet A)
      (fun (η : DirichletCharacter ℂ 816) (s : (ZMod 816)ˣ) ↦ η ↑(s⁻¹)) hw
      (fun η ↦ analyticOrderNatAt (entireL η) ρ) (weighted_relation hA cert hρ)
  have Wre : ∀ η : DirichletCharacter ℂ 816,
      0 ≤ (∑ s ∈ oduSet A, ∑ j ∈ range 8, η ↑(s⁻¹) ^ (2 * j + 1)).re := by
    intro η
    rcases ξ_s₀ η with h | h
    · rw [trace_eq_sum_pow, re_sum]
      refine sum_nonneg fun j _ ↦ re_coeff_nonneg_of_even hA (η ^ (2 * j + 1)) ?_
      rw [MulChar.pow_apply' η (by omega), h, one_pow]
    · rw [trace_of_odd hA h1 η h]
      norm_num
  have Wpos : 0 < (∑ s ∈ oduSet A, ∑ j ∈ range 8, ξ ↑(s⁻¹) ^ (2 * j + 1)).re := by
    rcases hξ with h | hall
    · rw [trace_of_odd hA h1 ξ h]
      norm_num
    · have h0 : ξ s₀ = 1 := hall _ s₀_mem_K
      rw [trace_eq_sum_pow, re_sum]
      have hnn : ∀ j ∈ range 8, 0 ≤ (∑ s ∈ oduSet A, (ξ ^ (2 * j + 1)) ↑(s⁻¹)).re :=
        fun j _ ↦ re_coeff_nonneg_of_even hA _
          (by rw [MulChar.pow_apply' ξ (by omega), h0, one_pow])
      refine lt_of_lt_of_le ?_ (single_le_sum hnn (mem_range.2 (by norm_num : 0 < 8)))
      simp only [mul_zero, zero_add, pow_one]
      have e := two_mul_coeff_of_even hA ξ h0
      have hc : ∑ s ∈ oduSet A, ξ ↑(s⁻¹) = cK ξ / 2 := by rw [← e]; ring
      rw [hc, cK_of_trivial ξ hall]
      have hK : (0 : ℝ) < #K := by exact_mod_cast card_pos.2 ⟨1, one_mem_K⟩
      have hre : ((#K : ℂ) / 2).re = (#K : ℝ) / 2 := by simp
      rw [hre]
      linarith
  have key := congrArg re G
  rw [re_sum, zero_re] at key
  have terms : ∀ η ∈ (univ : Finset (DirichletCharacter ℂ 816)),
      0 ≤ ((∑ s ∈ oduSet A, ∑ j ∈ range 8, η ↑(s⁻¹) ^ (2 * j + 1)) *
        (analyticOrderNatAt (entireL η) ρ : ℂ)).re := by
    intro η _
    rw [mul_re, natCast_re, natCast_im, mul_zero, sub_zero]
    exact mul_nonneg (Wre η) (Nat.cast_nonneg _)
  have hξ0 := (sum_eq_zero_iff_of_nonneg terms).1 key ξ (mem_univ _)
  rw [mul_re, natCast_re, natCast_im, mul_zero, sub_zero] at hξ0
  have hord : analyticOrderNatAt (entireL ξ) ρ = 0 := by
    have := (mul_eq_zero.1 hξ0).resolve_left Wpos.ne'
    exact_mod_cast this
  exact (tendsto_sub_mul_logDeriv_entireL ξ).1.1 hord

end Odu816
