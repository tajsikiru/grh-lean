import New.OduGaloisTrace

/-! One Odù and its own rotations, with no certificate.

For an Odù A ∋ 1, the selected set S_A and its rotations u⁻¹ S_A, for u ∈ S_A, are all admissible
selectors (each lies in the classes ≡ 1 mod 48). Adding their one-sided bounds before Landau's step
gives a prime sum whose Mellin residues carry the weight

  ∑_{u ∈ S_A} c_{u⁻¹ S_A}(ξ) = (∑_{u ∈ S_A} ξ(u)) c_A(ξ) = |c_A(ξ)|²,

real and non-negative, so no certificate is needed. The weight is the Odù's own power spectrum: it
depends on A, unlike the pair weights c_K + 1 − ξ(577). It is 64 on characters whose 17-part is
principal and |c_A(ξ)|² > 0 on odd ones, since c_A(ξ) has trace 8 and so is not zero. Hence every
order vanishes for the characters modulo 816 whose 17-part is principal or odd. -/

open Complex Filter Nat Real Set Topology DirichletCharacter Finset MeasureTheory

set_option maxRecDepth 20000

lemma IsPolar.zero : IsPolar (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℂ)) :=
  ⟨measurable_const, 0, fun _ ↦ 0, fun _ ↦ MeromorphicAt.const 0 _, fun v _ ↦ by simp,
    fun s _ ↦ by simp, by simpa using analyticOnNhd_const, fun ρ _ ↦ by simpa using tendsto_const_nhds⟩

/-- Finite sums of polar functions are polar, with the sum of the residues. -/
lemma IsPolar.finset_sum {ι : Type*} [DecidableEq ι] (T : Finset ι) {E : ι → ℝ → ℝ}
    {r : ι → ℂ → ℂ} (h : ∀ i ∈ T, IsPolar (E i) (r i)) :
    IsPolar (fun v ↦ ∑ i ∈ T, E i v) (fun s ↦ ∑ i ∈ T, r i s) := by
  revert h
  refine Finset.induction_on T (fun _ ↦ by simpa using IsPolar.zero) ?_
  intro i T hi ih h
  have := (h i (mem_insert_self _ _)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))
  simpa [sum_insert hi] using this

/-- Landau's step for a finite family of set prime sums whose one-sided bounds are added. -/
lemma sum_coeffSet_family_mul_order_eq_zero {M M' : ℕ} [NeZero M] [NeZero M'] (hM : M ∣ M')
    {ι : Type*} [DecidableEq ι] (T : Finset ι) (S : ι → Finset (ZMod M))
    (hS : ∀ i ∈ T, ∀ a ∈ S i, IsUnit a) {a : ZMod M'}
    {β : ℝ} (hβ : 1 / 2 < β) (ha : IsUnit a)
    (hreal : ∀ ξ : DirichletCharacter ℂ M, (∑ i ∈ T, coeffSet M (S i) ξ).re < 0 →
      ∀ x : ℝ, β < x → x < 1 → entireL ξ x ≠ 0)
    (h : ∀ d : Primes, d = a → (d.1 % 8 = 7 ∧ M'.Coprime d) ∧
      ∀ᶠ x in atTop, ∑ i ∈ T, primeErrorSet d M (S i) x ≤ x ^ (β - 1))
    {ρ : ℂ} (hρ : β < ρ.re) :
    ∑ ξ : DirichletCharacter ℂ M, (∑ i ∈ T, coeffSet M (S i) ξ) *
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
  have hP : IsPolar (fun v ↦ ∑ i ∈ T, primeErrorSet d M (S i) v.exp)
      (fun s ↦ (∑ ξ, (∑ i ∈ T, coeffSet M (S i) ξ) *
        ((analyticOrderNatAt (@entireL M _ ξ) s : ℂ) -
          analyticOrderNatAt (entireL (quadTwist ξ d)) s)) / φ M / (s * (1 - s))) := by
    have := IsPolar.finset_sum T (fun i hi ↦ isPolar_primeErrorSet (hS i hi) hco.1 hco.2)
    convert this using 1
    funext s
    beta_reduce
    have key : (∑ ξ, (∑ i ∈ T, coeffSet M (S i) ξ) *
        ((analyticOrderNatAt (@entireL M _ ξ) s : ℂ) -
          analyticOrderNatAt (entireL (quadTwist ξ d)) s)) / φ M / (s * (1 - s)) =
        ∑ i ∈ T, (∑ ξ, coeffSet M (S i) ξ *
          ((analyticOrderNatAt (@entireL M _ ξ) s : ℂ) -
            analyticOrderNatAt (entireL (quadTwist ξ d)) s)) / φ M / (s * (1 - s)) := by
      rw [← sum_div, ← sum_div, sum_comm]
      congr 2
      exact sum_congr rfl fun ξ _ ↦ sum_mul _ _ _
    first
    | exact key
    | exact key.symm
  -- the residues on the real axis have non-negative real part
  have hr : ∀ x : ℝ, β < x → 0 ≤ ((∑ ξ, (∑ i ∈ T, coeffSet M (S i) ξ) *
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
      have key : (∑ ξ, (∑ i ∈ T, coeffSet M (S i) ξ) *
          (analyticOrderNatAt (@entireL M _ ξ) (x : ℂ) : ℂ)) / φ M /
          ((x : ℂ) * (1 - x)) = (∑ ξ, (∑ i ∈ T, coeffSet M (S i) ξ) *
          (analyticOrderNatAt (@entireL M _ ξ) (x : ℂ) : ℂ)) *
          (((φ M * (x * (1 - x)))⁻¹ : ℝ) : ℂ) := by
        push_cast
        rw [div_div, div_eq_mul_inv]
      rw [key, re_mul_ofReal, re_sum]
      refine mul_nonneg (sum_nonneg fun ξ _ ↦ ?_) (inv_nonneg.2 hpos.le)
      by_cases hc : (∑ i ∈ T, coeffSet M (S i) ξ).re < 0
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

/-- The one-sided bound for any selected set inside the classes ≡ 1 mod 48. -/
lemma oneSidedK (S : Finset (ZMod 816)ˣ) (hSK : ∀ s ∈ S, s ∈ K) {ε : ℝ}
    (hε : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∀ d : Nat.Primes, (d : ZMod 314160) = 157079 → (d.1 % 8 = 7 ∧ (314160).Coprime d) ∧
      ∀ᶠ x in atTop, primeErrorSet d 816 (S.map ⟨Units.val, Units.val_injective⟩) x ≤
        x ^ (8 * ε + 2⁻¹ - 1) := by
  intro d h
  have hm : d.1 % 314160 = 157079 := by
    have := (ZMod.natCast_eq_natCast_iff' d.1 157079 314160).1 (by simpa using h)
    simpa using this
  let P : Parameters := ⟨314160, d, ⟨17, by norm_num⟩, d.2, by omega, 48, ⟨6545, by norm_num⟩,
    by omega, by decide, 816, ⟨17, by norm_num⟩, ⟨385, by norm_num⟩, S,
    fun s hs ↦ mem_K.1 (hSK s hs)⟩
  exact ⟨⟨by omega, by rw [Nat.Coprime, Nat.gcd_rec, hm]; norm_num⟩,
    eventually_primeError_le_rpow P hε⟩

lemma isUnit_of_mem_map' (S : Finset (ZMod 816)ˣ) :
    ∀ a ∈ S.map ⟨Units.val, Units.val_injective⟩, IsUnit a :=
  fun a ha ↦ by obtain ⟨u, -, rfl⟩ := mem_map.1 ha; exact u.isUnit

/-- The rotation u⁻¹ S_A of the selected set of an Odù. -/
noncomputable def rot (A : Finset (ZMod 17)ˣ) (u : (ZMod 816)ˣ) : Finset (ZMod 816)ˣ :=
  (oduSet A).image (u⁻¹ * ·)

lemma rot_sub_K {A : Finset (ZMod 17)ˣ} {u : (ZMod 816)ˣ} (hu : u ∈ oduSet A) :
    ∀ s ∈ rot A u, s ∈ K := by
  intro s hs
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hs
  exact mul_mem_K (inv_mem_K (mem_filter.1 hu).1) (mem_filter.1 hv).1

/-- ξ(u) is the conjugate of ξ(u⁻¹). -/
lemma apply_eq_conj_inv (ξ : DirichletCharacter ℂ 816) (u : (ZMod 816)ˣ) :
    ξ u = (starRingEnd ℂ) (ξ ↑(u⁻¹)) := by
  have hn : ‖ξ ↑(u⁻¹)‖ = 1 := ξ.unit_norm_eq_one u⁻¹
  have hmul : ξ ↑(u⁻¹) * ξ u = 1 := by
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  rw [eq_inv_of_mul_eq_one_right hmul, inv_def, normSq_eq_norm_sq, hn]
  simp

/-- The weight of a rotation: c_{u⁻¹ S_A}(ξ) = ξ(u) c_A(ξ). -/
lemma coeff_rot (A : Finset (ZMod 17)ˣ) (u : (ZMod 816)ˣ) (ξ : DirichletCharacter ℂ 816) :
    ∑ s ∈ rot A u, ξ ↑(s⁻¹) = ξ u * ∑ v ∈ oduSet A, ξ ↑(v⁻¹) := by
  rw [rot, sum_image (fun x _ y _ h ↦ mul_left_cancel h), mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [mul_inv_rev, inv_inv, Units.val_mul, map_mul, mul_comm]

/-- The weight of all rotations together is |c_A(ξ)|². -/
lemma coeff_rotations (A : Finset (ZMod 17)ˣ) (ξ : DirichletCharacter ℂ 816) :
    ∑ u ∈ oduSet A, ∑ s ∈ rot A u, ξ ↑(s⁻¹) =
      (normSq (∑ v ∈ oduSet A, ξ ↑(v⁻¹)) : ℂ) := by
  simp only [coeff_rot, ← sum_mul]
  rw [normSq_eq_conj_mul_self, map_sum]
  congr 1
  exact sum_congr rfl fun u _ ↦ apply_eq_conj_inv ξ u

/-- For an odd 17-part, an Odù A ∋ 1 has c_A(ξ) ≠ 0: its trace is 8. -/
lemma coeff_ne_zero_of_odd {A : Finset (ZMod 17)ˣ} (hA : IsOdu A) (h1 : 1 ∈ A)
    (ξ : DirichletCharacter ℂ 816) (h : ξ s₀ = -1) : ∑ v ∈ oduSet A, ξ ↑(v⁻¹) ≠ 0 := by
  intro h0
  have := galois_trace (ι := Unit) (oduSet A)
    (fun (_ : Unit) (s : (ZMod 816)ˣ) ↦ ξ ↑(s⁻¹)) (fun _ s ↦ apply_pow16 ξ s⁻¹)
    (fun _ ↦ 1) (by simp only [Finset.univ_unique, sum_singleton, Nat.cast_one, mul_one]; exact h0)
  simp only [Finset.univ_unique, sum_singleton, Nat.cast_one, mul_one] at this
  rw [trace_of_odd hA h1 ξ h] at this
  norm_num at this

/-- One Odù A ∋ 1 and its own rotations u⁻¹ S_A, with no certificate: no L-function modulo 816
whose 17-part is principal or odd vanishes in Re s > 1/2. The weights are |c_A(ξ)|². -/
theorem entireL_ne_zero_of_odu_rotations {A : Finset (ZMod 17)ˣ} (hA : IsOdu A) (h1 : 1 ∈ A)
    (ξ : DirichletCharacter ℂ 816) (hξ : ξ s₀ = -1 ∨ ∀ s ∈ K, ξ s = 1) {ρ : ℂ}
    (hρ : 1 / 2 < ρ.re) : entireL ξ ρ ≠ 0 := by
  set ε := (ρ.re ⊓ 1 - 2⁻¹) / 51
  have hε : 0 < ε := by grind
  have hε' : 0 < ε / 6 ∧ ε < 1 / 100 := by grind
  classical
  set T := oduSet A
  -- the added one-sided bounds of the rotations
  have hsum : ∀ d : Nat.Primes, (d : ZMod 314160) = 157079 →
      (d.1 % 8 = 7 ∧ (314160).Coprime d) ∧ ∀ᶠ x in atTop,
        ∑ u ∈ T, primeErrorSet d 816 ((rot A u).map ⟨Units.val, Units.val_injective⟩) x ≤
          x ^ (9 * ε + 2⁻¹ - 1) := by
    intro d h
    refine ⟨(oneSided A hε' d h).1, ?_⟩
    have hall : ∀ᶠ x in atTop, ∀ u ∈ T, primeErrorSet d 816
        ((rot A u).map ⟨Units.val, Units.val_injective⟩) x ≤ x ^ (8 * ε + 2⁻¹ - 1) :=
      (eventually_all_finset T).2 fun u hu ↦ (oneSidedK (rot A u) (rot_sub_K hu) hε' d h).2
    filter_upwards [hall, (tendsto_rpow_atTop hε).eventually_ge_atTop (#T : ℝ),
      eventually_gt_atTop 0] with x u w hx
    calc _ ≤ ∑ _u ∈ T, x ^ (8 * ε + 2⁻¹ - 1) := sum_le_sum u
      _ = #T * x ^ (8 * ε + 2⁻¹ - 1) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ x ^ ε * x ^ (8 * ε + 2⁻¹ - 1) := mul_le_mul_of_nonneg_right w (rpow_nonneg hx.le _)
      _ = x ^ (9 * ε + 2⁻¹ - 1) := by rw [← rpow_add hx]; congr 1; ring
  -- the weights |c_A(ξ)|²
  have W : ∀ η : DirichletCharacter ℂ 816,
      ∑ u ∈ T, coeffSet 816 ((rot A u).map ⟨Units.val, Units.val_injective⟩) η =
        (normSq (∑ v ∈ oduSet A, η ↑(v⁻¹)) : ℂ) := fun η ↦ by
    simp only [coeffSet_map]
    exact coeff_rotations A η
  have R := sum_coeffSet_family_mul_order_eq_zero (M := 816) (M' := 314160) ⟨385, by norm_num⟩
    T (fun u ↦ (rot A u).map ⟨Units.val, Units.val_injective⟩)
    (fun u _ ↦ isUnit_of_mem_map' (rot A u)) (a := 157079)
    (β := 9 * ε + 2⁻¹) (by linarith) isUnit_157079
    (fun η hc ↦ absurd hc (not_lt.2 (by simp only [W, ofReal_re]; exact normSq_nonneg _)))
    hsum (ρ := ρ) (by grind)
  simp only [W] at R
  have Wpos : 0 < normSq (∑ v ∈ oduSet A, ξ ↑(v⁻¹)) := by
    rw [normSq_pos]
    rcases hξ with h | hall
    · exact coeff_ne_zero_of_odd hA h1 ξ h
    · have h0 : ξ s₀ = 1 := hall _ s₀_mem_K
      have e := two_mul_coeff_of_even hA ξ h0
      have hc : ∑ s ∈ oduSet A, ξ ↑(s⁻¹) = cK ξ / 2 := by rw [← e]; ring
      rw [hc, cK_of_trivial ξ hall]
      have hK : (#K : ℂ) ≠ 0 := by exact_mod_cast (card_pos.2 ⟨1, one_mem_K⟩).ne'
      exact div_ne_zero hK two_ne_zero
  have key := congrArg re R
  rw [re_sum, zero_re] at key
  have terms : ∀ η ∈ (univ : Finset (DirichletCharacter ℂ 816)),
      0 ≤ ((normSq (∑ v ∈ oduSet A, η ↑(v⁻¹)) : ℂ) *
        (analyticOrderNatAt (entireL η) ρ : ℂ)).re := by
    intro η _
    rw [← ofReal_natCast, ← ofReal_mul, ofReal_re]
    exact mul_nonneg (normSq_nonneg _) (Nat.cast_nonneg _)
  have hξ0 := (sum_eq_zero_iff_of_nonneg terms).1 key ξ (mem_univ _)
  rw [← ofReal_natCast, ← ofReal_mul, ofReal_re] at hξ0
  have hord : analyticOrderNatAt (entireL ξ) ρ = 0 := by
    have := (mul_eq_zero.1 hξ0).resolve_left Wpos.ne'
    exact_mod_cast this
  exact (tendsto_sub_mul_logDeriv_entireL ξ).1.1 hord

end Odu816
