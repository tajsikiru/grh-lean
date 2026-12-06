import New.OduCriterion

/-! An Odù at modulus 816 = 48·17 as the selector of the volume argument.

An Odù is a set A of units modulo 17 holding exactly one of t and −t for every t. Its selected set
modulo 816 is the classes that are 1 modulo 48 with 17-part in A; the parameters are Q = 48 (the
modulus of the thick places' class −1), R = 816 and N₀ = 314160 = 816·385. With the real-segment
certificate as an explicit hypothesis (no L(s, ξ), ξ mod 816 with ξ(577) = −1, vanishes on
(1/2, 1)), the volume argument and Landau's step give, for each Odù, the weighted relation
∑_ξ c_A(ξ) ord_ρ L̃(ξ) = 0 in Re ρ > 1/2. An Odù A ∋ 1 and its mirror partner
A* = {1} ∪ −(A ∖ {1}) together weight every ξ by c_K(ξ) + 1 − ξ(577) ≥ 0, which is positive when
the 17-part of ξ is principal or odd; for those ξ, L̃(s, ξ) has no zero in Re s > 1/2.

This file: the Odù selection at modulus 816, its weighted relation, and the non-vanishing it
gives. -/

open Finset Complex DirichletCharacter Filter

set_option maxRecDepth 20000

namespace Odu816

lemma d48 : 48 ∣ 816 := ⟨17, by norm_num⟩
lemma d17 : 17 ∣ 816 := ⟨48, by norm_num⟩

lemma natCast_eq_of_mod {m a b : ℕ} (h : a % m = b % m) : (a : ZMod m) = b :=
  (ZMod.natCast_eq_natCast_iff' a b m).2 h

/-- Units modulo 816 that agree modulo 48 and modulo 17 are equal. -/
lemma units_eq {x y : (ZMod 816)ˣ} (h48 : ZMod.unitsMap d48 x = ZMod.unitsMap d48 y)
    (h17 : ZMod.unitsMap d17 x = ZMod.unitsMap d17 y) : x = y :=
  ZMod.units_eq_of_unitsMap_eq (by norm_num : 48 * 17 = 816) (by norm_num) d48 d17 h48 h17

/-- s₀ = 577, the class that is 1 modulo 48 and −1 modulo 17. -/
def s₀ : (ZMod 816)ˣ := ZMod.unitOfCoprime 577 (by norm_num)

lemma val_unitsMap_s₀ {m : ℕ} (h : m ∣ 816) :
    ((ZMod.unitsMap h s₀ : (ZMod m)ˣ) : ZMod m) = ((577 : ℕ) : ZMod m) := by
  rw [ZMod.unitsMap_val, s₀, ZMod.coe_unitOfCoprime, ZMod.cast_natCast h]

lemma unitsMap48_s₀ : ZMod.unitsMap d48 s₀ = 1 :=
  Units.ext (by
    rw [val_unitsMap_s₀, Units.val_one, ← Nat.cast_one]
    exact natCast_eq_of_mod (by norm_num))

lemma unitsMap17_s₀ : ZMod.unitsMap d17 s₀ = -1 := Units.ext (by
  rw [val_unitsMap_s₀, Units.val_neg, Units.val_one]
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← Nat.cast_one, ← Nat.cast_add]
  exact (ZMod.natCast_eq_zero_iff _ _).2 (by norm_num))

lemma s₀_sq : s₀ * s₀ = 1 :=
  units_eq (by rw [map_mul, unitsMap48_s₀, map_one, mul_one])
    (by rw [map_mul, unitsMap17_s₀, map_one, neg_mul_neg, mul_one])

lemma s₀_inv : s₀⁻¹ = s₀ := inv_eq_of_mul_eq_one_right s₀_sq

/-- The classes modulo 816 that are 1 modulo 48. -/
noncomputable def K : Finset (ZMod 816)ˣ := {s | ZMod.unitsMap d48 s = 1}

lemma mem_K {s : (ZMod 816)ˣ} : s ∈ K ↔ ZMod.unitsMap d48 s = 1 := by simp [K]

lemma one_mem_K : (1 : (ZMod 816)ˣ) ∈ K := mem_K.2 (map_one _)

lemma s₀_mem_K : s₀ ∈ K := mem_K.2 unitsMap48_s₀

lemma mul_mem_K {s t : (ZMod 816)ˣ} (hs : s ∈ K) (ht : t ∈ K) : s * t ∈ K :=
  mem_K.2 (by rw [map_mul, mem_K.1 hs, mem_K.1 ht, one_mul])

lemma inv_mem_K {s : (ZMod 816)ˣ} (hs : s ∈ K) : s⁻¹ ∈ K :=
  mem_K.2 (by rw [map_inv, mem_K.1 hs, inv_one])

lemma eq_one_of_mem_K {s : (ZMod 816)ˣ} (hs : s ∈ K) (h : ZMod.unitsMap d17 s = 1) : s = 1 :=
  units_eq (by rw [mem_K.1 hs, map_one]) (by rw [h, map_one])

lemma eq_s₀_of_mem_K {s : (ZMod 816)ˣ} (hs : s ∈ K) (h : ZMod.unitsMap d17 s = -1) : s = s₀ :=
  units_eq (by rw [mem_K.1 hs, unitsMap48_s₀]) (by rw [h, unitsMap17_s₀])

lemma one_ne_neg_one : (1 : (ZMod 17)ˣ) ≠ -1 := fun h ↦ by
  have h' : ((1 : (ZMod 17)ˣ) : ZMod 17) = ((-1 : (ZMod 17)ˣ) : ZMod 17) := congrArg Units.val h
  rw [Units.val_neg, Units.val_one] at h'
  have : ((2 : ℕ) : ZMod 17) = 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.cast_add, Nat.cast_one]
    nth_rewrite 1 [h']
    exact neg_add_cancel 1
  exact absurd ((ZMod.natCast_eq_zero_iff _ _).1 this) (by norm_num)

/-! Odùs and their selected sets. -/

/-- An Odù: a set of units modulo 17 holding exactly one of t and −t for every t. -/
def IsOdu (A : Finset (ZMod 17)ˣ) : Prop := ∀ t, t ∈ A ↔ -t ∉ A

/-- The selected set of an Odù: the classes modulo 816 that are 1 modulo 48 with 17-part in A. -/
noncomputable def oduSet (A : Finset (ZMod 17)ˣ) : Finset (ZMod 816)ˣ :=
  {s ∈ K | ZMod.unitsMap d17 s ∈ A}

/-- The mirror partner of an Odù containing 1: hour 1, and the negatives of its other hours. -/
noncomputable def partner (A : Finset (ZMod 17)ˣ) : Finset (ZMod 17)ˣ :=
  {t | t = 1 ∨ (t ≠ -1 ∧ -t ∈ A)}

lemma mem_partner {A : Finset (ZMod 17)ˣ} {t : (ZMod 17)ˣ} :
    t ∈ partner A ↔ t = 1 ∨ (t ≠ -1 ∧ -t ∈ A) := by simp [partner]

lemma neg_one_notMem {A : Finset (ZMod 17)ˣ} (hA : IsOdu A) (h1 : 1 ∈ A) :
    (-1 : (ZMod 17)ˣ) ∉ A := fun h ↦ (hA (-1)).1 h (by rwa [neg_neg])

lemma partner_isOdu {A : Finset (ZMod 17)ˣ} (hA : IsOdu A) (h1 : 1 ∈ A) : IsOdu (partner A) := by
  intro t
  simp only [mem_partner, neg_neg]
  by_cases ht1 : t = 1
  · subst ht1
    simp [one_ne_neg_one, one_ne_neg_one.symm]
  by_cases htm : t = -1
  · subst htm
    simp [one_ne_neg_one.symm]
  have h1' : ¬-t = 1 := fun h ↦ htm (by rw [← neg_neg t, h])
  have h2' : ¬-t = -1 := fun h ↦ ht1 (neg_inj.1 h)
  simp only [ht1, htm, h1', h2', false_or, ne_eq, not_false_eq_true, true_and]
  simpa using hA (-t)

/-- Hour weights of an Odù and its partner: 2 at hour 1, 0 at hour −1, 1 elsewhere. -/
lemma ind_add {A : Finset (ZMod 17)ˣ} (hA : IsOdu A) (h1 : 1 ∈ A) (t : (ZMod 17)ˣ) :
    ((if t ∈ A then 1 else 0 : ℂ) + if t ∈ partner A then 1 else 0) =
      1 + (if t = 1 then 1 else 0) - (if t = -1 then 1 else 0) := by
  by_cases ht1 : t = 1
  · subst ht1
    simp [h1, mem_partner, one_ne_neg_one] <;> norm_num
  by_cases htm : t = -1
  · subst htm
    simp [neg_one_notMem hA h1, mem_partner, one_ne_neg_one.symm]
  by_cases ht : t ∈ A
  · have : -t ∉ A := (hA t).1 ht
    simp [ht, mem_partner, ht1, htm, this]
  · have : -t ∈ A := by
      by_contra hc
      exact ht ((hA t).2 hc)
    simp [ht, mem_partner, ht1, htm, this]

/-! Character sums over the selected sets. -/

/-- c_K(ξ) = ∑_{s ∈ K} ξ(s)⁻¹. -/
noncomputable def cK (ξ : DirichletCharacter ℂ 816) : ℂ := ∑ s ∈ K, ξ ↑(s⁻¹)

lemma sum_oduSet (A : Finset (ZMod 17)ˣ) (f : (ZMod 816)ˣ → ℂ) :
    ∑ s ∈ oduSet A, f s = ∑ s ∈ K, if ZMod.unitsMap d17 s ∈ A then f s else 0 := sum_filter _ _

lemma coeffSet_map (S : Finset (ZMod 816)ˣ) (ξ : DirichletCharacter ℂ 816) :
    coeffSet 816 (S.map ⟨Units.val, Units.val_injective⟩) ξ = ∑ s ∈ S, ξ ↑(s⁻¹) := by
  simp [coeffSet, ZMod.inv_coe_unit]

lemma ξ_s₀ (ξ : DirichletCharacter ℂ 816) : ξ s₀ = 1 ∨ ξ s₀ = -1 := by
  have : ξ s₀ * ξ s₀ = 1 := by rw [← map_mul, ← Units.val_mul, s₀_sq, Units.val_one, map_one]
  exact mul_self_eq_one_iff.1 this

lemma inv_ξ_s₀ (ξ : DirichletCharacter ℂ 816) : (ξ s₀)⁻¹ = ξ s₀ := by
  rcases ξ_s₀ ξ with h | h <;> simp [h]

/-- An Odù containing 1 and its partner weight ξ by c_K(ξ) + 1 − ξ(s₀). -/
lemma coeff_pair {A : Finset (ZMod 17)ˣ} (hA : IsOdu A) (h1 : 1 ∈ A)
    (ξ : DirichletCharacter ℂ 816) :
    (∑ s ∈ oduSet A, ξ ↑(s⁻¹)) + ∑ s ∈ oduSet (partner A), ξ ↑(s⁻¹) = cK ξ + 1 - ξ s₀ := by
  rw [sum_oduSet, sum_oduSet, ← sum_add_distrib]
  have : cK ξ + 1 - ξ s₀ = ∑ s ∈ K,
      (1 + (if s = 1 then 1 else 0) - (if s = s₀ then 1 else 0)) * ξ ↑(s⁻¹) := by
    simp [add_mul, sub_mul, ite_mul, sum_add_distrib, sum_sub_distrib, sum_ite_eq', one_mem_K,
      s₀_mem_K, s₀_inv, inv_ξ_s₀, cK]
  rw [this]
  refine sum_congr rfl fun s hs ↦ ?_
  have e1 : ZMod.unitsMap d17 s = 1 ↔ s = 1 := ⟨eq_one_of_mem_K hs, fun h ↦ by rw [h, map_one]⟩
  have e2 : ZMod.unitsMap d17 s = -1 ↔ s = s₀ :=
    ⟨eq_s₀_of_mem_K hs, fun h ↦ by rw [h, unitsMap17_s₀]⟩
  rw [← if_congr e1 rfl rfl, ← if_congr e2 rfl rfl, ← ind_add hA h1]
  split_ifs <;> ring

/-- c_K(ξ) vanishes unless ξ is trivial on K. -/
lemma cK_eq_zero_or (ξ : DirichletCharacter ℂ 816) : cK ξ = 0 ∨ ∀ s ∈ K, ξ s = 1 := by
  by_cases hall : ∀ s ∈ K, ξ s = 1
  · exact Or.inr hall
  push_neg at hall
  obtain ⟨t, ht, hne⟩ := hall
  left
  have e : ξ t * cK ξ = cK ξ := by
    rw [cK, mul_sum]
    apply sum_nbij' (· * t⁻¹) (· * t)
    · intro s hs
      exact mul_mem_K hs (inv_mem_K ht)
    · intro s hs
      exact mul_mem_K hs ht
    · intro s _
      simp
    · intro s _
      simp
    · intro s _
      simp [mul_inv_rev, Units.val_mul, map_mul]
  have : (ξ t - 1) * cK ξ = 0 := by rw [sub_mul, e, one_mul, sub_self]
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)

lemma cK_of_trivial (ξ : DirichletCharacter ℂ 816) (hall : ∀ s ∈ K, ξ s = 1) : cK ξ = #K := by
  rw [cK, sum_congr rfl fun s hs ↦ hall _ (inv_mem_K hs), sum_const, nsmul_eq_mul, mul_one]

/-- For an Odù and ξ with ξ(s₀) = 1 (even 17-part), twice the weight of ξ is c_K(ξ). -/
lemma two_mul_coeff_of_even {A : Finset (ZMod 17)ˣ} (hA : IsOdu A) (ξ : DirichletCharacter ℂ 816)
    (h : ξ s₀ = 1) : 2 * ∑ s ∈ oduSet A, ξ ↑(s⁻¹) = cK ξ := by
  have shift : ∑ s ∈ oduSet A, ξ ↑(s⁻¹) =
      ∑ s ∈ K, if -ZMod.unitsMap d17 s ∈ A then ξ ↑(s⁻¹) else 0 := by
    rw [sum_oduSet]
    apply sum_nbij' (· * s₀) (· * s₀)
    · intro s hs
      exact mul_mem_K hs s₀_mem_K
    · intro s hs
      exact mul_mem_K hs s₀_mem_K
    · intro s _
      simp [mul_assoc, s₀_sq]
    · intro s _
      simp [mul_assoc, s₀_sq]
    · intro s _
      simp only [map_mul, unitsMap17_s₀, mul_neg_one, neg_neg, mul_inv_rev, s₀_inv, Units.val_mul,
        h, one_mul]
  rw [two_mul]
  nth_rewrite 2 [shift]
  rw [sum_oduSet, ← sum_add_distrib, cK]
  refine sum_congr rfl fun s _ ↦ ?_
  by_cases ht : ZMod.unitsMap d17 s ∈ A
  · simp [ht, (hA _).1 ht]
  · have : -ZMod.unitsMap d17 s ∈ A := by
      by_contra hc
      exact ht ((hA _).2 hc)
    simp [ht, this]

/-- The real-segment certificate gives Landau's sign condition for an Odù: only characters with odd
17-part can have a weight of negative real part. -/
lemma hreal_of_cert {A : Finset (ZMod 17)ˣ} (hA : IsOdu A)
    (cert : ∀ ξ : DirichletCharacter ℂ 816, ξ s₀ = -1 → ∀ x : ℝ, 1 / 2 < x → x < 1 →
      entireL ξ x ≠ 0) {β : ℝ} (hβ : 1 / 2 < β) :
    ∀ ξ : DirichletCharacter ℂ 816,
      (coeffSet 816 ((oduSet A).map ⟨Units.val, Units.val_injective⟩) ξ).re < 0 →
      ∀ x : ℝ, β < x → x < 1 → entireL ξ x ≠ 0 := by
  intro ξ hc x hx hx1
  rcases ξ_s₀ ξ with h | h
  · exfalso
    rw [coeffSet_map] at hc
    have e := two_mul_coeff_of_even hA ξ h
    have : ∑ s ∈ oduSet A, ξ ↑(s⁻¹) = cK ξ / 2 := by rw [← e]; ring
    rw [this] at hc
    rcases cK_eq_zero_or ξ with h0 | hall
    · rw [h0] at hc
      simp at hc
    · rw [cK_of_trivial ξ hall] at hc
      have : (0 : ℝ) ≤ #K := Nat.cast_nonneg _
      simp at hc <;> linarith
  · exact cert ξ h x (by linarith) hx1

/-- The weighted relation of a single Odù: under the certificate, ∑_ξ c_A(ξ) ord_ρ L̃(ξ) = 0 for
Re ρ > 1/2, where c_A(ξ) = ∑_{s ∈ oduSet A} ξ(s)⁻¹. -/
theorem weighted_relation {A : Finset (ZMod 17)ˣ} (hA : IsOdu A)
    (cert : ∀ ξ : DirichletCharacter ℂ 816, ξ s₀ = -1 → ∀ x : ℝ, 1 / 2 < x → x < 1 →
      entireL ξ x ≠ 0) {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    ∑ ξ : DirichletCharacter ℂ 816, (∑ s ∈ oduSet A, ξ ↑(s⁻¹)) *
      (analyticOrderNatAt (entireL ξ) ρ : ℂ) = 0 := by
  set ε := (ρ.re ⊓ 1 - 2⁻¹) / 51
  have hd : ∀ d : Nat.Primes, (d : ZMod 314160) = 157079 → (d.1 % 8 = 7 ∧ (314160).Coprime d) ∧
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
      eventually_primeError_le_rpow P (by grind)⟩
  have := sum_coeffSet_mul_order_eq_zero (M := 816) (M' := 314160) ⟨385, by norm_num⟩
    (S := (oduSet A).map ⟨Units.val, Units.val_injective⟩)
    (fun a ha ↦ by obtain ⟨u, -, rfl⟩ := mem_map.1 ha; exact u.isUnit) (a := 157079)
    (β := 8 * ε + 2⁻¹) (by grind) (.of_mul_eq_one 157079 (by
      have := (ZMod.natCast_eq_natCast_iff' (157079 * 157079) 1 314160).2 (by norm_num)
      push_cast at this
      exact this)) (hreal_of_cert hA cert (by grind)) hd (ρ := ρ) (by grind)
  simpa [coeffSet_map] using this

/-- No L-function modulo 816 whose 17-part is principal or odd vanishes in Re s > 1/2, given the
real-segment certificate and any Odù A ∋ 1: the weighted relations of A and of its mirror partner
add up to weights c_K(ξ) + 1 − ξ(577) ≥ 0, positive for these ξ. -/
theorem entireL_ne_zero_of_odu {A : Finset (ZMod 17)ˣ} (hA : IsOdu A) (h1 : 1 ∈ A)
    (cert : ∀ ξ : DirichletCharacter ℂ 816, ξ s₀ = -1 → ∀ x : ℝ, 1 / 2 < x → x < 1 →
      entireL ξ x ≠ 0)
    (ξ : DirichletCharacter ℂ 816) (hξ : ξ s₀ = -1 ∨ ∀ s ∈ K, ξ s = 1) {ρ : ℂ}
    (hρ : 1 / 2 < ρ.re) : entireL ξ ρ ≠ 0 := by
  have R1 := weighted_relation hA cert hρ
  have R2 := weighted_relation (partner_isOdu hA h1) cert hρ
  have hsum : ∑ η : DirichletCharacter ℂ 816, (cK η + 1 - η s₀) *
      (analyticOrderNatAt (entireL η) ρ : ℂ) = 0 := by
    have := congrArg₂ (· + ·) R1 R2
    simp only [add_zero, ← sum_add_distrib] at this
    rw [← this]
    refine sum_congr rfl fun η _ ↦ ?_
    rw [← coeff_pair hA h1 η]
    ring
  -- the weights are real and non-negative
  have Wre : ∀ η : DirichletCharacter ℂ 816,
      (cK η + 1 - η s₀).im = 0 ∧ 0 ≤ (cK η + 1 - η s₀).re := by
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
    exact mul_nonneg (Wre η).2 (Nat.cast_nonneg _)
  have hξ0 := (sum_eq_zero_iff_of_nonneg terms).1 key ξ (mem_univ _)
  rw [mul_re, natCast_re, natCast_im, mul_zero, sub_zero] at hξ0
  have hord : analyticOrderNatAt (entireL ξ) ρ = 0 := by
    have := (mul_eq_zero.1 hξ0).resolve_left Wpos.ne'
    exact_mod_cast this
  exact (tendsto_sub_mul_logDeriv_entireL ξ).1.1 hord

end Odu816
