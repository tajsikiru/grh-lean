import New.Data.Different

/-! Set-up for the separation of the selection modulus Q from N₀.

This file: balanced sets of places. A union of translates hT of a set T, over a set H of places
that the class modulo N₀ separates, has the same number of places in every class modulo N₀ that
it meets. The Chinese remainder theorem supplies the translates. -/

open Finset

namespace Balance

variable {G U : Type*} [Group G] [CommGroup U] [DecidableEq G] [DecidableEq U]

/-- Let f : G →* U be injective on H and equal to c on T. In H·T the fibre of f over u has #T
elements if u c⁻¹ lies in f(H), and none otherwise. -/
lemma card_filter_image_mul (f : G →* U) (H T : Finset G) (c : U) (hT : ∀ σ ∈ T, f σ = c)
    (hH : Set.InjOn f H) (u : U) :
    #{x ∈ image (fun p : G × G ↦ p.1 * p.2) (H ×ˢ T) | f x = u} =
      if ∃ h ∈ H, f h = u * c⁻¹ then #T else 0 := by
  split_ifs with hu
  · obtain ⟨h₀, hh₀, e⟩ := hu
    rw [← card_image_of_injective T (mul_right_injective h₀)]
    congr 1
    ext x
    simp only [mem_filter, mem_image, mem_product, Prod.exists]
    constructor
    · rintro ⟨⟨a, b, ⟨ha, hb⟩, rfl⟩, hx⟩
      refine ⟨b, hb, ?_⟩
      have : a = h₀ := hH ha hh₀ (by rw [e, ← hx, map_mul, hT b hb, mul_inv_cancel_right])
      rw [this]
    · rintro ⟨b, hb, rfl⟩
      exact ⟨⟨h₀, b, ⟨hh₀, hb⟩, rfl⟩, by rw [map_mul, e, hT b hb, inv_mul_cancel_right]⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    simp only [mem_image, mem_product, Prod.exists]
    rintro x ⟨a, b, ⟨ha, hb⟩, rfl⟩ hx
    exact hu ⟨a, ha, by rw [← hx, map_mul, hT b hb, mul_inv_cancel_right]⟩

omit [DecidableEq U] in
/-- Under the same hypotheses, H·T has #H·#T elements. -/
lemma card_image_mul (f : G →* U) (H T : Finset G) (c : U) (hT : ∀ σ ∈ T, f σ = c)
    (hH : Set.InjOn f H) : #(image (fun p : G × G ↦ p.1 * p.2) (H ×ˢ T)) = #H * #T := by
  rw [card_image_of_injOn, card_product]
  rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' e
  simp only [coe_product, Set.mem_prod, mem_coe] at hab hab' e
  have : a = a' := hH hab.1 hab'.1 (by
    have := congrArg f e
    rwa [map_mul, map_mul, hT b hab.2, hT b' hab'.2, mul_left_inj] at this)
  subst this
  rw [mul_right_inj] at e
  rw [e]

omit [DecidableEq U] in
/-- If f is 1 on H and c on T, it is c on H·T. -/
lemma eq_of_mem_image_mul (f : G →* U) (H T : Finset G) (c : U) (hH : ∀ h ∈ H, f h = 1)
    (hT : ∀ σ ∈ T, f σ = c) : ∀ σ ∈ image (fun p : G × G ↦ p.1 * p.2) (H ×ˢ T), f σ = c := by
  intro σ hσ
  simp only [mem_image, mem_product, Prod.exists] at hσ
  obtain ⟨a, b, ⟨ha, hb⟩, rfl⟩ := hσ
  rw [map_mul, hH a ha, hT b hb, one_mul]

omit [DecidableEq U] in
/-- A three-term condition seen through φ passes from T to H·T when φ is 1 on H. -/
lemma three_term_image_mul (φ : G →* U) (H T : Finset G) (hH : ∀ h ∈ H, φ h = 1) (L : ℕ)
    (t : ∀ i j, 0 < i → i < j → j ≤ L → ∀ σ ∈ T, ∀ τ ∈ T, ∀ ρ ∈ T,
      φ (τ / σ) ^ j = φ (ρ / σ) ^ i → φ (τ / σ) = 1) :
    ∀ i j, 0 < i → i < j → j ≤ L → ∀ σ ∈ image (fun p : G × G ↦ p.1 * p.2) (H ×ˢ T),
      ∀ τ ∈ image (fun p : G × G ↦ p.1 * p.2) (H ×ˢ T),
      ∀ ρ ∈ image (fun p : G × G ↦ p.1 * p.2) (H ×ˢ T),
      φ (τ / σ) ^ j = φ (ρ / σ) ^ i → φ (τ / σ) = 1 := by
  intro i j hi hij hj σ hσ τ hτ ρ hρ e
  simp only [mem_image, mem_product, Prod.exists] at hσ hτ hρ
  obtain ⟨a, b, ⟨ha, hb⟩, rfl⟩ := hσ
  obtain ⟨a', b', ⟨ha', hb'⟩, rfl⟩ := hτ
  obtain ⟨a'', b'', ⟨ha'', hb''⟩, rfl⟩ := hρ
  have key : ∀ x y z w, x ∈ H → z ∈ H → φ (x * y / (z * w)) = φ (y / w) := by
    intro x y z w hx hz
    rw [map_div, map_div, map_mul, map_mul, hH x hx, hH z hz, one_mul, one_mul]
  rw [key _ _ _ _ ha' ha, key _ _ _ _ ha'' ha] at e
  rw [key _ _ _ _ ha' ha]
  exact t i j hi hij hj b hb b' hb' b'' hb'' e

end Balance

namespace ZMod

/-- Two residues modulo n = ab, a and b coprime, that agree modulo a and modulo b are equal. -/
lemma eq_of_val_modEq {n a b : ℕ} [NeZero n] (h : a * b = n) (hab : a.Coprime b) {x y : ZMod n}
    (ha : x.val ≡ y.val [MOD a]) (hb : x.val ≡ y.val [MOD b]) : x = y := by
  have := (Nat.modEq_and_modEq_iff_modEq_mul hab).1 ⟨ha, hb⟩
  rw [h] at this
  rw [← natCast_zmod_val x, ← natCast_zmod_val y]
  exact (natCast_eq_natCast_iff _ _ _).2 this

/-- Units with the same image modulo a divisor a of n have values congruent modulo a. -/
lemma val_modEq_of_unitsMap_eq {n a : ℕ} [NeZero n] (d : a ∣ n) {x y : (ZMod n)ˣ}
    (h : unitsMap d x = unitsMap d y) : (x : ZMod n).val ≡ (y : ZMod n).val [MOD a] := by
  have := congrArg Units.val h
  rw [unitsMap_val, unitsMap_val, cast_eq_val, cast_eq_val] at this
  exact (natCast_eq_natCast_iff _ _ _).1 this

/-- Units modulo n = ab, a and b coprime, with the same images modulo a and modulo b are equal. -/
lemma units_eq_of_unitsMap_eq {n a b : ℕ} [NeZero n] (h : a * b = n) (hab : a.Coprime b)
    {x y : (ZMod n)ˣ} (da : a ∣ n) (db : b ∣ n) (ha : unitsMap da x = unitsMap da y)
    (hb : unitsMap db x = unitsMap db y) : x = y :=
  Units.ext (eq_of_val_modEq h hab (val_modEq_of_unitsMap_eq da ha)
    (val_modEq_of_unitsMap_eq db hb))

/-- Units modulo a and b, coprime with ab = n, come from a unit modulo n. -/
lemma exists_unitsMap_eq {n a b : ℕ} [NeZero n] (h : a * b = n) (hab : a.Coprime b)
    (da : a ∣ n) (db : b ∣ n) (α : (ZMod a)ˣ) (β : (ZMod b)ˣ) :
    ∃ x : (ZMod n)ˣ, unitsMap da x = α ∧ unitsMap db x = β := by
  have : NeZero a := ⟨fun ha ↦ NeZero.ne n (by rw [← h, ha, zero_mul])⟩
  have : NeZero b := ⟨fun hb ↦ NeZero.ne n (by rw [← h, hb, mul_zero])⟩
  let F : (ZMod n)ˣ → (ZMod a)ˣ × (ZMod b)ˣ := fun x ↦ (unitsMap da x, unitsMap db x)
  have inj : Function.Injective F := fun x y e ↦
    units_eq_of_unitsMap_eq h hab da db (congrArg Prod.fst e) (congrArg Prod.snd e)
  have card : Fintype.card (ZMod n)ˣ = Fintype.card ((ZMod a)ˣ × (ZMod b)ˣ) := by
    rw [Fintype.card_prod, card_units_eq_totient, card_units_eq_totient, card_units_eq_totient,
      ← h, Nat.totient_mul hab]
  obtain ⟨x, hx⟩ := ((Fintype.bijective_iff_injective_and_card F).2 ⟨inj, card⟩).2 (α, β)
  exact ⟨x, congrArg Prod.fst hx, congrArg Prod.snd hx⟩

/-- The kernel of reduction from units mod n to units mod m has φ(n)/φ(m) elements. -/
lemma card_unitsMap_eq_one_mul {n m : ℕ} [NeZero n] (h : m ∣ n) :
    #{u : (ZMod n)ˣ | unitsMap h u = 1} * m.totient = n.totient := by
  have : NeZero m := ⟨fun hm ↦ NeZero.ne n (zero_dvd_iff.1 (hm ▸ h))⟩
  have e := (unitsMap h).ker.card_mul_index
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 (unitsMap_surjective h), Subgroup.card_top] at e
  simp only [Nat.card_eq_fintype_card, card_units_eq_totient] at e
  rw [← e, ← Fintype.card_subtype]
  exact congrArg (· * _) (Fintype.card_congr (Equiv.refl _))

/-- All fibres of the reduction from units mod n to units mod m have the same size. -/
lemma card_fibre_unitsMap {n m : ℕ} [NeZero n] (h : m ∣ n) (s : (ZMod m)ˣ) :
    #{u : (ZMod n)ˣ | unitsMap h u = s} = #{u : (ZMod n)ˣ | unitsMap h u = 1} := by
  obtain ⟨u₀, hu₀⟩ := unitsMap_surjective h s
  apply card_nbij' (· * u₀⁻¹) (· * u₀)
  · intro u hu
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hu ⊢
    rw [map_mul, map_inv, hu, hu₀, mul_inv_cancel]
  · intro u hu
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hu ⊢
    rw [map_mul, hu, hu₀, one_mul]
  · intro u _
    simp
  · intro u _
    simp

/-- The units mod n reducing into a set S of units mod m number #S φ(n)/φ(m). -/
lemma card_unitsMap_mem_mul {n m : ℕ} [NeZero n] (h : m ∣ n) (S : Finset (ZMod m)ˣ) :
    #{u : (ZMod n)ˣ | unitsMap h u ∈ S} * m.totient = #S * n.totient := by
  rw [card_eq_sum_card_fiberwise (f := unitsMap h)
    (s := ({u | unitsMap h u ∈ S} : Finset (ZMod n)ˣ)) (t := S) (fun u hu ↦ by simpa using hu)]
  have e : ∀ b ∈ S, #{a ∈ ({u | unitsMap h u ∈ S} : Finset (ZMod n)ˣ) | unitsMap h a = b} =
      #{u : (ZMod n)ˣ | unitsMap h u = 1} := fun b hb ↦ by
    rw [← card_fibre_unitsMap h b, filter_filter]
    congr 1
    ext a
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨h' ▸ hb, h'⟩⟩
  rw [sum_congr rfl e, sum_const, smul_eq_mul, mul_assoc, card_unitsMap_eq_one_mul]

end ZMod

namespace Parameters

variable (P : Parameters) {s : ℕ}

lemma placeClass_apply {m} (d : m ∣ P.N₁ s) (v : P.Φ s) :
    P.placeClass d v = ZMod.unitsMap d (P.placeMulEquiv s v) := rfl

/-- Places of E with the same classes modulo coprime a and b, ab = N₁, are equal. -/
lemma eq_of_placeClass_eq {a b : ℕ} (h : a * b = P.N₁ s) (hab : a.Coprime b) (da : a ∣ P.N₁ s)
    (db : b ∣ P.N₁ s) {v w : P.Φ s} (ha : P.placeClass da v = P.placeClass da w)
    (hb : P.placeClass db v = P.placeClass db w) : v = w := by
  rw [placeClass_apply, placeClass_apply] at ha hb
  exact (P.placeMulEquiv s).injective (ZMod.units_eq_of_unitsMap_eq h hab da db ha hb)

/-- For coprime a, b with ab = N₁ and units α mod a, β mod b, some place has classes α and β. -/
lemma exists_placeClass_eq {a b : ℕ} (h : a * b = P.N₁ s) (hab : a.Coprime b) (da : a ∣ P.N₁ s)
    (db : b ∣ P.N₁ s) (α : (ZMod a)ˣ) (β : (ZMod b)ˣ) :
    ∃ v : P.Φ s, P.placeClass da v = α ∧ P.placeClass db v = β := by
  obtain ⟨x, hα, hβ⟩ := ZMod.exists_unitsMap_eq h hab da db α β
  exact ⟨(P.placeMulEquiv s).symm x, by rw [placeClass_apply, MulEquiv.apply_symm_apply, hα],
    by rw [placeClass_apply, MulEquiv.apply_symm_apply, hβ]⟩

/-! The translates. With A = N₀/Q and B = Q·3^c·2^s we have AB = N₁, A prime to B; the places that
are 1 modulo B are separated by their class modulo N₀, and these classes are exactly the classes
that are 1 modulo Q. -/

/-- The cofactor A = N₀/Q of the selection modulus. -/
def QA := P.N₀ / P.Q

lemma QA_mul_Q : P.QA * P.Q = P.N₀ := Nat.div_mul_cancel P.Q_dvd_N₀

lemma QA_dvd_N₀ : P.QA ∣ P.N₀ := Dvd.intro _ P.QA_mul_Q

lemma coprime_QA_Q : P.QA.Coprime P.Q := P.Q_compl.coprime_dvd_right (dvd_mul_left _ _)

variable (s) in
lemma QA_mul_QB : P.QA * (P.Q * towerDeg s) = P.N₁ s := by rw [← mul_assoc, QA_mul_Q]

variable (s) in
lemma coprime_QA_QB : P.QA.Coprime (P.Q * towerDeg s) := by
  have h6 : P.QA.Coprime 6 := P.Q_compl.coprime_dvd_right (dvd_mul_right _ _)
  show P.QA.Coprime (P.Q * (3 ^ (Nat.log 3 s + 5) * 2 ^ s))
  exact P.coprime_QA_Q.mul_right ((Nat.Coprime.pow_right _ (h6.coprime_dvd_right (by norm_num))).mul_right
    (Nat.Coprime.pow_right _ (h6.coprime_dvd_right (by norm_num))))

variable (s) in
lemma QA_dvd_N₁ : P.QA ∣ P.N₁ s := Dvd.intro _ (P.QA_mul_QB s)

variable (s) in
lemma QB_dvd_N₁ : P.Q * towerDeg s ∣ P.N₁ s := Dvd.intro_left _ (P.QA_mul_QB s)

variable (s) in
/-- The translating places: those that are 1 modulo B = Q·3^c·2^s. -/
noncomputable def thickShifts : Finset (P.Φ s) := {v | P.placeClass (P.QB_dvd_N₁ s) v = 1}

lemma placeClass_of_mem_thickShifts {v} (hv : v ∈ P.thickShifts s) :
    P.placeClass (P.QB_dvd_N₁ s) v = 1 := (mem_filter.1 hv).2

/-- The class modulo N₀ is injective on the translating places. -/
lemma injOn_thickShifts :
    Set.InjOn (P.placeClass (P.N₀.dvd_mul_right (towerDeg s))) (P.thickShifts s) := by
  intro v hv w hw e
  refine P.eq_of_placeClass_eq (P.QA_mul_QB s) (P.coprime_QA_QB s) (P.QA_dvd_N₁ s)
    (P.QB_dvd_N₁ s) ?_ ((P.placeClass_of_mem_thickShifts (mem_coe.1 hv)).trans
    (P.placeClass_of_mem_thickShifts (mem_coe.1 hw)).symm)
  rw [placeClass_of_dvd (P.N₀.dvd_mul_right _) P.QA_dvd_N₀ (P.QA_dvd_N₁ s) v,
    placeClass_of_dvd (P.N₀.dvd_mul_right _) P.QA_dvd_N₀ (P.QA_dvd_N₁ s) w, e]

/-- A translating place is 1 modulo Q. -/
lemma unitsMap_placeClass_of_mem_thickShifts {v} (hv : v ∈ P.thickShifts s) :
    ZMod.unitsMap P.Q_dvd_N₀ (P.placeClass (P.N₀.dvd_mul_right (towerDeg s)) v) = 1 := by
  rw [← placeClass_of_dvd (P.N₀.dvd_mul_right _) P.Q_dvd_N₀ (P.Q_dvd_N₁ s),
    placeClass_of_dvd (P.QB_dvd_N₁ s) (dvd_mul_right _ _) (P.Q_dvd_N₁ s),
    P.placeClass_of_mem_thickShifts hv, map_one]

/-- Every class modulo N₀ that is 1 modulo Q is the class of a translating place. -/
lemma exists_mem_thickShifts {u : (ZMod P.N₀)ˣ} (hu : ZMod.unitsMap P.Q_dvd_N₀ u = 1) :
    ∃ v ∈ P.thickShifts s, P.placeClass (P.N₀.dvd_mul_right (towerDeg s)) v = u := by
  obtain ⟨v, hA, hB⟩ := P.exists_placeClass_eq (P.QA_mul_QB s) (P.coprime_QA_QB s)
    (P.QA_dvd_N₁ s) (P.QB_dvd_N₁ s) (ZMod.unitsMap P.QA_dvd_N₀ u) 1
  refine ⟨v, mem_filter.2 ⟨mem_univ _, hB⟩, ZMod.units_eq_of_unitsMap_eq P.QA_mul_Q P.coprime_QA_Q
    P.QA_dvd_N₀ P.Q_dvd_N₀ ?_ ?_⟩
  · rw [← placeClass_of_dvd (P.N₀.dvd_mul_right _) P.QA_dvd_N₀ (P.QA_dvd_N₁ s), hA]
  · rw [← placeClass_of_dvd (P.N₀.dvd_mul_right _) P.Q_dvd_N₀ (P.Q_dvd_N₁ s), hu,
      placeClass_of_dvd (P.QB_dvd_N₁ s) (dvd_mul_right _ _) (P.Q_dvd_N₁ s), hB, map_one]

/-- The classes modulo N₀ of the translating places are exactly those that are 1 modulo Q. -/
lemma exists_mem_thickShifts_iff (u : (ZMod P.N₀)ˣ) :
    (∃ v ∈ P.thickShifts s, P.placeClass (P.N₀.dvd_mul_right (towerDeg s)) v = u) ↔
      ZMod.unitsMap P.Q_dvd_N₀ u = 1 :=
  ⟨fun ⟨_, hv, e⟩ ↦ e ▸ P.unitsMap_placeClass_of_mem_thickShifts hv, P.exists_mem_thickShifts⟩

/-- The selection modulus is even. -/
lemma two_dvd_Q : 2 ∣ P.Q := by
  by_contra h
  have hc : P.Q.Coprime 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h).symm
  exact P.d_congr_Q.2 ((Nat.Coprime.dvd_mul_left hc).1 P.d_congr_Q.1)

/-- There are φ(N₀)/φ(Q) translating places. -/
lemma card_thickShifts_mul : #(P.thickShifts s) * P.Q.totient = P.N₀.totient := by
  rw [← ZMod.card_unitsMap_eq_one_mul P.Q_dvd_N₀]
  congr 1
  refine card_bij (fun v _ ↦ P.placeClass (P.N₀.dvd_mul_right (towerDeg s)) v)
    (fun v hv ↦ mem_filter.2 ⟨mem_univ _, P.unitsMap_placeClass_of_mem_thickShifts hv⟩)
    (fun v hv w hw e ↦ P.injOn_thickShifts hv hw e) (fun u hu ↦ ?_)
  obtain ⟨v, hv, e⟩ := P.exists_mem_thickShifts (s := s) (mem_filter.1 hu).2
  exact ⟨v, hv, e⟩

/-! The translates for a selected set S of classes modulo R: the translating places whose class
modulo N₀ reduces into S. -/

variable (s) in
/-- The translating places whose class modulo N₀ reduces into S modulo R. -/
noncomputable def thickShiftsS : Finset (P.Φ s) := (P.thickShifts s).filter fun v ↦
  ZMod.unitsMap P.R_dvd_N₀ (P.placeClass (P.N₀.dvd_mul_right (towerDeg s)) v) ∈ P.S

lemma injOn_thickShiftsS :
    Set.InjOn (P.placeClass (P.N₀.dvd_mul_right (towerDeg s))) (P.thickShiftsS s) :=
  P.injOn_thickShifts.mono (coe_subset.2 (filter_subset _ _))

/-- A class modulo N₀ reducing into S is 1 modulo Q. -/
lemma unitsMap_Q_eq_one_of_mem_S {u : (ZMod P.N₀)ˣ} (h : ZMod.unitsMap P.R_dvd_N₀ u ∈ P.S) :
    ZMod.unitsMap P.Q_dvd_N₀ u = 1 :=
  calc ZMod.unitsMap P.Q_dvd_N₀ u = ZMod.unitsMap P.Q_dvd_R (ZMod.unitsMap P.R_dvd_N₀ u) :=
        (DFunLike.congr_fun (ZMod.unitsMap_comp P.Q_dvd_R P.R_dvd_N₀) u).symm
    _ = 1 := P.S_ker _ h

/-- The classes modulo N₀ of these places are exactly those reducing into S. -/
lemma exists_mem_thickShiftsS_iff (u : (ZMod P.N₀)ˣ) :
    (∃ v ∈ P.thickShiftsS s, P.placeClass (P.N₀.dvd_mul_right (towerDeg s)) v = u) ↔
      ZMod.unitsMap P.R_dvd_N₀ u ∈ P.S := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (mem_filter.1 hv).2
  · intro h
    obtain ⟨v, hv, e⟩ := P.exists_mem_thickShifts (s := s) (P.unitsMap_Q_eq_one_of_mem_S h)
    exact ⟨v, mem_filter.2 ⟨hv, by rw [e]; exact h⟩, e⟩

/-- There are #S φ(N₀)/φ(R) of them. -/
lemma card_thickShiftsS_mul : #(P.thickShiftsS s) * P.R.totient = #P.S * P.N₀.totient := by
  rw [← ZMod.card_unitsMap_mem_mul P.R_dvd_N₀ P.S]
  congr 1
  refine card_bij (fun v _ ↦ P.placeClass (P.N₀.dvd_mul_right (towerDeg s)) v)
    (fun v hv ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2⟩)
    (fun v hv w hw e ↦ P.injOn_thickShiftsS hv hw e) (fun u hu ↦ ?_)
  obtain ⟨v, hv, e⟩ := (P.exists_mem_thickShiftsS_iff (s := s) u).2 (mem_filter.1 hu).2
  exact ⟨v, hv, e⟩

end Parameters
