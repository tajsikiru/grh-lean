import New.Data.Different

/-! Set-up for the separation of the selection modulus Q from N₀.

This file: balanced sets of places. A union of translates hT of a set T, over a set H of places
that the class modulo N₀ separates, has the same number of places in every class modulo N₀ that
it meets. The Chinese remainder theorem supplies the translates. -/

open Finset

namespace Balance

variable {G U : Type*} [CommGroup G] [CommGroup U] [DecidableEq G] [DecidableEq U]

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

end Parameters
