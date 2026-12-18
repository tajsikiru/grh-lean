import New.OduGeneral
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.RepresentationTheory.Character

/-! The two identities behind `OduGeneral`, proved from OpenAI's residue formula.

`OduGeneral.lean` takes as hypotheses two identities about a residue density R : G → ℝ:
(I) the residues of all classes sum to zero, and (II) the residue of an induced weight equals
−(1/|H|) ∑_ψ ŵ(ψ) n_ψ. Here R is no longer arbitrary. It is defined by OpenAI's formula (3.6),

  R(x) = Re( −(1/|G|) ∑_i conj(χ_i(x)) n_i ),

from a finite family of class functions χ_i (in the application, the irreducible characters of G,
taken as characters of representations `FDRep ℂ G`) and orders n_i ∈ ℕ. Everything between the
formula and the two identities is proved here:

* Fourier inversion on a finite abelian group H, from Mathlib's orthogonality of characters
  (`sum_char_apply`, `fourier_inversion`);
* the conjugation substitution for class functions (`sum_ind_class`);
* Frobenius reciprocity for characters: ⟨χ, Ind ψ⟩_G = (1/|H|) ∑_h χ(ι h) ψ(h⁻¹) (`frobenius`);
* identity (II) (`sum_ind_mul_residueDensity`) and identity (I) (`sum_residueDensity`).

What remains as hypotheses are two statements about orders of L-functions, which Mathlib cannot yet
express because it has no Artin L-functions:

* `hζ`: ∑_i ⟨χ_i, 1⟩ n_i = 0. By the Artin formalism the left side is the order of ζ(s) at ρ,
  and ζ has no zero in (0, 1).
* `hArtin`: ∑_i ⟨χ_i, Ind ψ⟩ n_i = n_ψ ∈ ℕ. By the Artin formalism the left side is the order of
  L(s, Ind ψ) = L(s, ψ, K/K^H), a Hecke L-function, which is entire, so n_ψ ≥ 0. -/

open Complex Finset OduGeneral

set_option maxRecDepth 20000
set_option linter.unusedSectionVars false

namespace OduArtin

/-! ### Fourier analysis on a finite abelian group -/
section Dual
variable {H : Type*} [CommGroup H] [Fintype H] [DecidableEq H]

/-- The characters of H are the additive characters of `Additive H`. -/
noncomputable def dualEquiv : AddChar (Additive H) ℂ ≃ (H →* ℂ) where
  toFun φ :=
    { toFun := fun h ↦ φ (Additive.ofMul h)
      map_one' := by simp
      map_mul' := fun a b ↦ by simp [ofMul_mul, AddChar.map_add_eq_mul] }
  invFun ψ :=
    { toFun := fun a ↦ ψ a.toMul
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun a b ↦ by simp }
  left_inv φ := by ext a; simp
  right_inv ψ := by ext h; simp

noncomputable instance : Fintype (H →* ℂ) := Fintype.ofEquiv _ dualEquiv

/-- Orthogonality over the characters: ∑_ψ ψ(h) = |H| if h = 1, else 0. -/
lemma sum_char_apply (h : H) :
    ∑ ψ : H →* ℂ, ψ h = if h = 1 then (Fintype.card H : ℂ) else 0 := by
  rw [← Equiv.sum_comp dualEquiv]
  have e := AddChar.sum_apply_eq_ite (α := Additive H) (Additive.ofMul h)
  have e2 : ∀ φ : AddChar (Additive H) ℂ, (dualEquiv φ) h = φ (Additive.ofMul h) := fun _ ↦ rfl
  simp only [e2, e]
  by_cases hh : h = 1
  · subst hh; simp
  · simp [hh]

/-- Fourier inversion: ∑_ψ ŵ(ψ) ψ(h) = |H| w(h). -/
lemma fourier_inversion (f : H → ℂ) (h : H) :
    ∑ ψ : H →* ℂ, OduGeneral.fourier f ψ * ψ h = (Fintype.card H : ℂ) * f h := by
  have key : ∀ h' : H, ∑ ψ : H →* ℂ, f h' * ψ h'⁻¹ * ψ h =
      f h' * (if h'⁻¹ * h = 1 then (Fintype.card H : ℂ) else 0) := by
    intro h'
    rw [← sum_char_apply, mul_sum]
    refine sum_congr rfl fun ψ _ ↦ ?_
    rw [map_mul]; ring
  simp only [OduGeneral.fourier, sum_mul]
  rw [sum_comm, sum_congr rfl fun h' _ ↦ key h']
  simp only [inv_mul_eq_one, mul_ite, mul_zero]
  rw [sum_ite_eq']
  simp [mul_comm]

/-- ∑_h w(h) conj(F(h)) = (1/|H|) ∑_ψ conj(F̂(ψ)) ŵ(ψ). -/
lemma conj_fourier_expand (F w : H → ℂ) :
    ∑ h, w h * (starRingEnd ℂ) (F h) =
      ((Fintype.card H : ℂ))⁻¹ * ∑ ψ : H →* ℂ, (starRingEnd ℂ) (OduGeneral.fourier F ψ) * OduGeneral.fourier w ψ := by
  have hH : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hinv : ∀ h, (starRingEnd ℂ) (F h) = ((Fintype.card H : ℂ))⁻¹ *
      ∑ ψ : H →* ℂ, (starRingEnd ℂ) (OduGeneral.fourier F ψ) * (starRingEnd ℂ) (ψ h) := by
    intro h
    have e : F h = ((Fintype.card H : ℂ))⁻¹ * ∑ ψ : H →* ℂ, OduGeneral.fourier F ψ * ψ h := by
      rw [fourier_inversion]; field_simp
    rw [e]
    simp only [map_mul, map_inv₀, map_natCast, map_sum]
  calc ∑ h, w h * (starRingEnd ℂ) (F h)
      = ∑ h, ∑ ψ : H →* ℂ, ((Fintype.card H : ℂ))⁻¹ *
          ((starRingEnd ℂ) (OduGeneral.fourier F ψ) * (w h * ψ h⁻¹)) := by
        refine sum_congr rfl fun h _ ↦ ?_
        rw [hinv, mul_sum, mul_sum]
        refine sum_congr rfl fun ψ _ ↦ ?_
        rw [char_inv]; ring
    _ = ((Fintype.card H : ℂ))⁻¹ * ∑ ψ : H →* ℂ, (starRingEnd ℂ) (OduGeneral.fourier F ψ) * OduGeneral.fourier w ψ := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun ψ _ ↦ ?_
        rw [OduGeneral.fourier, mul_sum, mul_sum]

/-- The real part of an H-level residue. -/
lemma re_residue_form (F : (H →* ℂ) → ℂ) (n : (H →* ℂ) → ℕ) :
    (-((Fintype.card H : ℂ))⁻¹ * ∑ ψ : H →* ℂ, F ψ * (n ψ : ℂ)).re =
      -((Fintype.card H : ℝ))⁻¹ * ∑ ψ : H →* ℂ, (F ψ).re * (n ψ : ℝ) := by
  have e : -((Fintype.card H : ℂ))⁻¹ = ((-((Fintype.card H : ℝ))⁻¹ : ℝ) : ℂ) := by push_cast; ring
  rw [e, re_ofReal_mul, re_sum]
  congr 1
  refine sum_congr rfl fun ψ _ ↦ ?_
  rw [show ((n ψ : ℕ) : ℂ) = ((n ψ : ℝ) : ℂ) by norm_cast, re_mul_ofReal]

end Dual

/-! ### Class functions, induction and Frobenius reciprocity -/
section Group
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable {H : Type*} [CommGroup H] [Fintype H] [DecidableEq H] (ι : H →* G)

/-- The inner product ⟨f, g⟩_G = (1/|G|) ∑_x f(x) conj(g(x)). -/
noncomputable def innerG (f g : G → ℂ) : ℂ :=
  ((Fintype.card G : ℂ))⁻¹ * ∑ x, f x * (starRingEnd ℂ) (g x)

/-- The induced character Ind ψ (x) = (1/|H|) ∑_{y ∈ G} ψ(h), where ι h = y⁻¹ x y. -/
noncomputable def indChar (ψ : H →* ℂ) (x : G) : ℂ :=
  ((Fintype.card H : ℂ))⁻¹ * ∑ y : G, ∑ h : H, if ι h = y⁻¹ * x * y then ψ h else 0

/-- OpenAI's residue (3.6) as a density on G: R(x) = Re(−(1/|G|) ∑_i conj(χ_i(x)) n_i). -/
noncomputable def residueDensity {I : Type*} [Fintype I] (χ : I → G → ℂ) (n : I → ℕ) (x : G) : ℝ :=
  (-((Fintype.card G : ℂ))⁻¹ * ∑ i, (starRingEnd ℂ) (χ i x) * (n i : ℂ)).re

/-- The conjugation substitution: for a class function f,
∑_x (∑_y ∑_h [ι h = y⁻¹ x y] u(h)) f(x) = |G| ∑_h f(ι h) u(h). -/
lemma sum_ind_class (u : H → ℂ) (f : G → ℂ) (hf : ∀ g y : G, f (y * g * y⁻¹) = f g) :
    ∑ x : G, (∑ y : G, ∑ h : H, if ι h = y⁻¹ * x * y then u h else 0) * f x =
      (Fintype.card G : ℂ) * ∑ h, f (ι h) * u h := by
  have key : ∀ (y : G) (h : H),
      ∑ x : G, (if ι h = y⁻¹ * x * y then u h * f x else 0) = f (ι h) * u h := by
    intro y h
    have hx : ∀ x : G, (ι h = y⁻¹ * x * y) ↔ (x = y * ι h * y⁻¹) := by
      intro x
      constructor
      · intro e; rw [e]; group
      · intro e; rw [e]; group
    simp only [hx]
    rw [sum_ite_eq']
    simp only [mem_univ, ite_true]
    rw [hf]; ring
  calc ∑ x : G, (∑ y : G, ∑ h : H, if ι h = y⁻¹ * x * y then u h else 0) * f x
      = ∑ x : G, ∑ y : G, ∑ h : H, (if ι h = y⁻¹ * x * y then u h * f x else 0) := by
        refine sum_congr rfl fun x _ ↦ ?_
        rw [sum_mul]
        refine sum_congr rfl fun y _ ↦ ?_
        rw [sum_mul]
        refine sum_congr rfl fun h _ ↦ ?_
        split_ifs <;> simp
    _ = ∑ y : G, ∑ h : H, ∑ x : G, (if ι h = y⁻¹ * x * y then u h * f x else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun y _ ↦ ?_
        rw [sum_comm]
    _ = ∑ _y : G, ∑ h : H, f (ι h) * u h := by
        refine sum_congr rfl fun y _ ↦ sum_congr rfl fun h _ ↦ key y h
    _ = (Fintype.card G : ℂ) * ∑ h, f (ι h) * u h := by
        rw [sum_const, card_univ, nsmul_eq_mul]

/-- Frobenius reciprocity for characters: ⟨f, Ind ψ⟩_G = (1/|H|) ∑_h f(ι h) ψ(h⁻¹). -/
theorem frobenius (f : G → ℂ) (hf : ∀ g y : G, f (y * g * y⁻¹) = f g) (ψ : H →* ℂ) :
    innerG f (indChar ι ψ) = ((Fintype.card H : ℂ))⁻¹ * OduGeneral.fourier (fun h ↦ f (ι h)) ψ := by
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have e : ∑ x, f x * (starRingEnd ℂ) (indChar ι ψ x) = ((Fintype.card H : ℂ))⁻¹ *
      ∑ x : G, (∑ y : G, ∑ h : H,
        if ι h = y⁻¹ * x * y then (starRingEnd ℂ) (ψ h) else 0) * f x := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [indChar, map_mul, map_inv₀, map_natCast, map_sum, apply_ite (starRingEnd ℂ),
      map_zero]
    ring
  rw [innerG, e, sum_ind_class ι _ f hf, OduGeneral.fourier]
  have : ∀ h : H, f (ι h) * (starRingEnd ℂ) (ψ h) = f (ι h) * ψ h⁻¹ := fun h ↦ by rw [char_inv]
  rw [sum_congr rfl fun h _ ↦ this h]
  field_simp

variable {I : Type*} [Fintype I]

/-- The induced weight against one conjugated class function. -/
lemma sum_ind_mul_class (w : H → ℝ) (f : G → ℂ) (hf : ∀ g y : G, f (y * g * y⁻¹) = f g) :
    ∑ x, ((ind ι w x : ℝ) : ℂ) * f x =
      ((Fintype.card H : ℂ))⁻¹ * (Fintype.card G : ℂ) * ∑ h, f (ι h) * (w h : ℂ) := by
  have e : ∀ x, ((ind ι w x : ℝ) : ℂ) = ((Fintype.card H : ℂ))⁻¹ *
      ∑ y : G, ∑ h : H, if ι h = y⁻¹ * x * y then (w h : ℂ) else 0 := by
    intro x
    simp only [ind, ofReal_mul, ofReal_inv, ofReal_natCast, ofReal_sum, apply_ite ofReal,
      ofReal_zero]
  simp only [e]
  rw [show (∑ x, (((Fintype.card H : ℂ))⁻¹ *
        ∑ y : G, ∑ h : H, if ι h = y⁻¹ * x * y then (w h : ℂ) else 0) * f x) =
      ((Fintype.card H : ℂ))⁻¹ * ∑ x, (∑ y : G, ∑ h : H,
        if ι h = y⁻¹ * x * y then (w h : ℂ) else 0) * f x by
    rw [mul_sum]; exact sum_congr rfl fun x _ ↦ mul_assoc _ _ _]
  rw [sum_ind_class ι _ f hf]
  ring

/-- Identity (II), proved: the residue of an induced weight is the H-level residue. -/
theorem sum_ind_mul_residueDensity (χ : I → G → ℂ)
    (hχ : ∀ i (g y : G), χ i (y * g * y⁻¹) = χ i g) (n : I → ℕ) (nH : (H →* ℂ) → ℕ)
    (hArtin : ∀ ψ : H →* ℂ, ∑ i, innerG (χ i) (indChar ι ψ) * (n i : ℂ) = (nH ψ : ℂ))
    (w : H → ℝ) :
    ∑ x, ind ι w x * residueDensity χ n x =
      (-((Fintype.card H : ℂ))⁻¹ *
        ∑ ψ : H →* ℂ, OduGeneral.fourier (fun h ↦ (w h : ℂ)) ψ * (nH ψ : ℂ)).re := by
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hH : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have step : ∀ i, ∑ x, ((ind ι w x : ℝ) : ℂ) * (starRingEnd ℂ) (χ i x) =
      (Fintype.card G : ℂ) * ((Fintype.card H : ℂ))⁻¹ * ∑ ψ : H →* ℂ,
        (starRingEnd ℂ) (innerG (χ i) (indChar ι ψ)) * OduGeneral.fourier (fun h ↦ (w h : ℂ)) ψ := by
    intro i
    rw [sum_ind_mul_class ι w (fun x ↦ (starRingEnd ℂ) (χ i x)) (fun g y ↦ by simp only [hχ])]
    have e4 := conj_fourier_expand (fun h ↦ χ i (ι h)) (fun h ↦ (w h : ℂ))
    rw [show ∑ h, (starRingEnd ℂ) (χ i (ι h)) * (w h : ℂ) =
        ∑ h, (w h : ℂ) * (starRingEnd ℂ) (χ i (ι h)) from sum_congr rfl fun _ _ ↦ mul_comm _ _, e4]
    simp only [frobenius ι (χ i) (hχ i), map_mul, map_inv₀, map_natCast, mul_sum]
    refine sum_congr rfl fun ψ _ ↦ ?_
    ring
  calc ∑ x, ind ι w x * residueDensity χ n x
      = (∑ x, ((ind ι w x : ℝ) : ℂ) *
          (-((Fintype.card G : ℂ))⁻¹ * ∑ i, (starRingEnd ℂ) (χ i x) * (n i : ℂ))).re := by
        rw [re_sum]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [re_ofReal_mul]; rfl
    _ = (-((Fintype.card G : ℂ))⁻¹ * ∑ i, (n i : ℂ) *
          ∑ x, ((ind ι w x : ℝ) : ℂ) * (starRingEnd ℂ) (χ i x)).re := by
        congr 1
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i _ ↦ sum_congr rfl fun x _ ↦ ?_
        ring
    _ = (-((Fintype.card G : ℂ))⁻¹ * ∑ i, (n i : ℂ) *
          ((Fintype.card G : ℂ) * ((Fintype.card H : ℂ))⁻¹ * ∑ ψ : H →* ℂ,
            (starRingEnd ℂ) (innerG (χ i) (indChar ι ψ)) *
              OduGeneral.fourier (fun h ↦ (w h : ℂ)) ψ)).re := by
        simp only [step]
    _ = (-((Fintype.card H : ℂ))⁻¹ * ∑ ψ : H →* ℂ, OduGeneral.fourier (fun h ↦ (w h : ℂ)) ψ *
          (starRingEnd ℂ) (∑ i, innerG (χ i) (indChar ι ψ) * (n i : ℂ))).re := by
        congr 1
        simp only [map_sum, map_mul, map_natCast, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun ψ _ ↦ sum_congr rfl fun i _ ↦ ?_
        field_simp
    _ = (-((Fintype.card H : ℂ))⁻¹ *
          ∑ ψ : H →* ℂ, OduGeneral.fourier (fun h ↦ (w h : ℂ)) ψ * (nH ψ : ℂ)).re := by
        simp only [hArtin, map_natCast]

/-- Identity (I), proved: the residues of all classes sum to zero, given that the trivial
character's combination of orders (the order of ζ at ρ) vanishes. -/
theorem sum_residueDensity (χ : I → G → ℂ) (n : I → ℕ)
    (hζ : ∑ i, innerG (χ i) 1 * (n i : ℂ) = 0) :
    ∑ x, residueDensity χ n x = 0 := by
  have e : ∑ x, (-((Fintype.card G : ℂ))⁻¹ * ∑ i, (starRingEnd ℂ) (χ i x) * (n i : ℂ)) =
      -(starRingEnd ℂ) (∑ i, innerG (χ i) 1 * (n i : ℂ)) := by
    rw [← mul_sum, sum_comm]
    simp only [innerG, Pi.one_apply, map_one, mul_one, map_sum, map_mul, map_inv₀, map_natCast,
      neg_mul, mul_sum, sum_mul]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    ring
  have e2 : ∑ x, residueDensity χ n x =
      (∑ x, (-((Fintype.card G : ℂ))⁻¹ * ∑ i, (starRingEnd ℂ) (χ i x) * (n i : ℂ))).re := by
    rw [re_sum]; rfl
  rw [e2, e, hζ]
  simp

end Group

/-! ### The Odù statements with R given by OpenAI's formula -/
section Final
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable {H : Type*} [CommGroup H] [Fintype H] [DecidableEq H] {ι : H →* G}
variable {I : Type*} [Fintype I]

/-- The balance and the class, for residues given by OpenAI's formula (3.6). -/
theorem artin_excess (hι : Function.Injective ι) (χ : I → G → ℂ)
    (hχ : ∀ i (g y : G), χ i (y * g * y⁻¹) = χ i g) (n : I → ℕ) (nH : (H →* ℂ) → ℕ)
    (hζ : ∑ i, innerG (χ i) 1 * (n i : ℂ) = 0)
    (hArtin : ∀ ψ : H →* ℂ, ∑ i, innerG (χ i) (indChar ι ψ) * (n i : ℂ) = (nH ψ : ℂ))
    (A : Finset H) (hμ : 0 < spectralMass univ A nH) :
    ∑ x, compWeight ι A x * residueDensity χ n x = spectralMass univ A nH ∧
      ∃ x, x ≠ 1 ∧ 0 < compWeight ι A x ∧ 0 < residueDensity χ n x := by
  refine general_excess hι A univ nH _ (sum_residueDensity χ n hζ) ?_ hμ
  rw [sum_ind_mul_residueDensity ι χ hχ n nH hArtin, re_residue_form]
  simp only [ofReal_natCast, fourier_diffWeight, ofReal_re, spectralMass]
  ring

/-- The Odù in every Galois group, with R given by OpenAI's formula. -/
theorem artin_odu_excess [IsCyclic H] (hι : Function.Injective ι) (k : ℕ) (hk : 1 ≤ k)
    (hcard : Fintype.card H = 2 ^ k) {ε : H} (hε : ε * ε = 1) (hε1 : ε ≠ 1)
    {A : Finset H} (hA : IsOdu ε A) (h1 : 1 ∈ A) (χ : I → G → ℂ)
    (hχ : ∀ i (g y : G), χ i (y * g * y⁻¹) = χ i g) (n : I → ℕ) (nH : (H →* ℂ) → ℕ)
    (hζ : ∑ i, innerG (χ i) 1 * (n i : ℂ) = 0)
    (hArtin : ∀ ψ : H →* ℂ, ∑ i, innerG (χ i) (indChar ι ψ) * (n i : ℂ) = (nH ψ : ℂ))
    (hodd : ∃ ψ : H →* ℂ, nH ψ ≠ 0 ∧ ψ ε = -1) :
    0 < spectralMass univ A nH ∧
      ∃ x, x ≠ 1 ∧ 0 < compWeight ι A x ∧ 0 < residueDensity χ n x := by
  obtain ⟨ψ, hn, hψ⟩ := hodd
  refine general_odu_excess hι k hk hcard hε hε1 hA h1 univ nH ⟨ψ, mem_univ _, hn, hψ⟩ _
    (sum_residueDensity χ n hζ) ?_
  rw [sum_ind_mul_residueDensity ι χ hχ n nH hArtin, re_residue_form]
  simp only [ofReal_natCast, fourier_diffWeight, ofReal_re, spectralMass]
  ring

/-- Where the excess lies, with R given by OpenAI's formula: for a symmetric Odù S, some x with
positive residue has a conjugate outside ι(S). -/
theorem artin_symOdu_outside (hι : Function.Injective ι) {ε : H} (hε : ε * ε = 1)
    {S : Finset H} (hS : IsSymOdu ε S) (χ : I → G → ℂ)
    (hχ : ∀ i (g y : G), χ i (y * g * y⁻¹) = χ i g) (n : I → ℕ) (nH : (H →* ℂ) → ℕ)
    (hζ : ∑ i, innerG (χ i) 1 * (n i : ℂ) = 0)
    (hArtin : ∀ ψ : H →* ℂ, ∑ i, innerG (χ i) (indChar ι ψ) * (n i : ℂ) = (nH ψ : ℂ))
    (hodd : ∃ ψ : H →* ℂ, nH ψ ≠ 0 ∧ ψ ε = -1) :
    ∃ x, 0 < residueDensity χ n x ∧ ∃ y : G, ∀ h ∈ S, ι h ≠ y⁻¹ * x * y := by
  obtain ⟨ψ, hn, hψ⟩ := hodd
  refine general_symOdu_outside hι hε hS univ nH ⟨ψ, mem_univ _, hn, hψ⟩ _
    (sum_residueDensity χ n hζ) ?_
  rw [sum_ind_mul_residueDensity ι χ hχ n nH hArtin, re_residue_form]
  have hf : (fun h ↦ (((if h ∈ S then (1 : ℝ) else 0 : ℝ)) : ℂ)) =
      fun h ↦ if h ∈ S then (1 : ℂ) else 0 := by
    funext h; split_ifs <;> simp
  rw [hf]
  simp only [fourier_indicator]

end Final

/-! ### With the characters of actual representations -/
section Rep
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
variable {H : Type*} [CommGroup H] [Fintype H] [DecidableEq H] {ι : H →* G}
variable {I : Type*} [Fintype I]

/-- Characters of representations are class functions (Mathlib's `FDRep.char_conj`). -/
lemma fdrep_class (V : I → FDRep ℂ G) (i : I) (g y : G) :
    (V i).character (y * g * y⁻¹) = (V i).character g :=
  FDRep.char_conj (V i) g y

/-- The Odù in every Galois group, for the characters χ_i of representations V_i of G (the
irreducible representations, in the application). Only the two L-function statements remain as
hypotheses. -/
theorem rep_odu_excess [IsCyclic H] (hι : Function.Injective ι) (k : ℕ) (hk : 1 ≤ k)
    (hcard : Fintype.card H = 2 ^ k) {ε : H} (hε : ε * ε = 1) (hε1 : ε ≠ 1)
    {A : Finset H} (hA : IsOdu ε A) (h1 : 1 ∈ A) (V : I → FDRep ℂ G)
    (n : I → ℕ) (nH : (H →* ℂ) → ℕ)
    (hζ : ∑ i, innerG (V i).character 1 * (n i : ℂ) = 0)
    (hArtin : ∀ ψ : H →* ℂ,
      ∑ i, innerG (V i).character (indChar ι ψ) * (n i : ℂ) = (nH ψ : ℂ))
    (hodd : ∃ ψ : H →* ℂ, nH ψ ≠ 0 ∧ ψ ε = -1) :
    0 < spectralMass univ A nH ∧ ∃ x, x ≠ 1 ∧ 0 < compWeight ι A x ∧
      0 < residueDensity (fun i ↦ (V i).character) n x :=
  artin_odu_excess hι k hk hcard hε hε1 hA h1 _ (fdrep_class V) n nH hζ hArtin hodd

theorem rep_symOdu_outside (hι : Function.Injective ι) {ε : H} (hε : ε * ε = 1)
    {S : Finset H} (hS : IsSymOdu ε S) (V : I → FDRep ℂ G) (n : I → ℕ) (nH : (H →* ℂ) → ℕ)
    (hζ : ∑ i, innerG (V i).character 1 * (n i : ℂ) = 0)
    (hArtin : ∀ ψ : H →* ℂ,
      ∑ i, innerG (V i).character (indChar ι ψ) * (n i : ℂ) = (nH ψ : ℂ))
    (hodd : ∃ ψ : H →* ℂ, nH ψ ≠ 0 ∧ ψ ε = -1) :
    ∃ x, 0 < residueDensity (fun i ↦ (V i).character) n x ∧
      ∃ y : G, ∀ h ∈ S, ι h ≠ y⁻¹ * x * y :=
  artin_symOdu_outside hι hε hS _ (fdrep_class V) n nH hζ hArtin hodd

end Rep

end OduArtin
