import New.OduArtin

/-! The hypotheses of `OduArtin` are consistent.

A theorem whose hypotheses can never hold together is true and empty, as everything is true in a
ring where 0 = 1. This file exhibits one set of data that satisfies every hypothesis of
`OduArtin.artin_odu_excess` at once, including the strict one (an odd character with a zero), and
applies the theorem to it. The model is the smallest case: G = H the cyclic group of order 2
(k = 1), ι the identity, ε the generator, the Odù A = {1}, one class function χ (the sign
character) carrying one zero, and the H-level orders n_ψ = 1 on the odd character and 0 on the
trivial one. Both L-function statements, `hζ` and `hArtin`, are verified by computation here, not
assumed. The non-abelian example of the paper (the Galois group of x¹⁶ − 2) is a second model,
checked numerically. -/

open Complex Finset OduGeneral OduArtin

namespace OduModel

abbrev C2 := Multiplicative (ZMod 2)

/-- The generator ε. -/
def eps : C2 := Multiplicative.ofAdd 1

lemma eps_ne_one : eps ≠ 1 := by
  intro h
  have h2 := congrArg Multiplicative.toAdd h
  simp [eps] at h2

lemma eps_mul_eps : eps * eps = 1 := by
  rw [eps, ← ofAdd_add, show (1 + 1 : ZMod 2) = 0 from rfl, ofAdd_zero]

lemma C2_cases (x : C2) : x = 1 ∨ x = eps := by
  have hx : x = Multiplicative.ofAdd (Multiplicative.toAdd x) := rfl
  generalize Multiplicative.toAdd x = a at hx
  subst hx
  have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  rcases ha with rfl | rfl
  · left; rfl
  · right; rfl

lemma univ_C2 : (univ : Finset C2) = {1, eps} := by
  ext x
  simp only [mem_univ, mem_insert, mem_singleton, true_iff]
  exact C2_cases x

lemma sum_C2 (f : C2 → ℂ) : ∑ x, f x = f 1 + f eps := by
  rw [univ_C2, sum_pair (Ne.symm eps_ne_one)]

lemma card_C2 : Fintype.card C2 = 2 ^ 1 := rfl

/-- The sign character as a class function. -/
noncomputable def sgn (x : C2) : ℂ := if x = 1 then 1 else -1

/-- The sign character as a homomorphism (the odd character of H). -/
noncomputable def sgnHom : C2 →* ℂ where
  toFun := sgn
  map_one' := by simp [sgn]
  map_mul' a b := by
    rcases C2_cases a with rfl | rfl <;> rcases C2_cases b with rfl | rfl <;>
      simp [sgn, eps_mul_eps, eps_ne_one]

lemma sgnHom_apply (x : C2) : sgnHom x = sgn x := rfl

/-- For an abelian group mapped to itself by the identity, induction does nothing. -/
lemma indChar_id (ψ : C2 →* ℂ) (x : C2) : indChar (MonoidHom.id C2) ψ x = ψ x := by
  have hconj : ∀ y : C2, y⁻¹ * x * y = x := fun y ↦ by
    rw [mul_comm y⁻¹ x, mul_assoc, inv_mul_cancel, mul_one]
  simp only [indChar, MonoidHom.id_apply, hconj, sum_ite_eq', mem_univ, ite_true, sum_const,
    card_univ, nsmul_eq_mul]
  have : (Fintype.card C2 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp

/-- The H-level orders: one zero, on the odd character. -/
noncomputable def nH (ψ : C2 →* ℂ) : ℕ := if ψ eps = -1 then 1 else 0

lemma inner_sgn (ψ : C2 →* ℂ) :
    innerG sgn (indChar (MonoidHom.id C2) ψ) = (nH ψ : ℂ) := by
  have h2 : (Fintype.card C2 : ℂ) = 2 := by norm_num [card_C2]
  simp only [innerG, indChar_id, sum_C2, h2, sgn, map_one, ite_true, if_neg eps_ne_one]
  rcases char_eps_cases eps_mul_eps ψ with h | h
  · rw [h, nH, h, if_neg (by norm_num)]; simp
  · rw [h, nH, h, if_pos rfl]; simp; norm_num

lemma inner_sgn_one : innerG sgn (1 : C2 → ℂ) = 0 := by
  simp only [innerG, sum_C2, sgn, Pi.one_apply, map_one, ite_true, if_neg eps_ne_one]
  ring

/-- Every hypothesis of `artin_odu_excess` holds for this data. -/
theorem hypotheses_hold :
    Function.Injective (MonoidHom.id C2) ∧ Fintype.card C2 = 2 ^ 1 ∧ eps * eps = 1 ∧ eps ≠ 1 ∧
      IsOdu eps ({1} : Finset C2) ∧ (1 : C2) ∈ ({1} : Finset C2) ∧
      (∀ (i : Unit) (g y : C2), sgn (y * g * y⁻¹) = sgn g) ∧
      (∑ _i : Unit, innerG sgn 1 * ((1 : ℕ) : ℂ) = 0) ∧
      (∀ ψ : C2 →* ℂ, ∑ _i : Unit,
        innerG sgn (indChar (MonoidHom.id C2) ψ) * ((1 : ℕ) : ℂ) = (nH ψ : ℂ)) ∧
      (∃ ψ : C2 →* ℂ, nH ψ ≠ 0 ∧ ψ eps = -1) := by
  refine ⟨fun a b h ↦ h, card_C2, eps_mul_eps, eps_ne_one, ?_, mem_singleton_self _,
    ?_, ?_, ?_, ?_⟩
  · intro h
    rcases C2_cases h with rfl | rfl <;> simp [eps_mul_eps, eps_ne_one]
  · intro _ g y
    rw [mul_comm y g, mul_assoc, mul_inv_cancel, mul_one]
  · simp [inner_sgn_one]
  · intro ψ; simp [inner_sgn]
  · have h : sgnHom eps = -1 := by rw [sgnHom_apply]; simp [sgn, eps_ne_one]
    refine ⟨sgnHom, ?_, h⟩
    simp [nH, h]

/-- The theorem applied to the model: its conclusion is reached, so it is not vacuous. -/
theorem model_excess :
    0 < spectralMass univ ({1} : Finset C2) nH ∧
      ∃ x : C2, x ≠ 1 ∧ 0 < compWeight (MonoidHom.id C2) ({1} : Finset C2) x ∧
        0 < residueDensity (fun _ : Unit ↦ sgn) (fun _ ↦ 1) x := by
  obtain ⟨hι, hcard, hε, hε1, hA, h1, hχ, hζ, hArtin, hodd⟩ := hypotheses_hold
  exact artin_odu_excess hι 1 le_rfl hcard hε hε1 hA h1 (fun _ ↦ sgn) hχ (fun _ ↦ 1) nH hζ
    hArtin hodd

end OduModel
