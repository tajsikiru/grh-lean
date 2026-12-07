import New.OduCertFree

/-! A symmetric Odù exists: {1, 3, 5, 9, 10, 11, 13, 15} modulo 17. So the certificate-free
single-Odù theorem `Odu816.entireL_ne_zero_of_symOdu` is not vacuous. -/

namespace Odu816

/-- The residues {1, 3, 5, 9, 10, 11, 13, 15} modulo 17. -/
open Calc in
def symB : Finset (ZMod 17) := {1, 3, 5, 9, 10, 11, 13, 15}

open Calc in
lemma symB_odu : ∀ x : ZMod 17, x ≠ 0 → (x ∈ symB ↔ -x ∉ symB) := by decide

open Calc in
lemma symB_sym : ∀ x y : ZMod 17, x ∈ symB → x ≠ 1 → x * y = 1 → -y ∈ symB := by decide

/-- The Odù {1, 3, 5, 9, 10, 11, 13, 15}, as a set of units. -/
noncomputable def symExample : Finset (ZMod 17)ˣ :=
  Finset.univ.filter fun t ↦ (t : ZMod 17) ∈ symB

lemma isSymOdu_symExample : IsSymOdu symExample := by
  refine ⟨fun t ↦ ?_, ?_, fun t ht h1 ↦ ?_⟩
  · simp only [symExample, Finset.mem_filter, Finset.mem_univ, true_and, Units.val_neg]
    haveI : Fact (1 < 17) := ⟨by norm_num⟩
    exact symB_odu _ t.ne_zero
  · simp [symExample, symB]
  · simp only [symExample, Finset.mem_filter, Finset.mem_univ, true_and, Units.val_neg] at ht ⊢
    exact symB_sym _ _ ht (by rwa [Ne, Units.val_eq_one]) (Units.mul_inv t)

theorem exists_isSymOdu : ∃ A, IsSymOdu A := ⟨_, isSymOdu_symExample⟩

end Odu816
