import New.OduCertFree

/-! A symmetric Odù exists: {1, 3, 5, 9, 10, 11, 13, 15} modulo 17. So the certificate-free
single-Odù theorem `Odu816.entireL_ne_zero_of_symOdu` is not vacuous. -/

namespace Odu816

/-- The Odù {1, 3, 5, 9, 10, 11, 13, 15}. -/
def symExample : Finset (ZMod 17)ˣ :=
  Finset.univ.filter fun t ↦ (t : ZMod 17).val ∈ ({1, 3, 5, 9, 10, 11, 13, 15} : Finset ℕ)

lemma isSymOdu_symExample : IsSymOdu symExample := by
  unfold IsSymOdu IsOdu symExample
  decide

theorem exists_isSymOdu : ∃ A, IsSymOdu A := ⟨_, isSymOdu_symExample⟩

end Odu816
