import Main
import New.Selection816
import New.OduRotation
import New.OduExcess
import New.OduGeneral
import New.OduArtin
import New.OduModel

#print axioms riemannHypothesis
#print axioms riemannZeta_eq_zero_re
#print axioms LFunction_ne_zero_of_half_lt_re
#print axioms LFunction_eq_zero_re
#print axioms LFunction_eq_zero_re_of_isPrimitive

-- the selection modulus Q = 816 separated from N₀ = 314160 (branch odu-selection)
#print axioms New.entireL_ne_zero_816
#print axioms eventually_primeError_le_rpow

-- an Odù as the selector at modulus 816 (real-segment certificate as an explicit hypothesis)
#print axioms Odu816.weighted_relation
#print axioms Odu816.entireL_ne_zero_of_odu

-- without the certificate: an Odù with its partner, and a single symmetric Odù
#print axioms Odu816.entireL_ne_zero_of_odu_pair
#print axioms Odu816.entireL_ne_zero_of_symOdu
#print axioms Odu816.exists_isSymOdu

-- one Odù alone, through the Galois trace (with the certificate)
#print axioms Odu816.entireL_ne_zero_of_odu_trace

-- one Odù and its own rotations, no certificate
#print axioms Odu816.entireL_ne_zero_of_odu_rotations

-- where the excess of primes must lie (residue algebra of the explicit formula)
#print axioms OduExcess.residue_diffWeight
#print axioms OduExcess.residue_compWeight
#print axioms OduExcess.spectralMass_pos
#print axioms Odu816.odu_excess
#print axioms OduExcess.exists_class_excess
#print axioms Odu816.odu_excess_class
#print axioms OduExcess.exists_class_outside
#print axioms Odu816.symOdu_excess_outside

-- the Odù in every Galois group
#print axioms OduGeneral.residue_diffWeight
#print axioms OduGeneral.re_coeff_nonneg_sym
#print axioms OduGeneral.coeff_ne_zero_of_counts
#print axioms OduGeneral.injective_of_odd_cyclic
#print axioms OduGeneral.general_excess
#print axioms OduGeneral.general_odu_excess
#print axioms OduGeneral.general_symOdu_outside

-- the two identities, proved from OpenAI's residue formula
#print axioms OduArtin.fourier_inversion
#print axioms OduArtin.frobenius
#print axioms OduArtin.sum_ind_mul_residueDensity
#print axioms OduArtin.sum_residueDensity
#print axioms OduArtin.artin_excess
#print axioms OduArtin.rep_odu_excess
#print axioms OduArtin.rep_symOdu_outside

-- the hypotheses are consistent
#print axioms OduModel.hypotheses_hold
#print axioms OduModel.model_excess
