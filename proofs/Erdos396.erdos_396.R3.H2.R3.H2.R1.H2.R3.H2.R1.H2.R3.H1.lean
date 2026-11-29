import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R1_H2_R3
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R3.H2.R1.H2.R3.H1

Credit: @DPS0340
-/

namespace W78P_Erdos396_R3H2R3H2R1H2R3H2R1H2R3H1

open scoped BigOperators

theorem sol : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R1_H2_R3.H1 := by
  intro n k p hp hkn
  rw [Nat.descFactorial_eq_prod_range]
  have hne : ∀ i ∈ Finset.range (k + 1), n - i ≠ 0 := fun i hi => by
    have := Finset.mem_range.mp hi; omega
  rw [Nat.factorization_prod hne, Finsupp.finset_sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Nat.factorization_def (n - i) hp

end W78P_Erdos396_R3H2R3H2R1H2R3H2R1H2R3H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R1_H2_R3.H1 :=
  W78P_Erdos396_R3H2R3H2R1H2R3H2R1H2R3H1.sol
