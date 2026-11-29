import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R3_H2_R1_H1_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R1.H2.R3.H2.R1.H1.R1.H1

Credit: @DPS0340
-/

namespace W38P_Erdos396_R3H2R3H2R3H3R1H2R3H2R1H1R1H1

theorem sol : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R3_H2_R1_H1_R1.H1 := by
  intro p v j hp hj hcarry
  have hv_ne : v.centralBinom ≠ 0 := (Nat.centralBinom_pos v).ne'
  rw [hp.dvd_iff_one_le_factorization hv_ne, Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' (b := max (j + 1) (Nat.log p (v + v) + 1)) hp (by omega)]
  refine Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj, by omega⟩, ?_⟩⟩
  have hmod : v % p ^ j + v % p ^ j = 2 * (v % p ^ j) := by omega
  omega

end W38P_Erdos396_R3H2R3H2R3H3R1H2R3H2R1H1R1H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R3_H2_R1_H1_R1.H1 :=
  W38P_Erdos396_R3H2R3H2R3H3R1H2R3H2R1H1R1H1.sol
