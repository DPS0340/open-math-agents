import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R3.H1

Credit: @DPS0340
-/

namespace W14P_R2H2R2H2R2H2R1H2R3H1

theorem sol : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3.H1 := by
  intro p m hp hdvd
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul] at hdvd
  have hpos : 0 < (Nat.choose (m + m) m).factorization p :=
    Nat.Prime.factorization_pos_of_dvd hp (Nat.choose_pos (by omega)).ne' hdvd
  rw [Nat.factorization_choose' (b := 2 * m + 1) hp (by have := Nat.log_le_self p (m + m); omega)] at hpos
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  obtain ⟨hjIco, hcarry⟩ := Finset.mem_filter.mp hj
  exact ⟨j, (Finset.mem_Ico.mp hjIco).1, by omega⟩

end W14P_R2H2R2H2R2H2R1H2R3H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3.H1 :=
  W14P_R2H2R2H2R2H2R1H2R3H1.sol
