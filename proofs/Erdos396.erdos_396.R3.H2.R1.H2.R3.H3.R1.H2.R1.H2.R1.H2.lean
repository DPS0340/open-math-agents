import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1.H2 := by
  intro n k p hkn hnp
  refine Finset.sum_eq_zero (fun i hi => ?_)
  have hik : i < k + 1 := Finset.mem_range.mp hi
  have hpos : 0 < n - i := by omega
  have hlt : n - i < p := by omega
  exact padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt hpos hlt)
