import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3_H2_R2.H1 := by
  intro m D hD
  refine Nat.coprime_of_dvd (fun p hp hpm hpf => ?_)
  have hpD : p ≤ D := hp.dvd_factorial.mp hpf
  have hmin : m.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpm
  omega
