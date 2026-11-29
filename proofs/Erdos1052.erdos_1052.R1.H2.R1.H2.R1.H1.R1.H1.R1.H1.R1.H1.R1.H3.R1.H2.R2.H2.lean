import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R2.H2 := by
  intro e he
  set m := e / 8
  have hdecomp : e = 4 * (2 * m + 1) := by
    have hdm := Nat.div_add_mod e 8
    change 8 * m + e % 8 = e at hdm
    omega
  rw [hdecomp, pow_mul]
  have h1 := Odd.nat_add_dvd_pow_add_pow (4365089 ^ 4) 1 ⟨m, rfl⟩
  rw [one_pow] at h1
  exact h1
