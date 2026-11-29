import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R3_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R3_H2_R1.H1 := by
  intro S hS x hx y hy hxy
  have h1 := Nat.ordProj_mul_ordCompl_eq_self (1 + x) 2
  have h2 := Nat.ordProj_mul_ordCompl_eq_self (1 + y) 2
  rw [hS x (Finset.mem_coe.mp hx), mul_one] at h1
  rw [hS y (Finset.mem_coe.mp hy), mul_one] at h2
  change (1 + x).factorization 2 = (1 + y).factorization 2 at hxy
  have h3 : 1 + x = 1 + y := by rw [← h1, ← h2, hxy]
  omega
