import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro p n a hp h
  have hm : n % p ^ a ≤ n := Nat.mod_le n (p ^ a)
  exact Nat.le_log_of_pow_le hp (by omega)
