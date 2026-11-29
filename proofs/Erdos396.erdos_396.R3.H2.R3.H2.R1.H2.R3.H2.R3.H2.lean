import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R3.H2 := by
  intro p a n hp h
  exact (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp
    (dvd_trans h (Nat.succ_dvd_centralBinom n))
