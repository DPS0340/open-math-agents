import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R3.H2 := by
  intro p a n hp hn h
  have hsub : Finset.Icc 1 a ⊆ (Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hdvj : p ^ j ∣ n + 1 := dvd_trans (pow_dvd_pow p hj.2) h
    have hpj_le : p ^ j ≤ n + 1 := Nat.le_of_dvd (by omega) hdvj
    have hpj_ge2 : 2 ≤ p ^ j := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    have hjlog : j ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt (by omega)
    obtain ⟨q, hq⟩ := hdvj
    have hqpos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hqp
      · omega
      · exact hqp
    have hn_eq : n = (p ^ j - 1) + p ^ j * (q - 1) := by
      have : p ^ j * q = p ^ j + p ^ j * (q - 1) := by
        conv_lhs => rw [show q = 1 + (q - 1) by omega]
        ring
      omega
    have hmod : n % p ^ j = p ^ j - 1 := by
      rw [hn_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj.1, hjlog⟩, by omega⟩
  have hcard : (Finset.Icc 1 a).card = a := by simp
  rw [← hcard]
  exact Finset.card_le_card hsub
