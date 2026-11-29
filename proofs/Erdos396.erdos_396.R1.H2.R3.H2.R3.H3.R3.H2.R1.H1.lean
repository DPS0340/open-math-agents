import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H2_R1.H1 := by
  intro p n hp
  have hfac : (Nat.centralBinom n).factorization p =
      ((Finset.Ico 1 (Nat.log p (n + n) + 1)).filter fun i => p ^ i ≤ n % p ^ i + n % p ^ i).card := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    exact Nat.factorization_choose' hp (Nat.lt_succ_self _)
  have hset : Finset.Ico 1 (Nat.log p (n + n) + 1) = Finset.Icc 1 (Nat.log p (2 * n)) := by
    rw [← two_mul]
    ext j
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hfac, hset, Finset.card_filter]
  apply Finset.sum_le_sum
  intro j _
  split_ifs with hc
  · have hq : 0 < p ^ j := pow_pos hp.pos j
    have hdm := Nat.div_add_mod n (p ^ j)
    have hmul : (2 * (n / p ^ j) + 1) * p ^ j ≤ 2 * n := by nlinarith
    have hdiv := (Nat.le_div_iff_mul_le hq).mpr hmul
    omega
  · exact Nat.zero_le _
