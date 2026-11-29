import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2.H1 := by
  rintro n p _ rfl
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have h : n - n % p = p * (n / p) := by
      have := Nat.div_add_mod n p
      omega
    rw [h, Nat.mul_div_right _ hp]
