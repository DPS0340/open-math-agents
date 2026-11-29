import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R2

/-!
# Proof of Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R3.H2.R2.H2

Write `n = i + p * q` with `q = (n - i) / p`. Since `2 * i < p`, we have
`n / p = q` and `(2 * n) / p = 2 * q`. By Lucas's theorem,
`n.centralBinom = (2 * n).choose n ≡ ((2 * n) % p).choose (n % p) * (2 * q).choose q [MOD p]`,
and `p ∣ q.centralBinom = (2 * q).choose q` implies `p ∣ n.centralBinom`.
-/

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R2.H2 := by
  intro p n i hp h2i hin hdvd hcb
  haveI : Fact p.Prime := ⟨hp⟩
  have hp_pos : 0 < p := hp.pos
  obtain ⟨q, hq⟩ := hdvd
  have hq_eq : (n - i) / p = q := by
    rw [hq, Nat.mul_div_cancel_left _ hp_pos]
  rw [hq_eq, Nat.centralBinom_eq_two_mul_choose] at hcb
  have hn : n = i + p * q := by omega
  have hdiv_n : n / p = q := by
    rw [hn, Nat.add_mul_div_left _ _ hp_pos, Nat.div_eq_of_lt (by omega), zero_add]
  have h2n : 2 * n = 2 * i + p * (2 * q) := by
    have hmul : p * (2 * q) = 2 * (p * q) := by ring
    omega
  have hdiv_2n : (2 * n) / p = 2 * q := by
    rw [h2n, Nat.add_mul_div_left _ _ hp_pos, Nat.div_eq_of_lt h2i, zero_add]
  have hlucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := 2 * n) (k := n)
  rw [hdiv_2n, hdiv_n] at hlucas
  have hdvd_rhs : p ∣ ((2 * n) % p).choose (n % p) * (2 * q).choose q :=
    dvd_mul_of_dvd_right hcb _
  rw [Nat.centralBinom_eq_two_mul_choose]
  exact (Nat.ModEq.dvd_iff hlucas dvd_rfl).mpr hdvd_rhs
