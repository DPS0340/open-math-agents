import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R2

/-!
# Proof of Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R3.H2.R2.H1

Write `n = i + p * q`. Since `p ≤ 2 * i < 2 * p`, we have `n % p = i` and
`(2 * n) % p = 2 * i - p < i = n % p`. By Lucas's theorem,
`n.centralBinom = (2 * n).choose n ≡ ((2 * n) % p).choose (n % p) * _ = 0 [MOD p]`,
so `p ∣ n.centralBinom`.
-/

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R2.H1 := by
  intro p n i hp hip hin hdvd h2i
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, hq⟩ := hdvd
  have hn : n = i + p * q := by omega
  have hmod_n : n % p = i := by
    rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hip]
  have h2n : 2 * n = (2 * i - p) + p * (2 * q + 1) := by
    have hmul : p * (2 * q + 1) = 2 * (p * q) + p := by ring
    omega
  have hmod_2n : (2 * n) % p = 2 * i - p := by
    rw [h2n, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hlucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := 2 * n) (k := n)
  have hzero : (2 * i - p).choose i = 0 := Nat.choose_eq_zero_of_lt (by omega)
  rw [hmod_2n, hmod_n, hzero, zero_mul] at hlucas
  rw [Nat.centralBinom_eq_two_mul_choose]
  exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hlucas)
