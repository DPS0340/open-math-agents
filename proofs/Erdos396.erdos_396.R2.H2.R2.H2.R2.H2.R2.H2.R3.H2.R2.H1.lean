import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R3_H2_R2

/-!
# Proof of Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R3.H2.R2.H1

If `p ≤ 2 * (n % p)`, take `j = 1`.
If `1 ≤ j` and `p ^ j ≤ 2 * ((n / p) % p ^ j)`, take `j + 1`: writing
`n = p ^ (j + 1) * ((n / p) / p ^ j) + (p * ((n / p) % p ^ j) + n % p)` with remainder `< p ^ (j + 1)`
gives `n % p ^ (j + 1) = p * ((n / p) % p ^ j) + n % p`, hence `p ^ (j + 1) ≤ 2 * (n % p ^ (j + 1))`.
-/

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R3_H2_R2.H1 := by
  intro p n hp h
  rcases h with h0 | ⟨j, hj, hcarry⟩
  · exact ⟨1, le_rfl, by simpa only [pow_one] using h0⟩
  · refine ⟨j + 1, by omega, ?_⟩
    have hp_pos : 0 < p := by omega
    have hpj_pos : 0 < p ^ j := pow_pos hp_pos j
    have hdiv_n : p * (n / p) + n % p = n := Nat.div_add_mod n p
    have hrem_n : n % p < p := Nat.mod_lt n hp_pos
    have hdiv_q : p ^ j * ((n / p) / p ^ j) + (n / p) % p ^ j = n / p :=
      Nat.div_add_mod (n / p) (p ^ j)
    have hrem_q : (n / p) % p ^ j < p ^ j := Nat.mod_lt (n / p) hpj_pos
    have hdecomp : n = p * ((n / p) % p ^ j) + n % p + p ^ (j + 1) * ((n / p) / p ^ j) := by
      calc n = p * (n / p) + n % p := hdiv_n.symm
        _ = p * (p ^ j * ((n / p) / p ^ j) + (n / p) % p ^ j) + n % p := by rw [hdiv_q]
        _ = p * ((n / p) % p ^ j) + n % p + p ^ (j + 1) * ((n / p) / p ^ j) := by
            rw [pow_succ']; ring
    have hlt : p * ((n / p) % p ^ j) + n % p < p ^ (j + 1) := by
      have h1 : (n / p) % p ^ j + 1 ≤ p ^ j := hrem_q
      have h2 : p * ((n / p) % p ^ j + 1) ≤ p * p ^ j := Nat.mul_le_mul_left p h1
      rw [pow_succ']
      linarith
    have hmod : n % p ^ (j + 1) = p * ((n / p) % p ^ j) + n % p := by
      conv_lhs => rw [hdecomp]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [hmod, pow_succ']
    have hmul : p * p ^ j ≤ p * (2 * ((n / p) % p ^ j)) := Nat.mul_le_mul_left p hcarry
    have hcomm : p * (2 * ((n / p) % p ^ j)) = 2 * (p * ((n / p) % p ^ j)) := by ring
    rw [hcomm] at hmul
    omega
