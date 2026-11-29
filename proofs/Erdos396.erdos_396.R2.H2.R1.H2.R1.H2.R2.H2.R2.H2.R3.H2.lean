import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R3
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R2.H2.R2.H2.R3.H2

Credit: @DPS0340
-/

namespace W79P_Erdos396_R2H2R1H2R1H2R2H2R2H2R3H2

private lemma carry_to_digit (p m : ℕ) (hp : 0 < p) :
    ∀ j : ℕ, p ^ j ≤ 2 * (m % p ^ j) → ∃ r : ℕ, p ≤ 2 * (m / p ^ r % p)
  | 0, h => by simp [Nat.mod_one] at h
  | k + 1, h => by
    set d := m / p ^ k % p
    by_cases hd : p ≤ 2 * d
    · exact ⟨k, hd⟩
    · apply carry_to_digit p m hp k
      have hrem_split : m % p ^ (k + 1) = p ^ k * d + m % p ^ k := by
        have h1 : m = p ^ (k + 1) * (m / p ^ (k + 1)) + m % p ^ (k + 1) := (Nat.div_add_mod m (p ^ (k + 1))).symm
        have h2 : m / p ^ k = p * (m / p ^ (k + 1)) + m % p ^ (k + 1) / p ^ k := by
          conv_lhs => rw [h1, pow_succ, mul_assoc, mul_comm (p ^ k) p, ← mul_assoc, mul_assoc (p ^ k)]
          rw [Nat.mul_add_div (pow_pos hp k), pow_succ']
        have hd_eq : d = m % p ^ (k + 1) / p ^ k := by
          dsimp only [d]
          rw [h2, Nat.mul_add_mod]
          refine Nat.mod_eq_of_lt ?_
          rw [Nat.div_lt_iff_lt_mul (pow_pos hp k), mul_comm, ← pow_succ]
          exact Nat.mod_lt m (pow_pos hp (k + 1))
        have hmod_eq : m % p ^ (k + 1) % p ^ k = m % p ^ k :=
          Nat.mod_mod_of_dvd m (pow_dvd_pow p (Nat.le_succ k))
        rw [hd_eq, ← hmod_eq, Nat.div_add_mod]
      have h2d : 2 * d + 1 ≤ p := by omega
      have hmul : (2 * d + 1) * p ^ k ≤ p * p ^ k := Nat.mul_le_mul_right (p ^ k) h2d
      rw [hrem_split, pow_succ'] at h
      linarith

private lemma carry_to_digit_aux : ∀ p m j : ℕ, p ^ j ≤ 2 * (m % p ^ j) → ∃ r : ℕ, p ≤ 2 * (m / p ^ r % p) := by
  intro p m j h
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact ⟨0, by simp⟩
  · exact carry_to_digit p m hp j h

theorem sol : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R3.H2 := by
  rintro p c _ ⟨j, _, hj⟩
  exact carry_to_digit_aux p c j hj

end W79P_Erdos396_R2H2R1H2R1H2R2H2R2H2R3H2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R3.H2 :=
  W79P_Erdos396_R2H2R1H2R1H2R2H2R2H2R3H2.sol
