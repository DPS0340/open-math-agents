import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H1

Credit: @DPS0340
-/

namespace W23P_Erdos396_R1H2R1H2R3H2R1H2R1H2R1H1

private lemma digit_mem_digits (p : ℕ) (hp : 2 ≤ p) :
    ∀ (r x : ℕ), 0 < x / p ^ r → (x / p ^ r) % p ∈ p.digits x
  | 0, x, h => by
    simp only [pow_zero, Nat.div_one] at h ⊢
    rw [Nat.digits_def' (by omega) h]
    exact List.mem_cons_self
  | r + 1, x, h => by
    have hx : 0 < x := by
      by_contra h0; have h0' : x = 0 := Nat.eq_zero_of_not_pos h0; simp [h0'] at h
    rw [Nat.digits_def' (by omega) hx]
    refine List.mem_cons_of_mem _ ?_
    have h' : 0 < (x / p) / p ^ r := by rwa [Nat.div_div_eq_div_mul, ← pow_succ']
    simpa [Nat.div_div_eq_div_mul, pow_succ'] using digit_mem_digits p hp r (x / p) h'

theorem sol : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro p x r hp hle
  have hpos : 0 < x / p ^ r % p := by omega
  have hdiv : 0 < x / p ^ r := Nat.pos_of_ne_zero fun h => by simp [h] at hpos
  exact ⟨(x / p ^ r) % p, digit_mem_digits p hp r x hdiv, hle⟩

end W23P_Erdos396_R1H2R1H2R3H2R1H2R1H2R1H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1.H1 :=
  W23P_Erdos396_R1H2R1H2R3H2R1H2R1H2R1H1.sol
