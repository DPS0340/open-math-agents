import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1
import Mathlib

-- Credit: @DPS0340

namespace ProofSnipe396FirstCarry

private lemma mod_pow_succ_decomp (n p m : ℕ) (hp : 0 < p) :
    n % (p ^ m * p) = n % p ^ m + p ^ m * ((n / p ^ m) % p) := by
  have hpm : 0 < p ^ m := pow_pos hp m
  set q := n / p ^ m
  set r0 := n % p ^ m
  set d := q % p
  set q' := q / p
  have hr0 : r0 < p ^ m := Nat.mod_lt n hpm
  have hd : d < p := Nat.mod_lt q hp
  have hd1 : d + 1 ≤ p := Nat.succ_le_of_lt hd
  have hlt : r0 + p ^ m * d < p ^ m * p := by
    calc r0 + p ^ m * d < p ^ m + p ^ m * d := Nat.add_lt_add_right hr0 _
    _ = p ^ m * (d + 1) := by ring
    _ ≤ p ^ m * p := Nat.mul_le_mul_left (p ^ m) hd1
  have hq : p * q' + d = q := Nat.div_add_mod q p
  have hn : p ^ m * q + r0 = n := Nat.div_add_mod n (p ^ m)
  have heq : n = (r0 + p ^ m * d) + (p ^ m * p) * q' := by
    calc n = p ^ m * q + r0 := hn.symm
    _ = p ^ m * (p * q' + d) + r0 := by rw [hq]
    _ = (r0 + p ^ m * d) + (p ^ m * p) * q' := by ring
  conv_lhs => rw [heq]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private lemma carry_digit_aux (p n : ℕ) (hp : p.Prime) :
    ∀ j : ℕ, 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) →
      (p ≤ 2 * (n % p) ∨ ∃ r : ℕ, 1 ≤ r ∧ p ≤ 2 * ((n / p ^ r) % p)) := by
  intro j
  induction j with
  | zero => intro hj; omega
  | succ m ih =>
    intro _ hj
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · left
      simpa using hj
    · by_cases hprev : p ^ m ≤ 2 * (n % p ^ m)
      · exact ih hm hprev
      · right
        refine ⟨m, hm, ?_⟩
        by_contra hlt
        push_neg at hprev hlt
        have hdecomp : n % p ^ (m + 1) = n % p ^ m + p ^ m * ((n / p ^ m) % p) := by
          rw [pow_succ]
          exact mod_pow_succ_decomp n p m hp.pos
        have hd1 : 2 * ((n / p ^ m) % p) + 1 ≤ p := Nat.succ_le_of_lt hlt
        have hr1 : 2 * (n % p ^ m) + 1 ≤ p ^ m := Nat.succ_le_of_lt hprev
        have hbound : 2 * (n % p ^ (m + 1)) + 1 ≤ p ^ (m + 1) := by
          rw [hdecomp, pow_succ]
          calc 2 * (n % p ^ m + p ^ m * ((n / p ^ m) % p)) + 1
              = (2 * (n % p ^ m) + 1) + p ^ m * (2 * ((n / p ^ m) % p)) := by ring
          _ ≤ p ^ m + p ^ m * (2 * ((n / p ^ m) % p)) := Nat.add_le_add_right hr1 _
          _ = p ^ m * (2 * ((n / p ^ m) % p) + 1) := by ring
          _ ≤ p ^ m * p := Nat.mul_le_mul_left (p ^ m) hd1
        omega

end ProofSnipe396FirstCarry

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro p n hp ⟨j, hj1, hj⟩
  exact ProofSnipe396FirstCarry.carry_digit_aux p n hp j hj1 hj
