import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3_H3_R3
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R2.H2.R1.H2.R3.H3.R3.H3.R3.H1

Credit: @DPS0340
-/

namespace W79P_Erdos396_R2H2R1H2R3H3R3H3R3H1

private lemma digits_two_mul_sum_eq (p : ℕ) (hp : 1 < p) :
    ∀ n : ℕ, (∀ r : ℕ, 2 * ((n / p ^ r) % p) < p) →
      (Nat.digits p (2 * n)).sum = 2 * (Nat.digits p n).sum := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hsmall
    by_cases hn0 : n = 0
    · subst hn0; simp
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    have h0 : 2 * (n % p) < p := by simpa using hsmall 0
    have h2n : 2 * n = p * (2 * (n / p)) + 2 * (n % p) := by
      have := Nat.div_add_mod n p; linarith
    have hmod : (2 * n) % p = 2 * (n % p) := by
      rw [h2n, Nat.mul_add_mod, Nat.mod_eq_of_lt h0]
    have hdiv : (2 * n) / p = 2 * (n / p) := by
      rw [h2n, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h0, add_zero]
    have hsub : ∀ r : ℕ, 2 * (((n / p) / p ^ r) % p) < p := by
      intro r
      have h1 : (n / p) / p ^ r = n / p ^ (r + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ']
      rw [h1]
      exact hsmall (r + 1)
    have hlt : n / p < n := Nat.div_lt_self hnpos hp
    have hrec := ih (n / p) hlt hsub
    rw [Nat.digits_def' hp hnpos, Nat.digits_def' hp (by omega : 0 < 2 * n),
      List.sum_cons, List.sum_cons, hmod, hdiv, hrec]
    ring

theorem sol : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3_H3_R3.H1 := by
  intro p n hp hlt
  by_contra hno
  push Not at hno
  have heq := digits_two_mul_sum_eq p hp.one_lt n hno
  omega

end W79P_Erdos396_R2H2R1H2R3H3R3H3R3H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3_H3_R3.H1 :=
  W79P_Erdos396_R2H2R1H2R3H3R3H3R3H1.sol
