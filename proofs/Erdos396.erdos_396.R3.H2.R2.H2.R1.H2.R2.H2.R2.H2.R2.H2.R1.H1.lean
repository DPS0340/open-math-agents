import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2_H2_R2_H2_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R2.H2.R2.H2.R2.H2.R1.H1

Credit: @DPS0340
-/

namespace W67P_Erdos396_R3H2R2H2R1H2R2H2R2H2R2H2R1H1

open scoped BigOperators

theorem sol : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2_H2_R2_H2_R1.H1 := by
  intro p m hp
  haveI : Fact p.Prime := ⟨hp⟩
  have hlog2m : Nat.log p (2 * m) < 2 * m + 1 := Nat.lt_succ_of_le (Nat.log_le_self p (2 * m))
  have hlogm : Nat.log p m < 2 * m + 1 := lt_of_le_of_lt (Nat.log_le_self p m) (by omega)
  have hcb_eq : m.centralBinom * m.factorial * m.factorial = (2 * m).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rw [show 2 * m - m = m by omega] at h
    exact h
  have hfac_eq : m.centralBinom.factorization p + 2 * m.factorial.factorization p = (2 * m).factorial.factorization p := by
    have h1 := congrArg (fun x => x.factorization p) hcb_eq
    have hne1 : m.centralBinom ≠ 0 := (Nat.centralBinom_pos m).ne'
    have hne2 : m.factorial ≠ 0 := Nat.factorial_ne_zero m
    simp only [Nat.factorization_mul (mul_ne_zero hne1 hne2) hne2, Nat.factorization_mul hne1 hne2, Finsupp.coe_add, Pi.add_apply] at h1
    omega
  have hleg2m : (2 * m).factorial.factorization p = ∑ j ∈ Finset.Ico 1 (2 * m + 1), (2 * m) / p ^ j := by
    rw [Nat.factorization_def _ hp]
    exact padicValNat_factorial hlog2m
  have hlegm : m.factorial.factorization p = ∑ j ∈ Finset.Ico 1 (2 * m + 1), m / p ^ j := by
    rw [Nat.factorization_def _ hp]
    exact padicValNat_factorial hlogm
  have hsum_add : 2 * m.factorial.factorization p +
      ∑ j ∈ Finset.Ico 1 (2 * m + 1), ((2 * m) / p ^ j - 2 * (m / p ^ j)) =
      (2 * m).factorial.factorization p := by
    rw [hleg2m, hlegm, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpos : 0 < p ^ j := pow_pos hp.pos j
    have hdiv : m = p ^ j * (m / p ^ j) + m % p ^ j := (Nat.div_add_mod m (p ^ j)).symm
    have h2m : 2 * m = p ^ j * (2 * (m / p ^ j)) + 2 * (m % p ^ j) := by linarith
    have hle : 2 * (m / p ^ j) ≤ (2 * m) / p ^ j := by
      rw [h2m, Nat.mul_add_div hpos]; exact Nat.le_add_right _ _
    omega
  have hcb_sum : m.centralBinom.factorization p =
      ∑ j ∈ Finset.Ico 1 (2 * m + 1), ((2 * m) / p ^ j - 2 * (m / p ^ j)) := by omega
  rw [hcb_sum, Finset.card_filter]
  refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
  have hpos : 0 < p ^ j := pow_pos hp.pos j
  have hdiv : m = p ^ j * (m / p ^ j) + m % p ^ j := (Nat.div_add_mod m (p ^ j)).symm
  have hmod : m % p ^ j < p ^ j := Nat.mod_lt m hpos
  have h2m : 2 * m = p ^ j * (2 * (m / p ^ j)) + 2 * (m % p ^ j) := by linarith
  split_ifs with h
  · have hlt1 : 2 * (m % p ^ j) - p ^ j < p ^ j := by omega
    have heq : 2 * m = p ^ j * (2 * (m / p ^ j) + 1) + (2 * (m % p ^ j) - p ^ j) := by
      rw [h2m, mul_add, mul_one]; omega
    have hq : (2 * m) / p ^ j = 2 * (m / p ^ j) + 1 := by
      rw [heq, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt1, Nat.add_zero]
    omega
  · have hlt2 : 2 * (m % p ^ j) < p ^ j := by omega
    have hq : (2 * m) / p ^ j = 2 * (m / p ^ j) := by
      rw [h2m, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt2, Nat.add_zero]
    omega

end W67P_Erdos396_R3H2R2H2R1H2R2H2R2H2R2H2R1H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2_H2_R2_H2_R1.H1 :=
  W67P_Erdos396_R3H2R2H2R1H2R2H2R2H2R2H2R1H1.sol
