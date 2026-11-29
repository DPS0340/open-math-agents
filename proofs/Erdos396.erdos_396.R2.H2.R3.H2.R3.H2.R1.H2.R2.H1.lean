import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R2
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R2.H1 := by
  intro p n hp ⟨j, hj1, hjle⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have h2n : p ^ j ≤ 2 * n := hjle.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ j)))
  have hjlog : j ≤ Nat.log p (n + n) := by
    rw [← two_mul]
    exact Nat.le_log_of_pow_le hp.one_lt h2n
  have hch := Nat.factorization_choose' (p := p) (n := n) (k := n)
    (b := Nat.log p (n + n) + 1) hp (Nat.lt_succ_self _)
  have hjmem : j ∈ (Finset.Ico 1 (Nat.log p (n + n) + 1)).filter
      (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hj1, Nat.lt_succ_of_le hjlog⟩, by rw [← two_mul]; exact hjle⟩
  have hcb_pos : 1 ≤ n.centralBinom.factorization p := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul, hch]
    exact Finset.card_pos.mpr ⟨j, hjmem⟩
  have hvp_cb : 1 ≤ padicValNat p n.centralBinom := by
    rwa [← Nat.factorization_def n.centralBinom hp]
  have hfac : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
    rwa [show 2 * n - n = n by omega] at this
  have hC : n.centralBinom ≠ 0 := Nat.centralBinom_ne_zero n
  have hF : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hv := congrArg (padicValNat p) hfac
  rw [padicValNat.mul (mul_ne_zero hC hF) hF, padicValNat.mul hC hF] at hv
  have hL1 := sub_one_mul_padicValNat_factorial (p := p) n
  have hL2 := sub_one_mul_padicValNat_factorial (p := p) (2 * n)
  have hd1 := Nat.digit_sum_le p n
  have hd2 := Nat.digit_sum_le p (2 * n)
  have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  have hmul : (p - 1) * padicValNat p n.centralBinom + 2 * ((p - 1) * padicValNat p n.factorial) =
      (p - 1) * padicValNat p (2 * n).factorial := by
    rw [← hv]; ring
  have hpos_prod : 1 ≤ (p - 1) * padicValNat p n.centralBinom := Nat.mul_pos hp1 hvp_cb
  omega
