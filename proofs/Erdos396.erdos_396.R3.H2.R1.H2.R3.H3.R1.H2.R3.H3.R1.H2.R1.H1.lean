import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R3_H3_R1_H2_R1
import Mathlib

open Finset

private lemma carry_eq (p n j : ℕ) (hp : 0 < p) :
    (2 * n) / p ^ j - 2 * (n / p ^ j) = if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0 := by
  set d := p ^ j
  have hpos : 0 < d := pow_pos hp j
  have hdm : d * (n / d) + n % d = n := Nat.div_add_mod n d
  have hlt : n % d < d := Nat.mod_lt n hpos
  split_ifs with h
  · have h1 : 2 * n = d * (2 * (n / d) + 1) + (2 * (n % d) - d) := by
      have : 2 * (d * (n / d) + n % d) = 2 * n := by rw [hdm]
      have hd : d * (2 * (n / d) + 1) = 2 * (d * (n / d)) + d := by ring
      omega
    have hrem : (2 * (n % d) - d) / d = 0 := Nat.div_eq_of_lt (by omega)
    have h2 : (2 * n) / d = 2 * (n / d) + 1 := by
      rw [h1, Nat.mul_add_div hpos, hrem, add_zero]
    omega
  · have h1 : 2 * n = d * (2 * (n / d)) + 2 * (n % d) := by
      have : 2 * (d * (n / d) + n % d) = 2 * n := by rw [hdm]
      have hd : d * (2 * (n / d)) = 2 * (d * (n / d)) := by ring
      omega
    have hrem : (2 * (n % d)) / d = 0 := Nat.div_eq_of_lt (by omega)
    have h2 : (2 * n) / d = 2 * (n / d) := by
      rw [h1, Nat.mul_add_div hpos, hrem, add_zero]
    omega

private lemma centralBinom_factorization_eq_sum {p k : ℕ} (hp : p.Prime) :
    k.centralBinom.factorization p =
      ∑ j ∈ Icc 1 (Nat.log p (2 * k)), ((2 * k) / p ^ j - 2 * (k / p ^ j)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hmul : k.centralBinom * (k.factorial * k.factorial) = (2 * k).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    have hsub : 2 * k - k = k := by omega
    rw [hsub] at h
    linarith
  have hfac : k.centralBinom.factorization p + 2 * k.factorial.factorization p =
      (2 * k).factorial.factorization p := by
    have h := congrArg (fun x : ℕ => x.factorization p) hmul
    rw [Nat.factorization_mul (Nat.centralBinom_ne_zero k) (mul_ne_zero (Nat.factorial_ne_zero k) (Nat.factorial_ne_zero k)),
      Finsupp.add_apply,
      Nat.factorization_mul (Nat.factorial_ne_zero k) (Nat.factorial_ne_zero k),
      Finsupp.add_apply] at h
    omega
  set b := Nat.log p (2 * k) + 1
  have hlt2 : Nat.log p (2 * k) < b := Nat.lt_succ_self _
  have hlt1 : Nat.log p k < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hlt2
  have h2k : (2 * k).factorial.factorization p = ∑ j ∈ Ico 1 b, (2 * k) / p ^ j := by
    rw [Nat.factorization_def _ hp, padicValNat_factorial hlt2]
  have hk : k.factorial.factorization p = ∑ j ∈ Ico 1 b, k / p ^ j := by
    rw [Nat.factorization_def _ hp, padicValNat_factorial hlt1]
  have hle_term : ∀ j ∈ Ico 1 b, 2 * (k / p ^ j) ≤ (2 * k) / p ^ j := by
    intro j _
    have hpos : 0 < p ^ j := pow_pos hp.pos j
    have h1 : p ^ j * (2 * (k / p ^ j)) ≤ 2 * k := by
      calc p ^ j * (2 * (k / p ^ j)) = 2 * (p ^ j * (k / p ^ j)) := by ring
        _ ≤ 2 * k := Nat.mul_le_mul_left 2 (Nat.mul_div_le k (p ^ j))
    exact (Nat.le_div_iff_mul_le hpos).mpr (by rw [mul_comm]; exact h1)
  have hsub_sum : ∑ j ∈ Ico 1 b, ((2 * k) / p ^ j - 2 * (k / p ^ j)) +
      2 * ∑ j ∈ Ico 1 b, (k / p ^ j) = ∑ j ∈ Ico 1 b, (2 * k) / p ^ j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj => Nat.sub_add_cancel (hle_term j hj)
  have hIco : Ico 1 b = Icc 1 (Nat.log p (2 * k)) := rfl
  rw [← hIco]
  omega

private lemma centralBinom_factorization_eq_carries {p k : ℕ} (hp : p.Prime) :
    k.centralBinom.factorization p =
      ((Icc 1 (Nat.log p (2 * k))).filter (fun j => p ^ j ≤ 2 * (k % p ^ j))).card := by
  rw [centralBinom_factorization_eq_sum hp, Finset.card_filter]
  exact Finset.sum_congr rfl fun j _ => carry_eq p k j hp.pos

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R3_H3_R1_H2_R1.H1 := by
  intro p X hp
  rw [centralBinom_factorization_eq_carries hp]
  refine Finset.card_le_card fun j hj => ?_
  obtain ⟨hjIcc, hcar⟩ := Finset.mem_filter.mp hj
  obtain ⟨hj1, hjlog⟩ := Finset.mem_Icc.mp hjIcc
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, ?_⟩, hcar⟩
  by_cases hX0 : X = 0
  · subst hX0; simp at hjlog; omega
  · have hlt_pow : j < p ^ j := Nat.lt_pow_self hp.one_lt
    have hpow_le : p ^ j ≤ 2 * X :=
      (Nat.pow_le_pow_right hp.pos hjlog).trans (Nat.pow_log_le_self p (by omega))
    omega
