import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R1
import Mathlib

namespace OMA.Batch25_Carry

private lemma carry_eq_one {p n j : ℕ} (hp : 0 < p) (h : p ^ j ≤ 2 * (n % p ^ j)) :
    (2 * n) / p ^ j - 2 * (n / p ^ j) = 1 := by
  set m := p ^ j
  have hm : 0 < m := pow_pos hp j
  have hdm : m * (n / m) + n % m = n := Nat.div_add_mod n m
  have hmod : n % m < m := Nat.mod_lt n hm
  have h2n : 2 * n = m * (2 * (n / m) + 1) + (2 * (n % m) - m) := by
    have hm1 : m * (2 * (n / m) + 1) = 2 * (m * (n / m)) + m := by ring
    omega
  have hlt : 2 * (n % m) - m < m := by omega
  have hdiv : (2 * n) / m = 2 * (n / m) + 1 := by
    rw [h2n, Nat.mul_add_div hm, Nat.div_eq_of_lt hlt, add_zero]
  omega

private lemma mod_pow_succ_eq (n p k : ℕ) (hp : 0 < p) :
    n % p ^ (k + 1) = p ^ k * ((n / p ^ k) % p) + n % p ^ k := by
  have hpk : 0 < p ^ k := pow_pos hp k
  have h1 : n = p ^ k * (n / p ^ k) + n % p ^ k := (Nat.div_add_mod n (p ^ k)).symm
  have h2 : n / p ^ k = p * ((n / p ^ k) / p) + (n / p ^ k) % p := (Nat.div_add_mod (n / p ^ k) p).symm
  have h3 : n = p ^ (k + 1) * ((n / p ^ k) / p) + (p ^ k * ((n / p ^ k) % p) + n % p ^ k) := by
    calc n = p ^ k * (p * ((n / p ^ k) / p) + (n / p ^ k) % p) + n % p ^ k := by rw [← h2, ← h1]
      _ = p ^ (k + 1) * ((n / p ^ k) / p) + (p ^ k * ((n / p ^ k) % p) + n % p ^ k) := by rw [pow_succ]; ring
  have hlt : p ^ k * ((n / p ^ k) % p) + n % p ^ k < p ^ (k + 1) := by
    have hm1 : n % p ^ k < p ^ k := Nat.mod_lt n hpk
    have hm2 : (n / p ^ k) % p + 1 ≤ p := Nat.mod_lt _ hp
    have : p ^ k * ((n / p ^ k) % p) + p ^ k ≤ p ^ k * p := by
      calc p ^ k * ((n / p ^ k) % p) + p ^ k = p ^ k * ((n / p ^ k) % p + 1) := by ring
        _ ≤ p ^ k * p := Nat.mul_le_mul_left _ hm2
    rw [pow_succ]; omega
  conv_lhs => rw [h3]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

end OMA.Batch25_Carry

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R1.H1 := by
  intro n p r a hp hr hchain
  by_cases ha0 : a = 0
  · subst ha0; exact Nat.zero_le _
  have hcarry : ∀ t : ℕ, t < a → p ^ (r + t + 1) ≤ 2 * (n % p ^ (r + t + 1)) := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [Nat.add_zero, OMA.Batch25_Carry.mod_pow_succ_eq _ _ _ hp.pos, mul_add]
      have h1 : p ^ (r + 1) ≤ 2 * (p ^ r * ((n / p ^ r) % p)) := by
        rw [pow_succ]
        calc p ^ r * p ≤ p ^ r * (2 * ((n / p ^ r) % p)) := Nat.mul_le_mul_left _ hr
          _ = 2 * (p ^ r * ((n / p ^ r) % p)) := by ring
      omega
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have hdig := hchain (r + t + 1) (by omega) (by omega)
      have heq : r + (t + 1) + 1 = (r + t + 1) + 1 := by omega
      rw [heq, OMA.Batch25_Carry.mod_pow_succ_eq _ _ _ hp.pos, mul_add, pow_succ]
      have hmul : p ^ (r + t + 1) * p ≤ p ^ (r + t + 1) * (2 * ((n / p ^ (r + t + 1)) % p) + 1) :=
        Nat.mul_le_mul_left _ hdig
      have hexp : p ^ (r + t + 1) * (2 * ((n / p ^ (r + t + 1)) % p) + 1) =
          2 * (p ^ (r + t + 1) * ((n / p ^ (r + t + 1)) % p)) + p ^ (r + t + 1) := by ring
      omega
  have hsub : Finset.Icc (r + 1) (r + a) ⊆ Finset.Icc 1 (Nat.log p (2 * n)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    refine ⟨by omega, ?_⟩
    set t := j - r - 1
    have hjt : j = r + t + 1 := by omega
    have hcj : p ^ j ≤ 2 * (n % p ^ j) := hjt ▸ hcarry t (by omega)
    have hle2n : p ^ j ≤ 2 * n := hcj.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n _))
    exact Nat.le_log_of_pow_le hp.one_lt hle2n
  have hcard : (Finset.Icc (r + 1) (r + a)).card = a := by
    rw [Nat.card_Icc]; omega
  calc a = ∑ _j ∈ Finset.Icc (r + 1) (r + a), 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hcard]
    _ = ∑ j ∈ Finset.Icc (r + 1) (r + a), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        set t := j - r - 1
        have hjt : j = r + t + 1 := by omega
        exact (OMA.Batch25_Carry.carry_eq_one hp.pos (hjt ▸ hcarry t (by omega))).symm
    _ ≤ ∑ j ∈ Finset.Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) :=
        Finset.sum_le_sum_of_subset hsub
