import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2
import Mathlib

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R1

open Finset

def H1 : Prop :=
  ∀ n p : ℕ, p.Prime → 1 ≤ n →
    ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card ≤
      ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

def H2 : Prop :=
  ∀ n p : ℕ, p.Prime → 1 ≤ n →
    ((Finset.Ico 1 (Nat.log p n + 2)).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card ≤
      ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card

def H3 : Prop :=
  (∀ n p : ℕ, p.Prime → 1 ≤ n →
    ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card ≤
      ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  (∀ n p : ℕ, p.Prime → 1 ≤ n →
    ((Finset.Ico 1 (Nat.log p n + 2)).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card ≤
      ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card) →
  ((∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
    L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  (∀ p n : ℕ, p.Prime →
    ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k < n ∧
  (∀ p : ℕ, p.Prime → p ≤ k → ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤
  ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
  (∀ p : ℕ, p.Prime → k < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k → p ∣ n - i →
  padicValNat p (n - i) ≤
  ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
  (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
  padicValNat p (n - i) ≤
  ((Finset.Ico 1 (2 * ((n - i) / p ^ padicValNat p (n - i)) + 1)).filter
  fun j => p ^ j ≤ 2 * (((n - i) / p ^ padicValNat p (n - i)) % p ^ j)).card))

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2.H3 := by
  intro h1 h2 h3
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2.H3
  convert h3 h1 h2

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R1
