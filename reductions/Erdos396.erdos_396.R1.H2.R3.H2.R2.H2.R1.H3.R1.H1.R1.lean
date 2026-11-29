import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R1
import Mathlib

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R1_H1_R1

open Finset
open scoped Classical
open scoped BigOperators Classical

def H1 : Prop :=
  ∀ n p : ℕ, p.Prime → 1 ≤ n →
    ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card ≤
      ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

def H2 : Prop :=
  ∀ n p : ℕ, p.Prime → 1 ≤ n →
    ((Finset.Ico 1 (Nat.log p n + 2)).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card ≤
      ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card

def H3 : Prop :=
  ∀ n p j : ℕ, 0 < p →
    (p ^ j ≤ 2 * (n % p ^ j) ↔ 2 * (n / p ^ j) + 1 ≤ (2 * n) / p ^ j)

def H4 : Prop :=
  (∀ n p : ℕ, p.Prime → 1 ≤ n →
    ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card ≤
      ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  (∀ n p : ℕ, p.Prime → 1 ≤ n →
    ((Finset.Ico 1 (Nat.log p n + 2)).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card ≤
      ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card) →
  (∀ n p j : ℕ, 0 < p →
    (p ^ j ≤ 2 * (n % p ^ j) ↔ 2 * (n / p ^ j) + 1 ≤ (2 * n) / p ^ j)) →
  (∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k → ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤
    ((Finset.Ico 1 (Nat.log p n + 2)).filter fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)).card) ∧
    (∀ p : ℕ, p.Prime → k < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k → p ∣ n - i →
    padicValNat p (n - i) ≤
    ((Finset.Ico 1 (Nat.log p n + 2)).filter fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)).card) ∧
    ((∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
    padicValNat p (n - i) ≤ Nat.log p (n - i)) →
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
    padicValNat p (n - i) ≤
    ((Finset.Ico 1 (Nat.log p ((n - i) / p ^ padicValNat p (n - i)) + 2)).filter
    fun j => p ≤ 2 * ((((n - i) / p ^ padicValNat p (n - i)) / p ^ (j - 1)) % p)).card)))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R1.H1
  convert h4 h1 h2 h3

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R1_H1_R1
