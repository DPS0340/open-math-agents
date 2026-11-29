import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R2
import Mathlib

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R2_H3_R1

open Finset
open scoped BigOperators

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
  ((∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
    L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
    (∀ p n : ℕ, p.Prime →
    ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
    ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
    ∀ k : ℕ, 17 ≤ k →
    (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ n : ℕ, k + 2 ≤ n ∧ ((k + 2).factorial *
    ∏ p ∈ (Finset.Ioc ((k + 2) / 2) (k + 2)).filter Nat.Prime, p) ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → k + 2 < p →
    (n.descFactorial (k + 2)).factorization p ≤ n.centralBinom.factorization p)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R2.H3 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R2.H3
  convert h4 h1 h2 h3

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R2_H3_R1
