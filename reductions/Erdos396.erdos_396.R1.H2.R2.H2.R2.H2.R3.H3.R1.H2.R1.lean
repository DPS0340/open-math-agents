import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R1
import Mathlib

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R1_H2_R1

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
  (∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k + 1 ≤ n ∧ (k + 1).factorial ∣ n + 1 ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → k + 1 < 2 * p → ¬ p ^ 2 ∣ n + 1 - p) ∧
    (∀ i : ℕ, i ≤ k → ∀ p : ℕ, p.Prime → k + 1 < p → p ∣ n - i →
    if 2 * i < p ∧ 2 * n < p ^ 3 then p ^ 2 ≤ 2 * (n % p ^ 2)
    else let v := (n - i).factorization p
    let c := (n - i) / p ^ v
    v ≤ c.centralBinom.factorization p + (if p ≤ 2 * i then 1 else 0)))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R1.H2
  convert h4 h1 h2 h3

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R1_H2_R1
