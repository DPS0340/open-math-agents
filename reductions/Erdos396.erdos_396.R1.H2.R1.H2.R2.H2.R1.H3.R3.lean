import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1
import Mathlib

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H3_R3

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ n p j : ℕ, 0 < p → 2 * (n / p ^ j) ≤ (2 * n) / p ^ j

def H2 : Prop :=
  ∀ n p : ℕ, p.Prime → 0 < n → ∀ j : ℕ, Nat.log p (2 * n) < j → (2 * n) / p ^ j = 0

def H3 : Prop :=
  ∀ n p j : ℕ, p.Prime → 1 ≤ n → p ^ j ≤ 2 * (n % p ^ j) → j ≤ Nat.log p (2 * n)

def H4 : Prop :=
  (∀ n p j : ℕ, 0 < p → 2 * (n / p ^ j) ≤ (2 * n) / p ^ j) →
  (∀ n p : ℕ, p.Prime → 0 < n → ∀ j : ℕ, Nat.log p (2 * n) < j → (2 * n) / p ^ j = 0) →
  (∀ n p j : ℕ, p.Prime → 1 ≤ n → p ^ j ≤ 2 * (n % p ^ j) → j ≤ Nat.log p (2 * n)) →
  (∃ D L : ℕ, ∀ N ≥ L,
    let S := (Finset.range N).filter (fun m => 9 ≤ m ∧ ∀ n ∈ ({m, m+9} : Finset ℕ), ∀ p : ℕ, p.Prime → 17 < p → 2*n < p^3 →
    p ∣ n.descFactorial 9 → p^2 ≤ 2*(n % p^2))
    S.card ≤ D * (S.filter (fun m => ∀ n ∈ ({m, m+9} : Finset ℕ), ∀ p : ℕ, p.Prime → 17 < p → p^3 ≤ 2*n →
    (n.descFactorial 9).factorization p ≤ n.centralBinom.factorization p)).card)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1.H3 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1.H3
  convert h4 h1 h2 h3

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H3_R3
