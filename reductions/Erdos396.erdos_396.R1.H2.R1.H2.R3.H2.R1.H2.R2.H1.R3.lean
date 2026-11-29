import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2
import Mathlib

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R3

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
  (∃ c : ℕ, 1 ≤ c ∧ ∀ L : ℕ, ∃ N ≥ L,
    N < c * ((range N).filter (fun n => 18 ≤ n ∧
    ∀ i < 18, ∀ p : ℕ, p.Prime → 34 < p → p ∣ n - i → p ^ 2 ≤ 2 * n)).card)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2.H1 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2.H1
  convert h4 h1 h2 h3

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R3
