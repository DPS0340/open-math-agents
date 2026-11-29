import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2
import Mathlib

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R3

open Finset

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
  (∃ t : ℕ, ∀ i ∈ range 18, ∃ p r : ℕ,
    p.Prime ∧ r.Prime ∧ i < p ∧
    (p < r ∧ (i+1)*(r-p) < p ∧ p ≤ 2*((i+1)*(r-p)) ∧ 2*((i+1)*(r-p)) ≤ r) ∧
    (2431 * Nat.factorial 18)/(i+1)*(t+1)-1 = p*r)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2.H2
  first | exact h4 h1 h2 h3 | convert h4 h1 h2 h3

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R3
