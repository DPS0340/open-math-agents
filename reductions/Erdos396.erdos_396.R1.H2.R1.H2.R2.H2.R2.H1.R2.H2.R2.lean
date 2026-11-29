import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2
import Mathlib

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R2

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ n p j : ℕ, 0 < p → (2 * n) / p ^ j - 2 * (n / p ^ j) ≤ 1

def H2 : Prop :=
  ∀ n p j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) → p ^ j ≤ 2 * n

def H3 : Prop :=
  ∀ n p L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 → ∀ j ∈ Finset.Icc 1 L, p ^ j ≤ 2 * (n % p ^ j)

def H4 : Prop :=
  (∀ n p j : ℕ, 0 < p → (2 * n) / p ^ j - 2 * (n / p ^ j) ≤ 1) →
  (∀ n p j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) → p ^ j ≤ 2 * n) →
  (∀ n p L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 → ∀ j ∈ Finset.Icc 1 L, p ^ j ≤ 2 * (n % p ^ j)) →
  (∃ C : ℕ, 2 ≤ C ∧ ∀ k : ℕ, 3 ≤ k → ∀ L : ℕ, ∃ N ≥ L,
    N < C * ((range N).filter (fun m => 9 ≤ m ∧
    ∀ t ∈ Icc (m - 8) (m + 9), ∀ p : ℕ, p.Prime → 17 < p →
    N < p ^ k → t.factorization p ≤ t.centralBinom.factorization p)).card)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2.H2
  convert h4 h1 h2 h3

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R2
