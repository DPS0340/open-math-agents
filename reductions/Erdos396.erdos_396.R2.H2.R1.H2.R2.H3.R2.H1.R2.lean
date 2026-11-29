import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2
import Mathlib

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2

open Finset
open scoped Classical
open Finset Filter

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
  (∀ k L B₀ : ℕ, 0 < L → ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ B₀ ≤ B ∧
    ∀ M : ℕ, k+1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ D : ℕ, 0 < D ∧ ∀ H : ℕ, ∃ m ≥ H, ∃ A : Finset ℕ,
    A ⊆ range (4^m) ∧
    4^m+D*(L*((k+1)*(4^m/B))) ≤ D*A.card ∧
    ∀ t ∈ A, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
    p ∣ M*(t+1)-1-i → p^2 ≤ 2*(M*(t+1)-1))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2.H1 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2.H1
  convert h4 h1 h2 h3

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2
