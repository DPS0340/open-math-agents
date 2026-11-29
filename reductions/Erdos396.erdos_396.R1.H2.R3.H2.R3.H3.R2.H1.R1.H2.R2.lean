import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1
import Mathlib

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1_H2_R2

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
  (∀ k : ℕ, 6 ≤ k → ∃ d Y : ℕ, ∀ y ≥ Y, ∃ X₀ : ℕ, ∀ X ≥ X₀,
    let smooth := (range X).filter fun t =>
    let n := y.factorial ^ 2 * (t + 1) - 1
    ∀ i ≤ k, ∀ p : ℕ, p.Prime → y < p → p ∣ n - i → p ^ 2 ≤ 2 * n
    let bad := smooth.filter fun t =>
    let n := y.factorial ^ 2 * (t + 1) - 1
    ∃ p : ℕ, p.Prime ∧ y < p ∧ p ^ 2 ≤ 2 * n ∧
    (∃ i ≤ k, p ∣ n - i) ∧ ∀ j : ℕ, 2 * ((n / p) % p ^ j) < p ^ j
    (d + 1) * bad.card ≤ d * smooth.card)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1.H2
  convert h4 h1 h2 h3

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1_H2_R2
