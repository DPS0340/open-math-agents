import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H3_R1
import Mathlib

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R2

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
  (∃ B D L : ℕ, 0 < B ∧ ∀ N ≥ L,
    let hasCarry (p n : ℕ) : Prop := ∃ j : ℕ, 0 < j ∧ p^j ≤ 2*(n%p^j)
    let aboveCube (m : ℕ) : Prop := 9 ≤ m ∧ ∀ n ∈ ({m,m+9} : Finset ℕ), ∀ p : ℕ,
    p.Prime → 17 < p → 2*n < p^3 → p ∣ n.descFactorial 9 → p^2 ≤ 2*(n%p^2)
    let firstCopy (m : ℕ) : Prop := ∀ n ∈ ({m,m+9} : Finset ℕ), ∀ p : ℕ,
    p.Prime → 17 < p → p^3 ≤ 2*n → ∀ i < 9, p ∣ n-i → hasCarry p ((n-i)/p)
    let higherCopies (m : ℕ) : Prop := ∀ n ∈ ({m,m+9} : Finset ℕ), ∀ p : ℕ,
    p.Prime → 17 < p → p^3 ≤ 2*n → (∃ i < 9, p^2 ∣ n-i) →
    (n.descFactorial 9).factorization p ≤ n.centralBinom.factorization p
    let screened (N : ℕ) := (range N).filter aboveCube
    let firstStage (N : ℕ) := (screened N).filter firstCopy
    let fullStage (N : ℕ) := (firstStage N).filter higherCopies
    B*(firstStage N).card ≤ N →
    (firstStage N).card ≤ D*(fullStage N).card)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H3_R1.H2
  convert h4 h1 h2 h3

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R2
