import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1
import Mathlib

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H2_R2

open Finset
open scoped Classical
open Filter Finset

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
  (let S (N : ℕ) := (range N).filter (fun n => 18≤n ∧ ∀ p : ℕ, p.Prime → 34<p →
    p∣n.descFactorial 18 → p^2≤2*n)
    let P (d N n : ℕ) := (n.descFactorial 18).primeFactors.filter (fun p => N<p^d ∧
    ∀ j<d, 2*(((n/p)/p^j)%p)<p)
    ∃ C : ℕ, 0<C ∧ ∀ D : ℕ, 0<D → (∀ L : ℕ, ∃ N≥L, N<D*(S N).card) →
    ∃ d : ℕ, 5≤d ∧ 294912*D*C^2≤d^2 ∧ ∃ b : ℕ, b≤9*d ∧
    ∀ L : ℕ, ∃ N≥L, 34^d≤N ∧ N<C*D*(S N).card ∧
    ((S N).card : ℤ) ≤ (C : ℤ) * ∑ k∈range (2*b+2),
    (-1 : ℤ)^k * ∑ n∈S N, ((P d N n).card.choose k : ℤ))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1.H2
  convert h4 h1 h2 h3

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H2_R2
