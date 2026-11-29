import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R2

open Finset
open scoped Classical
open Finset Polynomial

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
  (∀ k : ℕ, 17≤k →
    (∃ n : ℕ, n.descFactorial (k+1) ∣ n.centralBinom) →
    let L := k+2
    ∃ u X : ℕ, 2≤u ∧ L+1≤X ∧ L.factorial^2∣X ∧
    (∀ d : ℕ, 0<d → d≤L → ∃ r y : ℕ, 0<r ∧ 2≤y ∧ r∣X ∧
    2*(u+1)*r.totient ≤ r ∧ X=d*y^r) ∧
    ∀ p : ℕ, p.Prime → L<p → 0<X%p → X%p≤L → p^u≤X →
    Nat.log p X / u ≤ ((Icc 1 (Nat.log p X)).filter
    (fun i => p ≤ 2*((X/p^i)%p))).card)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2
  convert h4 h1 h2 h3

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R2
