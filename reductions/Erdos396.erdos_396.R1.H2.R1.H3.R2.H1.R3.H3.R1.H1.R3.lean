import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R1
import Mathlib

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R1_H1_R3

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
  (∀ k : ℕ, 17 ≤ k →
    (∃ m : ℕ, m.descFactorial (k+1) ∣ m.centralBinom) →
    let L := k+2
    let M := L.factorial * ∏ p ∈ (Ioc (L/2) L).filter Nat.Prime, p
    ∀ d₀ : ℕ, ∃ d ≥ d₀, ∀ J₀ : ℕ, ∃ J ≥ J₀,
    let T := (Ico (2^J) (2^(J+1))).filter fun n : ℕ => L ≤ n ∧ M ∣ n+1 ∧
    ∀ i ∈ range L, ∀ p ∈ (n-i).primeFactors, L < p →
    p^(d*(n-i).factorization p) ≤ n-i
    T.Nonempty ∧ ∀ i ∈ range L, ∀ b ∈ range (J+1),
    let Q := fun n : ℕ => ((n-i).primeFactors.filter (fun p => L < p)).filter (fun p => Nat.log 2 p = b)
    let P := fun n : ℕ => (Q n).filter (fun p => (n-i).factorization p = 1)
    (2*L*(J+1)) * (∑ n ∈ T, ((P n).filter fun p =>
    (n-i).centralBinom.factorization p + (if p ≤ 2*i then 1 else 0) <
    (n-i).factorization p).card) ≤
    ∑ n ∈ T, ∑ p ∈ P n, (n-i).factorization p * Nat.log 2 p)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R1.H1 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R1.H1
  convert h4 h1 h2 h3

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R1_H1_R3
