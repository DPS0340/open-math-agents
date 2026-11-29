import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R3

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
  (∀ B : ℕ, 60 ≤ B →
    let M := 2431 * Nat.factorial 18
    ∀ T : ℕ,
    let S := (range T).filter (fun u =>
    let n := M * (B.factorial * (u + 1)) - 1
    ∀ i ∈ range 18,
    let q := M / (i + 1) * (B.factorial * (u + 1)) - 1
    ∀ p : ℕ, p.Prime → B < p → p ∣ q → p ^ 2 ≤ n + n)
    36 * (T / B + Nat.sqrt (M * B.factorial * T) + 1) < S.card →
    (S.filter (fun u =>
    let n := M * (B.factorial * (u + 1)) - 1
    ¬ ∀ i ∈ range 18,
    let q := M / (i + 1) * (B.factorial * (u + 1)) - 1
    ∀ p : ℕ, p.Prime → B < p → p ∣ q →
    ∃ a : ℕ, 2 ≤ a ∧ p ^ a ≤ n % p ^ a + n % p ^ a)).card ≤ S.card / 2)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2
  convert h4 h1 h2 h3

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R3
