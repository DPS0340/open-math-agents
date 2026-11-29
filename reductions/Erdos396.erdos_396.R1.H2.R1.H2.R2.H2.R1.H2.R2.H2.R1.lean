import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2
import Mathlib

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ n p : ℕ, p.Prime → 1 ≤ n →
    ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card ≤
      ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

def H2 : Prop :=
  ∀ n p : ℕ, p.Prime → 1 ≤ n →
    ((Finset.Ico 1 (Nat.log p n + 2)).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card ≤
      ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card

def H3 : Prop :=
  ∀ n p j : ℕ, 0 < p →
    (p ^ j ≤ 2 * (n % p ^ j) ↔ 2 * (n / p ^ j) + 1 ≤ (2 * n) / p ^ j)

def H4 : Prop :=
  (∀ n p : ℕ, p.Prime → 1 ≤ n →
    ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card ≤
      ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  (∀ n p : ℕ, p.Prime → 1 ≤ n →
    ((Finset.Ico 1 (Nat.log p n + 2)).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card ≤
      ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card) →
  (∀ n p j : ℕ, 0 < p →
    (p ^ j ≤ 2 * (n % p ^ j) ↔ 2 * (n / p ^ j) + 1 ≤ (2 * n) / p ^ j)) →
  (∃ D J : ℕ, ∀ Y ≥ J,
    let A := ((Icc (Y^3 + 9) (2*Y^3 - 9)).filter (fun m =>
    ∀ i < 9, ∃ a b c : ℕ, a ≤ Y ∧ b ≤ Y ∧ c ≤ Y ∧
    2*Y^2 ≤ a*b*c ∧ a*b*c ∣ m-i))
    A.card ≤ D * (A.filter (fun m : ℕ => ∀ i < 9, ∃ a b c : ℕ, a ≤ Y ∧ b ≤ Y ∧ c ≤ Y ∧
    2*Y^2 ≤ a*b*c ∧ a*b*c ∣ m+9-i)).card)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2.H2
  convert h4 h1 h2 h3

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1
