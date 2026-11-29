import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R1_H2_R3

open Filter Real
open scoped BigOperators
open scoped Classical

def H1 : Prop :=
  ∀ k p : ℕ, 2 ≤ k → 0 < p → ∀ E : Finset (ZMod p), (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) → E.card ≤ Erdos142.r k p

def H2 : Prop :=
  ∀ k : ℕ, ∃ c : ℕ → Fin (3 ^ k), ∀ a t : ℕ, c a = c (a + t) → c (a + t) = c (a + 2 * t) → 12 ^ k ∣ t

def H3 : Prop :=
  ∀ (S : Finset ℕ) (k : ℕ), 0 < k → 2 * ((S.powersetCard 3).filter (fun A => ∃ a d : ℕ, 0 < d ∧ A = {a, a + d, a + 2 * d})).card ≤ k ^ 3 * (k + 1) → ∃ B : Fin (k + k) → Finset ℕ, S ⊆ Finset.univ.biUnion B ∧ ∀ i, B i ⊆ S ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3

def H4 : Prop :=
  (∀ k p : ℕ, 2 ≤ k → 0 < p → ∀ E : Finset (ZMod p), (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) → E.card ≤ Erdos142.r k p) →
  (∀ k : ℕ, ∃ c : ℕ → Fin (3 ^ k), ∀ a t : ℕ, c a = c (a + t) → c (a + t) = c (a + 2 * t) → 12 ^ k ∣ t) →
  (∀ (S : Finset ℕ) (k : ℕ), 0 < k → 2 * ((S.powersetCard 3).filter (fun A => ∃ a d : ℕ, 0 < d ∧ A = {a, a + d, a + 2 * d})).card ≤ k ^ 3 * (k + 1) → ∃ B : Fin (k + k) → Finset ℕ, S ⊆ Finset.univ.biUnion B ∧ ∀ i, B i ⊆ S ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) →
  ∀ m : ℕ, 5 ≤ m →
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
  ∀ E : Finset (ZMod p),
  (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < m → a + (i : ZMod p) * d ∈ E) →
  (E.card : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ 5) →
  ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
  ∀ E : Finset (ZMod p), (0 : ZMod p) ∈ E →
  (¬ ∃ d : ZMod p, d ≠ 0 ∧ ∀ j : ℕ, j < m → ((j + 1 : ℕ) : ZMod p) * d ∈ E) →
  (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < m + 1 → a + (i : ZMod p) * d ∈ E) →
  (E.card : ℝ) ≤ C' * (p : ℝ) / Real.log (p : ℝ) ^ 5

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R1_H2_R3
