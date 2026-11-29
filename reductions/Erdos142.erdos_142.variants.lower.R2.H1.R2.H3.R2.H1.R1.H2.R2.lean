import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H1_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H1_R1_H2_R2

open Filter Real
open scoped Classical

def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop, (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log (N : ℝ))) ≤ (Erdos142.r 3 N : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, ∃ c : ℕ → Fin (3 ^ k), ∀ a t : ℕ, c a = c (a + t) → c (a + t) = c (a + 2 * t) → 12 ^ k ∣ t

def H3 : Prop :=
  ∀ᶠ L : ℕ in Filter.atTop, ∀ X : Finset ℕ, X ⊆ Finset.Icc 1 L → (X : Set ℕ).IsAPOfLengthFree 4 → ∃ Z : Finset ℕ, X ⊆ Z ∧ Z ⊆ Finset.Icc 1 (4 * L) ∧ (Z : Set ℕ).IsAPOfLengthFree 4 ∧ Erdos142.r 4 L + X.card ≤ Z.card ∧ 4 * L < Z.card ^ 2

def H4 : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop, (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log (N : ℝ))) ≤ (Erdos142.r 3 N : ℝ)) →
  (∀ k : ℕ, ∃ c : ℕ → Fin (3 ^ k), ∀ a t : ℕ, c a = c (a + t) → c (a + t) = c (a + 2 * t) → 12 ^ k ∣ t) →
  (∀ᶠ L : ℕ in Filter.atTop, ∀ X : Finset ℕ, X ⊆ Finset.Icc 1 L → (X : Set ℕ).IsAPOfLengthFree 4 → ∃ Z : Finset ℕ, X ⊆ Z ∧ Z ⊆ Finset.Icc 1 (4 * L) ∧ (Z : Set ℕ).IsAPOfLengthFree 4 ∧ Erdos142.r 4 L + X.card ≤ Z.card ∧ 4 * L < Z.card ^ 2) →
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
  ∀ E : Finset (ZMod p),
  let α : ℝ := (E.card : ℝ) / (p : ℝ)
  let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
  (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
  (∃ ξ : ZMod p → ZMod p,
  (p : ℝ) ^ 3 * (α ^ 4 / 6) ^ 8 ≤
  ∑ h : ZMod p,
  ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
  Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 ∧
  (p : ℝ) ^ 3 * (α ^ 4 / 6) ^ 32 ≤
  (((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
  (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
  ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℝ)) →
  (E.card : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ 5

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H1_R1.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H1_R1_H2_R2
