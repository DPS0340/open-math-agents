import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R3
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R3_H2_R3

open Filter Real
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
  ∃ (α ν c L K₀ T₀ R₀ : ℝ), 0 ≤ α ∧ α < ν ∧ ν < 1 ∧ 0 < c ∧ 0 < L ∧ 0 < K₀ ∧
  ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
  let p := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
  T₀ < p → K₀ * p ^ (1 - (ν - α) / 2) + R₀ ≤ Real.log (Real.log (N : ℝ)) →
  (∃ (q : ℕ) (_ : Fact q.Prime), 2 * N < q ∧ q ≤ 4 * N ∧
  let E : Finset (ZMod q) := S.image (fun x : ℕ => (x : ZMod q))
  let δ : ℝ := (E.card : ℝ) / (q : ℝ)
  let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - δ
  (q : ℝ) ^ 4 * (δ ^ 4 / 8) ^ 8 ≤
  ∑ x : ZMod q, ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
  f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
  f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) →
  ∃ a r M : ℕ, 0 < r ∧ 2 ≤ M ∧
  (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * r ∈ Finset.Icc 1 N) ∧
  let U := (Finset.Icc 1 M).filter (fun i ↦ a + (i - 1) * r ∈ S)
  let u := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))
  0 < U.card ∧ u + c * p ^ ν ≤ p ∧
  Real.log (Real.log (N : ℝ)) - Real.log (Real.log (M : ℝ)) ≤ L * p ^ α

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R3.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R3_H2_R3
