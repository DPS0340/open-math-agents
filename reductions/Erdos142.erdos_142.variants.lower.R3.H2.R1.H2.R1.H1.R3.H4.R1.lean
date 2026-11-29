import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R3
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R3_H4_R1

open Filter Real Finset
open scoped BigOperators NNReal
open scoped Classical

def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop, (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log (N : ℝ))) ≤ (Erdos142.r 3 N : ℝ)

def H2 : Prop :=
  ∀ k p : ℕ, 2 ≤ k → 0 < p → ∀ E : Finset (ZMod p), (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) → E.card ≤ Erdos142.r k p

def H3 : Prop :=
  ∀ k : ℕ, ∃ c : ℕ → Fin (3 ^ k), ∀ a t : ℕ, c a = c (a + t) → c (a + t) = c (a + 2 * t) → 12 ^ k ∣ t

def H4 : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop, (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log (N : ℝ))) ≤ (Erdos142.r 3 N : ℝ)) →
  (∀ k p : ℕ, 2 ≤ k → 0 < p → ∀ E : Finset (ZMod p), (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) → E.card ≤ Erdos142.r k p) →
  (∀ k : ℕ, ∃ c : ℕ → Fin (3 ^ k), ∀ a t : ℕ, c a = c (a + t) → c (a + t) = c (a + 2 * t) → 12 ^ k ∣ t) →
  ((  ∀ (c₁ : ℝ) (K₁ : ℕ), 0 < c₁ →
      ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
        ∀ E : Finset (ZMod q),
          let α : ℝ := (E.card : ℝ) / (q : ℝ)
          let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
          (q : ℝ) * exp (-c * log (log (q : ℝ)) ^ A) < (E.card : ℝ) →
          (∃ ξ : ZMod q → ZMod q,
            (q : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 ≤
              ∑ h : ZMod q,
                ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
                  Complex.exp (2 * π * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 ∧
            c₁ * α ^ K₁ * (q : ℝ) ^ 3 ≤
              ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
                (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
                  ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ)) →
          ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q) * d ∈ E) ∧
  (  ∀ k : ℕ, 5 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
        (N : ℝ) * exp (-c * log (log (N : ℝ)) ^ A) < (S.card : ℝ) →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R3.H4 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R3_H4_R1
