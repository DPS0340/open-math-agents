import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H2_R3
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H2_R3_H4_R2

open Filter Real Finset
open scoped BigOperators NNReal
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
  (∀ k : ℕ, 4 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop, (∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) < (S.card : ℝ) → ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) ∧ (N.Prime → ∀ E : Finset (ZMod N), (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) < (E.card : ℝ) → ∃ a d : ZMod N, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod N) * d ∈ E))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H2_R3.H4 := by
  intro h1 h2 h3 h4
  have h := h4 h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨A, c, hA, hc, hev⟩ := h 5 (by omega)
    refine ⟨A, c, hA, hc, ?_⟩
    filter_upwards [hev] with q hq _ E
    dsimp only
    intro hcard _
    exact hq.2 (Fact.out : q.Prime) E hcard
  · obtain ⟨A, c, hA, hc, hev⟩ := h 6 (by omega)
    refine ⟨A, c, hA, hc, ?_⟩
    filter_upwards [hev] with q hq _ E
    dsimp only
    intro hcard _
    exact hq.2 (Fact.out : q.Prime) E hcard
  · intro k hk
    obtain ⟨A, c, hA, hc, hev⟩ := h k (by omega)
    refine ⟨A, c, hA, hc, ?_⟩
    filter_upwards [hev] with N hN S hS hcard
    exact hN.1 S hS hcard

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H2_R3_H4_R2
