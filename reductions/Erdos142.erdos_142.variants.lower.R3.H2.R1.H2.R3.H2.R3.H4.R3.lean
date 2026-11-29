import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H2_R3
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H2_R3_H4_R3

open Filter Real Finset
open scoped BigOperators NNReal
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

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H2_R3_H4_R3
