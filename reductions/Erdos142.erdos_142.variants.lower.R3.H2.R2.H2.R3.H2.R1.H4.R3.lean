import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R3_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R3_H2_R1_H4_R3

open Filter Real Finset Erdos142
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
  (∀ k : ℕ, 4 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ p : ℕ in Filter.atTop, p.Prime → ∀ E : Finset (ZMod p), (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) → (E.card : ℝ) ≤ (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R3_H2_R1.H4 := by
  intro h1 h2 h3 h4
  have h := h4 h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨A, c, hA, hc, hev⟩ := h 5 (by omega)
    refine ⟨A, c, hA, hc, ?_⟩
    filter_upwards [hev] with q hq _ E
    dsimp only
    intro hcard _
    by_contra hno
    exact not_le_of_gt hcard (hq (Fact.out : q.Prime) E hno)
  · obtain ⟨A, c, hA, hc, hev⟩ := h 6 (by omega)
    refine ⟨A, c, hA, hc, ?_⟩
    filter_upwards [hev] with q hq _ E
    dsimp only
    intro hcard _
    by_contra hno
    exact not_le_of_gt hcard (hq (Fact.out : q.Prime) E hno)
  · intro k hk
    obtain ⟨A, c, hA, hc, hev⟩ := h k (by omega)
    refine ⟨1, c, A - 1, one_pos, hc, sub_pos.mpr hA, ?_⟩
    filter_upwards [hev] with p hp hprime E hno
    rw [one_mul, add_sub_cancel]
    exact hp hprime E hno

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R3_H2_R1_H4_R3
