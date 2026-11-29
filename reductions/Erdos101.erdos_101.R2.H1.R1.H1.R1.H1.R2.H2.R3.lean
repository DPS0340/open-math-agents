import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

def H1 : Prop :=
  ∀ S : Finset ℝ², ∀ (T₁ T₂ : Finset (S × S × S)) (a : (S × S × S) → ℝˣ),
    T₁ ⊆ T₂ →
    ∀ p q : ℝ² × ℝˣ,
      Relation.EqvGen (fun u v : ℝ² × ℝˣ =>
        ∃ e ∈ T₁, (e.2.2 : ℝ²) = u.1 ∧ (e.1 : ℝ²) = v.1 ∧ a e = v.2 / u.2) p q →
      Relation.EqvGen (fun u v : ℝ² × ℝˣ =>
        ∃ e ∈ T₂, (e.2.2 : ℝ²) = u.1 ∧ (e.1 : ℝ²) = v.1 ∧ a e = v.2 / u.2) p q

def H2 : Prop :=
  ∀ S : Finset ℝ², ∀ (T₀ : Finset (S × S × S)) (a b : (S × S × S) → ℝˣ),
    (∀ e ∈ T₀, (a e : ℝ) + (b e : ℝ) = 1 ∧
      (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²)) →
    ∀ e ∈ T₀, (e.1 : ℝ²) = ((a e : ℝ)⁻¹) • (e.2.2 : ℝ²) + (-(b e : ℝ) / (a e : ℝ)) • (e.2.1 : ℝ²)

def H3 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    ∀ T₀ : Finset (S × S × S),
      (∀ e ∈ T₀, line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∀ e ∈ T₀, (S.filter (fun p => p ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)])).card = 4

def H4 : Prop :=
  ∀ ρ₀ : ℝ, 0 < ρ₀ → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ (T₀ : Finset (S × S × S)) (a b : (S × S × S) → ℝˣ),
      (ExplicitDisjoint T₀ ∧
        (T₀ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
        (∀ e ∈ T₀, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
        (∃ c : ℝ² → Fin 3, ∀ e ∈ T₀, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
        (∀ e ∈ T₀, (a e : ℝ) + (b e : ℝ) = 1 ∧
          (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²))) →
      ρ₀ * (S.card : ℝ) ^ 2 ≤ T₀.card →
      (∀ e ∈ T₀, (e.1 : ℝ²) = ((a e : ℝ)⁻¹) • (e.2.2 : ℝ²) + (-(b e : ℝ) / (a e : ℝ)) • (e.2.1 : ℝ²) ∧
        (S.filter (fun p => p ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)])).card = 4) →
      ∃ T ⊆ T₀, ∃ T' ⊆ T, ρ * (S.card : ℝ) ^ 2 ≤ T'.card ∧
        (∀ x i j, Relation.EqvGen (fun p q : ℝ² × ℝˣ =>
          ∃ e ∈ T, (e.2.2 : ℝ²) = p.1 ∧ (e.1 : ℝ²) = q.1 ∧ a e = q.2 / p.2)
          (x, i) (x, j) → i = j)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2.H2 := by
  intro h1 h2 h3 h4 ρ₀ hρ₀
  obtain ⟨ρ, hρ, N, hN⟩ := h4 ρ₀ hρ₀
  refine ⟨ρ, hρ, N, fun S hSN h5 T₀ a b hstruct hcard => ?_⟩
  have hinv := h2 S T₀ a b hstruct.2.2.2.2
  have h4p := h3 S h5 T₀ (fun e he => (hstruct.2.2.1 e he).2.2.2)
  obtain ⟨T, hTT₀, T', hT'T, hT'card, hbal⟩ := hN S hSN h5 T₀ a b hstruct hcard (fun e he => ⟨hinv e he, h4p e he⟩)
  exact ⟨T', Finset.Subset.trans hT'T hTT₀, hT'card, fun x i j hij => hbal x i j (h1 S T' T a hT'T (x, i) (x, j) hij)⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3
