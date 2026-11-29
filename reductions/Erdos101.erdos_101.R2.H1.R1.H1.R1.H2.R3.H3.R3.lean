import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R3

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R3_H3_R3

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped Classical

def H1 : Prop :=
  ∀ S : Finset ℝ², ∀ (U₁ U₂ : Finset (S × S × S)) (a b : (S × S × S) → ℝˣ),
    U₁ ⊆ U₂ →
    ∀ p q : ℝ² × ℝˣ,
      Relation.EqvGen (fun u v : ℝ² × ℝˣ =>
        ∃ e ∈ U₁, (e.1 : ℝ²) = u.1 ∧ (e.2.1 : ℝ²) = v.1 ∧ b e / a e = v.2 / u.2) p q →
      Relation.EqvGen (fun u v : ℝ² × ℝˣ =>
        ∃ e ∈ U₂, (e.1 : ℝ²) = u.1 ∧ (e.2.1 : ℝ²) = v.1 ∧ b e / a e = v.2 / u.2) p q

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
  ∀ ρ : ℝ, 0 < ρ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ (T : Finset (S × S × S)) (a b : (S × S × S) → ℝˣ), (ExplicitDisjoint T ∧
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
      (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
      (∃ c : ℝ² → Fin 3, ∀ e ∈ T, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
      (∀ e ∈ T, (a e : ℝ) + (b e : ℝ) = 1 ∧
        (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²))) →
    ρ * (S.card : ℝ) ^ 2 ≤ T.card →
    (∀ x i j, Relation.EqvGen (fun p q : ℝ² × ℝˣ =>
        ∃ e ∈ T, (e.2.2 : ℝ²) = p.1 ∧ (e.1 : ℝ²) = q.1 ∧ a e = q.2 / p.2)
        (x, i) (x, j) → i = j) →
    (∀ e ∈ T, (e.1 : ℝ²) = ((a e : ℝ)⁻¹) • (e.2.2 : ℝ²) + (-(b e : ℝ) / (a e : ℝ)) • (e.2.1 : ℝ²) ∧
      (S.filter (fun p => p ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)])).card = 4) →
    ∃ U ⊆ T, ∃ U' ⊆ U, η * (S.card : ℝ) ^ 2 ≤ U'.card ∧
      (∀ x i j, Relation.EqvGen (fun p q : ℝ² × ℝˣ =>
        ∃ e ∈ U, (e.1 : ℝ²) = p.1 ∧ (e.2.1 : ℝ²) = q.1 ∧ b e / a e = q.2 / p.2)
        (x, i) (x, j) → i = j)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R3.H3 := by
  intro h1 h2 h3 h4 ρ hρ
  obtain ⟨η, hη, N, hN⟩ := h4 ρ hρ
  refine ⟨η, hη, N, fun S hSN h5 T a b hstruct hcard hbal _ _ _ => ?_⟩
  have hinv := h2 S T a b hstruct.2.2.2.2
  have h4p := h3 S h5 T (fun e he => (hstruct.2.2.1 e he).2.2.2)
  obtain ⟨U, hUT, U', hU'U, hU'card, hUbal⟩ := hN S hSN h5 T a b hstruct hcard hbal (fun e he => ⟨hinv e he, h4p e he⟩)
  exact ⟨U', Finset.Subset.trans hU'U hUT, hU'card, fun x i j hij => hUbal x i j (h1 S U' U a b hU'U (x, i) (x, j) hij)⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R3_H3_R3
