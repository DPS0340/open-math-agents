import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R3

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R3_H3_R2

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped Classical

def H1 : Prop :=
  ∀ S : Finset ℝ², ∀ T₀ : Finset (S × S × S),
    (T₀ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
    T₀.card ≤ S.card * S.card

def H2 : Prop :=
  ∀ S : Finset ℝ², ∀ T₀ : Finset (S × S × S),
    (T₀ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
    ∀ p : S, (T₀.filter (fun e => e.1 = p)).card ≤ S.card ∧
      (T₀.filter (fun e => e.2.1 = p)).card ≤ S.card

def H3 : Prop :=
  ∀ S : Finset ℝ², ∀ (T₀ : Finset (S × S × S)) (a b : (S × S × S) → ℝˣ),
    (∀ e ∈ T₀, (a e : ℝ) + (b e : ℝ) = 1 ∧
      (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²)) →
    ∀ e ∈ T₀, (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]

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
    T.card ≤ S.card * S.card →
    (∀ p : S, (T.filter (fun e => e.1 = p)).card ≤ S.card ∧
      (T.filter (fun e => e.2.1 = p)).card ≤ S.card) →
    (∀ e ∈ T, (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
    ∃ U ⊆ T, η * (S.card : ℝ) ^ 2 ≤ U.card ∧ (∀ x i j, Relation.EqvGen (fun p q : ℝ² × ℝˣ =>
        ∃ e ∈ U, (e.1 : ℝ²) = p.1 ∧ (e.2.1 : ℝ²) = q.1 ∧ b e / a e = q.2 / p.2)
        (x, i) (x, j) → i = j)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R3.H3 := by
  intro h1 h2 h3 h4 ρ hρ
  obtain ⟨η, hη, N, hN⟩ := h4 ρ hρ
  refine ⟨η, hη, N, fun S hSN h5 T a b hstruct hcard hbal _ _ _ => ?_⟩
  exact hN S hSN h5 T a b hstruct hcard hbal (h1 S T hstruct.2.1) (h2 S T hstruct.2.1) (h3 S T a b hstruct.2.2.2.2)

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R3_H3_R2
