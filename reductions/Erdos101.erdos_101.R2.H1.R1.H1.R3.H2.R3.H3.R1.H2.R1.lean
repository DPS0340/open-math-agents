import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R1
import Mathlib

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R1_H2_R1

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical
open SimpleGraph.TripartiteFromTriangles
open Finset EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical
open Finset
open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset

def H1 : Prop :=
  ∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 0 = c) → Collinear ℝ S

def H2 : Prop :=
  ∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 1 = c) → Collinear ℝ S

def H3 : Prop :=
  ∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 0 - p 1 = c) → Collinear ℝ S

def H4 : Prop :=
  (∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 0 = c) → Collinear ℝ S) →
  (∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 1 = c) → Collinear ℝ S) →
  (∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 0 - p 1 = c) → Collinear ℝ S) →
  (∀ (C : ℕ) (μ : ℝ), 0<μ → ∃ δ : ℝ, 0<δ ∧ ∃ N : ℕ,
    ∀ (W B : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)), N≤W.card →
    NonCollinearFor 5 (W : Set ℝ²) → B⊆W → (B.card : ℝ)^2≤C*W.card →
    (∀ L∈A, L∈linesWithPointsFor 4 (W : Set ℝ²) ∧ (∀ q∈B, q∉L) ∧
    ∃ v : Fin 4 ↪ W, ∃ b : Fin 4 × Fin 4 ↪ B, ∀ i,
    let l := line[ℝ, (b (i,0) : ℝ²), (b (i,1) : ℝ²)]
    let m := line[ℝ, (b (i,2) : ℝ²), (b (i,3) : ℝ²)]
    (v i : ℝ²)∈L ∧ l≠m ∧ (v i : ℝ²)∈l ∧ (v i : ℝ²)∈m) →
    let V := W × W × W
    let i (e : V) := (e.1,e.2.1)
    let j (e : V) := (e.1,e.2.2)
    let l (e : V) := line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]
    let ok (T : Finset V) (t : V → ℝ) (g h : W → W → ℝˣ) :=
    ExplicitDisjoint T ∧ Set.InjOn l T ∧ ∀ e∈T,
    e.1≠e.2.1 ∧ e.1≠e.2.2 ∧ e.2.1≠e.2.2 ∧ l e∈A ∧
    (e.2.2 : ℝ²)=(1-t e) • (e.1 : ℝ²)+t e • (e.2.1 : ℝ²) ∧
    t e*(g e.1 e.2.1 : ℝ)=1-t e ∧ (h e.1 e.2.2 : ℝ)=1-t e
    let R (E : Finset (W × W)) (u : W → W → ℝˣ) (p : W × W) := E.filter fun q =>
    (p.1,q.2)∈E ∧ (q.1,p.2)∈E ∧ q.1≠p.1 ∧ q.2≠p.2 ∧
    u p.1 p.2*u q.1 q.2=u p.1 q.2*u q.1 p.2
    ∀ T₀ t₀ g₀ h₀, ok T₀ t₀ g₀ h₀ →
    μ*(W.card : ℝ)^4 ≤ ∑ e∈T₀, ((R (T₀.image i) g₀ (i e)).card : ℝ) →
    ∃ T t g h, ok T t g h ∧ T.image l⊆T₀.image l ∧
    δ*(W.card : ℝ)^6 ≤ ∑ e∈T,
    ((R (T.image i) g (i e)).card : ℝ)*(R (T.image j) h (j e)).card)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R1.H2
  convert h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R1_H2_R1
