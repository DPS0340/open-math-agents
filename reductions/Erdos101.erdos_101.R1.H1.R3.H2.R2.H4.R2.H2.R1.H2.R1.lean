import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R1
import Mathlib

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R1_H2_R1

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical
open scoped Classical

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
  (∀ η : ℝ, 0 < η → η < 1 / 3 → ∃ k D d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W : Finset ℝ², N ≤ S.card → W ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    η * S.card ≤ W.card →
    let rich := linesWithPointsFor 4 (S : Set ℝ²)
    let a : ℝ := η ^ 2 / 8
    ∀ q r s : ℝ², q ∈ S → r ∈ S → s ∈ S → ¬ Collinear ℝ ({q,r,s} : Set ℝ²) →
    (∀ p ∈ W, p ∉ line[ℝ,q,r] ∧ p ∉ line[ℝ,r,s] ∧ p ∉ line[ℝ,s,q] ∧
    line[ℝ,q,p] ∈ rich ∧ line[ℝ,r,p] ∈ rich ∧ line[ℝ,s,p] ∈ rich) →
    (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
    ∀ L ∈ A, p ∈ L ∧ L ∈ rich) →
    let P := fun x : ℝ² => W.image (fun p => line[ℝ,x,p])
    Disjoint (P q) (P r) → Disjoint (P r) (P s) → Disjoint (P s) (P q) →
    η * S.card ≤ (P q).card → η * S.card ≤ (P r).card → η * S.card ≤ (P s).card →
    3 * (P q).card ≤ S.card - 1 → 3 * (P r).card ≤ S.card - 1 → 3 * (P s).card ≤ S.card - 1 →
    W.card ≤ (P q).card * (P r).card → W.card ≤ (P r).card * (P s).card →
    W.card ≤ (P s).card * (P q).card → 2 * (P q).card < W.card →
    (∃ L ∈ P q, 3 ≤ (W.filter (fun p => p ∈ L)).card) →
    ∀ A₀ : Finset (AffineSubspace ℝ ℝ²), (∀ L ∈ A₀, q ∉ L ∧ r ∉ L ∧ s ∉ L ∧ L ∈ rich) →
    (η * (S.card : ℝ) - 3) * W.card ≤ 4 * (A₀.card : ℝ) →
    ∀ t : ℝ, (∀ p ∈ S, ∀ b ∈ S, p 0 + t * p 1 = b 0 + t * b 1 → p = b) →
    (∀ B : List ℝ² → MvPolynomial (Fin 2) ℝ, (∀ v, B v ≠ 0 ∧ (B v).totalDegree ≤ D) →
    ∃ l : List ℝ², l.length = k ∧ l.Nodup ∧ (∀ p ∈ l, p ∈ W) ∧
    (∀ u p v, l = u ++ p :: v → eval (fun i => p i) (B v) ≠ 0) ∧
    ∃ C ⊆ (S \ W), a ^ (k+1) * S.card ≤ C.card ∧
    ∀ b ∈ C, ∀ p ∈ l, p ≠ b ∧ line[ℝ,p,b] ∈ rich) →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
    c * S.card ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R1.H2
  convert h4 h1 h2 h3

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R1_H2_R1
