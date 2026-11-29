import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3_H2_R2
import Mathlib

-- Credit: @DPS0340

namespace OMA.Proof_Erdos101_Up79382_H2

open Finset
open scoped BigOperators Classical

theorem solution_aux :
    OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3_H2_R2.H2 := by
  intro κ η hκ hη
  refine ⟨η * κ, mul_pos hη hκ, ?_⟩
  intro X _ E w Q δ hQ hcoll
  by_cases hQ_empty : Q = ∅
  · refine ⟨∅, Finset.empty_subset E, ?_, fun _ => 0, fun _ => 0, by simp⟩
    have hQ0 : (Q.card : ℝ) = 0 := by rw [hQ_empty]; simp
    have hX0 : (Fintype.card X : ℝ) = 0 := by
      by_contra hne
      have hpos : (0 : ℝ) < (Fintype.card X : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hne)
      have h4 : (0 : ℝ) < (Fintype.card X : ℝ) ^ 4 := by positivity
      nlinarith
    simp [hX0]
  have hQ_ne : Q.Nonempty := Finset.nonempty_iff_ne_empty.mpr hQ_empty
  have hQ_pos : (0 : ℝ) < (Q.card : ℝ) := by exact_mod_cast hQ_ne.card_pos
  -- Step 1: Pick most popular defect value c₀ ∈ Q.image δ
  let V : Finset ℝ := Q.image δ
  have hV_ne : V.Nonempty := hQ_ne.image δ
  obtain ⟨c₀, _, hmax_c⟩ := Finset.exists_max_image V (fun v => (Q.filter (fun q => δ q = v)).card) hV_ne
  let Qc : Finset ((X × X) × (X × X)) := Q.filter (fun q => δ q = c₀)
  have hcoll_eq : ((Q ×ˢ Q).filter (fun r => δ r.1 = δ r.2)).card =
      ∑ v ∈ V, (Q.filter (fun q => δ q = v)).card ^ 2 := by
    have hbij : ∀ v ∈ V,
        ((Q ×ˢ Q).filter (fun r => δ r.1 = v ∧ δ r.2 = v)).card =
          (Q.filter (fun q => δ q = v)).card ^ 2 := by
      intro v _
      rw [sq, ← Finset.card_product]
      congr 1; ext ⟨q₁, q₂⟩
      simp [Finset.mem_product, Finset.mem_filter]; tauto
    have hpart : (Q ×ˢ Q).filter (fun r => δ r.1 = δ r.2) =
        V.biUnion (fun v => (Q ×ˢ Q).filter (fun r => δ r.1 = v ∧ δ r.2 = v)) := by
      ext ⟨q₁, q₂⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, V, Finset.mem_image]
      constructor
      · rintro ⟨⟨hq₁, hq₂⟩, heq⟩
        exact ⟨δ q₁, ⟨q₁, hq₁, rfl⟩, ⟨hq₁, hq₂⟩, rfl, heq.symm⟩
      · rintro ⟨v, _, ⟨hq₁, hq₂⟩, h1, h2⟩
        exact ⟨⟨hq₁, hq₂⟩, h1.trans h2.symm⟩
    have hdisj : (V : Set ℝ).PairwiseDisjoint (fun v => (Q ×ˢ Q).filter (fun r => δ r.1 = v ∧ δ r.2 = v)) := by
      intro v₁ _ v₂ _ hne
      apply Finset.disjoint_left.mpr
      intro r hr₁ hr₂
      exact hne ((Finset.mem_filter.mp hr₁).2.1.symm.trans (Finset.mem_filter.mp hr₂).2.1)
    rw [hpart, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl hbij
  have hsum_V : ∑ v ∈ V, (Q.filter (fun q => δ q = v)).card = Q.card :=
    (Finset.card_eq_sum_card_fiberwise (f := δ) (s := Q) (t := V) (fun q hq => Finset.mem_image_of_mem δ hq)).symm
  have hcoll_le : ((Q ×ˢ Q).filter (fun r => δ r.1 = δ r.2)).card ≤ Qc.card * Q.card := by
    rw [hcoll_eq]
    calc ∑ v ∈ V, (Q.filter (fun q => δ q = v)).card ^ 2
        ≤ ∑ v ∈ V, Qc.card * (Q.filter (fun q => δ q = v)).card := by
          apply Finset.sum_le_sum; intro v hv
          rw [sq]
          exact Nat.mul_le_mul_right _ (hmax_c v hv)
      _ = Qc.card * ∑ v ∈ V, (Q.filter (fun q => δ q = v)).card := (Finset.mul_sum _ _ _).symm
      _ = Qc.card * Q.card := by rw [hsum_V]
  have hQc_lb : η * κ * (Fintype.card X : ℝ) ^ 4 ≤ (Qc.card : ℝ) := by
    have hcoll_leR : (((Q ×ˢ Q).filter (fun r => δ r.1 = δ r.2)).card : ℝ) ≤ (Qc.card : ℝ) * (Q.card : ℝ) := by
      exact_mod_cast hcoll_le
    have h1 : η * (Q.card : ℝ) ≤ (Qc.card : ℝ) := by nlinarith
    nlinarith
  -- Step 2: Fix q₂ = (x₀, y₀) ∈ X × X maximizing the fiber E' ⊆ E
  have hX_ne : (Finset.univ : Finset (X × X)).Nonempty := by
    obtain ⟨q₀, _⟩ := hQ_ne
    exact ⟨q₀.2, Finset.mem_univ _⟩
  let fib : X × X → Finset (X × X) := fun q₂ => E.filter (fun p => (p, q₂) ∈ Qc)
  obtain ⟨q₀, _, hmax_q⟩ := Finset.exists_max_image (Finset.univ : Finset (X × X)) (fun q₂ => (fib q₂).card) hX_ne
  have hQc_sum : Qc.card = ∑ q₂ : X × X, (fib q₂).card := by
    have h1 : Qc.card = ∑ q₂ : X × X, (Qc.filter (fun q => q.2 = q₂)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    rw [h1]
    apply Finset.sum_congr rfl; intro q₂ _
    refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqQc, hq2⟩
      have hq1E : q.1 ∈ E := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hqQc).1).1).1
      refine Finset.mem_filter.mpr ⟨hq1E, ?_⟩
      rwa [← hq2]
    · intro a ha b hb hab
      exact Prod.ext hab ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, hpQc⟩
      exact ⟨(p, q₂), Finset.mem_filter.mpr ⟨hpQc, rfl⟩, rfl⟩
  have hQc_le_fib : Qc.card ≤ Fintype.card X ^ 2 * (fib q₀).card := by
    rw [hQc_sum]
    calc ∑ q₂ : X × X, (fib q₂).card
        ≤ ∑ _q₂ : X × X, (fib q₀).card := Finset.sum_le_sum fun q₂ _ => hmax_q q₂ (Finset.mem_univ _)
      _ = (Finset.univ : Finset (X × X)).card * (fib q₀).card := by simp
      _ = Fintype.card X ^ 2 * (fib q₀).card := by simp [Fintype.card_prod, sq]
  have hX_pos : (0 : ℝ) < (Fintype.card X : ℝ) := by
    obtain ⟨q, _⟩ := hQ_ne
    have : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨q.1.1⟩
    exact_mod_cast this
  have hfib_lb : η * κ * (Fintype.card X : ℝ) ^ 2 ≤ ((fib q₀).card : ℝ) := by
    have hleR : (Qc.card : ℝ) ≤ (Fintype.card X : ℝ) ^ 2 * ((fib q₀).card : ℝ) := by
      exact_mod_cast hQc_le_fib
    have hcomb : (Fintype.card X : ℝ) ^ 2 * (η * κ * (Fintype.card X : ℝ) ^ 2) ≤
        (Fintype.card X : ℝ) ^ 2 * ((fib q₀).card : ℝ) := by linarith
    exact le_of_mul_le_mul_left hcomb (by positivity)
  refine ⟨fib q₀, Finset.filter_subset _ _, hfib_lb,
    fun x => w (x, q₀.2) + c₀ - w q₀, fun y => -w (q₀.1, y), ?_⟩
  intro p hp
  have hpQc : (p, q₀) ∈ Qc := (Finset.mem_filter.mp hp).2
  have hδ : w p - w (p.1, q₀.2) + w q₀ - w (q₀.1, p.2) = c₀ := (Finset.mem_filter.mp hpQc).2
  linarith

end OMA.Proof_Erdos101_Up79382_H2

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3_H2_R2.H2 :=
  OMA.Proof_Erdos101_Up79382_H2.solution_aux
