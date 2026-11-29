import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
# Linear Bound on Ordered Collinear Triples Pinned at a Point under `NonCollinearFor 5`
-/

namespace PinnedCollinearHelper

open EuclideanGeometry Finset
open scoped Classical

private lemma fiber_card_le_two {S : Finset ℝ²} (hnc : NonCollinearFor 5 (S : Set ℝ²))
    {z a : ℝ²} (hz : z ∈ S) (ha : a ∈ S) :
    (S.filter (fun b => a ≠ b ∧ z ≠ a ∧ z ≠ b ∧ z ∈ line[ℝ, a, b])).card ≤ 2 := by
  set F := S.filter (fun b => a ≠ b ∧ z ≠ a ∧ z ≠ b ∧ z ∈ line[ℝ, a, b])
  by_cases hza : z = a
  · have hempty : F = ∅ := by
      ext b
      simp [F, hza]
    rw [hempty]
    simp
  · by_contra! hgt
    obtain ⟨T, hTF, hTcard⟩ := Finset.exists_subset_card_eq (show 3 ≤ F.card by omega)
    obtain ⟨b₁, b₂, b₃, hb₁₂, hb₁₃, hb₂₃, rfl⟩ := Finset.card_eq_three.mp hTcard
    have memF (b : ℝ²) (hb : b ∈ ({b₁, b₂, b₃} : Finset ℝ²)) :
        b ∈ S ∧ a ≠ b ∧ z ≠ b ∧ b ∈ line[ℝ, z, a] := by
      have hbF := hTF hb
      obtain ⟨hbS, hab, _, hzb, hzl⟩ := Finset.mem_filter.mp hbF
      have hcol : Collinear ℝ ({z, a, b} : Set ℝ²) :=
        collinear_insert_of_mem_affineSpan_pair hzl
      have hbl : b ∈ line[ℝ, z, a] :=
        hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hza
      exact ⟨hbS, hab, hzb, hbl⟩
    obtain ⟨hb₁S, hab₁, hzb₁, hb₁l⟩ := memF b₁ (by simp)
    obtain ⟨hb₂S, hab₂, hzb₂, hb₂l⟩ := memF b₂ (by simp)
    obtain ⟨hb₃S, hab₃, hzb₃, hb₃l⟩ := memF b₃ (by simp)
    let U : Finset ℝ² := insert b₁ (insert b₂ (insert b₃ ({z, a} : Finset ℝ²)))
    have hU_sub : (U : Set ℝ²) ⊆ (S : Set ℝ²) := by
      intro x hx
      simp only [U, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hU_card : U.card = 5 := by
      dsimp only [U]
      rw [Finset.card_insert_of_notMem (by simp [hb₁₂, hb₁₃, Ne.symm hzb₁, Ne.symm hab₁]),
        Finset.card_insert_of_notMem (by simp [hb₂₃, Ne.symm hzb₂, Ne.symm hab₂]),
        Finset.card_insert_of_notMem (by simp [Ne.symm hzb₃, Ne.symm hab₃]),
        Finset.card_pair hza]
    have hU_ncard : (U : Set ℝ²).ncard = 5 := by
      rw [Set.ncard_coe_finset]
      exact hU_card
    have hU_col : Collinear ℝ (U : Set ℝ²) := by
      have hc := collinear_insert_insert_insert_of_mem_affineSpan_pair hb₁l hb₂l hb₃l
      simpa [U] using hc
    exact hnc (U : Set ℝ²) hU_sub U.finite_toSet hU_ncard hU_col

theorem main_thm :
    OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1.H2 := by
  intro S hnc z hz
  classical
  let P : ℝ² × ℝ² → Prop := fun p => p.1 ≠ p.2 ∧ z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ line[ℝ, p.1, p.2]
  have hsub : (S ×ˢ S).filter P ⊆
      S.biUnion (fun a => (S.filter (fun b => a ≠ b ∧ z ≠ a ∧ z ≠ b ∧ z ∈ line[ℝ, a, b])).image
        (fun b => (a, b))) := by
    intro p hp
    obtain ⟨hpS, hpP⟩ := Finset.mem_filter.mp hp
    obtain ⟨haS, hbS⟩ := Finset.mem_product.mp hpS
    exact Finset.mem_biUnion.mpr ⟨p.1, haS, Finset.mem_image.mpr
      ⟨p.2, Finset.mem_filter.mpr ⟨hbS, hpP⟩, Prod.eta p⟩⟩
  calc ((S ×ˢ S).filter P).card
      ≤ (S.biUnion (fun a =>
          (S.filter (fun b => a ≠ b ∧ z ≠ a ∧ z ≠ b ∧ z ∈ line[ℝ, a, b])).image
            (fun b => (a, b)))).card := Finset.card_le_card hsub
    _ ≤ ∑ a ∈ S, ((S.filter (fun b => a ≠ b ∧ z ≠ a ∧ z ≠ b ∧ z ∈ line[ℝ, a, b])).image
          (fun b => (a, b))).card := Finset.card_biUnion_le
    _ ≤ ∑ a ∈ S, (S.filter (fun b => a ≠ b ∧ z ≠ a ∧ z ≠ b ∧ z ∈ line[ℝ, a, b])).card :=
        Finset.sum_le_sum fun a _ => Finset.card_image_le
    _ ≤ ∑ _a ∈ S, 2 := Finset.sum_le_sum fun a ha => fiber_card_le_two hnc hz ha
    _ = 2 * S.card := by simp [Nat.mul_comm]

end PinnedCollinearHelper

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1.H2 :=
  PinnedCollinearHelper.main_thm
