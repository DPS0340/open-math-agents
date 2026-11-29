import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R3
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R2.H2.R1.H2.R2.H2.R3.H3

Credit: @DPS0340
-/

namespace W63P_Erdos101_R3H2R2H2R3H2R2H2R1H2R2H2R3H3

open EuclideanGeometry
open scoped Classical

theorem sol : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R3.H3 := by
  classical
  intro c hc V G hG
  have hind : ∀ k : ℕ, ∀ (V₁ : Finset ℝ²) (G₁ : Finset (AffineSubspace ℝ ℝ²)),
      V₁.card = k → V₁ ⊆ V → G₁ ⊆ G →
      (∀ L ∈ G₁, L ∈ linesWithPointsFor 4 (V₁ : Set ℝ²)) →
      ∃ (V' : Finset ℝ²) (G' : Finset (AffineSubspace ℝ ℝ²)),
        V' ⊆ V₁ ∧ G' ⊆ G₁ ∧
        (G₁.card : ℝ) - (G'.card : ℝ) ≤ c * (V.card : ℝ) * (V₁.card : ℝ) ∧
        (∀ L ∈ G', L ∈ linesWithPointsFor 4 (V' : Set ℝ²)) ∧
        (∀ p ∈ V', c * (V.card : ℝ) ≤ ((G'.filter (fun L => p ∈ L)).card : ℝ)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro V₁ G₁ hk hV₁ hG₁ hlines₁
      by_cases hall : ∀ p ∈ V₁, c * (V.card : ℝ) ≤ ((G₁.filter (fun L => p ∈ L)).card : ℝ)
      · exact ⟨V₁, G₁, Finset.Subset.rfl, Finset.Subset.rfl, by rw [sub_self]; positivity, hlines₁, hall⟩
      · push_neg at hall
        obtain ⟨p, hpV₁, hdeg_lt⟩ := hall
        let V₂ := V₁.erase p
        let G₂ := G₁.filter (fun L => p ∉ L)
        have hV₂_card : V₂.card < k := by rw [← hk]; exact Finset.card_erase_lt_of_mem hpV₁
        have hlines₂ : ∀ L ∈ G₂, L ∈ linesWithPointsFor 4 (V₂ : Set ℝ²) := by
          intro L hL
          have hLG₁ : L ∈ G₁ := (Finset.mem_filter.mp hL).1
          have hpnotL : p ∉ L := (Finset.mem_filter.mp hL).2
          obtain ⟨⟨a, ha, b, hb, hab, hLeq⟩, hnc⟩ := hlines₁ L hLG₁
          have ha' : a ∈ (V₂ : Set ℝ²) := by
            have haL : a ∈ L := hLeq ▸ subset_affineSpan ℝ _ (Set.mem_insert a _)
            exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h => hpnotL (h ▸ haL), Finset.mem_coe.mp ha⟩)
          have hb' : b ∈ (V₂ : Set ℝ²) := by
            have hbL : b ∈ L := hLeq ▸ subset_affineSpan ℝ _ (Set.mem_insert_of_mem a (Set.mem_singleton b))
            exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h => hpnotL (h ▸ hbL), Finset.mem_coe.mp hb⟩)
          have hinter : (L : Set ℝ²) ∩ (V₂ : Set ℝ²) = (L : Set ℝ²) ∩ (V₁ : Set ℝ²) := by
            ext x
            simp only [Set.mem_inter_iff, Finset.mem_coe, V₂, Finset.mem_erase, SetLike.mem_coe]
            constructor
            · rintro ⟨hxL, _, hxV₁⟩; exact ⟨hxL, hxV₁⟩
            · rintro ⟨hxL, hxV₁⟩; exact ⟨hxL, fun h => hpnotL (h ▸ hxL), hxV₁⟩
          exact ⟨⟨a, ha', b, hb', hab, hLeq⟩, by rwa [hinter]⟩
        obtain ⟨V', G', hV'sub, hG'sub, hdiff, hlines', hdeg'⟩ :=
          ih V₂.card hV₂_card V₂ G₂ rfl ((Finset.erase_subset p V₁).trans hV₁) ((Finset.filter_subset _ G₁).trans hG₁) hlines₂
        have hG₁_split : G₁.card = G₂.card + (G₁.filter (fun L => p ∈ L)).card := by
          have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun L => p ∈ L) G₁)
          have hsdiff : G₁ \ G₁.filter (fun L => p ∈ L) = G₂ := by
            ext L; simp only [Finset.mem_sdiff, Finset.mem_filter, G₂]; tauto
          rw [hsdiff] at h1
          omega
        have hV₁_eq : (V₁.card : ℝ) = (V₂.card : ℝ) + 1 := by
          have h1 : V₂.card + 1 = V₁.card := by
            dsimp only [V₂]; rw [Finset.card_erase_of_mem hpV₁]
            exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨p, hpV₁⟩)
          exact_mod_cast h1.symm
        have hG₁_r : (G₁.card : ℝ) - (G₂.card : ℝ) = ((G₁.filter (fun L => p ∈ L)).card : ℝ) := by
          have : (G₁.card : ℝ) = (G₂.card : ℝ) + ((G₁.filter (fun L => p ∈ L)).card : ℝ) := by exact_mod_cast hG₁_split
          linarith
        refine ⟨V', G', hV'sub.trans (Finset.erase_subset p V₁), hG'sub.trans (Finset.filter_subset _ G₁), ?_, hlines', hdeg'⟩
        rw [hV₁_eq]
        nlinarith
  obtain ⟨V', G', hV', hG', hdiff, hlines', hdeg'⟩ := hind V.card V G rfl Finset.Subset.rfl Finset.Subset.rfl hG
  exact ⟨V', G', hV', hG', by linarith [show c * (V.card : ℝ) * (V.card : ℝ) = c * (V.card : ℝ) ^ 2 by ring], hlines', hdeg'⟩

end W63P_Erdos101_R3H2R2H2R3H2R2H2R1H2R2H2R3H3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R3.H3 :=
  W63P_Erdos101_R3H2R2H2R3H2R2H2R1H2R2H2R3H3.sol
