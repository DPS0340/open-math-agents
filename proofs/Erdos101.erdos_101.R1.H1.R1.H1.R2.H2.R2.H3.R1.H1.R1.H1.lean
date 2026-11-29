import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2_H3_R1_H1_R1
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R2.H3.R1.H1.R1.H1

Credit: @DPS0340
-/

namespace W73P_Erdos101_R1H1R1H1R2H2R2H3R1H1R1H1

open EuclideanGeometry
open scoped Classical

theorem sol : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2_H3_R1_H1_R1.H1 := by
  classical
  intro s n hs V hVn G hGn hG3
  have hpeel : ∀ k : ℕ, ∀ (V' : Finset ℝ²) (G' : Finset (AffineSubspace ℝ ℝ²)),
      V'.card ≤ k → V' ⊆ V → G' ⊆ G →
      (∀ L ∈ G', 3 ≤ (V'.filter (fun p => p ∈ L)).card) →
      2 * n ^ 2 ≤ 2 * s * G'.card + 2 * n * (V.card - V'.card) →
      ∃ V₀ ⊆ V', ∃ G₀ ⊆ G', n ^ 2 ≤ 2 * s * G₀.card ∧
        (∀ L ∈ G₀, 3 ≤ (V₀.filter (fun p => p ∈ L)).card) ∧
        ∀ p ∈ V₀, n ≤ s * (G₀.filter (fun L => p ∈ L)).card := by
    intro k
    induction k with
    | zero =>
      intro V' G' hV0 hV'V hG'G h3 hinv
      have hVe : V' = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hV0)
      refine ⟨V', Finset.Subset.rfl, G', Finset.Subset.rfl, ?_, h3, fun p hp => by rw [hVe] at hp; exact absurd hp (Finset.notMem_empty p)⟩
      have hsub : V.card - V'.card ≤ V.card := Nat.sub_le _ _
      have hmul : 2 * n * (V.card - V'.card) ≤ n ^ 2 := by
        calc 2 * n * (V.card - V'.card) ≤ 2 * n * V.card := Nat.mul_le_mul_left _ hsub
          _ = n * (2 * V.card) := by ring
          _ ≤ n * n := Nat.mul_le_mul_left n hVn
          _ = n ^ 2 := (sq n).symm
      omega
    | succ k ih =>
      intro V' G' hVk hV'V hG'G h3 hinv
      by_cases hgood : ∀ p ∈ V', n ≤ s * (G'.filter (fun L => p ∈ L)).card
      · refine ⟨V', Finset.Subset.rfl, G', Finset.Subset.rfl, ?_, h3, hgood⟩
        have hsub : V.card - V'.card ≤ V.card := Nat.sub_le _ _
        have hmul : 2 * n * (V.card - V'.card) ≤ n ^ 2 := by
          calc 2 * n * (V.card - V'.card) ≤ 2 * n * V.card := Nat.mul_le_mul_left _ hsub
            _ = n * (2 * V.card) := by ring
            _ ≤ n * n := Nat.mul_le_mul_left n hVn
            _ = n ^ 2 := (sq n).symm
        omega
      · push Not at hgood
        obtain ⟨p, hpV', hplt⟩ := hgood
        let V'' := V'.erase p
        let G'' := G'.filter (fun L => p ∉ L)
        have hV''card : V''.card + 1 = V'.card := Finset.card_erase_add_one hpV'
        have hV'leV : V'.card ≤ V.card := Finset.card_le_card hV'V
        have hsub_eq : V.card - V''.card = (V.card - V'.card) + 1 := by omega
        have hGcard : G'.card = G''.card + (G'.filter (fun L => p ∈ L)).card := by
          have hun : G' = G'' ∪ G'.filter (fun L => p ∈ L) := by
            ext L; simp only [G'', Finset.mem_union, Finset.mem_filter]; by_cases h : p ∈ L <;> simp [h]
          have hdis : Disjoint G'' (G'.filter (fun L => p ∈ L)) := by
            rw [Finset.disjoint_left]; intro L h1 h2
            exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          conv_lhs => rw [hun]
          exact Finset.card_union_of_disjoint hdis
        have h3'' : ∀ L ∈ G'', 3 ≤ (V''.filter (fun q => q ∈ L)).card := by
          intro L hL
          obtain ⟨hLG', hpL⟩ := Finset.mem_filter.mp hL
          have hfeq : V''.filter (fun q => q ∈ L) = V'.filter (fun q => q ∈ L) := by
            ext q; simp only [V'', Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨⟨_, hq⟩, hqL⟩ => ⟨hq, hqL⟩, fun ⟨hq, hqL⟩ => ⟨⟨fun hqp => hpL (hqp ▸ hqL), hq⟩, hqL⟩⟩
          rw [hfeq]; exact h3 L hLG'
        have hinv'' : 2 * n ^ 2 ≤ 2 * s * G''.card + 2 * n * (V.card - V''.card) := by
          have hsplitG : 2 * s * G'.card = 2 * s * G''.card + 2 * (s * (G'.filter (fun L => p ∈ L)).card) := by
            rw [hGcard]; ring
          have hsplitV : 2 * n * (V.card - V''.card) = 2 * n * (V.card - V'.card) + 2 * n := by
            rw [hsub_eq]; ring
          omega
        obtain ⟨V₀, hV₀, G₀, hG₀, hG₀n, hG₀3, hG₀d⟩ := ih V'' G'' (by omega)
          ((Finset.erase_subset p V').trans hV'V) ((Finset.filter_subset _ G').trans hG'G) h3'' hinv''
        exact ⟨V₀, hV₀.trans (Finset.erase_subset p V'), G₀, hG₀.trans (Finset.filter_subset _ G'), hG₀n, hG₀3, hG₀d⟩
  exact hpeel V.card V G le_rfl Finset.Subset.rfl Finset.Subset.rfl hG3 (by rw [Nat.sub_self, mul_zero, add_zero]; nlinarith)

end W73P_Erdos101_R1H1R1H1R2H2R2H3R1H1R1H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2_H3_R1_H1_R1.H1 :=
  W73P_Erdos101_R1H1R1H1R2H2R2H3R1H1R1H1.sol
