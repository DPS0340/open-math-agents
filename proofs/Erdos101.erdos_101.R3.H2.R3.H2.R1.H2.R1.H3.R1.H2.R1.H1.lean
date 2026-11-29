import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1_H3_R1_H2_R1

/-!
# Proof of Erdos101.erdos_101.R3.H2.R3.H2.R1.H2.R1.H3.R1.H2.R1.H1

Given `W p = {a, b, c₁, d}` with `a, b, c₁, d ∈ B`, `a ≠ b`, `c₁ ≠ d`, and
`line[ℝ, a, b] ≠ line[ℝ, c₁, d]`, we immediately have `W p ⊆ B` and `(W p).card ≤ 4`.
Moreover, at least one of `c₁, d` lies outside `{a, b}` (otherwise `{c₁, d} = {a, b}`,
contradicting `line[ℝ, a, b] ≠ line[ℝ, c₁, d]`), giving a 3-element subset of `W p`.
-/

namespace OMA.Proof_Erdos101_Up90767_H1

open EuclideanGeometry Finset
open scoped Classical

theorem solution_aux :
    OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro B S W hW p hp
  obtain ⟨a, haB, b, hbB, c₁, hcB, d, hdB, hWp, hab, hcd, hline, _, _⟩ := hW p hp
  rw [hWp]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · have hex : (c₁ ≠ a ∧ c₁ ≠ b) ∨ (d ≠ a ∧ d ≠ b) := by
      by_contra h
      push Not at h
      obtain ⟨hc_in, hd_in⟩ := h
      by_cases hca : c₁ = a
      · have hdb : d = b := by
          by_contra hne
          have hda : d = a := by
            by_cases hda' : d = a
            · exact hda'
            · exact False.elim (hne (hd_in hda'))
          exact hcd (hca.trans hda.symm)
        exact hline (by rw [hca, hdb])
      · have hcb : c₁ = b := hc_in hca
        have hda : d = a := by
          by_contra hne
          exact hcd (hcb.trans (hd_in hne).symm)
        exact hline (by rw [hcb, hda, Set.pair_comm])
    rcases hex with ⟨hca, hcb⟩ | ⟨hda, hdb⟩
    · have hsub : ({c₁, a, b} : Finset ℝ²) ⊆ {a, b, c₁, d} := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx ⊢
        tauto
      have hcard3 : ({c₁, a, b} : Finset ℝ²).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hab]
        · simp [hca, hcb]
      exact hcard3 ▸ Finset.card_le_card hsub
    · have hsub : ({d, a, b} : Finset ℝ²) ⊆ {a, b, c₁, d} := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx ⊢
        tauto
      have hcard3 : ({d, a, b} : Finset ℝ²).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hab]
        · simp [hda, hdb]
      exact hcard3 ▸ Finset.card_le_card hsub
  · calc ({a, b, c₁, d} : Finset ℝ²).card
        ≤ ({b, c₁, d} : Finset ℝ²).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({c₁, d} : Finset ℝ²).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ ({d} : Finset ℝ²).card + 1 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
      _ = 4 := by rw [Finset.card_singleton]

end OMA.Proof_Erdos101_Up90767_H1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1_H3_R1_H2_R1.H1 :=
  OMA.Proof_Erdos101_Up90767_H1.solution_aux
