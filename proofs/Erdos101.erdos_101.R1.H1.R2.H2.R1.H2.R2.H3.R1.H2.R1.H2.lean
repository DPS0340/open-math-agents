import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R2_H3_R1_H2_R1

/-!
# Proof of Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R2.H3.R1.H2.R1.H2

For `1 ≤ η` and `1 ≤ S.card`, disjoint subsets `W0, W1 ⊆ S` each of cardinality at least
`η * S.card ≥ S.card` satisfy `2 * S.card ≤ W0.card + W1.card = (W0 ∪ W1).card ≤ S.card`,
a contradiction. Thus `H2` holds vacuously with `N = 1`.
-/

namespace OMA.Proof_Erdos101_Up87134_H2

open EuclideanGeometry Finset

theorem solution_aux :
    OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R2_H3_R1_H2_R1.H2 := by
  intro _ _ η hη hη1
  refine ⟨1, 1, by norm_num, 1, ?_⟩
  intro S W0 W1 W2 W3 hN hW0 hW1 _ _ hdisj01 _ _ _ _ _ _ _ hW0card hW1card
  exfalso
  have hsub : W0 ∪ W1 ⊆ S := Finset.union_subset hW0 hW1
  have hcard_le : W0.card + W1.card ≤ S.card := by
    rw [← Finset.card_union_of_disjoint hdisj01]
    exact Finset.card_le_card hsub
  have hcardR : (W0.card : ℝ) + (W1.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard_le
  have hS_ge1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hN
  have hS_le0 : (S.card : ℝ) ≤ (W0.card : ℝ) := by nlinarith
  have hS_le1 : (S.card : ℝ) ≤ (W1.card : ℝ) := by nlinarith
  linarith

end OMA.Proof_Erdos101_Up87134_H2

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R2_H3_R1_H2_R1.H2 :=
  OMA.Proof_Erdos101_Up87134_H2.solution_aux
