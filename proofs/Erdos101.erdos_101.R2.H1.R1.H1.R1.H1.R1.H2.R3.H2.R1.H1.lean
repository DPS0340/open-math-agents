import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R3_H2_R1
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R1.H2.R3.H2.R1.H1

Credit: @DPS0340
-/

namespace W48P_Erdos101_R2H1R1H1R1H1R1H2R3H2R1H1

open EuclideanGeometry

theorem sol : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R3_H2_R1.H1 := by
  intro S T hinj
  classical
  have hsub : T.image (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) ⊆
      (S ×ˢ S).image (fun p => line[ℝ, p.1, p.2]) := by
    intro L hL
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hL
    exact Finset.mem_image.mpr ⟨(t.1.1, t.2.1.1), Finset.mem_product.mpr ⟨t.1.2, t.2.1.2⟩, rfl⟩
  calc T.card = (T.image (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)])).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((S ×ˢ S).image (fun p => line[ℝ, p.1, p.2])).card := Finset.card_le_card hsub
    _ ≤ (S ×ˢ S).card := Finset.card_image_le
    _ = S.card * S.card := Finset.card_product S S
    _ = S.card ^ 2 := (sq S.card).symm

end W48P_Erdos101_R2H1R1H1R1H1R1H2R3H2R1H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R3_H2_R1.H1 :=
  W48P_Erdos101_R2H1R1H1R1H1R1H2R3H2R1H1.sol
