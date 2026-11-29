import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H1

Credit: @DPS0340
-/

namespace W25P_Erdos101_R1H2R1H2R3H2R1H2R1H2R1H1

open EuclideanGeometry

theorem sol : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro X Y B hB
  classical
  have hsub : B ⊆ (X ×ˢ Y).image (fun p => line[ℝ, p.1, p.2]) := by
    intro L hL
    obtain ⟨x, hx, y, hy, rfl⟩ := hB L hL
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
  calc B.card ≤ ((X ×ˢ Y).image (fun p => line[ℝ, p.1, p.2])).card := Finset.card_le_card hsub
    _ ≤ (X ×ˢ Y).card := Finset.card_image_le
    _ = X.card * Y.card := Finset.card_product X Y

end W25P_Erdos101_R1H2R1H2R3H2R1H2R1H2R1H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1.H1 :=
  W25P_Erdos101_R1H2R1H2R3H2R1H2R1H2R1H1.sol
