import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R2_H2_R2
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R3.H2.R2.H2.R2.H1

Credit: @DPS0340
-/

namespace W77P_Erdos142_variantslowerR1H2R3H1R1H1R2H2R3H2R2H2R2H1

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R2_H2_R2.H1 := by
  classical
  intro k N' r t' M' B hBN hM' hdens hk
  dsimp only
  let S := B ∩ Finset.Icc t' (t' + M')
  let B' := S.image (fun x => x - t')
  have hcard : B'.card = S.card := by
    refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
    have hxI := (Finset.mem_inter.mp (Finset.mem_coe.mp hx)).2
    have hyI := (Finset.mem_inter.mp (Finset.mem_coe.mp hy)).2
    have hx1 := (Finset.mem_Icc.mp hxI).1
    have hy1 := (Finset.mem_Icc.mp hyI).1
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hy
    have hxI := Finset.mem_Icc.mp (Finset.mem_inter.mp hxS).2
    exact Finset.mem_range.mpr (by omega)
  · rw [hcard]; dsimp only [S]; omega
  · intro a' d hd hAP
    have hmem : ∀ i : Fin k, t' + a' + i.val * d ∈ B := by
      intro i
      obtain ⟨x, hxS, hx_eq⟩ := Finset.mem_image.mp (hAP i)
      obtain ⟨hxB, hxI⟩ := Finset.mem_inter.mp hxS
      have hxt := (Finset.mem_Icc.mp hxI).1
      have heq : t' + a' + i.val * d = x := by omega
      rwa [heq]
    have hlast := hBN (hmem ⟨k - 1, by omega⟩)
    exact ⟨Finset.mem_range.mp hlast, hmem⟩

end W77P_Erdos142_variantslowerR1H2R3H1R1H1R2H2R3H2R2H2R2H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R2_H2_R2.H1 :=
  W77P_Erdos142_variantslowerR1H2R3H1R1H1R2H2R3H2R2H2R2H1.sol
