import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R2.H2.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2

Credit: @DPS0340
-/

namespace W76P_Erdos142_variantslowerR2H1R1H2R2H1R3H1R2H2R1H1R2H2R1H2R1H2R1H2

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro T B s hs hB hno
  let T1 := T.image (fun x => x + s)
  let T2 := T.image (fun x => x + 2 * s)
  have hT1_card : T1.card = T.card := Finset.card_image_of_injective T (fun _ _ h => by omega)
  have hT2_card : T2.card = T.card := Finset.card_image_of_injective T (fun _ _ h => by omega)
  have hdis01 : Disjoint T T1 := by
    rw [Finset.disjoint_left]; intro y hyT hy1
    obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp hy1
    exact (hno x hxT).1 hyT
  have hdis02 : Disjoint T T2 := by
    rw [Finset.disjoint_left]; intro y hyT hy2
    obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp hy2
    exact (hno x hxT).2 hyT
  have hdis12 : Disjoint T1 T2 := by
    rw [Finset.disjoint_left]; intro y hy1 hy2
    obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp hy1
    obtain ⟨x2, hx2, heq⟩ := Finset.mem_image.mp hy2
    have hxeq : x2 + s = x1 := by omega
    exact (hno x2 hx2).1 (hxeq ▸ hx1)
  have hsub : T ∪ T1 ∪ T2 ⊆ B := by
    intro y hy
    rcases Finset.mem_union.mp hy with h01 | h2
    · rcases Finset.mem_union.mp h01 with h0 | h1
      · exact (hB y h0).1
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1; exact (hB x hx).2.1
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h2; exact (hB x hx).2.2
  have hcard : (T ∪ T1 ∪ T2).card = 3 * T.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdis02, hdis12⟩),
      Finset.card_union_of_disjoint hdis01, hT1_card, hT2_card]; ring
  rw [← hcard]
  exact Finset.card_le_card hsub

end W76P_Erdos142_variantslowerR2H1R1H2R2H1R3H1R2H2R1H1R2H2R1H2R1H2R1H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1.H2 :=
  W76P_Erdos142_variantslowerR2H1R1H2R2H1R3H1R2H2R1H1R2H2R1H2R1H2R1H2.sol
