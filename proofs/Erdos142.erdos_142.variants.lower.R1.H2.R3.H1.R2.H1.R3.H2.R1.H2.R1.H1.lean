import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R3.H2.R1.H2.R1.H1

Credit: @DPS0340
-/

namespace W51P_Erdos142_variantslowerR1H2R3H1R2H1R3H2R1H2R1H1

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R1_H2_R1.H1 := by
  classical
  intro k p hk _ E hfew
  let P : Finset (ZMod p × ZMod p) := Finset.univ.filter (fun u : ZMod p × ZMod p =>
    u.2 ≠ 0 ∧ ∀ i : ℕ, i < k → u.1 + (i : ZMod p) * u.2 ∈ E)
  let B : Finset (ZMod p) := E \ P.image Prod.fst
  refine ⟨B, Finset.sdiff_subset, ?_, ?_⟩
  · have h1 : (P.image Prod.fst).card ≤ P.card := Finset.card_image_le
    have hP_le : 2 * P.card ≤ E.card := by convert hfew using 2
    have h2 : E.card ≤ B.card + (P.image Prod.fst).card := by
      have hsub : E ⊆ B ∪ P.image Prod.fst := by
        intro x hx
        by_cases hm : x ∈ P.image Prod.fst
        · exact Finset.mem_union_right _ hm
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hm⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  · rintro ⟨a, d, hd0, hap⟩
    have haB : a ∈ B := by simpa using hap 0 (by omega)
    have hP : (a, d) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd0, fun i hi => Finset.sdiff_subset (hap i hi)⟩
    have haImg : a ∈ P.image Prod.fst := Finset.mem_image.mpr ⟨(a, d), hP, rfl⟩
    exact (Finset.mem_sdiff.mp haB).2 haImg

end W51P_Erdos142_variantslowerR1H2R3H1R2H1R3H2R1H2R1H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R1_H2_R1.H1 :=
  W51P_Erdos142_variantslowerR1H2R3H1R2H1R3H2R1H2R1H1.sol
