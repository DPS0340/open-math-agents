import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H1_R1
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R2.H2.R1.H1.R1.H1

Credit: @DPS0340
-/

namespace W14P_variantslowerR1H2R1H1R2H2R1H1R1H1

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H1_R1.H1 := by
  intro S a q M hq
  have hinj : Set.InjOn (fun i : ℕ => a + (i - 1) * q) (Finset.Icc 1 M : Set ℕ) := by
    intro i hi j hj hij
    dsimp only at hij
    simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
    have hmul : (i - 1) * q = (j - 1) * q := by omega
    have hsub : i - 1 = j - 1 := Nat.eq_of_mul_eq_mul_right hq hmul
    omega
  have heq : ((Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S)).image
      (fun i => a + (i - 1) * q) = ((Finset.Icc 1 M).image (fun i => a + (i - 1) * q)) ∩ S := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨i, ⟨hi, hxS⟩, rfl⟩
      exact ⟨⟨i, hi, rfl⟩, hxS⟩
    · rintro ⟨⟨i, hi, rfl⟩, hxS⟩
      exact ⟨i, ⟨hi, hxS⟩, rfl⟩
  rw [← heq, Finset.card_image_of_injOn (hinj.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1))]

end W14P_variantslowerR1H2R1H1R2H2R1H1R1H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H1_R1.H1 :=
  W14P_variantslowerR1H2R1H1R2H2R1H1R1H1.sol
