import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2_H2_R1
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R2.H1.R2.H2.R1.H1

Credit: @DPS0340
-/

namespace W32P_Erdos142_variantslowerR1H2R1H1R2H1R2H2R1H1

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2_H2_R1.H1 := by
  intro S a q M hq
  have hinj : Set.InjOn (fun i : ℕ => a + (i - 1) * q)
      (((Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S) : Finset ℕ) : Set ℕ) := by
    intro i hi j hj h
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).1).1
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).1).1
    have hmul : (i - 1) * q = (j - 1) * q := Nat.add_left_cancel h
    have hsub : i - 1 = j - 1 := Nat.eq_of_mul_eq_mul_right hq hmul
    omega
  rw [← Finset.card_image_of_injOn hinj]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
  constructor
  · rintro ⟨i, ⟨hi, hxS⟩, rfl⟩
    exact ⟨⟨i, hi, rfl⟩, hxS⟩
  · rintro ⟨⟨i, hi, rfl⟩, hxS⟩
    exact ⟨i, ⟨hi, hxS⟩, rfl⟩

end W32P_Erdos142_variantslowerR1H2R1H1R2H1R2H2R1H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2_H2_R1.H1 :=
  W32P_Erdos142_variantslowerR1H2R1H1R2H1R2H2R1H1.sol
