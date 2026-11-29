import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R3_H2_R1
import Mathlib

-- Proof of step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R2.H1.R3.H2.R1.H1
-- Credit: @DPS0340

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R3_H2_R1.H1 := by
  intro S a q M hq
  let f : ℕ → ℕ := fun i => a + (i - 1) * q
  have hinj : Set.InjOn f ((Finset.Icc 1 M).filter (fun i => f i ∈ S) : Set ℕ) := by
    intro i hi j hj heq
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).1).1
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).1).1
    have hmul : (i - 1) * q = (j - 1) * q := Nat.add_left_cancel heq
    have hsub : i - 1 = j - 1 := Nat.eq_of_mul_eq_mul_right hq hmul
    omega
  have himg : ((Finset.Icc 1 M).filter (fun i => f i ∈ S)).image f =
      ((Finset.Icc 1 M).image f) ∩ S := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨i, ⟨hi, hfi⟩, rfl⟩
      exact ⟨⟨i, hi, rfl⟩, hfi⟩
    · rintro ⟨⟨i, hi, rfl⟩, hfi⟩
      exact ⟨i, ⟨hi, hfi⟩, rfl⟩
  rw [← himg, Finset.card_image_of_injOn hinj]
