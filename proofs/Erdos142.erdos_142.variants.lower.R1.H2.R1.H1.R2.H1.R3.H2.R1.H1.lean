import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R3_H2_R1.H1 := by
  intro S a q M hq
  let g : ℕ → ℕ := fun i => a + (i - 1) * q
  have hset : ((Finset.Icc 1 M).image g) ∩ S =
      ((Finset.Icc 1 M).filter (fun i => g i ∈ S)).image g := by
    ext y
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hyS⟩
      exact ⟨i, ⟨hi, hyS⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hgiS⟩, rfl⟩
      exact ⟨⟨i, hi, rfl⟩, hgiS⟩
  have hinj : Set.InjOn g ↑((Finset.Icc 1 M).filter (fun i => g i ∈ S)) := by
    intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hi₁ hi₂
    dsimp [g] at heq
    have hmul : (i₁ - 1) * q = (i₂ - 1) * q := Nat.add_left_cancel heq
    have hsub : i₁ - 1 = i₂ - 1 := Nat.eq_of_mul_eq_mul_right hq hmul
    omega
  change ((Finset.Icc 1 M).filter (fun i => g i ∈ S)).card = (((Finset.Icc 1 M).image g) ∩ S).card
  rw [hset, Finset.card_image_of_injOn hinj]
