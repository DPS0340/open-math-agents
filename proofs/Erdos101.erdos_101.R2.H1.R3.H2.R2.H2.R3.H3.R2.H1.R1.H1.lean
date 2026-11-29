import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3_H3_R2_H1_R1

/-!
# Proof of Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R3.H3.R2.H1.R1.H1

Affine Ceva's theorem on `ℝ²`: since `{x, y, z}` is non-collinear, `{x - z, y - z}` is linearly
independent. Expanding `p ∈ line[ℝ, z, w] ∩ line[ℝ, y, w'] ∩ line[ℝ, x, w'']` in the basis
`{x - z, y - z}` yields `s₁ * a₁ = a₂ * (s₁ - 1)` and `s₁ * (1 - a₁) = (1 - a₃) * (s₁ - 1)`.
Since `a₁ ≠ 0`, `s₁ ≠ 1`, so eliminating `s₁` gives `a₂ * (1 - a₁) = a₁ * (1 - a₃)`, hence
`a₂ * (1 - a₁) / (a₁ * (1 - a₃)) = 1`.
-/

namespace OMA.Proof_Erdos101_Up94484_H1

open EuclideanGeometry

theorem solution_aux :
    OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3_H3_R2_H1_R1.H1 := by
  intro x y z w w' w'' hnc ⟨p, hp1, hp2, hp3⟩ a₁ a₂ a₃ hw hw' hw'' ha1 ha3
  have hlin : ∀ c₁ c₂ : ℝ, c₁ • (x - z) + c₂ • (y - z) = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ hcomb
    by_contra hnot
    have hne : c₁ ≠ 0 ∨ c₂ ≠ 0 := by tauto
    rcases hne with hc1 | hc2
    · apply hnc
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨z, y - z, fun q hq => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with hq | hq | hq
      · rw [hq]
        refine ⟨-c₂ / c₁, ?_⟩
        have h1 : c₁ • (x - z) = (-c₂) • (y - z) := by
          have := eq_neg_of_add_eq_zero_left hcomb
          simpa [neg_smul] using this
        have h2 : x - z = (-c₂ / c₁) • (y - z) := by
          calc x - z = (c₁⁻¹ * c₁) • (x - z) := by rw [inv_mul_cancel₀ hc1, one_smul]
            _ = c₁⁻¹ • (c₁ • (x - z)) := by rw [mul_smul]
            _ = c₁⁻¹ • ((-c₂) • (y - z)) := by rw [h1]
            _ = (-c₂ / c₁) • (y - z) := by rw [smul_smul]; congr 1; ring
        simp only [vadd_eq_add]
        rw [← h2]
        abel
      · rw [hq]; exact ⟨1, by simp [vadd_eq_add]⟩
      · rw [hq]; exact ⟨0, by simp [vadd_eq_add]⟩
    · apply hnc
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨z, x - z, fun q hq => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with hq | hq | hq
      · rw [hq]; exact ⟨1, by simp [vadd_eq_add]⟩
      · rw [hq]
        refine ⟨-c₁ / c₂, ?_⟩
        have h1 : c₂ • (y - z) = (-c₁) • (x - z) := by
          have := eq_neg_of_add_eq_zero_right hcomb
          simpa [neg_smul] using this
        have h2 : y - z = (-c₁ / c₂) • (x - z) := by
          calc y - z = (c₂⁻¹ * c₂) • (y - z) := by rw [inv_mul_cancel₀ hc2, one_smul]
            _ = c₂⁻¹ • (c₂ • (y - z)) := by rw [mul_smul]
            _ = c₂⁻¹ • ((-c₁) • (x - z)) := by rw [h1]
            _ = (-c₁ / c₂) • (x - z) := by rw [smul_smul]; congr 1; ring
        simp only [vadd_eq_add]
        rw [← h2]
        abel
      · rw [hq]; exact ⟨0, by simp [vadd_eq_add]⟩
  have h1a2_ne : 1 - a₂ ≠ 0 := by
    intro h0
    have ha2 : a₂ = 1 := by linarith
    have hzx : z = x := by rw [hw', ha2]; simp
    have := (hlin 1 0 (by simp [hzx])).1
    norm_num at this
  have ha3_ne : a₃ ≠ 0 := by
    intro h0
    have hzy : z = y := by rw [hw'', h0]; simp
    have := (hlin 0 1 (by simp [hzy])).2
    norm_num at this
  obtain ⟨s₁, hs1⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp3
  obtain ⟨s₂, hs2⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp2
  obtain ⟨s₃, hs3⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp1
  have hp_z : p - z = (s₁ * a₁) • (x - z) + (s₁ * (1 - a₁)) • (y - z) := by
    have hline : p = (1 - s₁) • z + s₁ • w := by
      simpa [AffineMap.lineMap_apply_module] using hs1.symm
    rw [hline, hw]
    module
  have hwp_rel : (1 - a₂) • (w' - z) = (-a₂) • (x - z) := by
    have h0 : a₂ • (x - z) + (1 - a₂) • (w' - z) = 0 := by
      have h1 : a₂ • (x - z) + (1 - a₂) • (w' - z) = (a₂ • x + (1 - a₂) • w') - z := by module
      rw [h1, ← hw', sub_self]
    have := eq_neg_of_add_eq_zero_right h0
    simpa [neg_smul] using this
  have hp_y : (1 - a₂) • (p - z) = (-s₂ * a₂) • (x - z) + ((1 - a₂) * (1 - s₂)) • (y - z) := by
    have hline : p = (1 - s₂) • y + s₂ • w' := by
      simpa [AffineMap.lineMap_apply_module] using hs2.symm
    have hstep : p - z = (1 - s₂) • (y - z) + s₂ • (w' - z) := by
      rw [hline]; module
    calc (1 - a₂) • (p - z)
        = (1 - a₂) • ((1 - s₂) • (y - z)) + s₂ • ((1 - a₂) • (w' - z)) := by
            rw [hstep, smul_add, smul_comm (1 - a₂) s₂]
      _ = (1 - a₂) • ((1 - s₂) • (y - z)) + s₂ • ((-a₂) • (x - z)) := by rw [hwp_rel]
      _ = (-s₂ * a₂) • (x - z) + ((1 - a₂) * (1 - s₂)) • (y - z) := by module
  have hwpp_rel : a₃ • (w'' - z) = (-(1 - a₃)) • (y - z) := by
    have h0 : a₃ • (w'' - z) + (1 - a₃) • (y - z) = 0 := by
      have h1 : a₃ • (w'' - z) + (1 - a₃) • (y - z) = (a₃ • w'' + (1 - a₃) • y) - z := by module
      rw [h1, ← hw'', sub_self]
    have hneg := eq_neg_of_add_eq_zero_left h0
    rw [← neg_smul] at hneg
    exact hneg
  have hp_x : a₃ • (p - z) = (a₃ * (1 - s₃)) • (x - z) + (-s₃ * (1 - a₃)) • (y - z) := by
    have hline : p = (1 - s₃) • x + s₃ • w'' := by
      simpa [AffineMap.lineMap_apply_module] using hs3.symm
    have hstep : p - z = (1 - s₃) • (x - z) + s₃ • (w'' - z) := by
      rw [hline]; module
    calc a₃ • (p - z)
        = a₃ • ((1 - s₃) • (x - z)) + s₃ • (a₃ • (w'' - z)) := by
            rw [hstep, smul_add, smul_comm a₃ s₃]
      _ = a₃ • ((1 - s₃) • (x - z)) + s₃ • ((-(1 - a₃)) • (y - z)) := by rw [hwpp_rel]
      _ = (a₃ * (1 - s₃)) • (x - z) + (-s₃ * (1 - a₃)) • (y - z) := by module
  have hcmp1 : ((1 - a₂) * (s₁ * a₁) - (-s₂ * a₂)) • (x - z) +
      ((1 - a₂) * (s₁ * (1 - a₁)) - (1 - a₂) * (1 - s₂)) • (y - z) = 0 := by
    have h1 : (1 - a₂) • (p - z) =
        ((1 - a₂) * (s₁ * a₁)) • (x - z) + ((1 - a₂) * (s₁ * (1 - a₁))) • (y - z) := by
      rw [hp_z]; module
    have hdiff : ((1 - a₂) * (s₁ * a₁) - (-s₂ * a₂)) • (x - z) +
        ((1 - a₂) * (s₁ * (1 - a₁)) - (1 - a₂) * (1 - s₂)) • (y - z) =
        (((1 - a₂) * (s₁ * a₁)) • (x - z) + ((1 - a₂) * (s₁ * (1 - a₁))) • (y - z)) -
        ((-s₂ * a₂) • (x - z) + ((1 - a₂) * (1 - s₂)) • (y - z)) := by module
    rw [hdiff, ← h1, ← hp_y, sub_self]
  obtain ⟨heq1, heq2⟩ := hlin _ _ hcmp1
  have hcmp2 : (a₃ * (s₁ * a₁) - a₃ * (1 - s₃)) • (x - z) +
      (a₃ * (s₁ * (1 - a₁)) - (-s₃ * (1 - a₃))) • (y - z) = 0 := by
    have h1 : a₃ • (p - z) =
        (a₃ * (s₁ * a₁)) • (x - z) + (a₃ * (s₁ * (1 - a₁))) • (y - z) := by
      rw [hp_z]; module
    have hdiff : (a₃ * (s₁ * a₁) - a₃ * (1 - s₃)) • (x - z) +
        (a₃ * (s₁ * (1 - a₁)) - (-s₃ * (1 - a₃))) • (y - z) =
        ((a₃ * (s₁ * a₁)) • (x - z) + (a₃ * (s₁ * (1 - a₁))) • (y - z)) -
        ((a₃ * (1 - s₃)) • (x - z) + (-s₃ * (1 - a₃)) • (y - z)) := by module
    rw [hdiff, ← h1, ← hp_x, sub_self]
  obtain ⟨heq3, heq4⟩ := hlin _ _ hcmp2
  have hs2_eq : s₁ * (1 - a₁) = 1 - s₂ := by
    have : (1 - a₂) * (s₁ * (1 - a₁) - (1 - s₂)) = 0 := by linear_combination heq2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h h1a2_ne
    · linarith
  have hs3_eq : s₁ * a₁ = 1 - s₃ := by
    have : a₃ * (s₁ * a₁ - (1 - s₃)) = 0 := by linear_combination heq3
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h ha3_ne
    · linarith
  have hA : s₁ * a₁ = a₂ * (s₁ - 1) := by
    linear_combination heq1 - a₂ * hs2_eq
  have hB : s₁ * (1 - a₁) = (1 - a₃) * (s₁ - 1) := by
    linear_combination heq4 - (1 - a₃) * hs3_eq
  have hs1_ne : s₁ - 1 ≠ 0 := by
    intro h0
    have hs1_one : s₁ = 1 := by linarith
    rw [hs1_one] at hA
    have : a₁ = 0 := by linarith
    exact ha1 this
  have hprod : a₂ * (1 - a₁) = a₁ * (1 - a₃) := by
    have hmul : (a₂ * (1 - a₁) - a₁ * (1 - a₃)) * (s₁ - 1) = 0 := by
      linear_combination (1 - a₁) * hA.symm - a₁ * hB.symm
    rcases mul_eq_zero.mp hmul with h | h
    · linarith
    · exact absurd h hs1_ne
  have hden : a₁ * (1 - a₃) ≠ 0 := mul_ne_zero ha1 (sub_ne_zero.mpr ha3.symm)
  rw [hprod, div_self hden]

end OMA.Proof_Erdos101_Up94484_H1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3_H3_R2_H1_R1.H1 :=
  OMA.Proof_Erdos101_Up94484_H1.solution_aux
