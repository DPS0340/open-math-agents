import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3_H3_R2
import Mathlib

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3_H3_R2.H2 := by
  intro x y z w w' w'' hnc hcol a₁ a₂ a₃ hw hz1 hz2 ha1 ha3
  set u : ℝ² := x - y
  set v : ℝ² := z - y
  -- 1. Show u and v are linearly independent (else {x, y, z} is collinear!)
  have hlin : ∀ α β : ℝ, α • u + β • v = 0 → α = 0 ∧ β = 0 := by
    intro α β hαβ
    by_cases hα : α = 0
    · refine ⟨hα, ?_⟩
      by_contra hβ
      rw [hα, zero_smul, zero_add] at hαβ
      have hv0 : v = 0 := (smul_eq_zero.mp hαβ).resolve_left hβ
      have hzy : z = y := sub_eq_zero.mp hv0
      apply hnc
      rw [show ({x, y, z} : Set ℝ²) = {x, y} by ext p; simp [hzy]]
      exact collinear_pair ℝ x y
    · exfalso
      apply hnc
      have hu : u = (-β / α) • v := by
        have h1 : α • u = (-β) • v := by
          have : α • u + β • v = 0 := hαβ
          calc α • u = (α • u + β • v) - β • v := by abel
            _ = 0 - β • v := by rw [this]
            _ = (-β) • v := by rw [zero_sub, neg_smul]
        calc u = α⁻¹ • (α • u) := by rw [inv_smul_smul₀ hα]
          _ = α⁻¹ • ((-β) • v) := by rw [h1]
          _ = (-β / α) • v := by rw [smul_smul]; congr 1; ring
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨y, v, fun p hp => ?_⟩
      rcases hp with hpx | hpy | hpz
      · refine ⟨-β / α, ?_⟩
        rw [hpx]
        change x = (-β / α) • v + y
        rw [← hu]; dsimp [u]; abel
      · exact ⟨0, by rw [hpy]; simp⟩
      · refine ⟨1, ?_⟩
        rw [hpz]
        change z = (1 : ℝ) • v + y
        rw [one_smul]; dsimp [v]; abel
  -- 2. Deduce a₃ ≠ 0 (else z = y, contradicting ¬ Collinear {x, y, z})
  have ha3_ne0 : a₃ ≠ 0 := by
    intro h0
    rw [h0, zero_smul, sub_zero, one_smul, zero_add] at hz2
    have hv0 : v = 0 := sub_eq_zero.mpr hz2
    have h := (hlin 0 1 (by simp [hv0])).2
    norm_num at h
  -- 3. Express w - y, w'' - y, and (1 - a₂) • (w' - y) in terms of u, v
  have hwy : w - y = a₁ • u := by
    rw [hw]; dsimp [u]; module
  have hw''y : w'' - y = a₃⁻¹ • v := by
    have h1 : v = a₃ • (w'' - y) := by dsimp [v]; rw [hz2]; module
    rw [h1, inv_smul_smul₀ ha3_ne0]
  have hw'y : (1 - a₂) • (w' - y) = (-a₂) • u + v := by
    have h1 : v = a₂ • u + (1 - a₂) • (w' - y) := by dsimp [u, v]; rw [hz1]; module
    calc (1 - a₂) • (w' - y) = v - a₂ • u := by rw [h1]; abel
      _ = (-a₂) • u + v := by rw [neg_smul]; abel
  -- 4. Use Collinear ℝ {w, w', w''} to write w' - w = t • (w'' - w)!
  have hw''_ne_w : w'' ≠ w := by
    intro heq
    have h1 : a₁ • u + (-a₃⁻¹) • v = 0 := by
      have : w - y = w'' - y := congrArg (· - y) heq.symm
      rw [hwy, hw''y] at this
      calc a₁ • u + (-a₃⁻¹) • v = a₁ • u - a₃⁻¹ • v := by rw [neg_smul]; abel
        _ = 0 := sub_eq_zero.mpr this
    exact ha1 (hlin a₁ (-a₃⁻¹) h1).1
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p₀, v₀, hv₀⟩ := hcol
  obtain ⟨r1, hr1⟩ := hv₀ w (by simp)
  obtain ⟨r2, hr2⟩ := hv₀ w' (by simp)
  obtain ⟨r3, hr3⟩ := hv₀ w'' (by simp)
  have hr31 : r3 - r1 ≠ 0 := by
    intro h0
    have hr : r3 = r1 := sub_eq_zero.mp h0
    apply hw''_ne_w
    rw [hr3, hr1, hr]
  set t := (r2 - r1) / (r3 - r1)
  have hcol_vec : w' - w = t • (w'' - w) := by
    change w = r1 • v₀ + p₀ at hr1
    change w' = r2 • v₀ + p₀ at hr2
    change w'' = r3 • v₀ + p₀ at hr3
    have h21 : w' - w = (r2 - r1) • v₀ := by rw [hr2, hr1]; module
    have h31 : w'' - w = (r3 - r1) • v₀ := by rw [hr3, hr1]; module
    rw [h21, h31, smul_smul]
    congr 1
    dsimp [t]
    field_simp
  -- 5. Scale by (1 - a₂) and equate u, v coefficients!
  have hlhs : (1 - a₂) • (w' - w) = (-a₂ - (1 - a₂) * a₁) • u + (1 : ℝ) • v := by
    have hsplit : w' - w = (w' - y) - (w - y) := by abel
    rw [hsplit, smul_sub, hw'y, hwy, smul_smul]
    module
  have hrhs : (1 - a₂) • (t • (w'' - w)) = (-((1 - a₂) * t * a₁)) • u + ((1 - a₂) * t * a₃⁻¹) • v := by
    have hsplit : w'' - w = (w'' - y) - (w - y) := by abel
    rw [hsplit, hw''y, hwy, smul_smul, smul_sub, smul_smul, smul_smul]
    module
  have hcomb : ((-a₂ - (1 - a₂) * a₁) + (1 - a₂) * t * a₁) • u + (1 - (1 - a₂) * t * a₃⁻¹) • v = 0 := by
    have heq : (1 - a₂) • (w' - w) - (1 - a₂) • (t • (w'' - w)) = 0 := by rw [hcol_vec, sub_self]
    rw [hlhs, hrhs] at heq
    convert heq using 1
    module
  obtain ⟨hu_eq, hv_eq⟩ := hlin _ _ hcomb
  have ht_eq : (1 - a₂) * t = a₃ := by
    have h1 : (1 - a₂) * t * a₃⁻¹ = 1 := by linarith
    calc (1 - a₂) * t = (1 - a₂) * t * a₃⁻¹ * a₃ := by field_simp
      _ = 1 * a₃ := by rw [h1]
      _ = a₃ := one_mul _
  have hfinal : a₂ * (1 - a₁) = -(a₁ * (1 - a₃)) := by
    have h2 : -a₂ - (1 - a₂) * a₁ + a₃ * a₁ = 0 := by rw [← ht_eq]; exact hu_eq
    linarith
  have hden : a₁ * (1 - a₃) ≠ 0 := mul_ne_zero ha1 (sub_ne_zero.mpr (Ne.symm ha3))
  rw [div_eq_iff hden]
  linarith
