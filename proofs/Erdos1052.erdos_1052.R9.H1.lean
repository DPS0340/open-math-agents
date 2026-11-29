import OMAReductions.R_Erdos1052_erdos_1052_R9
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R9.H1 := by
  intro S hS
  set A : Finset ℕ := {3, 5, 7, 11}
  have hunion : (S ∩ A) ∪ (S \ A) = S := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hsplit : ∏ p ∈ S, (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹) =
      (∏ p ∈ S ∩ A, (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹)) * (∏ p ∈ S \ A, (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹)) := by
    rw [← Finset.prod_union disjoint_inf_sdiff, hunion]
  have h_small : ∏ p ∈ S ∩ A, (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹) ≤ (10 / 9 : ℝ) * (26 / 25) * (50 / 49) * (122 / 121) := by
    have hunionA : (S ∩ A) ∪ (A \ S) = A := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hdisjA : Disjoint (S ∩ A) (A \ S) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
    have hge1 : (1 : ℝ) ≤ ∏ p ∈ A \ S, (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹) :=
      Finset.one_le_prod (fun p _ => by
        have : (0 : ℝ) ≤ ((p ^ 2 : ℕ) : ℝ)⁻¹ := by positivity
        linarith)
    have hnn : 0 ≤ ∏ p ∈ S ∩ A, (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹) :=
      Finset.prod_nonneg (fun p _ => by positivity)
    have hleA : ∏ p ∈ S ∩ A, (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹) ≤ ∏ p ∈ A, (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹) := by
      calc ∏ p ∈ S ∩ A, (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹)
          = (∏ p ∈ S ∩ A, (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹)) * 1 := (mul_one _).symm
        _ ≤ (∏ p ∈ S ∩ A, (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹)) * (∏ p ∈ A \ S, (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹)) :=
            mul_le_mul_of_nonneg_left hge1 hnn
        _ = ∏ p ∈ A, (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹) := by rw [← Finset.prod_union hdisjA, hunionA]
    have hAval : ∏ p ∈ A, (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹) = (10 / 9 : ℝ) * (26 / 25) * (50 / 49) * (122 / 121) := by
      norm_num [A]
    linarith
  have h_tail_exp : ∏ p ∈ S \ A, (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹) ≤ Real.exp (∑ p ∈ S \ A, ((p ^ 2 : ℕ) : ℝ)⁻¹) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod (fun p _ => by positivity) (fun p _ => ?_)
    linarith [Real.add_one_le_exp (((p ^ 2 : ℕ) : ℝ)⁻¹)]
  set N := (S \ A).sup id + 10
  have h_sum_le : ∑ p ∈ S \ A, ((p ^ 2 : ℕ) : ℝ)⁻¹ ≤ 1 / 22 := by
    let f (m : ℕ) : ℕ := 2 * m + 1
    have hsub : S \ A ⊆ (Finset.Ico 6 N).image f := by
      intro p hp
      have hpS := (Finset.mem_sdiff.mp hp).1
      have hpA := (Finset.mem_sdiff.mp hp).2
      obtain ⟨hpr, hp2⟩ := hS p hpS
      have hodd : p % 2 = 1 := by
        obtain ⟨k, hk⟩ := hpr.odd_of_ne_two hp2; omega
      simp only [A, Finset.mem_insert, Finset.mem_singleton, not_or] at hpA
      have hge3 : 3 ≤ p := by have := hpr.two_le; omega
      have hp9 : p ≠ 9 := by rintro rfl; exact absurd hpr (by norm_num)
      have hge13 : 13 ≤ p := by omega
      have hleN : p < N := by
        have : p ≤ (S \ A).sup id := Finset.le_sup (f := id) hp
        omega
      refine Finset.mem_image.mpr ⟨(p - 1) / 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      dsimp only [f]; omega
    have h1 : ∑ p ∈ S \ A, ((p ^ 2 : ℕ) : ℝ)⁻¹ ≤ ∑ p ∈ (Finset.Ico 6 N).image f, ((p ^ 2 : ℕ) : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hinj : Set.InjOn f (Finset.Ico 6 N : Set ℕ) := fun m1 _ m2 _ h => by dsimp only [f] at h; omega
    rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)] at h1
    have h2 : ∑ m ∈ Finset.Ico 6 N, (((f m) ^ 2 : ℕ) : ℝ)⁻¹ ≤
        ∑ m ∈ Finset.Ico 6 N, ((1 : ℝ) / (2 * (2 * (m : ℝ) - 1)) - 1 / (2 * (2 * (m : ℝ) + 1))) := by
      refine Finset.sum_le_sum (fun m hm => ?_)
      have hm6 : 6 ≤ m := (Finset.mem_Ico.mp hm).1
      have hmR : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm6
      dsimp only [f]
      push_cast
      have hpos1 : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
      have hpos2 : (0 : ℝ) < 2 * (m : ℝ) + 1 := by linarith
      rw [inv_eq_one_div, div_sub_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have htele : ∀ K : ℕ, 6 ≤ K →
        ∑ m ∈ Finset.Ico 6 K, ((1 : ℝ) / (2 * (2 * (m : ℝ) - 1)) - 1 / (2 * (2 * (m : ℝ) + 1))) =
        1 / 22 - 1 / (2 * (2 * (K : ℝ) - 1)) := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base => simp; norm_num
      | succ k hk ih =>
        rw [Finset.sum_Ico_succ_top hk, ih]
        push_cast
        ring
    have hN6 : 6 ≤ N := by omega
    have h3 := htele N hN6
    have hNpos : (0 : ℝ) < 2 * (2 * (N : ℝ) - 1) := by
      have : (6 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN6
      linarith
    have h4 : 1 / 22 - 1 / (2 * (2 * (N : ℝ) - 1)) ≤ 1 / 22 := by
      have : (0 : ℝ) < 1 / (2 * (2 * (N : ℝ) - 1)) := by positivity
      linarith
    linarith
  have hexp_le : Real.exp (1 / 22 : ℝ) ≤ 22 / 21 := by
    have h1 : (21 / 22 : ℝ) ≤ Real.exp (-(1 / 22 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 22 : ℝ))]
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 22 : ℝ) := Real.exp_pos _
    have h2 : (21 / 22 : ℝ) * Real.exp (1 / 22 : ℝ) ≤ 1 := by
      calc (21 / 22 : ℝ) * Real.exp (1 / 22 : ℝ)
          ≤ (Real.exp (1 / 22 : ℝ))⁻¹ * Real.exp (1 / 22 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 hpos.le
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    linarith
  have h_tail : ∏ p ∈ S \ A, (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹) ≤ 22 / 21 :=
    h_tail_exp.trans ((Real.exp_le_exp.mpr h_sum_le).trans hexp_le)
  have h_tail_nn : 0 ≤ ∏ p ∈ S \ A, (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹) :=
    Finset.prod_nonneg (fun _ _ => by positivity)
  have h_prod : ∏ p ∈ S, (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹) ≤
      ((10 / 9 : ℝ) * (26 / 25) * (50 / 49) * (122 / 121)) * (22 / 21) := by
    rw [hsplit]
    exact mul_le_mul h_small h_tail h_tail_nn (by norm_num)
  linarith
