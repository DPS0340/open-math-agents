import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R1
import Mathlib

-- Credit: @DPS0340

namespace OMA.Proof_Erdos1052_Up73135

open Finset
open scoped BigOperators

private lemma prod_gap :
    ∀ B : ℕ, ∀ α : ℚ, 0 < α →
      ∃ δ : ℚ, 0 < δ ∧
        ∀ (s : Finset ℕ) (q : ℕ → ℕ), s.card ≤ B →
          (∀ i ∈ s, 0 < q i) →
          (∏ i ∈ s, (1 + ((q i : ℚ))⁻¹)) < α →
          (∏ i ∈ s, (1 + ((q i : ℚ))⁻¹)) + δ ≤ α := by
  intro B
  induction B with
  | zero =>
    intro α hα
    by_cases h1 : 1 < α
    · refine ⟨α - 1, by linarith, ?_⟩
      intro s q hs _ _
      have hempty : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
      subst hempty
      simp
    · refine ⟨1, by norm_num, ?_⟩
      intro s q hs _ hlt
      have hempty : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
      subst hempty
      simp at hlt
      linarith
  | succ B ih =>
    intro α hα
    by_cases h1 : 1 < α
    · -- Pick M large enough that (1 + 1/M)^(B+1) ≤ (1 + α) / 2
      -- Note: for M ≥ 2*(B+1), (1 + 1/M)^(B+1) ≤ 1 + 2*(B+1)/M via induction on n:
      -- actually for 0 ≤ x ≤ 1/(2*n), (1 + x)^n ≤ 1 + 2*n*x!
      have hbernoulli : ∀ (n : ℕ) (x : ℚ), 0 ≤ x → (2 * n : ℚ) * x ≤ 1 →
          (1 + x) ^ n ≤ 1 + (2 * n : ℚ) * x := by
        intro n
        induction n with
        | zero => intro x _ _; simp
        | succ n ihn =>
          intro x hx hle
          have hle' : (2 * n : ℚ) * x ≤ 1 := by
            have : (0 : ℚ) ≤ 2 * x := by linarith
            push_cast at hle ⊢; linarith
          have hprev := ihn x hx hle'
          have h1x : 0 ≤ 1 + x := by linarith
          have hstep : (1 + x) ^ (n + 1) ≤ (1 + (2 * n : ℚ) * x) * (1 + x) := by
            rw [pow_succ]
            exact mul_le_mul_of_nonneg_right hprev h1x
          have hquad : (2 * n : ℚ) * x * x ≤ x := by
            nlinarith
          push_cast at hle ⊢
          nlinarith
      -- Choose M : ℕ so that (2*(B+1) : ℚ) / M ≤ min 1 ((α - 1) / 2)
      obtain ⟨M, hM⟩ := exists_nat_gt (max (4 * (B + 1 : ℚ)) (4 * (B + 1 : ℚ) / (α - 1)))
      have hM_pos : 0 < M := by
        have h4 : (0 : ℚ) < 4 * (B + 1 : ℚ) := by positivity
        have hlt : (0 : ℚ) < (M : ℚ) := lt_of_lt_of_le h4 (le_trans (le_max_left _ _) hM.le)
        exact_mod_cast hlt
      have hM_qpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM_pos
      have hsmall_bound : (1 + ((M : ℚ))⁻¹) ^ (B + 1) ≤ (1 + α) / 2 := by
        have h1M : (2 * (B + 1 : ℕ) : ℚ) * ((M : ℚ))⁻¹ ≤ 1 := by
          have hge : 4 * (B + 1 : ℚ) ≤ (M : ℚ) := le_trans (le_max_left _ _) hM.le
          rw [mul_inv_le_iff₀ hM_qpos]
          push_cast; linarith
        have h2M : (2 * (B + 1 : ℕ) : ℚ) * ((M : ℚ))⁻¹ ≤ (α - 1) / 2 := by
          have hge : 4 * (B + 1 : ℚ) / (α - 1) ≤ (M : ℚ) := le_trans (le_max_right _ _) hM.le
          have hα1 : (0 : ℚ) < α - 1 := by linarith
          have hge' : 4 * (B + 1 : ℚ) ≤ (M : ℚ) * (α - 1) := (div_le_iff₀ hα1).mp hge
          rw [mul_inv_le_iff₀ hM_qpos]
          push_cast; linarith
        have hb := hbernoulli (B + 1) ((M : ℚ))⁻¹ (by positivity) h1M
        linarith
      -- For each r ∈ Icc 1 M, apply IH at α / (1 + 1/r)
      have hih_r : ∀ r ∈ Finset.Icc 1 M,
          ∃ δr : ℚ, 0 < δr ∧
            ∀ (t : Finset ℕ) (q : ℕ → ℕ), t.card ≤ B →
              (∀ i ∈ t, 0 < q i) →
              (∏ i ∈ t, (1 + ((q i : ℚ))⁻¹)) < α / (1 + ((r : ℚ))⁻¹) →
              (∏ i ∈ t, (1 + ((q i : ℚ))⁻¹)) + δr ≤ α / (1 + ((r : ℚ))⁻¹) := by
        intro r hr
        have hr_pos : (0 : ℚ) < (r : ℚ) := by
          have : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          exact_mod_cast (show 0 < r by omega)
        exact ih (α / (1 + ((r : ℚ))⁻¹)) (div_pos hα (by positivity))
      choose δ_fn hδ_pos hδ_spec using hih_r
      -- Take min of (α - 1) / 2 and all δ_fn r
      let S_vals : Finset ℚ := insert ((α - 1) / 2)
        ((Finset.Icc 1 M).attach.image fun r => δ_fn r.1 r.2)
      have hS_ne : S_vals.Nonempty := Finset.insert_nonempty _ _
      let δ : ℚ := S_vals.min' hS_ne
      have hδ_gt0 : 0 < δ := by
        have hmem := Finset.min'_mem S_vals hS_ne
        dsimp only [δ, S_vals]
        simp only [S_vals, Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and,
          Subtype.exists] at hmem
        rcases hmem with h | ⟨r, hr, h⟩
        · rw [h]; linarith
        · rw [← h]; exact hδ_pos r hr
      have hδ_le_half : δ ≤ (α - 1) / 2 :=
        Finset.min'_le S_vals _ (Finset.mem_insert_self _ _)
      have hδ_le_r : ∀ r (hr : r ∈ Finset.Icc 1 M), δ ≤ δ_fn r hr := by
        intro r hr
        apply Finset.min'_le S_vals
        refine Finset.mem_insert_of_mem ?_
        exact Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_attach _ _, rfl⟩
      refine ⟨δ, hδ_gt0, ?_⟩
      intro s q hs hq hlt
      by_cases hex : ∃ i ∈ s, q i ≤ M
      · obtain ⟨i₀, hi₀, hqi₀⟩ := hex
        have hqi₀_pos : 0 < q i₀ := hq i₀ hi₀
        have hr_mem : q i₀ ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hqi₀_pos, hqi₀⟩
        have hfac_pos : (0 : ℚ) < 1 + ((q i₀ : ℚ))⁻¹ := by positivity
        have hfac_ge1 : (1 : ℚ) ≤ 1 + ((q i₀ : ℚ))⁻¹ := by
          have : (0 : ℚ) ≤ ((q i₀ : ℚ))⁻¹ := by positivity
          linarith
        have hsplit : (∏ i ∈ s, (1 + ((q i : ℚ))⁻¹)) =
            (1 + ((q i₀ : ℚ))⁻¹) * (∏ i ∈ s.erase i₀, (1 + ((q i : ℚ))⁻¹)) :=
          (Finset.mul_prod_erase s (fun i => 1 + ((q i : ℚ))⁻¹) hi₀).symm
        have hsub_lt : (∏ i ∈ s.erase i₀, (1 + ((q i : ℚ))⁻¹)) < α / (1 + ((q i₀ : ℚ))⁻¹) := by
          rw [lt_div_iff₀ hfac_pos, mul_comm]
          rwa [← hsplit]
        have hcard_erase : (s.erase i₀).card ≤ B := by
          rw [Finset.card_erase_of_mem hi₀]
          omega
        have hsub_gap := hδ_spec (q i₀) hr_mem (s.erase i₀) q hcard_erase
          (fun i hi => hq i (Finset.mem_of_mem_erase hi)) hsub_lt
        have hmul := mul_le_mul_of_nonneg_left hsub_gap hfac_pos.le
        rw [mul_add, mul_div_cancel₀ _ hfac_pos.ne', ← hsplit] at hmul
        have hδ_le := hδ_le_r (q i₀) hr_mem
        have hδ_mul : δ ≤ (1 + ((q i₀ : ℚ))⁻¹) * δ_fn (q i₀) hr_mem := by
          calc δ ≤ δ_fn (q i₀) hr_mem := hδ_le
            _ = 1 * δ_fn (q i₀) hr_mem := (one_mul _).symm
            _ ≤ (1 + ((q i₀ : ℚ))⁻¹) * δ_fn (q i₀) hr_mem :=
              mul_le_mul_of_nonneg_right hfac_ge1 (hδ_pos _ hr_mem).le
        linarith
      · push Not at hex
        have hprod_le : (∏ i ∈ s, (1 + ((q i : ℚ))⁻¹)) ≤ (1 + ((M : ℚ))⁻¹) ^ (B + 1) := by
          calc (∏ i ∈ s, (1 + ((q i : ℚ))⁻¹))
              ≤ ∏ _i ∈ s, (1 + ((M : ℚ))⁻¹) := by
                apply Finset.prod_le_prod
                · intro i _; positivity
                · intro i hi
                  have hgt : M < q i := hex i hi
                  have hle : (M : ℚ) ≤ (q i : ℚ) := by exact_mod_cast hgt.le
                  have hinv : ((q i : ℚ))⁻¹ ≤ ((M : ℚ))⁻¹ := inv_anti₀ hM_qpos hle
                  linarith
            _ = (1 + ((M : ℚ))⁻¹) ^ s.card := by simp
            _ ≤ (1 + ((M : ℚ))⁻¹) ^ (B + 1) :=
              pow_le_pow_right₀ (by have h0 : (0 : ℚ) ≤ ((M : ℚ))⁻¹ := by { positivity }; linarith) hs
        linarith
    · refine ⟨1, by norm_num, ?_⟩
      intro s q _ hq hlt
      have hge1 : (1 : ℚ) ≤ ∏ i ∈ s, (1 + ((q i : ℚ))⁻¹) := by
        apply Finset.one_le_prod
        intro i _
        have : (0 : ℚ) ≤ ((q i : ℚ))⁻¹ := by positivity
        linarith
      linarith

theorem solution_aux :
    OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R1.H2 := by
  intro B
  obtain ⟨δ, hδ_pos, hδ⟩ := prod_gap B 2 (by norm_num)
  obtain ⟨D, hD⟩ := exists_nat_gt (δ⁻¹)
  refine ⟨D, ?_⟩
  intro s q hs hq hlt
  have h1 := hδ s q hs hq hlt
  have hinv_le : 1 / (D + 1 : ℚ) ≤ δ := by
    have hD1_pos : (0 : ℚ) < (D + 1 : ℚ) := by positivity
    rw [div_le_iff₀ hD1_pos]
    have hgt : δ⁻¹ < (D + 1 : ℚ) := lt_trans hD (by linarith)
    have hmul := mul_lt_mul_of_pos_left hgt hδ_pos
    rw [mul_inv_cancel₀ hδ_pos.ne'] at hmul
    linarith
  linarith

end OMA.Proof_Erdos1052_Up73135

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R1.H2 :=
  OMA.Proof_Erdos1052_Up73135.solution_aux
