import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R3

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H1.R2.H2.R3.H2

For `N ≥ 2 ^ max j₀ 3`, let `j = Nat.log 2 N ≥ max j₀ 3`. Then `2 ^ j ≤ N < 2 ^ (j + 1)`,
so interval subadditivity gives `r k N ≤ 2 * r k (2 ^ j)`. Since `16 = 2 ^ 4 < (8 / 3) ^ 3 ≤ exp 3`,
we have `4 * log 2 < 3`, hence `log N < (j + 1) * log 2 ≤ j` for `j ≥ 3`. Therefore
`exp (-c * j ^ ε) ≤ exp (-c * log N ^ ε)` and `r k N ≤ 2 * N * exp (-c * log N ^ ε)`.
-/

namespace OMA.Proof_Erdos142_Up92438_H2

open Erdos142 Finset Filter Real

private lemma r_subadd_two (k M N : ℕ) (hN : N ≤ 2 * M) : r k N ≤ 2 * r k M := by
  classical
  unfold Erdos142.r
  refine csSup_le' ?_
  rintro _ ⟨S, hSsub, hSfree, rfl⟩
  let B (j : ℕ) : Finset ℕ := S.filter (fun x => j * M + 1 ≤ x ∧ x ≤ (j + 1) * M)
  have hcov : S ⊆ (range 2).biUnion B := by
    intro x hx
    have hxI := Finset.mem_Icc.mp (hSsub hx)
    have hM_pos : 0 < M := by omega
    by_cases hxM : x ≤ M
    · exact mem_biUnion.mpr ⟨0, mem_range.mpr (by decide), mem_filter.mpr ⟨hx, by omega, by omega⟩⟩
    · exact mem_biUnion.mpr ⟨1, mem_range.mpr (by decide), mem_filter.mpr ⟨hx, by omega, by omega⟩⟩
  have hB_le : ∀ j ∈ range 2, (B j).card ≤ Erdos142.r k M := by
    intro j _
    let T : Finset ℕ := (B j).image (fun x => x - j * M)
    have hinj : Set.InjOn (fun x => x - j * M) (B j : Set ℕ) := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hx1 := (mem_filter.mp (mem_coe.mp hx)).2.1
      have hy1 := (mem_filter.mp (mem_coe.mp hy)).2.1
      omega
    have hTcard : T.card = (B j).card := Finset.card_image_of_injOn hinj
    have hTsub : T ⊆ Finset.Icc 1 M := by
      intro y hy
      rcases mem_image.mp hy with ⟨x, hx, rfl⟩
      have hxB := (mem_filter.mp hx).2
      have hmul : (j + 1) * M = j * M + M := by ring
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hTfree : (T : Set ℕ).IsAPOfLengthFree k := by
      intro t ht hAP
      obtain ⟨a, d, hcard, heq⟩ := hAP
      let t' : Set ℕ := (fun y => y + j * M) '' t
      have ht'_sub : t' ⊆ (S : Set ℕ) := by
        rintro z ⟨y, hy, rfl⟩
        have hyT : y ∈ T := Finset.mem_coe.mp (ht hy)
        rcases mem_image.mp hyT with ⟨x, hxB, hxy⟩
        have hx1 := (mem_filter.mp hxB).2.1
        have hxeq : y + j * M = x := by omega
        change y + j * M ∈ (S : Set ℕ)
        rw [hxeq]
        exact Finset.mem_coe.mpr (mem_filter.mp hxB).1
      have ht'_AP : t'.IsAPOfLength k := by
        refine ⟨a + j * M, d, ?_, ?_⟩
        · have h_inj : Function.Injective (fun y : ℕ => y + j * M) := fun a b h => by dsimp only at h; omega
          have henc : ENat.card t' = ENat.card t := ENat.card_image_of_injective (fun y => y + j * M) t h_inj
          exact henc.trans hcard
        · ext z
          simp only [t', Set.mem_image, heq, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨y, ⟨i, hi, rfl⟩, rfl⟩
            exact ⟨i, hi, by simp [smul_eq_mul]; ring⟩
          · rintro ⟨i, hi, rfl⟩
            exact ⟨a + i • d, ⟨i, hi, rfl⟩, by simp [smul_eq_mul]; ring⟩
      exact hSfree t' ht'_sub ht'_AP
    rw [← hTcard]
    apply le_csSup
    · refine ⟨M, ?_⟩
      rintro _ ⟨U, hU, -, rfl⟩
      exact (Finset.card_le_card hU).trans_eq (by simp [Nat.card_Icc])
    · exact ⟨T, hTsub, hTfree, rfl⟩
  calc S.card ≤ ((range 2).biUnion B).card := Finset.card_le_card hcov
    _ ≤ ∑ j ∈ range 2, (B j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ range 2, Erdos142.r k M := Finset.sum_le_sum hB_le
    _ = 2 * Erdos142.r k M := by simp

private lemma four_log_two_le_three : 4 * Real.log (2 : ℝ) ≤ 3 := by
  have hsum : (∑ i ∈ range 4, (1 : ℝ) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp 1 :=
    Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
  have he1 : (8 : ℝ) / 3 ≤ Real.exp 1 := by
    have hval : (∑ i ∈ range 4, (1 : ℝ) ^ i / (Nat.factorial i : ℝ)) = 8 / 3 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    linarith
  have h16 : (2 : ℝ) ^ 4 ≤ Real.exp 3 := by
    have hpow : ((8 : ℝ) / 3) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he1 3
    have hexp3 : (Real.exp 1) ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hexp3] at hpow
    linarith [show (2 : ℝ) ^ 4 ≤ ((8 : ℝ) / 3) ^ 3 by norm_num]
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 4) h16
  rw [Real.log_pow, Real.log_exp] at hlog
  push_cast at hlog
  exact hlog

theorem solution_aux :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R3.H2 := by
  intro k c ε hc hε hev
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp hev
  refine eventually_atTop.mpr ⟨2 ^ max j₀ 3, fun N hN => ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le (pow_pos (by decide) _) hN
  set j := Nat.log 2 N
  have hj_ge : max j₀ 3 ≤ j := Nat.le_log_of_pow_le (by decide : 1 < 2) hN
  have hj_j0 : j₀ ≤ j := le_trans (le_max_left _ _) hj_ge
  have hj_3 : 3 ≤ j := le_trans (le_max_right _ _) hj_ge
  have h2j_le : 2 ^ j ≤ N := Nat.pow_log_le_self 2 hN_pos.ne'
  have hN_lt : N < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have hN_le_2 : N ≤ 2 * 2 ^ j := by rw [pow_succ'] at hN_lt; omega
  have hr_sub : (r k N : ℝ) ≤ 2 * (r k (2 ^ j) : ℝ) := by
    exact_mod_cast r_subadd_two k (2 ^ j) N hN_le_2
  have hdyad := hj₀ j hj_j0
  have hlogN_le_j : Real.log (N : ℝ) ≤ (j : ℝ) := by
    have hNR : (N : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast hN_lt.le
    have hlog := Real.log_le_log (Nat.cast_pos.mpr hN_pos) hNR
    rw [Real.log_pow] at hlog
    push_cast at hlog
    have h4l2 := four_log_two_le_three
    have hj3R : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_3
    nlinarith
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hrpow : Real.log (N : ℝ) ^ ε ≤ (j : ℝ) ^ ε :=
    Real.rpow_le_rpow hlog_nn hlogN_le_j hε.le
  have hexp_le : Real.exp (-c * (j : ℝ) ^ ε) ≤ Real.exp (-c * Real.log (N : ℝ) ^ ε) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hrpow hc.le
    linarith
  have h2jR : (2 : ℝ) ^ j ≤ (N : ℝ) := by exact_mod_cast h2j_le
  calc (r k N : ℝ)
      ≤ 2 * (r k (2 ^ j) : ℝ) := hr_sub
    _ ≤ 2 * ((2 : ℝ) ^ j * Real.exp (-c * (j : ℝ) ^ ε)) :=
        mul_le_mul_of_nonneg_left hdyad (by norm_num)
    _ ≤ 2 * ((N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul h2jR hexp_le (Real.exp_pos _).le (Nat.cast_nonneg N)) (by norm_num)
    _ = 2 * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε) := by ring

end OMA.Proof_Erdos142_Up92438_H2

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R3.H2 :=
  OMA.Proof_Erdos142_Up92438_H2.solution_aux
