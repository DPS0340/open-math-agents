import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R2
import Mathlib

-- Credit: @DPS0340

namespace OMA.Proof_Erdos396_Up75446_H1

open Finset Real
open scoped BigOperators Classical

private lemma theta_diff_eq (u : ℕ) :
    Chebyshev.theta ((4 * u : ℕ) : ℝ) - Chebyshev.theta (u : ℝ) =
      ∑ p ∈ (Finset.Ioc u (4 * u)).filter Nat.Prime, Real.log (p : ℝ) := by
  have h1 : Chebyshev.theta ((4 * u : ℕ) : ℝ) =
      ∑ p ∈ (Finset.Ioc 0 (4 * u)).filter Nat.Prime, Real.log (p : ℝ) := by
    simp only [Chebyshev.theta, Nat.floor_natCast]
  have h2 : Chebyshev.theta (u : ℝ) =
      ∑ p ∈ (Finset.Ioc 0 u).filter Nat.Prime, Real.log (p : ℝ) := by
    simp only [Chebyshev.theta, Nat.floor_natCast]
  rw [h1, h2]
  have hunion : (Finset.Ioc 0 (4 * u)).filter Nat.Prime =
      (Finset.Ioc 0 u).filter Nat.Prime ∪ (Finset.Ioc u (4 * u)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hp0, hp4⟩, hpr⟩
      by_cases hpu : p ≤ u
      · exact Or.inl ⟨⟨hp0, hpu⟩, hpr⟩
      · exact Or.inr ⟨⟨by omega, hp4⟩, hpr⟩
    · rintro (⟨⟨hp0, hpu⟩, hpr⟩ | ⟨⟨hpu, hp4⟩, hpr⟩)
      · exact ⟨⟨hp0, by omega⟩, hpr⟩
      · exact ⟨⟨by omega, hp4⟩, hpr⟩
  have hdisj : Disjoint ((Finset.Ioc 0 u).filter Nat.Prime) ((Finset.Ioc u (4 * u)).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1).2
    have h2' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
    omega
  rw [hunion, Finset.sum_union hdisj]
  ring

private lemma theta_diff_ge (u : ℕ) (hu : 10 ^ 8 ≤ u) :
    (u : ℝ) * Real.log 2 ≤ Chebyshev.theta ((4 * u : ℕ) : ℝ) - Chebyshev.theta (u : ℝ) := by
  have hge := Chebyshev.theta_ge (4 * u)
  have hle := Chebyshev.theta_le_log4_mul_x (x := (u : ℝ)) (Nat.cast_nonneg u)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [hlog4] at hle
  have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h4u_cast : ((4 * u : ℕ) : ℝ) = 4 * (u : ℝ) := by push_cast; ring
  have h4u_ge : (4 * 10 ^ 8 : ℝ) ≤ ((4 * u : ℕ) : ℝ) := by
    exact_mod_cast (show 4 * 10 ^ 8 ≤ 4 * u by omega)
  let r : ℝ := Real.sqrt (Real.sqrt ((4 * u : ℕ) : ℝ))
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = Real.sqrt ((4 * u : ℕ) : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hr4 : r ^ 4 = ((4 * u : ℕ) : ℝ) := by
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = (Real.sqrt ((4 * u : ℕ) : ℝ)) ^ 2 := by rw [hr2]
      _ = ((4 * u : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hr2_ge : (72 : ℝ) ^ 2 ≤ r ^ 2 := by
    by_contra hlt
    push Not at hlt
    have h1 : (r ^ 2) ^ 2 < ((72 : ℝ) ^ 2) ^ 2 := by nlinarith [sq_nonneg r]
    have h2 : ((72 : ℝ) ^ 2) ^ 2 ≤ (4 * 10 ^ 8 : ℝ) := by norm_num
    nlinarith
  have hr_ge : (72 : ℝ) ≤ r := by
    by_contra hlt
    push Not at hlt
    nlinarith
  have hlog_4u : Real.log ((4 * u : ℕ) : ℝ) ≤ 4 * r := by
    rw [← hr4, Real.log_pow]
    have hr_log : Real.log r ≤ r := by
      have := Real.log_le_sub_one_of_pos (show 0 < r by linarith)
      linarith
    push_cast
    linarith
  have hlog_4u1 : Real.log (((4 * u : ℕ) : ℝ) + 1) ≤ 1 + 4 * r := by
    have hle2 : ((4 * u : ℕ) : ℝ) + 1 ≤ 2 * ((4 * u : ℕ) : ℝ) := by linarith
    have hpos : (0 : ℝ) < ((4 * u : ℕ) : ℝ) := by linarith
    calc Real.log (((4 * u : ℕ) : ℝ) + 1)
        ≤ Real.log (2 * ((4 * u : ℕ) : ℝ)) := Real.log_le_log (by linarith) hle2
      _ = Real.log 2 + Real.log ((4 * u : ℕ) : ℝ) := Real.log_mul (by norm_num) hpos.ne'
      _ ≤ 1 + 4 * r := by linarith
  have h4u1_cast : ((4 * u + 1 : ℕ) : ℝ) = ((4 * u : ℕ) : ℝ) + 1 := by push_cast; ring
  have herr : Real.log ((4 * u + 1 : ℕ) : ℝ) + 2 * Real.sqrt ((4 * u : ℕ) : ℝ) * Real.log ((4 * u : ℕ) : ℝ) ≤
      (u : ℝ) * Real.log 2 := by
    rw [h4u1_cast, ← hr2]
    have hterm2 : 2 * r ^ 2 * Real.log ((4 * u : ℕ) : ℝ) ≤ 8 * r ^ 3 := by
      have : 0 ≤ 2 * r ^ 2 := by positivity
      nlinarith
    have h14 : 1 + 4 * r ≤ r ^ 3 := by nlinarith [sq_nonneg r]
    have h9r3 : 9 * r ^ 3 ≤ r ^ 4 / 8 := by nlinarith [sq_nonneg r]
    have hu_eq : r ^ 4 / 8 = (u : ℝ) / 2 := by linarith [hr4, h4u_cast]
    have hu_pos : (0 : ℝ) < (u : ℝ) := by linarith [h4u_ge, h4u_cast]
    have hhalf : (u : ℝ) / 2 ≤ (u : ℝ) * Real.log 2 := by nlinarith
    linarith
  rw [h4u_cast] at hge ⊢
  rw [h4u1_cast, h4u_cast] at herr
  linarith

private lemma band_recip_ge (k b : ℕ) (hk : 4 ≤ k) (hb : 100 ≤ b) :
    (1 : ℝ) / (16 * ((k : ℝ) + 1)) ≤
      ∑ p ∈ (Finset.Ioc (b ^ k) (b ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  let K : ℕ := Nat.log 4 b
  have hK_pos : 1 ≤ K := by
    dsimp only [K]
    exact Nat.le_log_of_pow_le (by norm_num : 1 < 4) (by omega : 4 ^ 1 ≤ b)
  have h4K_le : 4 ^ K ≤ b := Nat.pow_log_le_self 4 (by omega)
  have hb_lt : b < 4 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 4) b
  have hb_le_42K : b ≤ 4 ^ (2 * K) := by
    exact le_trans hb_lt.le (Nat.pow_le_pow_right (by norm_num) (by omega : K + 1 ≤ 2 * K))
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < b by omega))
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlogb_le : Real.log (b : ℝ) ≤ 4 * (K : ℝ) * Real.log 2 := by
    have h1 : Real.log (b : ℝ) ≤ Real.log ((4 ^ (2 * K) : ℕ) : ℝ) :=
      Real.log_le_log hb_pos (by exact_mod_cast hb_le_42K)
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, hlog4] at h1
    push_cast at h1
    linarith
  let blk : ℕ → Finset ℕ := fun j =>
    (Finset.Ioc (4 ^ j * b ^ k) (4 * (4 ^ j * b ^ k))).filter Nat.Prime
  have hblk_sub : (Finset.range K).biUnion blk ⊆ (Finset.Ioc (b ^ k) (b ^ (k + 1))).filter Nat.Prime := by
    intro p hp
    obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hp
    have hjK : j < K := Finset.mem_range.mp hj
    rcases Finset.mem_filter.mp hpj with ⟨hpIoc, hpr⟩
    rcases Finset.mem_Ioc.mp hpIoc with ⟨hlo, hhi⟩
    have h1 : b ^ k ≤ 4 ^ j * b ^ k := Nat.le_mul_of_pos_left _ (pow_pos (by norm_num) j)
    have h2 : 4 * (4 ^ j * b ^ k) ≤ b ^ (k + 1) := by
      have hpow : 4 ^ (j + 1) ≤ 4 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc 4 * (4 ^ j * b ^ k) = 4 ^ (j + 1) * b ^ k := by rw [pow_succ']; ring
        _ ≤ 4 ^ K * b ^ k := Nat.mul_le_mul_right _ hpow
        _ ≤ b * b ^ k := Nat.mul_le_mul_right _ h4K_le
        _ = b ^ (k + 1) := (pow_succ' b k).symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hpr⟩
  have hblk_disj : ((Finset.range K : Finset ℕ) : Set ℕ).PairwiseDisjoint blk := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro p hpi hpj
    have hi := Finset.mem_Ioc.mp (Finset.mem_filter.mp hpi).1
    have hj := Finset.mem_Ioc.mp (Finset.mem_filter.mp hpj).1
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hpow : 4 ^ (i + 1) ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hle : 4 * (4 ^ i * b ^ k) ≤ 4 ^ j * b ^ k := by
        calc 4 * (4 ^ i * b ^ k) = 4 ^ (i + 1) * b ^ k := by rw [pow_succ']; ring
          _ ≤ 4 ^ j * b ^ k := Nat.mul_le_mul_right _ hpow
      omega
    · have hpow : 4 ^ (j + 1) ≤ 4 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hle : 4 * (4 ^ j * b ^ k) ≤ 4 ^ i * b ^ k := by
        calc 4 * (4 ^ j * b ^ k) = 4 ^ (j + 1) * b ^ k := by rw [pow_succ']; ring
          _ ≤ 4 ^ i * b ^ k := Nat.mul_le_mul_right _ hpow
      omega
  have hblk_ge : ∀ j ∈ Finset.range K,
      Real.log 2 / (4 * ((k : ℝ) + 1) * Real.log (b : ℝ)) ≤ ∑ p ∈ blk j, (1 : ℝ) / (p : ℝ) := by
    intro j hj
    have hjK : j < K := Finset.mem_range.mp hj
    let u : ℕ := 4 ^ j * b ^ k
    have hu_ge : 10 ^ 8 ≤ u := by
      have hb4 : 10 ^ 8 ≤ b ^ 4 := by
        calc 10 ^ 8 = (100 : ℕ) ^ 4 := by norm_num
          _ ≤ b ^ 4 := Nat.pow_le_pow_left hb 4
      have hbk : b ^ 4 ≤ b ^ k := Nat.pow_le_pow_right (by omega) hk
      exact le_trans (le_trans hb4 hbk) (Nat.le_mul_of_pos_left _ (pow_pos (by norm_num) j))
    have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
    have h4u_le : 4 * u ≤ b ^ (k + 1) := by
      have hpow : 4 ^ (j + 1) ≤ 4 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc 4 * u = 4 ^ (j + 1) * b ^ k := by dsimp only [u]; rw [pow_succ']; ring
        _ ≤ 4 ^ K * b ^ k := Nat.mul_le_mul_right _ hpow
        _ ≤ b * b ^ k := Nat.mul_le_mul_right _ h4K_le
        _ = b ^ (k + 1) := (pow_succ' b k).symm
    have hdenom_pos : 0 < ((k : ℝ) + 1) * Real.log (b : ℝ) * (4 * (u : ℝ)) := by positivity
    have hsum_log : (u : ℝ) * Real.log 2 ≤ ∑ p ∈ blk j, Real.log (p : ℝ) := by
      have h1 := theta_diff_ge u hu_ge
      rw [theta_diff_eq u] at h1
      exact h1
    have hterm_le : ∀ p ∈ blk j,
        Real.log (p : ℝ) / (((k : ℝ) + 1) * Real.log (b : ℝ) * (4 * (u : ℝ))) ≤ (1 : ℝ) / (p : ℝ) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpIoc, hpr⟩
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      have hp_le_4u : p ≤ 4 * u := (Finset.mem_Ioc.mp hpIoc).2
      have hp_le_bk1 : p ≤ b ^ (k + 1) := le_trans hp_le_4u h4u_le
      have hlogp_le : Real.log (p : ℝ) ≤ ((k : ℝ) + 1) * Real.log (b : ℝ) := by
        have h1 : Real.log (p : ℝ) ≤ Real.log ((b ^ (k + 1) : ℕ) : ℝ) :=
          Real.log_le_log hp_pos (by exact_mod_cast hp_le_bk1)
        rw [Nat.cast_pow, Real.log_pow] at h1
        push_cast at h1
        exact h1
      have hp_le_r : (p : ℝ) ≤ 4 * (u : ℝ) := by exact_mod_cast hp_le_4u
      rw [div_le_div_iff₀ hdenom_pos hp_pos, one_mul]
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
      calc Real.log (p : ℝ) * (p : ℝ)
          ≤ (((k : ℝ) + 1) * Real.log (b : ℝ)) * (4 * (u : ℝ)) :=
            mul_le_mul hlogp_le hp_le_r hp_pos.le (by positivity)
        _ = ((k : ℝ) + 1) * Real.log (b : ℝ) * (4 * (u : ℝ)) := by ring
    calc Real.log 2 / (4 * ((k : ℝ) + 1) * Real.log (b : ℝ))
        = ((u : ℝ) * Real.log 2) / (((k : ℝ) + 1) * Real.log (b : ℝ) * (4 * (u : ℝ))) := by
            field_simp [hu_pos.ne', hlogb_pos.ne']
      _ ≤ (∑ p ∈ blk j, Real.log (p : ℝ)) / (((k : ℝ) + 1) * Real.log (b : ℝ) * (4 * (u : ℝ))) :=
            div_le_div_of_nonneg_right hsum_log hdenom_pos.le
      _ = ∑ p ∈ blk j, Real.log (p : ℝ) / (((k : ℝ) + 1) * Real.log (b : ℝ) * (4 * (u : ℝ))) :=
            Finset.sum_div _ _ _
      _ ≤ ∑ p ∈ blk j, (1 : ℝ) / (p : ℝ) := Finset.sum_le_sum hterm_le
  have hsum_ge : (K : ℝ) * (Real.log 2 / (4 * ((k : ℝ) + 1) * Real.log (b : ℝ))) ≤
      ∑ p ∈ (Finset.Ioc (b ^ k) (b ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    calc (K : ℝ) * (Real.log 2 / (4 * ((k : ℝ) + 1) * Real.log (b : ℝ)))
        = ∑ _j ∈ Finset.range K, Real.log 2 / (4 * ((k : ℝ) + 1) * Real.log (b : ℝ)) := by
            simp
      _ ≤ ∑ j ∈ Finset.range K, ∑ p ∈ blk j, (1 : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum hblk_ge
      _ = ∑ p ∈ (Finset.range K).biUnion blk, (1 : ℝ) / (p : ℝ) :=
            (Finset.sum_biUnion hblk_disj).symm
      _ ≤ ∑ p ∈ (Finset.Ioc (b ^ k) (b ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hblk_sub (fun _ _ _ => by positivity)
  have hfinal : (1 : ℝ) / (16 * ((k : ℝ) + 1)) ≤
      (K : ℝ) * (Real.log 2 / (4 * ((k : ℝ) + 1) * Real.log (b : ℝ))) := by
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [show (K : ℝ) * (Real.log 2 / (4 * ((k : ℝ) + 1) * Real.log (b : ℝ))) =
        ((K : ℝ) * Real.log 2) / (4 * ((k : ℝ) + 1) * Real.log (b : ℝ)) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact hfinal.trans hsum_ge

theorem solution_aux :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R2.H1 := by
  refine ⟨(80 * 96) ^ 18, by positivity, 100, ?_⟩
  intro b hb A J
  have hA := band_recip_ge 4 b (by omega) hb
  have hJ := band_recip_ge 5 b (by omega) hb
  have hA' : (1 : ℝ) / 80 ≤ ∑ p ∈ A, (1 : ℝ) / (p : ℝ) := by
    convert hA using 1
    norm_num
  have hJ' : (1 : ℝ) / 96 ≤ ∑ q ∈ J, (1 : ℝ) / (q : ℝ) := by
    convert hJ using 1
    norm_num
  have hprod : (1 : ℝ) / (80 * 96) ≤ (∑ p ∈ A, (1 : ℝ) / (p : ℝ)) * (∑ q ∈ J, (1 : ℝ) / (q : ℝ)) := by
    calc (1 : ℝ) / (80 * 96) = ((1 : ℝ) / 80) * ((1 : ℝ) / 96) := by norm_num
      _ ≤ (∑ p ∈ A, (1 : ℝ) / (p : ℝ)) * (∑ q ∈ J, (1 : ℝ) / (q : ℝ)) :=
          mul_le_mul hA' hJ' (by positivity) (by linarith)
  have hpow : ((1 : ℝ) / (80 * 96)) ^ 18 ≤
      ((∑ p ∈ A, (1 : ℝ) / (p : ℝ)) * (∑ q ∈ J, (1 : ℝ) / (q : ℝ))) ^ 18 :=
    pow_le_pow_left₀ (by positivity) hprod 18
  have hreal : (1 : ℝ) ≤ (((80 * 96) ^ 18 : ℕ) : ℝ) *
      ((∑ p ∈ A, (1 : ℝ) / (p : ℝ)) * (∑ q ∈ J, (1 : ℝ) / (q : ℝ))) ^ 18 := by
    have hmul := mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ (((80 * 96) ^ 18 : ℕ) : ℝ) by positivity)
    have h1 : (((80 * 96) ^ 18 : ℕ) : ℝ) * ((1 : ℝ) / (80 * 96)) ^ 18 = 1 := by
      push_cast; norm_num
    linarith
  have hcastA : ((∑ p ∈ A, (1 : ℚ) / (p : ℚ) : ℚ) : ℝ) = ∑ p ∈ A, (1 : ℝ) / (p : ℝ) := by
    push_cast; rfl
  have hcastJ : ((∑ q ∈ J, (1 : ℚ) / (q : ℚ) : ℚ) : ℝ) = ∑ q ∈ J, (1 : ℝ) / (q : ℝ) := by
    push_cast; rfl
  rw [← hcastA, ← hcastJ] at hreal
  exact_mod_cast hreal

end OMA.Proof_Erdos396_Up75446_H1

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R2.H1 :=
  OMA.Proof_Erdos396_Up75446_H1.solution_aux
