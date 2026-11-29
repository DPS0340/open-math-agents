import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @DPS0340

namespace OMA.Proof_up_scott1_396_1pt

open Finset
open scoped BigOperators Classical

private lemma inv_sq_sum_le {B : ℕ} (hB : 1 ≤ B) :
    ∀ R : ℕ, B ≤ R →
      ∑ m ∈ Finset.Icc (B + 1) R, ((1 : ℝ) / (m : ℝ) ^ 2) ≤ 1 / (B : ℝ) - 1 / (R : ℝ) := by
  intro R hBR
  induction R, hBR using Nat.le_induction with
  | base =>
    have hempty : Finset.Icc (B + 1) B = ∅ := Finset.Icc_eq_empty (by omega)
    simp [hempty]
  | succ R hBR ih =>
    have hmem : R + 1 ∉ Finset.Icc (B + 1) R := by simp
    have hins : Finset.Icc (B + 1) (R + 1) = insert (R + 1) (Finset.Icc (B + 1) R) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert hmem]
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
    have hR1_pos : (0 : ℝ) < ((R + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((R + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (R : ℝ) - 1 / ((R + 1 : ℕ) : ℝ) := by
      have hcast : ((R + 1 : ℕ) : ℝ) = (R : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hdiff : (1 : ℝ) / (R : ℝ) - 1 / ((R : ℝ) + 1) = 1 / ((R : ℝ) * ((R : ℝ) + 1)) := by
        field_simp [hR_pos.ne', (show (R : ℝ) + 1 ≠ 0 by linarith)]
        ring
      have hle : (1 : ℝ) / ((R : ℝ) + 1) ^ 2 ≤ 1 / ((R : ℝ) * ((R : ℝ) + 1)) := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      linarith
    linarith

private lemma coprime_pow_sq_filter_card_le {M T p i : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime M (p ^ 2)) (hMi : i + 1 ≤ M) :
    ((Finset.range T).filter (fun u => p ^ 2 ∣ M * (u + 1) - 1 - i)).card ≤ T / p ^ 2 + 1 := by
  let F := (Finset.range T).filter (fun u => p ^ 2 ∣ M * (u + 1) - 1 - i)
  have hmaps : ∀ u ∈ F, u / p ^ 2 ∈ Finset.range (T / p ^ 2 + 1) := by
    intro u hu
    have huT : u < T := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
    have hle : u / p ^ 2 ≤ T / p ^ 2 := Nat.div_le_div_right huT.le
    exact Finset.mem_range.mpr (by omega)
  have hinj : Set.InjOn (fun u => u / p ^ 2) (F : Set ℕ) := by
    intro u₁ hu₁ u₂ hu₂ hdiv_eq
    have h1 : p ^ 2 ∣ M * (u₁ + 1) - 1 - i := (Finset.mem_filter.mp hu₁).2
    have h2 : p ^ 2 ∣ M * (u₂ + 1) - 1 - i := (Finset.mem_filter.mp hu₂).2
    have hp2_pos : 0 < p ^ 2 := by have := hp.pos; positivity
    have hle_case : ∀ a b : ℕ, a ≤ b → a / p ^ 2 = b / p ^ 2 →
        p ^ 2 ∣ M * (a + 1) - 1 - i → p ^ 2 ∣ M * (b + 1) - 1 - i → a = b := by
      intro a b hab hq ha hb
      have hba_lt : b - a < p ^ 2 := by
        have ha_le : p ^ 2 * (b / p ^ 2) ≤ a := by rw [← hq]; exact Nat.mul_div_le a (p ^ 2)
        have hb_eq : p ^ 2 * (b / p ^ 2) + b % p ^ 2 = b := Nat.div_add_mod b (p ^ 2)
        have hb_m : b % p ^ 2 < p ^ 2 := Nat.mod_lt b hp2_pos
        omega
      have hsum : (M * (a + 1) - 1 - i) + M * (b - a) = M * (b + 1) - 1 - i := by
        have hMa : i + 1 ≤ M * (a + 1) := le_trans hMi (Nat.le_mul_of_pos_right M (Nat.succ_pos a))
        have hMb : i + 1 ≤ M * (b + 1) := le_trans hMi (Nat.le_mul_of_pos_right M (Nat.succ_pos b))
        have hmul : M * (a + 1) + M * (b - a) = M * (b + 1) := by
          rw [← Nat.mul_add]
          congr 1
          omega
        omega
      have hdvd_Mba : p ^ 2 ∣ M * (b - a) := (Nat.dvd_add_right ha).mp (hsum ▸ hb)
      have hdvd_ba : p ^ 2 ∣ b - a := hcop.symm.dvd_of_dvd_mul_left hdvd_Mba
      rcases Nat.eq_zero_or_pos (b - a) with h0 | hpos
      · omega
      · have := Nat.le_of_dvd hpos hdvd_ba
        omega
    rcases le_total u₁ u₂ with hle | hle
    · exact hle_case u₁ u₂ hle hdiv_eq h1 h2
    · exact (hle_case u₂ u₁ hle hdiv_eq.symm h2 h1).symm
  calc F.card
      ≤ (Finset.range (T / p ^ 2 + 1)).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = T / p ^ 2 + 1 := Finset.card_range _

private lemma core_bound :
    ∀ k : ℕ, 5 ≤ k → ∀ C : ℕ, 2 ≤ C →
      ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B → ∃ T₀ : ℕ, ∀ T ≥ T₀,
        C * ((Finset.range T).filter (fun u =>
          let n := B.factorial ^ (k + 1) * (u + 1) - 1
          ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ n - i)).card ≤ T := by
  intro k hk C hC
  refine ⟨2 * C * (k + 1) + 2, ?_⟩
  intro B hB
  let M := B.factorial ^ (k + 1)
  have hB2 : 2 ≤ B := by omega
  have hM_pos : 0 < M := by positivity
  have hMk : k + 2 ≤ M := by
    have h2Ck : k + 2 ≤ B := by nlinarith
    have hfac : B ≤ B.factorial := Nat.self_le_factorial B
    have h1 : B ≤ M := le_trans hfac (Nat.le_self_pow (by omega) B.factorial)
    omega
  refine ⟨(2 * C * (k + 1)) ^ 2 * M + B ^ 2 + 1, ?_⟩
  intro T hT
  let R := Nat.sqrt (M * T)
  have hBR : B ≤ R := by
    apply Nat.le_sqrt.mpr
    have h1 : B ^ 2 ≤ T := by omega
    calc B * B = B ^ 2 := (sq B).symm
      _ ≤ T := h1
      _ ≤ M * T := Nat.le_mul_of_pos_left T hM_pos
  let Bad := (Finset.range T).filter (fun u =>
    ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ M * (u + 1) - 1 - i)
  have hBad_sub : Bad ⊆ (Finset.range (k + 1)).biUnion (fun i =>
      (Finset.Icc (B + 1) R).biUnion (fun p =>
        if p.Prime then (Finset.range T).filter (fun u => p ^ 2 ∣ M * (u + 1) - 1 - i) else ∅)) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huT, i, hik, p, hp, hBp, hdvd⟩
    have hu_lt : u < T := Finset.mem_range.mp huT
    have hpos_val : 0 < M * (u + 1) - 1 - i := by
      have h1 : i + 2 ≤ M := by omega
      have h2 : M ≤ M * (u + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos u)
      omega
    have hle_MT : M * (u + 1) - 1 - i ≤ M * T := by
      have h1 : M * (u + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
      omega
    have hp2_le : p ^ 2 ≤ M * T := (Nat.le_of_dvd hpos_val hdvd).trans hle_MT
    have hp_le_R : p ≤ R := Nat.le_sqrt.mpr (by simpa [sq] using hp2_le)
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_Icc.mpr ⟨by omega, hp_le_R⟩, ?_⟩
    rw [if_pos hp]
    exact Finset.mem_filter.mpr ⟨huT, hdvd⟩
  have hBad_le : Bad.card ≤ (k + 1) * ∑ p ∈ Finset.Icc (B + 1) R, (T / p ^ 2 + 1) := by
    have h1 := (Finset.card_le_card hBad_sub).trans Finset.card_biUnion_le
    have h2 : ∑ i ∈ Finset.range (k + 1),
        ((Finset.Icc (B + 1) R).biUnion (fun p =>
          if p.Prime then (Finset.range T).filter (fun u => p ^ 2 ∣ M * (u + 1) - 1 - i) else ∅)).card ≤
        ∑ _i ∈ Finset.range (k + 1), ∑ p ∈ Finset.Icc (B + 1) R, (T / p ^ 2 + 1) := by
      apply Finset.sum_le_sum
      intro i hi
      have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p hpI => ?_)
      by_cases hpp : p.Prime
      · rw [if_pos hpp]
        have hBp : B < p := by have := (Finset.mem_Icc.mp hpI).1; omega
        have hnot_fac : ¬ p ∣ B.factorial := fun hd => by
          have := hpp.dvd_factorial.mp hd; omega
        have hcop_p : Nat.Coprime B.factorial p := (hpp.coprime_iff_not_dvd.mpr hnot_fac).symm
        have hcop_M : Nat.Coprime M (p ^ 2) := (hcop_p.pow_left (k + 1)).pow_right 2
        exact coprime_pow_sq_filter_card_le hpp hcop_M (by omega)
      · rw [if_neg hpp]; simp
    have h3 : (∑ _i ∈ Finset.range (k + 1), ∑ p ∈ Finset.Icc (B + 1) R, (T / p ^ 2 + 1)) =
        (k + 1) * ∑ p ∈ Finset.Icc (B + 1) R, (T / p ^ 2 + 1) := by
      simp
    exact h1.trans (h2.trans h3.le)
  -- Convert to ℝ and apply telescoping sum bound
  have hsum_real : ((∑ p ∈ Finset.Icc (B + 1) R, (T / p ^ 2 + 1) : ℕ) : ℝ) ≤
      (T : ℝ) / (B : ℝ) + (R : ℝ) := by
    rw [Nat.cast_sum]
    have hsplit : (∑ p ∈ Finset.Icc (B + 1) R, ((T / p ^ 2 + 1 : ℕ) : ℝ)) =
        (∑ p ∈ Finset.Icc (B + 1) R, ((T / p ^ 2 : ℕ) : ℝ)) + ((Finset.Icc (B + 1) R).card : ℝ) := by
      simp [Finset.sum_add_distrib]
    rw [hsplit]
    have hdiv_le : ∑ p ∈ Finset.Icc (B + 1) R, ((T / p ^ 2 : ℕ) : ℝ) ≤ (T : ℝ) / (B : ℝ) := by
      calc ∑ p ∈ Finset.Icc (B + 1) R, ((T / p ^ 2 : ℕ) : ℝ)
          ≤ ∑ p ∈ Finset.Icc (B + 1) R, (T : ℝ) * (1 / (p : ℝ) ^ 2) := by
            apply Finset.sum_le_sum; intro p hpI
            have hp_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by
              have : 0 < p := by have := (Finset.mem_Icc.mp hpI).1; omega
              positivity
            have hnat : (T / p ^ 2) * p ^ 2 ≤ T := Nat.div_mul_le_self T (p ^ 2)
            have hreal : ((T / p ^ 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 ≤ (T : ℝ) := by exact_mod_cast hnat
            rw [mul_one_div, le_div_iff₀ hp_pos]
            exact hreal
        _ = (T : ℝ) * ∑ p ∈ Finset.Icc (B + 1) R, (1 / (p : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
        _ ≤ (T : ℝ) * (1 / (B : ℝ) - 1 / (R : ℝ)) :=
            mul_le_mul_of_nonneg_left (inv_sq_sum_le (by omega) R hBR) (Nat.cast_nonneg T)
        _ ≤ (T : ℝ) * (1 / (B : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg T)
            have : (0 : ℝ) ≤ 1 / (R : ℝ) := by positivity
            linarith
        _ = (T : ℝ) / (B : ℝ) := by ring
    have hcard_le : ((Finset.Icc (B + 1) R).card : ℝ) ≤ (R : ℝ) := by
      have : (Finset.Icc (B + 1) R).card ≤ R := by rw [Nat.card_Icc]; omega
      exact_mod_cast this
    linarith
  have hreal_final : ((C * Bad.card : ℕ) : ℝ) ≤ (T : ℝ) := by
    have hBad_r : (Bad.card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ((T : ℝ) / (B : ℝ) + (R : ℝ)) := by
      have h1 : (Bad.card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ((∑ p ∈ Finset.Icc (B + 1) R, (T / p ^ 2 + 1) : ℕ) : ℝ) := by
        exact_mod_cast hBad_le
      exact h1.trans (mul_le_mul_of_nonneg_left hsum_real (Nat.cast_nonneg _))
    have hB_rpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
    have hterm1 : (C : ℝ) * ((k + 1 : ℕ) : ℝ) * ((T : ℝ) / (B : ℝ)) ≤ (T : ℝ) / 2 := by
      have h2CkB : 2 * (C : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ (B : ℝ) := by
        exact_mod_cast (show 2 * C * (k + 1) ≤ B by omega)
      rw [mul_div_assoc', div_le_div_iff₀ hB_rpos two_pos]
      nlinarith [Nat.cast_nonneg (α := ℝ) T]
    have hterm2 : (C : ℝ) * ((k + 1 : ℕ) : ℝ) * (R : ℝ) ≤ (T : ℝ) / 2 := by
      have hR2 : (R : ℝ) ^ 2 ≤ (M : ℝ) * (T : ℝ) := by
        have hnat : R * R ≤ M * T := Nat.sqrt_le (M * T)
        have hr : (R : ℝ) * (R : ℝ) ≤ (M : ℝ) * (T : ℝ) := by exact_mod_cast hnat
        simpa [sq] using hr
      have hT_big : ((2 * C * (k + 1)) ^ 2 * M : ℝ) ≤ (T : ℝ) := by
        exact_mod_cast (show (2 * C * (k + 1)) ^ 2 * M ≤ T by omega)
      have hsq_le : ((C : ℝ) * ((k + 1 : ℕ) : ℝ) * (R : ℝ)) ^ 2 ≤ ((T : ℝ) / 2) ^ 2 := by
        have h1 : (C : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * (R : ℝ) ^ 2 ≤
            (C : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * ((M : ℝ) * (T : ℝ)) :=
          mul_le_mul_of_nonneg_left hR2 (by positivity)
        have h2 : 4 * ((C : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * (M : ℝ)) ≤ (T : ℝ) := by
          have hident : 4 * ((C : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * (M : ℝ)) = ((2 * C * (k + 1)) ^ 2 * M : ℝ) := by push_cast; ring
          linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) T]
      nlinarith [show (0 : ℝ) ≤ (C : ℝ) * ((k + 1 : ℕ) : ℝ) * (R : ℝ) by positivity,
                 show (0 : ℝ) ≤ (T : ℝ) / 2 by positivity]
    have hmul := mul_le_mul_of_nonneg_left hBad_r (Nat.cast_nonneg (α := ℝ) C)
    push_cast
    linarith
  exact_mod_cast hreal_final

theorem solution_aux : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1_H3_R1_H2_R1.H2 := by
  intro k hk C hC
  obtain ⟨B₀, hB₀⟩ := core_bound k hk C hC
  refine ⟨B₀, fun B hB => hB₀ B (le_trans (le_max_left B₀ _) hB)⟩

end OMA.Proof_up_scott1_396_1pt

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1_H3_R1_H2_R1.H2 :=
  OMA.Proof_up_scott1_396_1pt.solution_aux
