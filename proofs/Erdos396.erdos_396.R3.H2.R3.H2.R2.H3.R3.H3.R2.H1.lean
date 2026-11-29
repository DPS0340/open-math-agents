import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3_H3_R2
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R3.H3.R2.H1

Credit: @DPS0340
-/

namespace W81P_Erdos396_R3H2R3H2R2H3R3H3R2H1

open scoped BigOperators

theorem sol : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3_H3_R2.H1 := by
  classical
  intro m B T hB
  dsimp only
  let M := B.factorial ^ (m + 1)
  by_cases hT0 : T = 0
  · subst hT0; simp
  have hTpos : 0 < T := Nat.pos_of_ne_zero hT0
  have hBpos : 0 < B := by omega
  have hMge : B ≤ M := (Nat.self_le_factorial B).trans (Nat.le_self_pow (by omega : m + 1 ≠ 0) _)
  let L := Nat.sqrt (M * T)
  let P := (Finset.Ioc B L).filter Nat.Prime
  have hcov : ((Finset.range T).filter (fun t =>
      ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ i ≤ m, p ^ 2 ∣ (M * (t + 1) - 1) - i)) ⊆
      (Finset.range (m + 1)).biUnion (fun i =>
        P.biUnion (fun p => (Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i))) := by
    intro t ht
    obtain ⟨htR, p, hp, hBp, i, him, hdvd⟩ := Finset.mem_filter.mp ht
    have htlt : t < T := Finset.mem_range.mp htR
    have hMmul : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    have hpos_val : 0 < (M * (t + 1) - 1) - i := by omega
    have hle_MT : (M * (t + 1) - 1) - i ≤ M * T := by
      have h1 : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
      omega
    have hp2le : p ^ 2 ≤ M * T := (Nat.le_of_dvd hpos_val hdvd).trans hle_MT
    have hpL : p ≤ L := Nat.le_sqrt.mpr (by simpa [sq] using hp2le)
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hBp, hpL⟩, hp⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨htR, hdvd⟩
  have hcard1 : ((Finset.range T).filter (fun t =>
      ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ i ≤ m, p ^ 2 ∣ (M * (t + 1) - 1) - i)).card ≤
      ∑ i ∈ Finset.range (m + 1), ∑ p ∈ P,
        ((Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i)).card := by
    refine (Finset.card_le_card hcov).trans ?_
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => Finset.card_biUnion_le)
  have hfiber : ∀ i ∈ Finset.range (m + 1), ∀ p ∈ P,
      ((Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i)).card ≤ T / p ^ 2 + 1 := by
    intro i hi p hpP
    have him : i ≤ m := by have := Finset.mem_range.mp hi; omega
    obtain ⟨hpIoc, hpPrime⟩ := Finset.mem_filter.mp hpP
    have hBp : B < p := (Finset.mem_Ioc.mp hpIoc).1
    have hcop : Nat.Coprime (p ^ 2) M := by
      have hndvd : ¬ p ∣ B.factorial := by
        rw [hpPrime.dvd_factorial]; omega
      have hcp1 : Nat.Coprime p B.factorial := hpPrime.coprime_iff_not_dvd.mpr hndvd
      exact (hcp1.pow_left 2).pow_right (m + 1)
    let F := (Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i)
    have hmaps : ∀ t ∈ F, t / p ^ 2 ∈ Finset.range (T / p ^ 2 + 1) := by
      intro t ht
      have htlt : t < T := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right htlt.le))
    have hinj : Set.InjOn (fun t => t / p ^ 2) (F : Set ℕ) := by
      intro t₁ ht₁ t₂ ht₂ hqeq
      have hd₁ : p ^ 2 ∣ (M * (t₁ + 1) - 1) - i := (Finset.mem_filter.mp ht₁).2
      have hd₂ : p ^ 2 ∣ (M * (t₂ + 1) - 1) - i := (Finset.mem_filter.mp ht₂).2
      have hdvd_diff : ∀ a b, a ≤ b → p ^ 2 ∣ (M * (a + 1) - 1) - i → p ^ 2 ∣ (M * (b + 1) - 1) - i →
          p ^ 2 ∣ b - a := by
        intro a b hab hda hdb
        have hMa : M ≤ M * (a + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos a)
        have hMb : M * (a + 1) ≤ M * (b + 1) := Nat.mul_le_mul_left M (by omega)
        have hsub : ((M * (b + 1) - 1) - i) - ((M * (a + 1) - 1) - i) = M * (b - a) := by
          have : M * (b + 1) = M * (a + 1) + M * (b - a) := by
            rw [← Nat.mul_add]; congr 1; omega
          omega
        have hdM : p ^ 2 ∣ M * (b - a) := hsub ▸ Nat.dvd_sub hdb hda
        exact hcop.dvd_of_dvd_mul_left hdM
      have hmod : t₁ % p ^ 2 = t₂ % p ^ 2 := by
        rcases le_total t₁ t₂ with hle | hle
        · obtain ⟨k, hk⟩ := hdvd_diff t₁ t₂ hle hd₁ hd₂
          have heq : t₂ = t₁ + p ^ 2 * k := by omega
          rw [heq, Nat.add_mul_mod_self_left]
        · obtain ⟨k, hk⟩ := hdvd_diff t₂ t₁ hle hd₂ hd₁
          have heq : t₁ = t₂ + p ^ 2 * k := by omega
          rw [heq, Nat.add_mul_mod_self_left]
      have h1 := Nat.div_add_mod t₁ (p ^ 2)
      have h2 := Nat.div_add_mod t₂ (p ^ 2)
      dsimp only at hqeq
      rw [hqeq, hmod] at h1
      omega
    have hsub : F.image (fun t => t / p ^ 2) ⊆ Finset.range (T / p ^ 2 + 1) := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      exact hmaps t ht
    calc F.card = (F.image (fun t => t / p ^ 2)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (T / p ^ 2 + 1)).card := Finset.card_le_card hsub
      _ = T / p ^ 2 + 1 := Finset.card_range _
  have hPcard : P.card ≤ L := by
    calc P.card ≤ (Finset.Ioc B L).card := Finset.card_filter_le _ _
      _ = L - B := Nat.card_Ioc B L
      _ ≤ L := Nat.sub_le L B
  have hsum_div : ∑ p ∈ P, (T / p ^ 2) ≤ T / B := by
    have hle1 : ∑ p ∈ P, (T / p ^ 2) ≤ ∑ n ∈ Finset.Ioc B L, (T / n ^ 2) :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    suffices h : ∑ n ∈ Finset.Ioc B L, (T / n ^ 2) ≤ T / B from hle1.trans h
    by_cases hLB : L ≤ B
    · have hem : Finset.Ioc B L = ∅ := Finset.Ioc_eq_empty (by omega)
      rw [hem]; simp
    have hBL : B < L := by omega
    have hreal : ((∑ n ∈ Finset.Ioc B L, (T / n ^ 2) : ℕ) : ℝ) ≤ (T : ℝ) / (B : ℝ) := by
      rw [Nat.cast_sum]
      have hterm : ∀ n ∈ Finset.Ioc B L, ((T / n ^ 2 : ℕ) : ℝ) ≤
          (T : ℝ) * (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
        intro n hn
        have hnB : B < n := (Finset.mem_Ioc.mp hn).1
        have hn1 : 1 ≤ n := by omega
        have hn2 : 2 ≤ n := by omega
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
        have hdiv : ((T / n ^ 2 : ℕ) : ℝ) ≤ (T : ℝ) / (n : ℝ) ^ 2 := by
          rw [le_div_iff₀ (pow_pos hn_pos 2)]
          exact_mod_cast Nat.div_mul_le_self T (n ^ 2)
        have hle_n1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
        have hfrac : (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
          have hnm : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
            rw [Nat.cast_sub hn1, Nat.cast_one]; ring
          have hsub_eq : (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) =
              1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by
            rw [div_sub_div _ _ hn1_pos.ne' hn_pos.ne', one_mul, mul_one, hnm]
          rw [hsub_eq, div_le_div_iff₀ (pow_pos hn_pos 2) (mul_pos hn1_pos hn_pos), one_mul, one_mul, sq]
          exact mul_le_mul_of_nonneg_right hle_n1 hn_pos.le
        calc ((T / n ^ 2 : ℕ) : ℝ) ≤ (T : ℝ) / (n : ℝ) ^ 2 := hdiv
          _ = (T : ℝ) * (1 / (n : ℝ) ^ 2) := by ring
          _ ≤ (T : ℝ) * (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg T)
      calc ∑ n ∈ Finset.Ioc B L, ((T / n ^ 2 : ℕ) : ℝ)
          ≤ ∑ n ∈ Finset.Ioc B L, (T : ℝ) * (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = (T : ℝ) * ∑ n ∈ Finset.Ioc B L, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
            rw [← Finset.mul_sum]
        _ ≤ (T : ℝ) * (1 / (B : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg T)
            have hbij : ∑ n ∈ Finset.Ioc B L, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
                ∑ j ∈ Finset.range (L - B), (1 / ((B + j : ℕ) : ℝ) - 1 / ((B + (j + 1) : ℕ) : ℝ)) := by
              refine Finset.sum_nbij (fun n => n - (B + 1)) ?_ ?_ ?_ ?_
              · intro n hn; have := Finset.mem_Ioc.mp hn; exact Finset.mem_range.mpr (by omega)
              · intro a ha b hb hab
                have := Finset.mem_Ioc.mp ha; have := Finset.mem_Ioc.mp hb; dsimp only at hab; omega
              · intro j hj
                have hjlt := Finset.mem_range.mp hj
                exact ⟨B + 1 + j, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
              · intro n hn
                have := Finset.mem_Ioc.mp hn
                have h1 : B + (n - (B + 1)) = n - 1 := by omega
                have h2 : B + (n - (B + 1) + 1) = n := by omega
                rw [h1, h2]
            rw [hbij, Finset.sum_range_sub' (fun j => 1 / ((B + j : ℕ) : ℝ)) (L - B)]
            simp only [add_zero]
            have hnn : (0 : ℝ) ≤ 1 / ((B + (L - B) : ℕ) : ℝ) := by positivity
            linarith
        _ = (T : ℝ) / (B : ℝ) := by ring
    have hBposR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hBpos
    have hmulR : ((∑ n ∈ Finset.Ioc B L, (T / n ^ 2) : ℕ) : ℝ) * (B : ℝ) ≤ (T : ℝ) :=
      (le_div_iff₀ hBposR).mp hreal
    have hmulN : (∑ n ∈ Finset.Ioc B L, (T / n ^ 2)) * B ≤ T := by exact_mod_cast hmulR
    exact (Nat.le_div_iff_mul_le hBpos).mpr hmulN
  calc ((Finset.range T).filter (fun t =>
        ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ i ≤ m, p ^ 2 ∣ (M * (t + 1) - 1) - i)).card
      ≤ ∑ i ∈ Finset.range (m + 1), ∑ p ∈ P,
          ((Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i)).card := hcard1
    _ ≤ ∑ _i ∈ Finset.range (m + 1), (T / B + L + 1) := by
        refine Finset.sum_le_sum fun i hi => ?_
        calc ∑ p ∈ P, ((Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i)).card
            ≤ ∑ p ∈ P, (T / p ^ 2 + 1) := Finset.sum_le_sum fun p hp => hfiber i hi p hp
          _ = (∑ p ∈ P, T / p ^ 2) + P.card := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
          _ ≤ T / B + L + 1 := by omega
    _ = (m + 1) * (T / B + L + 1) := by simp

end W81P_Erdos396_R3H2R3H2R2H3R3H3R2H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3_H3_R2.H1 :=
  W81P_Erdos396_R3H2R3H2R2H3R3H3R2H1.sol
