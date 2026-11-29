import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R3
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R3.H3.R3.H1

For each `i ≤ m` and each prime `p > B` dividing `M * (t + 1) - 1 - i` with square `p ^ 2`:
1. Since `M = B! ^ (m + 1) ≥ m + 2`, `1 ≤ M * (t + 1) - 1 - i ≤ M * T`, so `p ≤ Nat.sqrt (M * T)`
   and `Nat.Coprime (p ^ 2) M`.
2. For any `k` with `Nat.Coprime (k ^ 2) M`, distinct solutions `t₁, t₂ < T` satisfy `k ^ 2 ∣ t₂ - t₁`,
   so `t ↦ t / k ^ 2` is injective into `range (T / k ^ 2 + 1)`, giving at most `T / k ^ 2 + 1`
   solutions.
3. Summing over `k ∈ Ioc B (Nat.sqrt (M * T))` using `∑_{k ∈ Ioc B S} 1 / k ^ 2 ≤ 1 / B` yields
   `∑ T / k ^ 2 ≤ T / B` and `(Ioc B S).card ≤ S`, so each `i ≤ m` contributes at most
   `T / B + Nat.sqrt (M * T)`. Summing over `i ∈ range (m + 1)` concludes.
-/

namespace OMA.Proof_Erdos396_Up102520_H1

open Finset
open scoped BigOperators Classical

private lemma inv_sq_sum_le (a b : ℕ) (ha : 1 ≤ a) :
    ∑ k ∈ Ioc a b, (1 : ℚ) / (k : ℚ) ^ 2 ≤ 1 / (a : ℚ) := by
  induction b with
  | zero =>
    have : Ioc a 0 = ∅ := Ioc_eq_empty (by omega)
    rw [this, sum_empty]
    positivity
  | succ b ih =>
    by_cases h : a ≤ b
    · have hsplit : Ioc a (b + 1) = insert (b + 1) (Ioc a b) := by
        ext k; simp only [mem_Ioc, mem_insert]; omega
      have hnot : b + 1 ∉ Ioc a b := by simp [mem_Ioc]
      rw [hsplit, sum_insert hnot]
      -- Strengthen by induction on b with exact upper bound 1/a - 1/b
      have hstrong : ∀ n : ℕ, a ≤ n →
          ∑ k ∈ Ioc a n, (1 : ℚ) / (k : ℚ) ^ 2 ≤ 1 / (a : ℚ) - 1 / (n : ℚ) := by
        intro n han
        induction n with
        | zero => omega
        | succ n ihn =>
          by_cases h' : a ≤ n
          · have hs : Ioc a (n + 1) = insert (n + 1) (Ioc a n) := by
              ext k; simp only [mem_Ioc, mem_insert]; omega
            have hn : n + 1 ∉ Ioc a n := by simp [mem_Ioc]
            rw [hs, sum_insert hn]
            have hstep : (1 : ℚ) / ((n + 1 : ℕ) : ℚ) ^ 2 ≤ 1 / (n : ℚ) - 1 / ((n + 1 : ℕ) : ℚ) := by
              have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
              have hn1_pos : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
              have hdiff : 1 / (n : ℚ) - 1 / ((n + 1 : ℕ) : ℚ) = 1 / ((n : ℚ) * ((n + 1 : ℕ) : ℚ)) := by
                push_cast; field_simp [hn_pos.ne', (show (n : ℚ) + 1 ≠ 0 by linarith)]; ring
              rw [hdiff]
              refine one_div_le_one_div_of_le (mul_pos hn_pos hn1_pos) ?_
              push_cast; nlinarith
            linarith [ihn h']
          · have heq : n + 1 = a := by omega
            rw [heq, Ioc_self, sum_empty]
            simp
      have h1 := hstrong (b + 1) (by omega)
      rw [hsplit, sum_insert hnot] at h1
      have hnn : (0 : ℚ) ≤ 1 / ((b + 1 : ℕ) : ℚ) := by positivity
      linarith
    · have hempty : Ioc a (b + 1) = ∅ := Ioc_eq_empty (by omega)
      rw [hempty, sum_empty]
      positivity

theorem solution_aux :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R3.H1 := by
  intro m B T hB
  dsimp only
  let M : ℕ := B.factorial ^ (2 * m + 2)
  let S : ℕ := Nat.sqrt (M * T)
  have hB2 : 2 ≤ B := by omega
  have hB_pos : 0 < B := by omega
  have hfac2 : 2 ≤ B.factorial := by
    calc 2 = (2 : ℕ).factorial := by decide
      _ ≤ B.factorial := Nat.factorial_le hB2
  have hM_ge : m + 2 ≤ M := by
    have h1 : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (m + 1) ≤ B.factorial ^ (2 * m + 2) := (Nat.pow_le_pow_left hfac2 (m + 1)).trans (Nat.pow_le_pow_right (by omega) (by omega))
    dsimp [M]; omega
  let Bad := (Finset.range T).filter (fun t =>
    ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ i ≤ m, p ^ 2 ∣ (M * (t + 1) - 1) - i)
  let Pr := (Ioc B S).filter (fun k => Nat.Coprime (k ^ 2) M)
  let F (i k : ℕ) : Finset ℕ := (Finset.range T).filter (fun t => k ^ 2 ∣ (M * (t + 1) - 1) - i)
  have hcov : Bad ⊆ (range (m + 1)).biUnion (fun i => Pr.biUnion (fun k => F i k)) := by
    intro t ht
    rcases mem_filter.mp ht with ⟨htT, p, hp, hBp, i, him, hp2⟩
    have ht_lt : t < T := mem_range.mp htT
    have hMt1 : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
    have hval_pos : 0 < (M * (t + 1) - 1) - i := by omega
    have hval_le : (M * (t + 1) - 1) - i ≤ M * T := by
      have : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
      omega
    have hp2_le : p ^ 2 ≤ M * T := (Nat.le_of_dvd hval_pos hp2).trans hval_le
    have hp_le_S : p ≤ S := Nat.le_sqrt.mpr (by simpa [sq] using hp2_le)
    have hp_ndvd_fac : ¬ p ∣ B.factorial := by
      rw [hp.dvd_factorial]; omega
    have hp_ndvd_M : ¬ p ∣ M := fun hd => hp_ndvd_fac (hp.dvd_of_dvd_pow hd)
    have hcop : Nat.Coprime (p ^ 2) M := (hp.coprime_iff_not_dvd.mpr hp_ndvd_M).pow_left 2
    exact mem_biUnion.mpr ⟨i, mem_range.mpr (by omega),
      mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hBp, hp_le_S⟩, hcop⟩,
        mem_filter.mpr ⟨htT, hp2⟩⟩⟩
  have hF_le : ∀ i ∈ range (m + 1), ∀ k ∈ Pr, (F i k).card ≤ T / k ^ 2 + 1 := by
    intro i hi k hk
    have him : i ≤ m := by have := mem_range.mp hi; omega
    rcases mem_filter.mp hk with ⟨hkIoc, hcop⟩
    have hk_pos : 0 < k := by have := (mem_Ioc.mp hkIoc).1; omega
    have hk2_pos : 0 < k ^ 2 := pow_pos hk_pos 2
    have hmaps : ∀ t ∈ F i k, t / k ^ 2 ∈ range (T / k ^ 2 + 1) := by
      intro t ht
      have ht_lt : t < T := mem_range.mp (mem_filter.mp ht).1
      have hle : t / k ^ 2 ≤ T / k ^ 2 := Nat.div_le_div_right ht_lt.le
      exact mem_range.mpr (by omega)
    have hinj : Set.InjOn (fun t : ℕ => t / k ^ 2) ((F i k : Finset ℕ) : Set ℕ) := by
      intro t₁ ht1 t₂ ht2 hdiv
      dsimp only at hdiv
      have hd1 : k ^ 2 ∣ (M * (t₁ + 1) - 1) - i := (mem_filter.mp ht1).2
      have hd2 : k ^ 2 ∣ (M * (t₂ + 1) - 1) - i := (mem_filter.mp ht2).2
      have haux : ∀ a b : ℕ, a ≤ b → a / k ^ 2 = b / k ^ 2 →
          k ^ 2 ∣ (M * (a + 1) - 1) - i → k ^ 2 ∣ (M * (b + 1) - 1) - i → a = b := by
        intro a b hab hq ha hb
        have hlt : b - a < k ^ 2 := by
          have ha_eq := Nat.div_add_mod a (k ^ 2)
          have hb_eq := Nat.div_add_mod b (k ^ 2)
          have hmb := Nat.mod_lt b hk2_pos
          rw [hq] at ha_eq
          set x := k ^ 2 * (b / k ^ 2)
          have h1 : x ≤ a := ha_eq ▸ Nat.le_add_right x (a % k ^ 2)
          have h2 : b < x + k ^ 2 := hb_eq ▸ Nat.add_lt_add_left hmb x
          omega
        have hMa : M ≤ M * (a + 1) := Nat.le_mul_of_pos_right M (by omega)
        have hMb : M ≤ M * (b + 1) := Nat.le_mul_of_pos_right M (by omega)
        have hadd : (M * (a + 1) - 1) - i + M * (b - a) = (M * (b + 1) - 1) - i := by
          have hmul : M * (a + 1) + M * (b - a) = M * (b + 1) := by
            rw [← Nat.mul_add]; congr 1; omega
          omega
        have hdM : k ^ 2 ∣ M * (b - a) := (Nat.dvd_add_right ha).mp (hadd ▸ hb)
        have hd_diff : k ^ 2 ∣ b - a := hcop.dvd_of_dvd_mul_left hdM
        have hzero : b - a = 0 := by
          by_contra hne
          have := Nat.le_of_dvd (by omega) hd_diff
          omega
        omega
      rcases le_total t₁ t₂ with hle | hle
      · exact haux t₁ t₂ hle hdiv hd1 hd2
      · exact (haux t₂ t₁ hle hdiv.symm hd2 hd1).symm
    calc (F i k).card
        = ((F i k).image (fun t => t / k ^ 2)).card := (card_image_of_injOn hinj).symm
      _ ≤ (range (T / k ^ 2 + 1)).card := card_le_card (image_subset_iff.mpr hmaps)
      _ = T / k ^ 2 + 1 := card_range _
  have hsum_div : ∑ k ∈ Ioc B S, T / k ^ 2 ≤ T / B := by
    have hQ : ((∑ k ∈ Ioc B S, T / k ^ 2 : ℕ) : ℚ) ≤ (T : ℚ) / (B : ℚ) := by
      have hterm : ∀ k ∈ Ioc B S, ((T / k ^ 2 : ℕ) : ℚ) ≤ (T : ℚ) * ((1 : ℚ) / (k : ℚ) ^ 2) := by
        intro k hk
        have hk_pos : 0 < k := by have := (mem_Ioc.mp hk).1; omega
        have hk2_pos : (0 : ℚ) < (k : ℚ) ^ 2 := pow_pos (Nat.cast_pos.mpr hk_pos) 2
        have hdiv : ((T / k ^ 2 : ℕ) : ℚ) ≤ (T : ℚ) / (k : ℚ) ^ 2 := by
          rw [le_div_iff₀ hk2_pos]; exact_mod_cast Nat.div_mul_le_self T (k ^ 2)
        have heq : (T : ℚ) / (k : ℚ) ^ 2 = (T : ℚ) * ((1 : ℚ) / (k : ℚ) ^ 2) := by ring
        linarith
      calc ((∑ k ∈ Ioc B S, T / k ^ 2 : ℕ) : ℚ)
          = ∑ k ∈ Ioc B S, ((T / k ^ 2 : ℕ) : ℚ) := by push_cast; rfl
        _ ≤ ∑ k ∈ Ioc B S, (T : ℚ) * ((1 : ℚ) / (k : ℚ) ^ 2) := sum_le_sum hterm
        _ = (T : ℚ) * ∑ k ∈ Ioc B S, (1 : ℚ) / (k : ℚ) ^ 2 := (mul_sum _ _ _).symm
        _ ≤ (T : ℚ) * (1 / (B : ℚ)) :=
            mul_le_mul_of_nonneg_left (inv_sq_sum_le B S (by omega)) (Nat.cast_nonneg T)
        _ = (T : ℚ) / (B : ℚ) := by ring
    have hmulQ : (((∑ k ∈ Ioc B S, T / k ^ 2) * B : ℕ) : ℚ) ≤ (T : ℚ) := by
      have hB_rpos : (0 : ℚ) < (B : ℚ) := Nat.cast_pos.mpr hB_pos
      have h1 := (le_div_iff₀ hB_rpos).mp hQ
      simpa only [Nat.cast_mul] using h1
    have hmulN : (∑ k ∈ Ioc B S, T / k ^ 2) * B ≤ T := by exact_mod_cast hmulQ
    exact (Nat.le_div_iff_mul_le hB_pos).mpr hmulN
  have hper_i : ∀ i ∈ range (m + 1), (Pr.biUnion (fun k => F i k)).card ≤ T / B + S + 1 := by
    intro i hi
    have hPr_sub : Pr ⊆ Ioc B S := filter_subset _ _
    have hIoc_le : (Ioc B S).card ≤ S := by rw [Nat.card_Ioc]; omega
    calc (Pr.biUnion (fun k => F i k)).card
        ≤ ∑ k ∈ Pr, (F i k).card := card_biUnion_le
      _ ≤ ∑ k ∈ Pr, (T / k ^ 2 + 1) := sum_le_sum fun k hk => hF_le i hi k hk
      _ ≤ ∑ k ∈ Ioc B S, (T / k ^ 2 + 1) :=
          sum_le_sum_of_subset hPr_sub
      _ = (∑ k ∈ Ioc B S, T / k ^ 2) + (Ioc B S).card := by simp [sum_add_distrib]
      _ ≤ T / B + S + 1 := by omega
  calc Bad.card
      ≤ ∑ i ∈ range (m + 1), (Pr.biUnion (fun k => F i k)).card :=
        (card_le_card hcov).trans card_biUnion_le
    _ ≤ ∑ _i ∈ range (m + 1), (T / B + S + 1) := sum_le_sum hper_i
    _ = (m + 1) * (T / B + S + 1) := by simp

end OMA.Proof_Erdos396_Up102520_H1

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R3.H1 :=
  OMA.Proof_Erdos396_Up102520_H1.solution_aux
