import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R1
import Mathlib

open scoped Classical


namespace OMA.ChebPi

private theorem cheb_interval {A m : ℕ} (hm : 4 ^ (4 * A) ≤ m) :
    4 * A * ((Finset.Ioc m (2 * m)).filter Nat.Prime).card ≤ m := by
  set S := (Finset.Ioc m (2 * m)).filter Nat.Prime
  have hdvd : ∀ p ∈ S, p ∣ (2 * m).choose m := by
    intro p hp
    obtain ⟨hmem, hpr⟩ := Finset.mem_filter.mp hp
    obtain ⟨hgt, hle⟩ := Finset.mem_Ioc.mp hmem
    have hmul := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rw [show 2 * m - m = m by omega] at hmul
    have hpf : p ∣ (2 * m).factorial := hpr.dvd_factorial.mpr hle
    rw [← hmul] at hpf
    have hnd : ¬ p ∣ m.factorial := fun h => by
      have := hpr.dvd_factorial.mp h
      omega
    rcases hpr.dvd_mul.mp hpf with h1 | h2
    · rcases hpr.dvd_mul.mp h1 with h11 | h12
      · exact h11
      · exact absurd h12 hnd
    · exact absurd h2 hnd
  have hprod_dvd : ∏ p ∈ S, p ∣ (2 * m).choose m := by
    have hgen : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → (∀ p ∈ T, p ∣ (2 * m).choose m) →
        ∏ p ∈ T, p ∣ (2 * m).choose m := by
      intro T
      refine Finset.induction_on T (by simp) (fun a s ha ih hpr hd => ?_)
      rw [Finset.prod_insert ha]
      have hapr : a.Prime := hpr a (Finset.mem_insert_self a s)
      have hcop : Nat.Coprime a (∏ p ∈ s, p) := Nat.Coprime.prod_right (fun q hq =>
        (Nat.coprime_primes hapr (hpr q (Finset.mem_insert_of_mem hq))).mpr (fun h => ha (h ▸ hq)))
      exact hcop.mul_dvd_of_dvd_of_dvd (hd a (Finset.mem_insert_self a s))
        (ih (fun q hq => hpr q (Finset.mem_insert_of_mem hq))
            (fun q hq => hd q (Finset.mem_insert_of_mem hq)))
    exact hgen S (fun p hp => (Finset.mem_filter.mp hp).2) hdvd
  have hchoose_le : (2 * m).choose m ≤ 4 ^ m := by
    have hsum : (2 * m).choose m ≤ ∑ k ∈ Finset.range (2 * m + 1), (2 * m).choose k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    rw [Nat.sum_range_choose, pow_mul] at hsum
    simpa [show 2 ^ 2 = 4 by norm_num] using hsum
  have hprod_le : ∏ p ∈ S, p ≤ 4 ^ m :=
    (Nat.le_of_dvd (Nat.choose_pos (by omega)) hprod_dvd).trans hchoose_le
  have hpow_le : 4 ^ (4 * A * S.card) ≤ ∏ p ∈ S, p := by
    rw [pow_mul, ← Finset.prod_const]
    refine Finset.prod_le_prod' (fun p hp => ?_)
    have hgt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    omega
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 4)).mp (hpow_le.trans hprod_le)

theorem pi_linear_bound (A : ℕ) (hA : 1 ≤ A) :
    ∀ X : ℕ, 2 * A * ((Finset.range X).filter Nat.Prime).card ≤ X + 4 * A * 4 ^ (4 * A) := by
  set M := 4 ^ (4 * A)
  have hM4 : 4 ≤ M := le_trans (by norm_num : 4 ≤ 4 ^ 4) (Nat.pow_le_pow_right (by norm_num) (by omega))
  intro X
  induction X using Nat.strong_induction_on with
  | h X ih =>
    by_cases hX : X ≤ 2 * M
    · have hcard : ((Finset.range X).filter Nat.Prime).card ≤ X := by
        simpa using Finset.card_filter_le (Finset.range X) Nat.Prime
      have h1 : 2 * A * ((Finset.range X).filter Nat.Prime).card ≤ 2 * A * X :=
        Nat.mul_le_mul_left _ hcard
      have h2 : 2 * A * X ≤ 4 * A * M := by nlinarith
      omega
    · set m := X / 2
      have hmM : M ≤ m := by omega
      have hmlt : m + 1 < X := by omega
      have hsub : (Finset.range X).filter Nat.Prime ⊆
          (Finset.range (m + 1)).filter Nat.Prime ∪ (Finset.Ioc m (2 * m)).filter Nat.Prime := by
        intro p hp
        obtain ⟨hpr, hprime⟩ := Finset.mem_filter.mp hp
        rw [Finset.mem_range] at hpr
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
        by_cases hpm : p ≤ m
        · left; exact ⟨by omega, hprime⟩
        · right; exact ⟨⟨by omega, by omega⟩, hprime⟩
      have hcard_le : ((Finset.range X).filter Nat.Prime).card ≤
          ((Finset.range (m + 1)).filter Nat.Prime).card + ((Finset.Ioc m (2 * m)).filter Nat.Prime).card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hih := ih (m + 1) hmlt
      have hcheb := cheb_interval hmM
      have h2cheb : 2 * (2 * A * ((Finset.Ioc m (2 * m)).filter Nat.Prime).card) =
          4 * A * ((Finset.Ioc m (2 * m)).filter Nat.Prime).card := by ring
      have hmul_le : 2 * A * ((Finset.range X).filter Nat.Prime).card ≤
          2 * A * ((Finset.range (m + 1)).filter Nat.Prime).card +
          2 * A * ((Finset.Ioc m (2 * m)).filter Nat.Prime).card := by
        rw [← mul_add]; exact Nat.mul_le_mul_left _ hcard_le
      omega

theorem pi_asymp (A : ℕ) (hA : 1 ≤ A) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, A * ((Finset.range X).filter Nat.Prime).card ≤ X := by
  refine ⟨4 * A * 4 ^ (4 * A), fun X hX => ?_⟩
  have h := pi_linear_bound A hA X
  have h2a : 2 * (A * ((Finset.range X).filter Nat.Prime).card) =
      2 * A * ((Finset.range X).filter Nat.Prime).card := by ring
  omega

end OMA.ChebPi


theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R1.H2 := by
  intro C hC
  obtain ⟨X₀, hX⟩ := OMA.ChebPi.pi_asymp (200 * C) (by omega)
  refine ⟨max X₀ (100 * C), fun N hN => ?_⟩
  have hNX : X₀ ≤ N := le_trans (le_max_left _ _) hN
  have hNC : 100 * C ≤ N := le_trans (le_max_right _ _) hN
  set Bad := (Finset.range N).filter (fun m => ∃ t ∈ Finset.Icc (m - 8) (m + 9),
    ∃ p : ℕ, p.Prime ∧ N < 4 * p ∧ p ∣ t)
  set Pr := (Finset.range (N + 10)).filter Nat.Prime
  have hsub : Bad ⊆ Finset.range 9 ∪ Pr.biUnion (fun p =>
      (Finset.Icc 1 4).biUnion (fun k => Finset.Icc (k * p - 9) (k * p + 8))) := by
    intro m hm
    simp only [Bad, Finset.mem_filter, Finset.mem_range] at hm
    obtain ⟨hmN, t, htIcc, p, hpr, hNp, hpt⟩ := hm
    rw [Finset.mem_Icc] at htIcc
    rw [Finset.mem_union]
    by_cases hm9 : m < 9
    · left; exact Finset.mem_range.mpr hm9
    · right
      have ht_pos : 1 ≤ t := by omega
      have ht_lt : t < N + 10 := by omega
      have hp_le : p ≤ t := Nat.le_of_dvd ht_pos hpt
      have hp_mem : p ∈ Pr := by
        simp only [Pr, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hpr⟩
      obtain ⟨k, hk⟩ := hpt
      have hk1 : 1 ≤ k := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp at hk; omega
        · omega
      have hk4 : k ≤ 4 := by
        by_contra h5
        have h5le : 5 ≤ k := by omega
        have h5p : 5 * p ≤ k * p := Nat.mul_le_mul_right p h5le
        have : p * k = k * p := mul_comm p k
        omega
      refine Finset.mem_biUnion.mpr ⟨p, hp_mem, Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk4⟩, ?_⟩⟩
      rw [Finset.mem_Icc]
      have : k * p = t := by linarith [mul_comm p k]
      omega
  have hbi_le : (Pr.biUnion (fun p => (Finset.Icc 1 4).biUnion (fun k => Finset.Icc (k * p - 9) (k * p + 8)))).card ≤
      72 * Pr.card := by
    refine Finset.card_biUnion_le.trans ?_
    have hinner : ∀ p ∈ Pr, ((Finset.Icc 1 4).biUnion (fun k => Finset.Icc (k * p - 9) (k * p + 8))).card ≤ 72 := by
      intro p _
      refine Finset.card_biUnion_le.trans ?_
      have hk18 : ∀ k ∈ Finset.Icc 1 4, (Finset.Icc (k * p - 9) (k * p + 8)).card ≤ 18 := by
        intro k _
        rw [Nat.card_Icc]
        omega
      calc ∑ k ∈ Finset.Icc 1 4, (Finset.Icc (k * p - 9) (k * p + 8)).card
          ≤ ∑ _k ∈ Finset.Icc 1 4, 18 := Finset.sum_le_sum hk18
        _ = (Finset.Icc 1 4).card * 18 := by rw [Finset.sum_const, smul_eq_mul]
        _ = 72 := by norm_num
    calc ∑ p ∈ Pr, ((Finset.Icc 1 4).biUnion (fun k => Finset.Icc (k * p - 9) (k * p + 8))).card
        ≤ ∑ _p ∈ Pr, 72 := Finset.sum_le_sum hinner
      _ = 72 * Pr.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hBad_le : Bad.card ≤ 9 + 72 * Pr.card := by
    calc Bad.card ≤ (Finset.range 9 ∪ Pr.biUnion _).card := Finset.card_le_card hsub
      _ ≤ (Finset.range 9).card + (Pr.biUnion _).card := Finset.card_union_le _ _
      _ ≤ 9 + 72 * Pr.card := by rw [Finset.card_range]; omega
  have hpi : 200 * C * Pr.card ≤ N + 10 := by
    convert hX (N + 10) (by omega)
  have hmul : C * Bad.card ≤ 9 * C + 72 * C * Pr.card := by
    have := Nat.mul_le_mul_left C hBad_le
    linarith
  have h72 : 2 * (72 * C * Pr.card) ≤ 200 * C * Pr.card := by nlinarith
  have hfinal : C * Bad.card ≤ N := by omega
  convert hfinal using 2
