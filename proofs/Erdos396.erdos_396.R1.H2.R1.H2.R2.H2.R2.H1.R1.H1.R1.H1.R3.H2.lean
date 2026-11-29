import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R3
import Mathlib

/-!
Proof of `Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1.R3.H2`:
Purely in `ℕ` via dyadic central binomial bounds:
for `m₁ = N / 4`, all primes `p ∈ (N/4, N+9)` lie in `(m₁, 2m₁] ∪ (2m₁, 4m₁] ∪ (4m₁, 8m₁]`,
so `∏ p ≤ (2m₁ choose m₁) * (4m₁ choose 2m₁) * (8m₁ choose 4m₁) ≤ 4^(7m₁) ≤ 4^(2N)`.
For `N ≥ max 100 (4 * 4^(20*C))`, every such prime satisfies `p ≥ 4^(20*C)`, giving
`10 * C * |P| ≤ N`, and each `p ∈ P` has at most 4 positive multiples `< N + 9`, so
`C * |Bad| ≤ C * (1 + 4 * |P|) ≤ N`.
-/

namespace OMA.Proof_Erdos396_Up85372_H2

open Finset
open scoped BigOperators Classical

private lemma prod_primes_dvd_of_forall_dvd (s : Finset ℕ) (M : ℕ)
    (hpr : ∀ p ∈ s, p.Prime) (hdvd : ∀ p ∈ s, p ∣ M) :
    (∏ p ∈ s, p) ∣ M := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_pr := hpr a (Finset.mem_insert_self a s)
    have ha_dvd := hdvd a (Finset.mem_insert_self a s)
    have hs_dvd := ih (fun p hp => hpr p (Finset.mem_insert_of_mem hp))
      (fun p hp => hdvd p (Finset.mem_insert_of_mem hp))
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      have hp_pr := hpr p (Finset.mem_insert_of_mem hp)
      exact (Nat.coprime_primes ha_pr hp_pr).mpr (fun h => ha (h ▸ hp))
    exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

private lemma prod_primes_band_le (m : ℕ) :
    ∏ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, p ≤ 4 ^ m := by
  have hchoose_le : Nat.choose (2 * m) m ≤ 4 ^ m := by
    have h1 : Nat.choose (2 * m) m ≤ ∑ k ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    rw [Nat.sum_range_choose] at h1
    have h4 : 2 ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
    omega
  have hchoose_pos : 0 < Nat.choose (2 * m) m := Nat.choose_pos (by omega)
  have hdvd : (∏ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, p) ∣ Nat.choose (2 * m) m := by
    apply prod_primes_dvd_of_forall_dvd
    · intro p hp; exact (Finset.mem_filter.mp hp).2
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hIoc, hp_pr⟩
      rcases Finset.mem_Ioc.mp hIoc with ⟨hm_lt, hp_le⟩
      have hfac := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
      have h2mm : 2 * m - m = m := by omega
      rw [h2mm] at hfac
      have hp_2m : p ∣ (2 * m).factorial := hp_pr.dvd_factorial.mpr hp_le
      have hp_not_m : ¬ p ∣ m.factorial := fun h => by
        have := hp_pr.dvd_factorial.mp h; omega
      have hp_not_mm : ¬ p ∣ m.factorial * m.factorial := fun h => by
        rcases hp_pr.dvd_mul.mp h with h1 | h1 <;> exact hp_not_m h1
      rw [← hfac, mul_assoc] at hp_2m
      rcases hp_pr.dvd_mul.mp hp_2m with hch | hmm
      · exact hch
      · exact absurd hmm hp_not_mm
  exact (Nat.le_of_dvd hchoose_pos hdvd).trans hchoose_le

private lemma prod_le_prod_of_subset {s t : Finset ℕ} (hst : s ⊆ t) (h1 : ∀ x ∈ t, 1 ≤ x) :
    ∏ x ∈ s, x ≤ ∏ x ∈ t, x := by
  rw [← Finset.prod_sdiff hst]
  have hsd_pos : 1 ≤ ∏ x ∈ t \ s, x :=
    Finset.one_le_prod' fun x hx => h1 x (Finset.mem_sdiff.mp hx).1
  exact Nat.le_mul_of_pos_left _ hsd_pos

private lemma prod_union_le (s t : Finset ℕ) (hs : ∀ x ∈ s, 1 ≤ x) (ht : ∀ x ∈ t, 1 ≤ x) :
    ∏ x ∈ s ∪ t, x ≤ (∏ x ∈ s, x) * (∏ x ∈ t, x) := by
  have h1 : ∏ x ∈ s ∪ t, x = (∏ x ∈ s \ t, x) * (∏ x ∈ t, x) := by
    rw [← Finset.prod_union Finset.sdiff_disjoint, Finset.sdiff_union_self_eq_union]
  rw [h1]
  exact Nat.mul_le_mul_right _ (prod_le_prod_of_subset Finset.sdiff_subset hs)

theorem solution_aux :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R3.H2 := by
  intro C hC
  refine ⟨max 100 (4 * 4 ^ (20 * C)), fun N hN => ?_⟩
  have hN100 : 100 ≤ N := le_trans (le_max_left _ _) hN
  have hNbig : 4 * 4 ^ (20 * C) ≤ N := le_trans (le_max_right _ _) hN
  let P : Finset ℕ := (Finset.range (N + 9)).filter (fun p => p.Prime ∧ N < 4 * p)
  set m := N / 4
  have hm_ge : 4 ^ (20 * C) ≤ m := by omega
  have hm_le : 4 * m ≤ N := Nat.mul_div_le N 4
  have hN_le_8m : N + 9 ≤ 8 * m := by omega
  -- Cover P by 3 dyadic bands (m, 2m] ∪ (2m, 4m] ∪ (4m, 8m]
  let B1 := (Finset.Ioc m (2 * m)).filter Nat.Prime
  let B2 := (Finset.Ioc (2 * m) (4 * m)).filter Nat.Prime
  let B3 := (Finset.Ioc (4 * m) (8 * m)).filter Nat.Prime
  have hPsub : P ⊆ B1 ∪ B2 ∪ B3 := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_lt, hp_pr, hp4⟩
    rw [Finset.mem_range] at hp_lt
    have hm_lt_p : m < p := by omega
    by_cases h1 : p ≤ 2 * m
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hm_lt_p, h1⟩, hp_pr⟩))
    · by_cases h2 : p ≤ 4 * m
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, h2⟩, hp_pr⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hp_pr⟩)
  have hge1_B : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∀ p ∈ S, 1 ≤ p :=
    fun S hS p hp => (hS p hp).one_lt.le
  have hB1_pr : ∀ p ∈ B1, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hB2_pr : ∀ p ∈ B2, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hB3_pr : ∀ p ∈ B3, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hB12_pr : ∀ p ∈ B1 ∪ B2, p.Prime := fun p hp => by
    rcases Finset.mem_union.mp hp with h | h
    · exact hB1_pr p h
    · exact hB2_pr p h
  have hB123_pr : ∀ p ∈ B1 ∪ B2 ∪ B3, p.Prime := fun p hp => by
    rcases Finset.mem_union.mp hp with h | h
    · exact hB12_pr p h
    · exact hB3_pr p h
  have hprod_ub : ∏ p ∈ P, p ≤ 4 ^ (2 * N) := by
    have h1 := prod_le_prod_of_subset hPsub (hge1_B _ hB123_pr)
    have h2 := prod_union_le (B1 ∪ B2) B3 (hge1_B _ hB12_pr) (hge1_B _ hB3_pr)
    have h3 := prod_union_le B1 B2 (hge1_B _ hB1_pr) (hge1_B _ hB2_pr)
    have hb1 : ∏ p ∈ B1, p ≤ 4 ^ m := prod_primes_band_le m
    have hb2 : ∏ p ∈ B2, p ≤ 4 ^ (2 * m) := by
      have := prod_primes_band_le (2 * m)
      simpa [show 2 * (2 * m) = 4 * m by omega] using this
    have hb3 : ∏ p ∈ B3, p ≤ 4 ^ (4 * m) := by
      have := prod_primes_band_le (4 * m)
      simpa [show 2 * (4 * m) = 8 * m by omega] using this
    have hmul : (∏ p ∈ B1, p) * (∏ p ∈ B2, p) * (∏ p ∈ B3, p) ≤ 4 ^ m * 4 ^ (2 * m) * 4 ^ (4 * m) :=
      Nat.mul_le_mul (Nat.mul_le_mul hb1 hb2) hb3
    have hpow_eq : 4 ^ m * 4 ^ (2 * m) * 4 ^ (4 * m) = 4 ^ (7 * m) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hpow_le : 4 ^ (7 * m) ≤ 4 ^ (2 * N) := Nat.pow_le_pow_right (by decide) (by omega)
    calc
      ∏ p ∈ P, p ≤ ∏ p ∈ B1 ∪ B2 ∪ B3, p := h1
      _ ≤ (∏ p ∈ B1 ∪ B2, p) * (∏ p ∈ B3, p) := h2
      _ ≤ ((∏ p ∈ B1, p) * (∏ p ∈ B2, p)) * (∏ p ∈ B3, p) := Nat.mul_le_mul_right _ h3
      _ ≤ 4 ^ (7 * m) := hpow_eq ▸ hmul
      _ ≤ 4 ^ (2 * N) := hpow_le
  have hprod_lb : 4 ^ (20 * C * P.card) ≤ ∏ p ∈ P, p := by
    rw [pow_mul]
    calc
      (4 ^ (20 * C)) ^ P.card = ∏ _p ∈ P, 4 ^ (20 * C) := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ P, p := Finset.prod_le_prod' fun p hp => by
        have hp4 := (Finset.mem_filter.mp hp).2.2
        omega
  have hexp_le : 20 * C * P.card ≤ 2 * N :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 4)).mp (hprod_lb.trans hprod_ub)
  -- Each p ∈ P has at most 4 positive multiples in range (N + 9)
  let Bad := (Finset.range (N + 9)).filter (fun t => ∃ p : ℕ, p.Prime ∧ N < 4 * p ∧ p ∣ t)
  have hBad_sub : Bad ⊆ insert 0 (P.biUnion (fun p => (Finset.Icc 1 4).image (fun k => k * p))) := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨ht_lt, p, hp_pr, hp4, hp_dvd⟩
    rw [Finset.mem_range] at ht_lt
    by_cases ht0 : t = 0
    · exact Finset.mem_insert.mpr (Or.inl ht0)
    · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨p, ?_, ?_⟩))
      · have hp_le_t : p ≤ t := Nat.le_of_dvd (by omega) hp_dvd
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp_pr, hp4⟩
      · obtain ⟨k, hk⟩ := hp_dvd
        have hk1 : 1 ≤ k := by
          by_contra hk0; have : k = 0 := by omega
          rw [this, mul_zero] at hk; exact ht0 hk
        have hk4 : k ≤ 4 := by
          by_contra hk5
          have h5 : 5 * p ≤ t := by
            have hle : 5 * p ≤ k * p := Nat.mul_le_mul_right p (by omega)
            rw [mul_comm k p, ← hk] at hle
            exact hle
          omega
        exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk4⟩, by rw [hk, mul_comm]⟩
  have hBad_card : Bad.card ≤ 1 + 4 * P.card := by
    have h1 := Finset.card_le_card hBad_sub
    have h2 := Finset.card_insert_le 0 (P.biUnion (fun p => (Finset.Icc 1 4).image (fun k => k * p)))
    have h3 : (P.biUnion (fun p => (Finset.Icc 1 4).image (fun k => k * p))).card ≤ 4 * P.card := by
      calc
        (P.biUnion (fun p => (Finset.Icc 1 4).image (fun k => k * p))).card
            ≤ ∑ p ∈ P, ((Finset.Icc 1 4).image (fun k => k * p)).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ P, 4 := Finset.sum_le_sum fun _ _ =>
          Finset.card_image_le.trans (by rw [Nat.card_Icc])
        _ = 4 * P.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hC_small : 10 * C ≤ N := by
    have h1 : 20 * C < 2 ^ (20 * C) := Nat.lt_two_pow_self
    have h2 : 2 ^ (20 * C) ≤ 4 ^ (20 * C) := Nat.pow_le_pow_left (by decide) _
    omega
  have hmul_bad : C * Bad.card ≤ C + 4 * (C * P.card) := by
    have := Nat.mul_le_mul_left C hBad_card
    calc
      C * Bad.card ≤ C * (1 + 4 * P.card) := this
      _ = C + 4 * (C * P.card) := by ring
  have h10 : 10 * (C * P.card) ≤ N := by
    have : 20 * (C * P.card) = 20 * C * P.card := by ring
    omega
  change C * Bad.card ≤ N
  omega

end OMA.Proof_Erdos396_Up85372_H2

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R3.H2 :=
  OMA.Proof_Erdos396_Up85372_H2.solution_aux
