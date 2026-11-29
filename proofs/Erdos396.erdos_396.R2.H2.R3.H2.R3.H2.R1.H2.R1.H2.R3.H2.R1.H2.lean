import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R3_H2_R1

/-!
Proof of `Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R1.H2.R1.H2.R3.H2.R1.H2`:
Elementary pure-`ℕ` Chebyshev dyadic proof of `π(X) = o(X)`:
for every `j ≥ 2`, `∏_{2^j ≤ p < 2^(j+1)} p ∣ (2 * 2^j).choose (2^j) ≤ 2^(2 * 2^j)` gives
`j * π([2^j, 2^(j+1))) ≤ 2 * 2^j`. Taking `J = max 2 (8 * A)` and `X₀ = 4 * A * 2^J`,
summing over `j ∈ Icc J (Nat.log 2 X)` bounds `A * π(X) ≤ X`.
-/

namespace OMA.Proof_Erdos396_Up80083_H2

open Finset

private lemma prod_distinct_primes_dvd {P : Finset ℕ} {M : ℕ}
    (hpr : ∀ p ∈ P, p.Prime) (hdvd : ∀ p ∈ P, p ∣ M) : (∏ p ∈ P, p) ∣ M := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    rw [prod_insert hps]
    have hp_pr : p.Prime := hpr p (mem_insert_self p s)
    have hs_dvd : (∏ q ∈ s, q) ∣ M :=
      ih (fun q hq => hpr q (mem_insert_of_mem hq)) (fun q hq => hdvd q (mem_insert_of_mem hq))
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_pr : q.Prime := hpr q (mem_insert_of_mem hq)
      have hne : p ≠ q := fun h => hps (h ▸ hq)
      exact (Nat.coprime_primes hp_pr hq_pr).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (mem_insert_self p s)) hs_dvd

private lemma dyadic_prime_count_le (j : ℕ) (hj : 2 ≤ j) :
    j * ((Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card ≤ 2 * 2 ^ j := by
  let m := 2 ^ j
  let P := (Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime
  have h2m : 2 ^ (j + 1) = 2 * m := by dsimp only [m]; rw [pow_succ']
  have hm_not_prime : ¬ m.Prime := by
    intro hmp
    have h2dvd : 2 ∣ m := dvd_pow_self 2 (by omega)
    have h2eq : 2 = m := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hmp).mp h2dvd
    have h4le : 4 ≤ m := by
      dsimp only [m]
      have : 2 ^ 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
      omega
    omega
  have hdvd_cb : ∀ p ∈ P, p ∣ (2 * m).choose m := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpI, hp_pr⟩
    rcases mem_Ico.mp hpI with ⟨hlo, hhi⟩
    have hgt : m < p := lt_of_le_of_ne hlo (fun h => hm_not_prime (h ▸ hp_pr))
    have hle2m : p ≤ 2 * m := by omega
    have hfac := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rw [show 2 * m - m = m by omega] at hfac
    have hp_2m : p ∣ (2 * m).factorial := hp_pr.dvd_factorial.mpr hle2m
    rw [← hfac] at hp_2m
    have hp_not_m : ¬ p ∣ m.factorial := by rw [hp_pr.dvd_factorial]; omega
    rcases hp_pr.dvd_mul.mp hp_2m with h1 | h2
    · rcases hp_pr.dvd_mul.mp h1 with hcb | hm'
      · exact hcb
      · exact absurd hm' hp_not_m
    · exact absurd h2 hp_not_m
  have hprod_dvd : (∏ p ∈ P, p) ∣ (2 * m).choose m :=
    prod_distinct_primes_dvd (fun p hp => (mem_filter.mp hp).2) hdvd_cb
  have hcb_pos : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
  have hcb_le : (2 * m).choose m ≤ 2 ^ (2 * m) := by
    have hsum := Nat.sum_range_choose (2 * m)
    have hmem : m ∈ range (2 * m + 1) := mem_range.mpr (by omega)
    calc (2 * m).choose m ≤ ∑ k ∈ range (2 * m + 1), (2 * m).choose k :=
          single_le_sum (f := fun k => (2 * m).choose k) (fun _ _ => Nat.zero_le _) hmem
      _ = 2 ^ (2 * m) := hsum
  have hprod_le : ∏ p ∈ P, p ≤ 2 ^ (2 * m) :=
    le_trans (Nat.le_of_dvd hcb_pos hprod_dvd) hcb_le
  have hprod_ge : 2 ^ (j * P.card) ≤ ∏ p ∈ P, p := by
    calc 2 ^ (j * P.card) = (2 ^ j) ^ P.card := by rw [pow_mul]
      _ = ∏ _p ∈ P, 2 ^ j := by rw [prod_const]
      _ ≤ ∏ p ∈ P, p := prod_le_prod' fun p hp => (mem_Ico.mp (mem_filter.mp hp).1).1
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (le_trans hprod_ge hprod_le)

private lemma sum_two_pow_range (n : ℕ) : ∑ j ∈ range n, 2 ^ j + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    omega

theorem solution_aux :
    OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R3_H2_R1.H2 := by
  intro A hA
  let J := max 2 (8 * A)
  have hJ2 : 2 ≤ J := le_max_left _ _
  have hJ8A : 8 * A ≤ J := le_max_right _ _
  refine ⟨4 * A * 2 ^ J, fun X hX => ?_⟩
  let Pr := (range X).filter Nat.Prime
  let PrSmall := Pr.filter (fun p => p < 2 ^ J)
  let PrBig := Pr.filter (fun p => 2 ^ J ≤ p)
  have hsplit : Pr.card ≤ PrSmall.card + PrBig.card := by
    have hsub : Pr ⊆ PrSmall ∪ PrBig := by
      intro p hp
      by_cases h : p < 2 ^ J
      · exact mem_union_left _ (mem_filter.mpr ⟨hp, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hp, by omega⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hsmall_le : PrSmall.card ≤ 2 ^ J := by
    have hsub : PrSmall ⊆ range (2 ^ J) := fun p hp => mem_range.mpr (mem_filter.mp hp).2
    simpa using card_le_card hsub
  have hsmall_bound : 2 * A * PrSmall.card ≤ X := by
    have h1 : 2 * A * PrSmall.card ≤ 2 * A * 2 ^ J := Nat.mul_le_mul_left (2 * A) hsmall_le
    nlinarith
  let K := Nat.log 2 X
  have hX_ne : X ≠ 0 := by
    have : 0 < 2 ^ J := by positivity
    nlinarith
  have h2K_le : 2 ^ K ≤ X := Nat.pow_log_le_self 2 hX_ne
  have h2K_gt : X < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) X
  have hbig_sub : PrBig ⊆ (Icc J K).biUnion (fun j => (Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpPr, hp_ge⟩
    rcases mem_filter.mp hpPr with ⟨hpX, hp_pr⟩
    have hp_ltX : p < X := mem_range.mp hpX
    let j := Nat.log 2 p
    have h2j_le : 2 ^ j ≤ p := Nat.pow_log_le_self 2 hp_pr.ne_zero
    have h2j_gt : p < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
    have hj_lo : J ≤ j := Nat.le_log_of_pow_le (by norm_num) hp_ge
    have hj_hi : j ≤ K := Nat.log_mono_right (le_of_lt hp_ltX)
    exact mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj_lo, hj_hi⟩,
      mem_filter.mpr ⟨mem_Ico.mpr ⟨h2j_le, h2j_gt⟩, hp_pr⟩⟩
  have hbig_card : PrBig.card ≤ ∑ j ∈ Icc J K, ((Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card :=
    (card_le_card hbig_sub).trans card_biUnion_le
  have hbig_bound : 2 * A * PrBig.card ≤ X := by
    have h4 : 4 * A * PrBig.card ≤ ∑ j ∈ Icc J K, 2 ^ j := by
      calc 4 * A * PrBig.card
          ≤ 4 * A * ∑ j ∈ Icc J K, ((Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card :=
            Nat.mul_le_mul_left _ hbig_card
        _ = ∑ j ∈ Icc J K, 4 * A * ((Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card := by
            rw [mul_sum]
        _ ≤ ∑ j ∈ Icc J K, 2 ^ j := by
            apply sum_le_sum; intro j hj
            have hjJ : J ≤ j := (mem_Icc.mp hj).1
            have hdy := dyadic_prime_count_le j (le_trans hJ2 hjJ)
            have h8 : 8 * A * ((Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card ≤ 2 * 2 ^ j :=
              le_trans (Nat.mul_le_mul_right _ (le_trans hJ8A hjJ)) hdy
            nlinarith
    have hsum_le : ∑ j ∈ Icc J K, 2 ^ j ≤ ∑ j ∈ range (K + 1), 2 ^ j :=
      sum_le_sum_of_subset fun j hj => mem_range.mpr (by have := (mem_Icc.mp hj).2; omega)
    have hgeom := sum_two_pow_range (K + 1)
    have h2K1 : 2 ^ (K + 1) = 2 * 2 ^ K := by rw [pow_succ']
    nlinarith
  have htot : 2 * A * Pr.card ≤ 2 * X := by
    calc 2 * A * Pr.card ≤ 2 * A * (PrSmall.card + PrBig.card) := Nat.mul_le_mul_left _ hsplit
      _ = 2 * A * PrSmall.card + 2 * A * PrBig.card := by ring
      _ ≤ X + X := Nat.add_le_add hsmall_bound hbig_bound
      _ = 2 * X := by ring
  nlinarith

end OMA.Proof_Erdos396_Up80083_H2

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R3_H2_R1.H2 :=
  OMA.Proof_Erdos396_Up80083_H2.solution_aux
