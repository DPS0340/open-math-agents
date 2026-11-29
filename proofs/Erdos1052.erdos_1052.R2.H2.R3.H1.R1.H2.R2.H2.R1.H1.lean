import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H2_R1
import Mathlib

-- Credit: @DPS0340

namespace OMA.Proof_Erdos1052_Up67241

open Finset
open scoped BigOperators Classical

private lemma exists_prime_mod3_eq_two :
    ∀ n : ℕ, n % 3 = 2 → ∃ s : ℕ, s.Prime ∧ s ∣ n ∧ s % 3 = 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hne0 : n ≠ 0 := by omega
    have hne1 : n ≠ 1 := by omega
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hne1
    have hpdvd : p ∣ n := Nat.minFac_dvd n
    by_cases hp2 : p % 3 = 2
    · exact ⟨p, hp, hpdvd, hp2⟩
    · have hp0 : p % 3 ≠ 0 := by
        intro h0
        have h3n : 3 ∣ n := (Nat.dvd_of_mod_eq_zero h0).trans hpdvd
        omega
      have hp1 : p % 3 = 1 := by omega
      let k := n / p
      have hpk : p * k = n := Nat.mul_div_cancel' hpdvd
      have hkn : k < n := Nat.div_lt_self (Nat.pos_of_ne_zero hne0) hp.one_lt
      have hk2 : k % 3 = 2 := by
        have hmod : (p * k) % 3 = 2 := by rw [hpk]; exact hn
        rw [Nat.mul_mod, hp1, one_mul, Nat.mod_mod] at hmod
        exact hmod
      obtain ⟨s, hs, hsk, hs2⟩ := ih k hkn hk2
      exact ⟨s, hs, hsk.trans (Nat.div_dvd_of_dvd hpdvd), hs2⟩

private lemma part2 :
    ∀ q r s : ℕ, q.Prime → r.Prime → s.Prime → 3 ≤ q → 3 ≤ r → r < s →
      r ∣ 1 + q → s ∣ 1 + q → 2 * r * (r + 2) ≤ 1 + q := by
  intro q r s hq hr hs hq3 hr3 hrs hrq hsq
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hr_odd : Odd r := hr.odd_of_ne_two (by omega)
  have hs_odd : Odd s := hs.odd_of_ne_two (by omega)
  have h2_dvd : 2 ∣ 1 + q := by
    obtain ⟨k, rfl⟩ := hq_odd
    exact ⟨k + 1, by omega⟩
  have hcop2r : Nat.Coprime 2 r := (Nat.prime_two.coprime_iff_not_dvd).mpr (fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp hd; omega)
  have hcop2s : Nat.Coprime 2 s := (Nat.prime_two.coprime_iff_not_dvd).mpr (fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hs).mp hd; omega)
  have hcoprs : Nat.Coprime r s := (hr.coprime_iff_not_dvd).mpr (fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq hr hs).mp hd; omega)
  have h2r_dvd : 2 * r ∣ 1 + q := hcop2r.mul_dvd_of_dvd_of_dvd h2_dvd hrq
  have h2rs_dvd : 2 * r * s ∣ 1 + q := (hcop2s.mul_left hcoprs).mul_dvd_of_dvd_of_dvd h2r_dvd hsq
  have hle : 2 * r * s ≤ 1 + q := Nat.le_of_dvd (by omega) h2rs_dvd
  have hr2s : r + 2 ≤ s := by
    obtain ⟨a, ha⟩ := hr_odd
    obtain ⟨b, hb⟩ := hs_odd
    omega
  nlinarith

private lemma part1 :
    ∀ (a c : ℕ) (S : Finset ℕ), Odd c →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
        (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) →
      (S.filter (fun q => 3 < q ∧
        ((1 + q).factorization 2 % 2 = 0 ∨
          ∃ w ∈ insert 3 (c.primeFactors.erase 2), w ∣ 1 + q))).card ≤
        2 * (c.factorization 3 + 1) + ∑ w ∈ c.primeFactors.erase 2, (c.factorization w + 1) := by
  intro a c S hc hS hEq
  have hc_ne0 : c ≠ 0 := by obtain ⟨k, rfl⟩ := hc; omega
  have h2a_ne0 : 2 ^ a ≠ 0 := by positivity
  have hprodS_ne0 : ∏ p ∈ S, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have hprodS1_ne0 : ∏ p ∈ S, (1 + p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  have hprodB1_ne0 : ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  have hrhs_ne0 : (2 * (2 ^ a * c)) * (∏ p ∈ S, p) ≠ 0 := by positivity
  -- Compute factorization of RHS at any odd prime w
  have hfac_rhs : ∀ w : ℕ, w.Prime → w ≠ 2 →
      ((2 * (2 ^ a * c)) * (∏ p ∈ S, p)).factorization w =
        c.factorization w + (if w ∈ S then 1 else 0) := by
    intro w hw hw2
    have hnot2 : ¬ w ∣ 2 := fun hd => hw2 ((Nat.prime_dvd_prime_iff_eq hw Nat.prime_two).mp hd)
    have hnot2a : ¬ w ∣ 2 ^ a := fun hd => hnot2 (hw.dvd_of_dvd_pow hd)
    rw [Nat.factorization_mul (by positivity) hprodS_ne0,
      Nat.factorization_mul (by decide) (by positivity),
      Nat.factorization_mul h2a_ne0 hc_ne0,
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnot2,
      Nat.factorization_eq_zero_of_not_dvd hnot2a,
      Nat.factorization_prod (fun p hp => (hS p hp).1.ne_zero),
      Finsupp.finsetSum_apply]
    have hsum : ∑ p ∈ S, p.factorization w = if w ∈ S then 1 else 0 := by
      by_cases hwS : w ∈ S
      · rw [if_pos hwS, Finset.sum_eq_single w]
        · exact hw.factorization_self
        · intro p hp hpw
          exact Nat.factorization_eq_zero_of_not_dvd fun hd =>
            hpw ((Nat.prime_dvd_prime_iff_eq hw (hS p hp).1).mp hd).symm
        · intro hns; exact absurd hwS hns
      · rw [if_neg hwS]
        apply Finset.sum_eq_zero
        intro p hp
        exact Nat.factorization_eq_zero_of_not_dvd fun hd =>
          hwS (((Nat.prime_dvd_prime_iff_eq hw (hS p hp).1).mp hd) ▸ hp)
    simp [hsum]
  -- Bound count of q ∈ S with w ∣ 1 + q by RHS.factorization w
  have hcnt_le : ∀ w : ℕ, w.Prime → w ≠ 2 →
      (S.filter (fun q => w ∣ 1 + q)).card ≤ c.factorization w + 1 := by
    intro w hw hw2
    have h1 : (S.filter (fun q => w ∣ 1 + q)).card ≤ ∑ q ∈ S, (1 + q).factorization w := by
      calc (S.filter (fun q => w ∣ 1 + q)).card
          = ∑ _q ∈ S.filter (fun q => w ∣ 1 + q), 1 := by simp
        _ ≤ ∑ q ∈ S.filter (fun q => w ∣ 1 + q), (1 + q).factorization w := by
            apply Finset.sum_le_sum
            intro q hq
            exact (hw.dvd_iff_one_le_factorization (by omega)).mp (Finset.mem_filter.mp hq).2
        _ ≤ ∑ q ∈ S, (1 + q).factorization w :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ S)
    have h2 : ∑ q ∈ S, (1 + q).factorization w ≤ ((2 * (2 ^ a * c)) * (∏ p ∈ S, p)).factorization w := by
      have hprod_fac : (∏ p ∈ S, (1 + p)).factorization w = ∑ q ∈ S, (1 + q).factorization w := by
        rw [Nat.factorization_prod (fun q _ => by omega), Finsupp.finsetSum_apply]
      rw [← hEq, Nat.factorization_mul hprodB1_ne0 hprodS1_ne0, Finsupp.add_apply, hprod_fac]
      omega
    have h3 := hfac_rhs w hw hw2
    split_ifs at h3 <;> omega
  -- Split target filter into A (q ≠ 2 ∧ 3 ∣ 1+q), B (∃ w ∈ c.primeFactors.erase 2, w ∣ 1+q), C (even v_2, neither A nor B)
  let A := S.filter (fun q => q ≠ 2 ∧ 3 ∣ 1 + q)
  let B := S.filter (fun q => ∃ w ∈ c.primeFactors.erase 2, w ∣ 1 + q)
  let C := S.filter (fun q => 3 < q ∧ (1 + q).factorization 2 % 2 = 0 ∧ ¬ 3 ∣ 1 + q ∧
    ∀ w ∈ c.primeFactors.erase 2, ¬ w ∣ 1 + q)
  have hsub : S.filter (fun q => 3 < q ∧
      ((1 + q).factorization 2 % 2 = 0 ∨
        ∃ w ∈ insert 3 (c.primeFactors.erase 2), w ∣ 1 + q)) ⊆ A ∪ (B ∪ C) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqS, hq3, hcond⟩
    simp only [Finset.mem_union, Finset.mem_filter, A, B, C]
    by_cases h3q : 3 ∣ 1 + q
    · exact Or.inl ⟨hqS, by omega, h3q⟩
    · by_cases hBq : ∃ w ∈ c.primeFactors.erase 2, w ∣ 1 + q
      · exact Or.inr (Or.inl ⟨hqS, hBq⟩)
      · push_neg at hBq
        rcases hcond with heven | ⟨w, hw, hwq⟩
        · exact Or.inr (Or.inr ⟨hqS, hq3, heven, h3q, hBq⟩)
        · rcases Finset.mem_insert.mp hw with rfl | hwc
          · exact absurd hwq h3q
          · exact absurd hwq (hBq w hwc)
  have hA_le : A.card ≤ c.factorization 3 + 1 := by
    have hsubA : A ⊆ S.filter (fun q => 3 ∣ 1 + q) := fun q hq => by
      rcases Finset.mem_filter.mp hq with ⟨hqS, _, h3q⟩
      exact Finset.mem_filter.mpr ⟨hqS, h3q⟩
    exact (Finset.card_le_card hsubA).trans (hcnt_le 3 Nat.prime_three (by decide))
  have hB_le : B.card ≤ ∑ w ∈ c.primeFactors.erase 2, (c.factorization w + 1) := by
    have hBsub : B ⊆ (c.primeFactors.erase 2).biUnion (fun w => S.filter (fun q => w ∣ 1 + q)) := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqS, w, hwc, hwq⟩
      exact Finset.mem_biUnion.mpr ⟨w, hwc, Finset.mem_filter.mpr ⟨hqS, hwq⟩⟩
    calc B.card
        ≤ ((c.primeFactors.erase 2).biUnion (fun w => S.filter (fun q => w ∣ 1 + q))).card :=
          Finset.card_le_card hBsub
      _ ≤ ∑ w ∈ c.primeFactors.erase 2, (S.filter (fun q => w ∣ 1 + q)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ w ∈ c.primeFactors.erase 2, (c.factorization w + 1) := by
          apply Finset.sum_le_sum
          intro w hw
          rcases Finset.mem_erase.mp hw with ⟨hw2, hwc⟩
          exact hcnt_le w (Nat.prime_of_mem_primeFactors hwc) hw2
  -- Show C.card ≤ A.card by injecting q ∈ C into s ∈ A with s ∣ 1 + q
  have hex_succ : ∀ q ∈ C, ∃ s ∈ A, s ∣ 1 + q := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqS, hq3, heven, hnot3, hnotB⟩
    have hqp : q.Prime := (hS q hqS).1
    have hq_mod3 : q % 3 = 1 := by
      have hne0 : q % 3 ≠ 0 := fun h0 => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp (Nat.dvd_of_mod_eq_zero h0)
        omega
      omega
    let v := (1 + q).factorization 2
    let m := ordCompl[2] (1 + q)
    have hdecomp : 2 ^ v * m = 1 + q := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
    have hv_even : ∃ k, v = 2 * k := ⟨v / 2, by omega⟩
    obtain ⟨k, hk⟩ := hv_even
    have h2v_mod3 : 2 ^ v % 3 = 1 := by
      rw [hk, pow_mul, Nat.pow_mod]
      norm_num
    have hm_mod3 : m % 3 = 2 := by
      have hmod : (2 ^ v * m) % 3 = 2 := by rw [hdecomp]; omega
      rw [Nat.mul_mod, h2v_mod3, one_mul, Nat.mod_mod] at hmod
      exact hmod
    obtain ⟨s, hsp, hsm, hs3⟩ := exists_prime_mod3_eq_two m hm_mod3
    have hm_odd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    have hsne2 : s ≠ 2 := fun h2 => hm_odd (h2 ▸ hsm)
    have hsne3 : s ≠ 3 := by omega
    have hsq : s ∣ 1 + q := hsm.trans ⟨2 ^ v, by rw [mul_comm, hdecomp]⟩
    have hs_not_c : ¬ s ∣ c := by
      intro hsc
      have hmem : s ∈ c.primeFactors.erase 2 :=
        Finset.mem_erase.mpr ⟨hsne2, Nat.mem_primeFactors.mpr ⟨hsp, hsc, hc_ne0⟩⟩
      exact hnotB s hmem hsq
    have hs_rhs : s ∣ (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by
      rw [← hEq]
      exact (hsq.trans (Finset.dvd_prod_of_mem (fun p => 1 + p) hqS)).trans (dvd_mul_left _ _)
    have hs_not_2ac : ¬ s ∣ 2 * (2 ^ a * c) := by
      intro h
      rcases (Nat.Prime.dvd_mul hsp).mp h with h2 | h2ac
      · exact hsne2 ((Nat.prime_dvd_prime_iff_eq hsp Nat.prime_two).mp h2)
      · rcases (Nat.Prime.dvd_mul hsp).mp h2ac with h2a | hc'
        · exact hsne2 ((Nat.prime_dvd_prime_iff_eq hsp Nat.prime_two).mp (hsp.dvd_of_dvd_pow h2a))
        · exact hs_not_c hc'
    have hs_prod : s ∣ ∏ p ∈ S, p :=
      ((Nat.Prime.dvd_mul hsp).mp hs_rhs).resolve_left hs_not_2ac
    obtain ⟨p, hpS, hsp_dvd⟩ := (hsp.prime.dvd_finsetProd_iff (fun p => p)).mp hs_prod
    have hsS : s ∈ S := ((Nat.prime_dvd_prime_iff_eq hsp (hS p hpS).1).mp hsp_dvd) ▸ hpS
    exact ⟨s, Finset.mem_filter.mpr ⟨hsS, hsne2, by omega⟩, hsq⟩
  let f : ℕ → ℕ := fun q => if h : q ∈ C then Classical.choose (hex_succ q h) else 0
  have hf_mem : ∀ q ∈ C, f q ∈ A := fun q hq => by
    simp only [f, dif_pos hq]; exact (Classical.choose_spec (hex_succ q hq)).1
  have hf_dvd : ∀ q ∈ C, f q ∣ 1 + q := fun q hq => by
    simp only [f, dif_pos hq]; exact (Classical.choose_spec (hex_succ q hq)).2
  have hf_inj : Set.InjOn f (C : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ hfeq
    by_contra hne
    let s := f q₁
    have hsA : s ∈ A := hf_mem q₁ hq₁
    have hsS : s ∈ S := (Finset.mem_filter.mp hsA).1
    have hsp : s.Prime := (hS s hsS).1
    have hsne2 : s ≠ 2 := (Finset.mem_filter.mp hsA).2.1
    have hd1 : s ∣ 1 + q₁ := hf_dvd q₁ hq₁
    have hd2 : s ∣ 1 + q₂ := by simpa only [s, hfeq] using hf_dvd q₂ hq₂
    have hq₁S : q₁ ∈ S := (Finset.mem_filter.mp hq₁).1
    have hq₂S : q₂ ∈ S := (Finset.mem_filter.mp hq₂).1
    have hq₂_er : q₂ ∈ S.erase q₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, hq₂S⟩
    have hprod_eq : ∏ p ∈ S, (1 + p) = (1 + q₁) * ((1 + q₂) * ∏ p ∈ (S.erase q₁).erase q₂, (1 + p)) := by
      rw [← Finset.mul_prod_erase S (fun p => 1 + p) hq₁S]
      congr 1
      rw [← Finset.mul_prod_erase (S.erase q₁) (fun p => 1 + p) hq₂_er]
    have hs2_rhs : s ^ 2 ∣ (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by
      rw [← hEq, sq]
      have hs2_prod : s * s ∣ ∏ p ∈ S, (1 + p) := by
        rw [hprod_eq, ← mul_assoc]
        exact (mul_dvd_mul hd1 hd2).trans (dvd_mul_right _ _)
      exact hs2_prod.trans (dvd_mul_left _ _)
    have h2le : 2 ≤ ((2 * (2 ^ a * c)) * (∏ p ∈ S, p)).factorization s :=
      (hsp.pow_dvd_iff_le_factorization hrhs_ne0).mp hs2_rhs
    have hs_not_c : ¬ s ∣ c := fun hsc => (hS s hsS).2 (hsc.trans (dvd_mul_left c (2 ^ a)))
    have hfac1 : ((2 * (2 ^ a * c)) * (∏ p ∈ S, p)).factorization s = 1 := by
      rw [hfac_rhs s hsp hsne2, Nat.factorization_eq_zero_of_not_dvd hs_not_c, if_pos hsS]
    omega
  have hC_le : C.card ≤ A.card := Finset.card_le_card_of_injOn f hf_mem hf_inj
  have hu1 : (A ∪ (B ∪ C)).card ≤ A.card + (B ∪ C).card := Finset.card_union_le A (B ∪ C)
  have hu2 : (B ∪ C).card ≤ B.card + C.card := Finset.card_union_le B C
  have hle0 := Finset.card_le_card hsub
  omega

theorem solution_aux :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H2_R1.H1 :=
  ⟨part1, part2⟩

end OMA.Proof_Erdos1052_Up67241

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H2_R1.H1 :=
  OMA.Proof_Erdos1052_Up67241.solution_aux
