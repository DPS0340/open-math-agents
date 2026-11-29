import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R1_H2_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H1.R1.H2.R2.H1

Credit: @DPS0340
-/

namespace W38P_Erdos1052_R2H1R1H2R2H1R1H1R1H2R2H1

open scoped BigOperators

private lemma sum_all_unitary (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  have hset : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      rcases (Nat.le_of_dvd hn hd).lt_or_eq with h | h
      · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, h⟩, hd, hc⟩
      · left; exact h
    · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
      · refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
        rw [Nat.div_self hn]; exact Nat.coprime_one_right _
      · exact ⟨⟨hd, hn.ne'⟩, hc⟩
  rw [hset, Finset.sum_insert, add_comm]
  simp [Erdos1052.properUnitaryDivisors]

private lemma prod_ne_zero (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero

private lemma sub_mem (n : ℕ) (hn : 0 < n) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  have hn' : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
      * (∏ p ∈ T, p ^ n.factorization p) = n := by
    rw [Finset.prod_sdiff hT]
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hd0 : 0 < ∏ p ∈ T, p ^ n.factorization p :=
    Nat.pos_of_ne_zero (prod_ne_zero n T hT)
  have hdiv : n / (∏ p ∈ T, p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p :=
    Nat.div_eq_of_eq_mul_left hd0 hn'.symm
  simp only [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨Dvd.intro_left _ hn', hn.ne'⟩, ?_⟩
  rw [hdiv]
  apply Nat.Coprime.prod_left; intro p hp
  apply Nat.Coprime.prod_right; intro q hq
  rw [Finset.mem_sdiff] at hq
  apply Nat.Coprime.pow
  rw [Nat.coprime_primes (Nat.mem_primeFactors.1 (hT hp)).1 (Nat.mem_primeFactors.1 hq.1).1]
  rintro rfl; exact hq.2 hp

private lemma pf_prod (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p).primeFactors = T := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, -⟩
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
    have hqP := (Nat.mem_primeFactors.1 (hT hq)).1
    rw [(Nat.prime_dvd_prime_iff_eq hp hqP).1 (hp.dvd_of_dvd_pow hpq)]
    exact hq
  · intro hp
    have hpP := Nat.mem_primeFactors.1 (hT hp)
    have hne : n.factorization p ≠ 0 :=
      (Nat.Prime.factorization_pos_of_dvd hpP.1 hpP.2.2 hpP.2.1).ne'
    refine ⟨hpP.1, ?_, prod_ne_zero n T hT⟩
    exact dvd_trans (dvd_pow_self p hne) (Finset.dvd_prod_of_mem _ hp)

private lemma right_inv (n : ℕ) (hn : 0 < n) (d : ℕ)
    (hd : d ∈ n.divisors.filter (fun d => d.Coprime (n / d))) :
    ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hd, -⟩, hc⟩ := hd
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' hd
  have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_ne_zero hd0)).ne'
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.mem_primeFactors.1 hp
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  have hz : (n / d).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.dvd_gcd hp'.2.1 h
    rw [Nat.Coprime.gcd_eq_one hc] at this
    exact hp'.1.not_dvd_one this
  have h2 : n.factorization p = d.factorization p := by
    conv_lhs => rw [hnd]
    rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hz, add_zero]
  rw [h2]

private lemma sum_eq_euler (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  symm
  apply Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
  · intro T hT; exact sub_mem n hn T (Finset.mem_powerset.1 hT)
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    exact Finset.mem_powerset.2 (Nat.primeFactors_mono hd.1.1 hn.ne')
  · intro T hT; exact pf_prod n T (Finset.mem_powerset.1 hT)
  · intro d hd; exact right_inv n hn d hd
  · intro T _; rfl

private lemma upn_euler_prod (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← sum_eq_euler n hn.2, sum_all_unitary n hn.2, hn.1]; ring


private lemma upn_v2_erase2 (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ∣ n ∧ n.factorization 2 + 1 = ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
  have hn_pos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hn_pos.ne'
  have hprod := upn_euler_prod n hn
  have h2dvd : 2 ∣ n := by
    by_contra hnot2
    have hodd : ∀ p ∈ n.primeFactors, p % 2 = 1 := fun p hp => by
      rcases (Nat.prime_of_mem_primeFactors hp).eq_two_or_odd with rfl | h
      · exact absurd (Nat.dvd_of_mem_primeFactors hp) hnot2
      · exact h
    have hn_gt1 : 1 < n := by
      by_contra hle; have hn1 : n = 1 := by omega
      subst hn1; simp at hprod
    obtain ⟨p, hp⟩ := Nat.exists_prime_and_dvd hn_gt1.ne'
    have hpmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp.1, hp.2, hn0⟩
    by_cases hcard : n.primeFactors.card = 1
    · obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard
      have hr_full : r ^ n.factorization r = n := by
        have := (Nat.prod_primeFactors_pow_factorization hn0).symm
        rwa [hr, Finset.prod_singleton] at this
      rw [hr, Finset.prod_singleton, hr_full] at hprod; omega
    · have hgt1 : 1 < n.primeFactors.card := by
        have : 0 < n.primeFactors.card := Finset.card_pos.mpr ⟨p, hpmem⟩; omega
      obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp hgt1
      have h1 : 2 ∣ 1 + q₁ ^ n.factorization q₁ := by
        have : q₁ ^ n.factorization q₁ % 2 = 1 := by rw [Nat.pow_mod, hodd q₁ hq₁, one_pow]; norm_num
        omega
      have h2 : 2 ∣ 1 + q₂ ^ n.factorization q₂ := by
        have : q₂ ^ n.factorization q₂ % 2 = 1 := by rw [Nat.pow_mod, hodd q₂ hq₂, one_pow]; norm_num
        omega
      have hd4 : 4 ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
        rw [← Finset.mul_prod_erase n.primeFactors _ hq₁,
            ← Finset.mul_prod_erase (n.primeFactors.erase q₁) _ (Finset.mem_erase.mpr ⟨hne.symm, hq₂⟩),
            ← mul_assoc]
        exact dvd_mul_of_dvd_left (mul_dvd_mul h1 h2) _
      rw [hprod] at hd4
      have : n % 2 = 0 := by omega
      exact hnot2 (Nat.dvd_of_mod_eq_zero this)
  refine ⟨h2dvd, ?_⟩
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hfac_ge1 : 1 ≤ n.factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization hn0).mp h2dvd
  have hne : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by positivity
  have h1 := congrArg (fun m => m.factorization 2) hprod
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0, Finsupp.coe_add, Pi.add_apply,
      Nat.prime_two.factorization_self, add_comm 1] at h1
  rw [← Finset.add_sum_erase n.primeFactors (fun p => (1 + p ^ n.factorization p).factorization 2) h2mem] at h1
  have h2odd : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    refine Nat.factorization_eq_zero_of_not_dvd ?_
    have : 2 ^ n.factorization 2 % 2 = 0 :=
      Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
    omega
  rw [h2odd, zero_add] at h1
  exact h1.symm


theorem sol : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R1_H2_R2.H1 := by
  intro n hn S R T hScard
  have hn0 : n ≠ 0 := hn.2.ne'
  obtain ⟨_, hv2⟩ := upn_v2_erase2 n hn
  have hSR_disj : Disjoint S R := by
    rw [Finset.disjoint_left]
    intro p hpS hpR
    exact (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have hSR_union : S ∪ R = n.primeFactors.erase 2 := by
    ext p
    simp only [S, R, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    tauto
  have hSR_le : S.card + R.card ≤ n.factorization 2 + 1 := by
    rw [← Finset.card_union_of_disjoint hSR_disj, hSR_union, hv2]
    calc (n.primeFactors.erase 2).card = ∑ _p ∈ n.primeFactors.erase 2, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 :=
        Finset.sum_le_sum fun p hp => by
          obtain ⟨hp2, hp_pf⟩ := Finset.mem_erase.mp hp
          have hpo : p % 2 = 1 := (Nat.prime_of_mem_primeFactors hp_pf).eq_two_or_odd.resolve_left hp2
          have hpow : p ^ n.factorization p % 2 = 1 := by rw [Nat.pow_mod, hpo, one_pow]; norm_num
          exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp (by omega)
  have hfac2_ge3 : 3 ≤ n.factorization 2 := by omega
  have hT_sub : T ⊆ n.primeFactors := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hT0 : ∏ q ∈ T, q ^ n.factorization q ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hT_sub hq)).ne_zero
  have hS10 : ∏ p ∈ S, (p + 1) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hdvd : (∏ q ∈ T, q ^ n.factorization q) ∣ (∏ p ∈ S, (p + 1)) := by
    rw [← Nat.factorization_le_iff_dvd hT0 hS10]
    intro r
    rw [Nat.factorization_prod (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hT_sub hq)).ne_zero),
        Finsupp.finsetSum_apply,
        Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply]
    have hT_sum : ∑ q ∈ T, (q ^ n.factorization q).factorization r = if r ∈ T then n.factorization r else 0 := by
      have h1 : ∑ q ∈ T, (q ^ n.factorization q).factorization r =
          ∑ q ∈ T, (if q = r then n.factorization q else 0) :=
        Finset.sum_congr rfl fun q hq => by
          rw [(Nat.prime_of_mem_primeFactors (hT_sub hq)).factorization_pow, Finsupp.single_apply]
      rw [h1, Finset.sum_ite_eq']
    rw [hT_sum]
    split_ifs with hrT
    · obtain ⟨p, hpS, h2r, _⟩ := (Finset.mem_filter.mp hrT).2.2.2.2
      have hrp : r.Prime := Nat.prime_of_mem_primeFactors (hT_sub hrT)
      have hle_p : n.factorization r ≤ (p + 1).factorization r :=
        (hrp.pow_dvd_iff_le_factorization (by positivity)).mp (dvd_trans (dvd_mul_left _ 2) h2r)
      exact hle_p.trans (Finset.single_le_sum (f := fun i => (i + 1).factorization r) (fun _ _ => Nat.zero_le _) hpS)
    · exact Nat.zero_le _
  have h25 : 25 ^ T.card ≤ ∏ p ∈ S, (p + 1) := by
    have h1 : 25 ^ T.card ≤ ∏ q ∈ T, q ^ n.factorization q := by
      calc 25 ^ T.card = ∏ _q ∈ T, 25 := by simp
        _ ≤ ∏ q ∈ T, q ^ n.factorization q := Finset.prod_le_prod' fun q hq => by
          have hq5 := (Finset.mem_filter.mp hq).2.1
          have hqe := (Finset.mem_filter.mp hq).2.2.1
          calc 25 = 5 ^ 2 := by norm_num
            _ ≤ q ^ 2 := Nat.pow_le_pow_left hq5 2
            _ ≤ q ^ n.factorization q := Nat.pow_le_pow_right (by omega) hqe
    exact h1.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hS10) hdvd)
  exact ⟨⟨hSR_le, hfac2_ge3⟩, hdvd, h25⟩

end W38P_Erdos1052_R2H1R1H2R2H1R1H1R1H2R2H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R1_H2_R2.H1 :=
  W38P_Erdos1052_R2H1R1H2R2H1R1H1R1H2R2H1.sol
