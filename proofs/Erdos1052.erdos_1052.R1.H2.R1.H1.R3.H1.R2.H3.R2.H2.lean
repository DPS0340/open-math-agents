import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2_H3_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R2.H3.R2.H2

Credit: @DPS0340
-/

namespace W24P_Erdos1052_R1H2R1H1R3H1R2H3R2H2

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

theorem sol : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2_H3_R2.H2 := by
  intro n hn S hS P a ha1
  have hn_pos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hn_pos.ne'
  have ha_eq : a = n.factorization 2 := by
    dsimp only [a]; exact (Nat.factorization_def n Nat.prime_two).symm
  have h2mem : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨Nat.prime_two, ?_, hn0⟩
    exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hn0).mpr (by omega)
  have hprod_eq : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← sum_eq_euler n hn_pos, sum_all_unitary n hn_pos, hn.1]; ring
  have hseed_dvd_2n : 2 ^ a + 1 ∣ 2 * n := by
    have h1 := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
    rw [hprod_eq, ← ha_eq, add_comm] at h1
    exact h1
  have hcop : Nat.Coprime (2 ^ a + 1) (2 ^ (a + 1)) := by
    refine Nat.Coprime.pow_right (a + 1) ?_
    rw [Nat.coprime_two_right]
    exact Nat.odd_iff.mpr (by have : 2 ^ a % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega)); omega)
  have hdiv_eq : 2 * n = 2 ^ (a + 1) * (n / 2 ^ a) := by
    have h2a_dvd : 2 ^ a ∣ n := by rw [ha_eq]; exact Nat.ordProj_dvd n 2
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel' h2a_dvd]
  have hseed_dvd : 2 ^ a + 1 ∣ n / 2 ^ a := by
    rw [hdiv_eq] at hseed_dvd_2n
    exact hcop.dvd_of_dvd_mul_left hseed_dvd_2n
  have hdisj_SP : Disjoint S P := by
    rw [Finset.disjoint_left]
    intro p hpS hpP
    obtain ⟨hp_prime, _, hp2d⟩ := (hS p).mp hpS
    have hfac1 : n.factorization p = 1 := (Finset.mem_filter.mp hpP).2.2
    have hge2 : 2 ≤ n.factorization p :=
      (Nat.Prime.pow_dvd_iff_le_factorization hp_prime hn0).mp hp2d
    omega
  have hunion_SP : n.primeFactors.erase 2 = S ∪ P := by
    ext p
    simp only [Finset.mem_erase, Nat.mem_primeFactors, Finset.mem_union, P, Finset.mem_filter, hS]
    constructor
    · rintro ⟨hp2, hp_prime, hpd, -⟩
      have hge1 : 1 ≤ n.factorization p :=
        (Nat.Prime.dvd_iff_one_le_factorization hp_prime hn0).mp hpd
      by_cases h1 : n.factorization p = 1
      · right; exact ⟨⟨hp_prime, hpd, hn0⟩, hp2, h1⟩
      · left
        exact ⟨hp_prime, hp2, (Nat.Prime.pow_dvd_iff_le_factorization hp_prime hn0).mpr (by omega)⟩
    · rintro (⟨hp_prime, hp2, hp2d⟩ | ⟨⟨hp_prime, hpd, -⟩, hp2, -⟩)
      · exact ⟨hp2, hp_prime, dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hp2d, hn0⟩
      · exact ⟨hp2, hp_prime, hpd, hn0⟩
  have hfac_n : 2 ^ a * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p = n := by
    have hfull : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
      (Nat.prod_primeFactors_pow_factorization hn0).symm
    rw [← Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem, ← ha_eq] at hfull
    exact hfull
  have hodd_prod : (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) = n / 2 ^ a := by
    have h2a_pos : 0 < 2 ^ a := by positivity
    have heq1 : ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p = n / 2 ^ a := by
      have := congrArg (· / 2 ^ a) hfac_n
      rwa [Nat.mul_div_cancel_left _ h2a_pos] at this
    rw [← heq1, hunion_SP, Finset.prod_union hdisj_SP]
    congr 1
    exact Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  refine ⟨hseed_dvd, hodd_prod, ?_⟩
  intro p hp
  have hdiv_ne : n / 2 ^ a ≠ 0 := by
    intro hz
    have h2a_dvd : 2 ^ a ∣ n := by rw [ha_eq]; exact Nat.ordProj_dvd n 2
    have := Nat.mul_div_cancel' h2a_dvd
    rw [hz, mul_zero] at this
    exact hn0 this.symm
  have hp_div : p ∈ (n / 2 ^ a).primeFactors := Nat.primeFactors_mono hseed_dvd hdiv_ne hp
  rw [← hunion_SP]
  refine Finset.mem_erase.mpr ⟨?_, Nat.primeFactors_mono (Nat.div_dvd_of_dvd (by rw [ha_eq]; exact Nat.ordProj_dvd n 2)) hn0 hp_div⟩
  intro hp2; subst hp2
  have h2d : 2 ∣ 2 ^ a + 1 := Nat.dvd_of_mem_primeFactors hp
  have : 2 ^ a % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
  omega

end W24P_Erdos1052_R1H2R1H1R3H1R2H3R2H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2_H3_R2.H2 :=
  W24P_Erdos1052_R1H2R1H1R3H1R2H3R2H2.sol
