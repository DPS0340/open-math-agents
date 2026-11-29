import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3

Credit: @DPS0340
-/

namespace W81P_Erdos1052_R2H1R1H1R1H2R1H1R1H2R1H3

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


private lemma upn_basic : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < n ∧ 1 ≤ padicValNat 2 n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  intro n hn
  have hn_pos : 0 < n := hn.2
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    have h1 := sum_all_unitary n hn_pos
    have h2 := sum_eq_euler n hn_pos
    have h3 : ∑ i ∈ Erdos1052.properUnitaryDivisors n, i = n := hn.1
    omega
  have h2dvd : 2 ∣ n := by
    by_contra hndvd
    rcases lt_trichotomy n.primeFactors.card 1 with h0 | h1 | hgt1
    · have hem : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hem, Finset.prod_empty] at hprod
      omega
    · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h1
      have hq_mem : q ∈ n.primeFactors := by rw [hq]; exact Finset.mem_singleton_self q
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have hfac_n : n = q ^ n.factorization q := by
        have hf := Nat.factorization_prod_pow_eq_self hn_pos.ne'
        rw [Finsupp.prod, Nat.support_factorization, hq, Finset.prod_singleton] at hf
        exact hf.symm
      rw [hq, Finset.prod_singleton] at hprod
      have hqe1 : q ^ n.factorization q = 1 := by omega
      have hn1 : n = 1 := hfac_n.trans hqe1
      rw [hn1] at hq_mem
      exact (Finset.notMem_empty q) (by simpa using hq_mem)
    · obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp hgt1
      have hodd : ∀ q ∈ n.primeFactors, 2 ∣ 1 + q ^ n.factorization q := by
        intro q hq
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hq2 : q ≠ 2 := fun h => hndvd (h ▸ Nat.dvd_of_mem_primeFactors hq)
        have hqo : q % 2 = 1 := hqp.eq_two_or_odd.resolve_left hq2
        have : q ^ n.factorization q % 2 = 1 := by rw [Nat.pow_mod, hqo, one_pow]; norm_num
        omega
      have hsub : ({q₁, q₂} : Finset ℕ) ⊆ n.primeFactors := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hdvd_prod : (∏ p ∈ ({q₁, q₂} : Finset ℕ), (1 + p ^ n.factorization p)) ∣
          ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
        Finset.prod_dvd_prod_of_subset _ _ _ hsub
      rw [Finset.prod_pair hne, hprod] at hdvd_prod
      have h4dvd : 2 * 2 ∣ (1 + q₁ ^ n.factorization q₁) * (1 + q₂ ^ n.factorization q₂) :=
        mul_dvd_mul (hodd q₁ hq₁) (hodd q₂ hq₂)
      have h4n : 2 * 2 ∣ 2 * n := h4dvd.trans hdvd_prod
      exact hndvd ((Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp h4n)
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨hn_pos, one_le_padicValNat_of_dvd hn_pos.ne' h2dvd, hprod⟩

theorem sol : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  refine ⟨0, ?_⟩
  intro n hn
  repeat intro
  exfalso
  obtain ⟨hn_pos, ha1, hprod⟩ := upn_basic n hn
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  set a := n.factorization 2
  have h2dvd : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn_pos.ne').mpr (by omega)
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn_pos.ne'⟩
  have hsplit : (1 + 2 ^ a) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 * n := by
    rw [Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem, hprod]
  have hpow_dvd : 2 ^ a ∣ n := Nat.ordProj_dvd n 2
  have hcop : Nat.Coprime (2 ^ a + 1) (2 ^ (a + 1)) := by
    refine Nat.Coprime.pow_right _ ?_
    rw [Nat.coprime_two_right]
    obtain ⟨k, hk⟩ := dvd_pow_self 2 (by omega : a ≠ 0)
    exact ⟨k, by omega⟩
  have hseed : 2 ^ a + 1 ∣ n := by
    have heq : (2 ^ a + 1) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 ^ (a + 1) * (n / 2 ^ a) := by
      have hdiv := Nat.mul_div_cancel' hpow_dvd
      calc (2 ^ a + 1) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)
          = (1 + 2 ^ a) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by ring
        _ = 2 * n := hsplit
        _ = 2 * (2 ^ a * (n / 2 ^ a)) := by rw [hdiv]
        _ = 2 ^ (a + 1) * (n / 2 ^ a) := by rw [pow_succ]; ring
    exact (hcop.dvd_of_dvd_mul_left ⟨_, heq.symm⟩).trans (Nat.div_dvd_of_dvd hpow_dvd)

  have hbad : n.factorization 2 % 4 = 2 ∧ ¬ 5 ∣ n := by assumption
  obtain ⟨ha2, h5n⟩ := hbad
  have hmod : ∀ j : ℕ, 2 ^ (4 * j + 2) % 5 = 4 := fun j => by
    induction j with
    | zero => decide
    | succ j ih => rw [show 4 * (j + 1) + 2 = 4 * j + 2 + 4 by omega, pow_add, Nat.mul_mod, ih]; decide
  have hd5 : 5 ∣ 2 ^ a + 1 := by
    have := hmod (a / 4)
    rw [show 4 * (a / 4) + 2 = a by omega] at this; omega
  exact h5n (hd5.trans hseed)

end W81P_Erdos1052_R2H1R1H1R1H2R1H1R1H2R1H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 :=
  W81P_Erdos1052_R2H1R1H1R1H2R1H1R1H2R1H3.sol
