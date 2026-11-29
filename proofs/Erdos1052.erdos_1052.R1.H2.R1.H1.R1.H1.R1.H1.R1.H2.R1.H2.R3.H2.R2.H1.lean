import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H2.R2.H1

Credit: @DPS0340
-/

namespace W77P_Erdos1052_R1H2R1H1R1H1R1H1R1H2R1H2R3H2R2H1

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

theorem sol : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R2.H1 := by
  classical
  intro n hn
  obtain ⟨hn_pos, ha1, hprod⟩ := upn_basic n hn
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  set a := padicValNat 2 n
  have h2dvd : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn_pos.ne').mpr (by omega)
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn_pos.ne'⟩
  set S := n.primeFactors.erase 2
  have hScard_eq : S.card + 1 = n.primeFactors.card := Finset.card_erase_add_one h2mem
  have hsplit : (1 + 2 ^ a) * ∏ p ∈ S, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← hfac2, Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem, hprod]
  have hpow_dvd : 2 ^ a ∣ n := by rw [← hfac2]; exact Nat.ordProj_dvd n 2
  have hcop : Nat.Coprime (2 ^ a + 1) (2 ^ (a + 1)) := by
    refine Nat.Coprime.pow_right _ ?_
    rw [Nat.coprime_two_right]
    obtain ⟨k, hk⟩ := dvd_pow_self 2 (by omega : a ≠ 0)
    exact ⟨k, by omega⟩
  have hseed : 2 ^ a + 1 ∣ n / 2 ^ a := by
    have heq : (2 ^ a + 1) * ∏ p ∈ S, (1 + p ^ n.factorization p) = 2 ^ (a + 1) * (n / 2 ^ a) := by
      have hdiv := Nat.mul_div_cancel' hpow_dvd
      calc (2 ^ a + 1) * ∏ p ∈ S, (1 + p ^ n.factorization p)
          = (1 + 2 ^ a) * ∏ p ∈ S, (1 + p ^ n.factorization p) := by ring
        _ = 2 * n := hsplit
        _ = 2 * (2 ^ a * (n / 2 ^ a)) := by rw [hdiv]
        _ = 2 ^ (a + 1) * (n / 2 ^ a) := by rw [pow_succ]; ring
    exact hcop.dvd_of_dvd_mul_left ⟨_, heq.symm⟩
  have hS_prod : n = 2 ^ a * ∏ p ∈ S, p ^ n.factorization p := by
    have hf := Nat.factorization_prod_pow_eq_self hn_pos.ne'
    rw [Finsupp.prod, Nat.support_factorization, ← Finset.mul_prod_erase _ _ h2mem, hfac2] at hf
    exact hf.symm
  have hbal : (2 ^ a + 1) * ∏ p ∈ S, (1 + p ^ n.factorization p) = 2 ^ (a + 1) * ∏ p ∈ S, p ^ n.factorization p := by
    calc (2 ^ a + 1) * ∏ p ∈ S, (1 + p ^ n.factorization p)
        = (1 + 2 ^ a) * ∏ p ∈ S, (1 + p ^ n.factorization p) := by ring
      _ = 2 * n := hsplit
      _ = 2 * (2 ^ a * ∏ p ∈ S, p ^ n.factorization p) := congrArg (2 * ·) hS_prod
      _ = 2 ^ (a + 1) * ∏ p ∈ S, p ^ n.factorization p := by rw [pow_succ]; ring
  have hbalQ : (∏ p ∈ S, (1 + (((p ^ n.factorization p : ℕ) : ℚ))⁻¹)) = (2 ^ (a + 1) : ℚ) / (2 ^ a + 1 : ℚ) := by
    have hq_pos : ∀ p ∈ S, (0 : ℚ) < ((p ^ n.factorization p : ℕ) : ℚ) := fun p hp => by
      have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
      exact_mod_cast pow_pos hpp.pos (n.factorization p)
    have hprod_ne : (∏ p ∈ S, ((p ^ n.factorization p : ℕ) : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => (hq_pos p hp).ne'
    have hbalQ' : ((2 ^ a + 1 : ℚ)) * ∏ p ∈ S, (1 + ((p ^ n.factorization p : ℕ) : ℚ)) =
        (2 ^ (a + 1) : ℚ) * ∏ p ∈ S, ((p ^ n.factorization p : ℕ) : ℚ) := by
      have hc : (((2 ^ a + 1) * ∏ p ∈ S, (1 + p ^ n.factorization p) : ℕ) : ℚ) =
          (((2 ^ (a + 1) * ∏ p ∈ S, p ^ n.factorization p) : ℕ) : ℚ) := by exact_mod_cast hbal
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_prod] using hc
    have hrewrite : ∏ p ∈ S, (1 + (((p ^ n.factorization p : ℕ) : ℚ))⁻¹) =
        (∏ p ∈ S, (1 + ((p ^ n.factorization p : ℕ) : ℚ))) / ∏ p ∈ S, ((p ^ n.factorization p : ℕ) : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hne := (hq_pos p hp).ne'
      field_simp [hne]; ring
    rw [hrewrite, div_eq_div_iff hprod_ne (by positivity)]
    linarith
  have hS_le_a1 : S.card ≤ a + 1 := by
    have h2pow : 2 ^ S.card ∣ ∏ p ∈ S, (1 + p ^ n.factorization p) := by
      rw [← Finset.prod_const]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
      obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hp
      have hpo := (Nat.prime_of_mem_primeFactors hpf).eq_two_or_odd.resolve_left hp2
      have : p ^ n.factorization p % 2 = 1 := by rw [Nat.pow_mod, hpo, one_pow]; norm_num
      omega
    have hd2 : 2 ^ S.card ∣ 2 * n := hsplit ▸ dvd_mul_of_dvd_right h2pow _
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 2 * n ≠ 0)).mp hd2
    rw [Nat.factorization_mul (by omega) hn_pos.ne', Finsupp.add_apply, Nat.prime_two.factorization_self, hfac2] at hle
    omega
  have hratio_mono : ∀ {x y : ℕ}, 0 < x → x ≤ y → (1 + (y : ℚ)⁻¹) ≤ (1 + (x : ℚ)⁻¹) := fun {x y} hx hxy => by
    have hxQ : (0 : ℚ) < (x : ℚ) := by exact_mod_cast hx
    have hxyQ : (x : ℚ) ≤ (y : ℚ) := by exact_mod_cast hxy
    have : (y : ℚ)⁻¹ ≤ (x : ℚ)⁻¹ := inv_anti₀ hxQ hxyQ
    linarith
  have hge_pow : ∀ p ∈ S, p ≤ p ^ n.factorization p := fun p hp => by
    have hpf := Finset.mem_of_mem_erase hp
    have hpp := Nat.prime_of_mem_primeFactors hpf
    have h1 : 1 ≤ n.factorization p := (hpp.dvd_iff_one_le_factorization hn_pos.ne').mp (Nat.dvd_of_mem_primeFactors hpf)
    exact Nat.le_self_pow (by omega) p
  refine ⟨⟨?_, ?_⟩, hseed⟩
  · intro h5
    have ha3 : 3 ≤ a := by omega
    by_contra hlt4
    have ha_eq : a = 3 := by omega
    have hS4 : S.card = 4 := by omega
    have h9dvd : 9 ∣ n := by
      have : 2 ^ 3 + 1 ∣ n / 2 ^ 3 := ha_eq ▸ hseed
      exact this.trans (Nat.div_dvd_of_dvd (ha_eq ▸ hpow_dvd))
    have h3mem : 3 ∈ S := Finset.mem_erase.mpr ⟨by omega,
      Nat.mem_primeFactors.mpr ⟨Nat.prime_three, (show 3 ∣ 9 by decide).trans h9dvd, hn_pos.ne'⟩⟩
    have h3pow : 9 ≤ 3 ^ n.factorization 3 := by
      have h2le : 2 ≤ n.factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization hn_pos.ne').mp h9dvd
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ n.factorization 3 := Nat.pow_le_pow_right (by omega) h2le
    let S' := S.erase 3
    have hS'card : S'.card = 3 := by dsimp only [S']; have := Finset.card_erase_add_one h3mem; omega
    have hS'_primes : ∀ p ∈ S', p.Prime ∧ 5 ≤ p := by
      intro p hp
      obtain ⟨hp3, hpS⟩ := Finset.mem_erase.mp hp
      obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hpS
      have hpp := Nat.prime_of_mem_primeFactors hpf
      have h2 := hpp.two_le
      have hne4 : p ≠ 4 := fun h => by rw [h] at hpp; exact absurd hpp (by decide)
      exact ⟨hpp, by omega⟩
    have hLlen : (S'.sort (· ≤ ·)).length = 3 := by rw [Finset.length_sort, hS'card]
    have hLsort : (S'.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort S' (· ≤ ·)
    have hLnd : (S'.sort (· ≤ ·)).Nodup := Finset.sort_nodup S' (· ≤ ·)
    have hLmem : ∀ x, x ∈ S'.sort (· ≤ ·) ↔ x ∈ S' := fun x => Finset.mem_sort (· ≤ ·)
    generalize S'.sort (· ≤ ·) = L at hLlen hLsort hLnd hLmem
    rcases L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | _⟩⟩⟩
    · simp at hLlen
    · simp at hLlen
    · simp at hLlen
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hLsort
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hLnd
      obtain ⟨⟨h12, h13⟩, h23⟩ := hLsort
      obtain ⟨⟨hne12, hne13⟩, hne23⟩ := hLnd
      have hp1 := hS'_primes p1 ((hLmem p1).mp (by simp))
      have hp2 := hS'_primes p2 ((hLmem p2).mp (by simp))
      have hp3 := hS'_primes p3 ((hLmem p3).mp (by simp))
      have hp1_ge : 5 ≤ p1 := hp1.2
      have hp2_ge : 7 ≤ p2 := by
        have : p2 ≠ 6 := fun h => by rw [h] at hp2; exact absurd hp2.1 (by decide)
        omega
      have hp3_ge : 11 ≤ p3 := by
        have h8 : p3 ≠ 8 := fun h => by rw [h] at hp3; exact absurd hp3.1 (by decide)
        have h9 : p3 ≠ 9 := fun h => by rw [h] at hp3; exact absurd hp3.1 (by decide)
        have h10 : p3 ≠ 10 := fun h => by rw [h] at hp3; exact absurd hp3.1 (by decide)
        omega
      have hS'_eq : S' = {p1, p2, p3} := by ext x; rw [← hLmem x]; simp
      have hprod_S : ∏ p ∈ S, (1 + (((p ^ n.factorization p : ℕ) : ℚ))⁻¹) ≤ (1 + (9 : ℚ)⁻¹) * ((1 + (5 : ℚ)⁻¹) * ((1 + (7 : ℚ)⁻¹) * (1 + (11 : ℚ)⁻¹))) := by
        rw [← Finset.mul_prod_erase S _ h3mem]
        change (1 + (((3 ^ n.factorization 3 : ℕ) : ℚ))⁻¹) * ∏ p ∈ S', (1 + (((p ^ n.factorization p : ℕ) : ℚ))⁻¹) ≤ _
        rw [hS'_eq, Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega), Finset.prod_singleton]
        have b0 := hratio_mono (by omega : 0 < 9) h3pow
        have b1 := hratio_mono (by omega : 0 < 5) (hp1_ge.trans (hge_pow p1 (Finset.mem_of_mem_erase ((hLmem p1).mp (by simp)))))
        have b2 := hratio_mono (by omega : 0 < 7) (hp2_ge.trans (hge_pow p2 (Finset.mem_of_mem_erase ((hLmem p2).mp (by simp)))))
        have b3 := hratio_mono (by omega : 0 < 11) (hp3_ge.trans (hge_pow p3 (Finset.mem_of_mem_erase ((hLmem p3).mp (by simp)))))
        exact mul_le_mul b0 (mul_le_mul b1 (mul_le_mul b2 b3 (by positivity) (by positivity)) (by positivity) (by positivity)) (by positivity) (by positivity)
      rw [hbalQ, ha_eq] at hprod_S
      norm_num at hprod_S
    · simp at hLlen
  · intro ha4
    by_contra hlt5
    have hS_le3 : S.card ≤ 3 := by omega
    have hS_primes : ∀ p ∈ S, p.Prime ∧ 3 ≤ p := by
      intro p hp
      obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hp
      have hpp := Nat.prime_of_mem_primeFactors hpf
      have := hpp.two_le
      exact ⟨hpp, by omega⟩
    have hprod_ub : ∏ p ∈ S, (1 + (((p ^ n.factorization p : ℕ) : ℚ))⁻¹) ≤ (1 + (3 : ℚ)⁻¹) * ((1 + (5 : ℚ)⁻¹) * (1 + (7 : ℚ)⁻¹)) := by
      have hprod_le : (∏ p ∈ S, (1 + (((p ^ n.factorization p : ℕ) : ℚ))⁻¹)) ≤ ∏ p ∈ S, (1 + (p : ℚ)⁻¹) :=
        Finset.prod_le_prod (fun _ _ => by positivity) fun p hp =>
          hratio_mono (hS_primes p hp).1.pos (hge_pow p hp)
      refine hprod_le.trans ?_
      have hLlen : (S.sort (· ≤ ·)).length = S.card := Finset.length_sort _
      have hLsort : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
      have hLnd : (S.sort (· ≤ ·)).Nodup := Finset.sort_nodup S (· ≤ ·)
      have hLmem : ∀ x, x ∈ S.sort (· ≤ ·) ↔ x ∈ S := fun x => Finset.mem_sort (· ≤ ·)
      generalize S.sort (· ≤ ·) = L at hLlen hLsort hLnd hLmem
      rcases L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | _⟩⟩⟩
      · have hSe : S = ∅ := by ext x; rw [← hLmem x]; simp
        rw [hSe, Finset.prod_empty]; norm_num
      · have hp1 := hS_primes p1 ((hLmem p1).mp (by simp))
        have hSe : S = {p1} := by ext x; rw [← hLmem x]; simp
        rw [hSe, Finset.prod_singleton]
        have b1 := hratio_mono (by omega : 0 < 3) hp1.2
        linarith
      · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq, List.Pairwise.nil, and_true] at hLsort
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true] at hLnd
        have hp1 := hS_primes p1 ((hLmem p1).mp (by simp))
        have hp2 := hS_primes p2 ((hLmem p2).mp (by simp))
        have hp2_ge : 5 ≤ p2 := by
          have : p2 ≠ 4 := fun h => by rw [h] at hp2; exact absurd hp2.1 (by decide)
          omega
        have hSe : S = {p1, p2} := by ext x; rw [← hLmem x]; simp
        rw [hSe, Finset.prod_insert (by simp; omega), Finset.prod_singleton]
        have b1 := hratio_mono (by omega : 0 < 3) hp1.2
        have b2 := hratio_mono (by omega : 0 < 5) hp2_ge
        have h12 : (1 + (p1 : ℚ)⁻¹) * (1 + (p2 : ℚ)⁻¹) ≤ (1 + (3 : ℚ)⁻¹) * (1 + (5 : ℚ)⁻¹) :=
          mul_le_mul b1 b2 (by positivity) (by positivity)
        linarith
      · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hLsort
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hLnd
        obtain ⟨⟨h12, h13⟩, h23⟩ := hLsort
        obtain ⟨⟨hne12, hne13⟩, hne23⟩ := hLnd
        have hp1 := hS_primes p1 ((hLmem p1).mp (by simp))
        have hp2 := hS_primes p2 ((hLmem p2).mp (by simp))
        have hp3 := hS_primes p3 ((hLmem p3).mp (by simp))
        have hp2_ge : 5 ≤ p2 := by
          have : p2 ≠ 4 := fun h => by rw [h] at hp2; exact absurd hp2.1 (by decide)
          omega
        have hp3_ge : 7 ≤ p3 := by
          have : p3 ≠ 6 := fun h => by rw [h] at hp3; exact absurd hp3.1 (by decide)
          omega
        have hSe : S = {p1, p2, p3} := by ext x; rw [← hLmem x]; simp
        rw [hSe, Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega), Finset.prod_singleton]
        have b1 := hratio_mono (by omega : 0 < 3) hp1.2
        have b2 := hratio_mono (by omega : 0 < 5) hp2_ge
        have b3 := hratio_mono (by omega : 0 < 7) hp3_ge
        exact mul_le_mul b1 (mul_le_mul b2 b3 (by positivity) (by positivity)) (by positivity) (by positivity)
      · simp at hLlen; omega
    have hlb : (32 : ℚ) / 17 ≤ (2 ^ (a + 1) : ℚ) / (2 ^ a + 1 : ℚ) := by
      have h2a : (16 : ℚ) ≤ (2 ^ a : ℚ) := by
        have : 2 ^ 4 ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha4
        exact_mod_cast this
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have : (2 ^ (a + 1) : ℚ) = 2 * (2 ^ a : ℚ) := by rw [pow_succ]; ring
      linarith
    rw [hbalQ] at hprod_ub
    norm_num at hprod_ub hlb
    linarith

end W77P_Erdos1052_R1H2R1H1R1H1R1H1R1H2R1H2R3H2R2H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R2.H1 :=
  W77P_Erdos1052_R1H2R1H1R1H1R1H1R1H2R1H2R3H2R2H1.sol
