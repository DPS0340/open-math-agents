import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.R3.H2

Credit: @DPS0340
-/

namespace W81P_Erdos1052_R1H2R1H1R1H1R1H1R1H2R1H3R1H3R3H2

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

private lemma prod_bound_except (T K : Finset ℕ) (c : ℚ) (hc : 1 ≤ c) (f g : ℕ → ℚ)
    (hf_nn : ∀ p ∈ T, 0 ≤ f p) (hg_ge : ∀ p ∈ K, c ≤ g p)
    (hf_le : ∀ p ∈ T, (p ∈ K → f p ≤ g p) ∧ (p ∉ K → f p ≤ c)) :
    ∏ p ∈ T, f p ≤ c ^ T.card * ∏ p ∈ K, (g p / c) := by
  classical
  have hc_pos : 0 < c := by linarith
  let h : ℕ → ℚ := fun p => if p ∈ K then g p / c else 1
  have h1 : ∀ p ∈ T, f p ≤ c * h p := by
    intro p hp
    dsimp only [h]
    by_cases hpK : p ∈ K
    · rw [if_pos hpK, mul_div_cancel₀ _ hc_pos.ne']
      exact (hf_le p hp).1 hpK
    · rw [if_neg hpK, mul_one]
      exact (hf_le p hp).2 hpK
  have hprod_le : ∏ p ∈ T, f p ≤ c ^ T.card * ∏ p ∈ T, h p := by
    calc ∏ p ∈ T, f p ≤ ∏ p ∈ T, (c * h p) := Finset.prod_le_prod hf_nn h1
      _ = (∏ _p ∈ T, c) * ∏ p ∈ T, h p := Finset.prod_mul_distrib
      _ = c ^ T.card * ∏ p ∈ T, h p := by rw [Finset.prod_const]
  have hT_eq : ∏ p ∈ T, h p = ∏ p ∈ T ∩ K, h p := by
    symm
    refine Finset.prod_subset Finset.inter_subset_left fun p hp hnot => ?_
    have hpK : p ∉ K := fun hK => hnot (Finset.mem_inter.mpr ⟨hp, hK⟩)
    simp only [h, if_neg hpK]
  have hK_le : ∏ p ∈ T ∩ K, h p ≤ ∏ p ∈ K, h p := by
    have hsdiff := Finset.prod_sdiff (Finset.inter_subset_right (s₁ := T) (s₂ := K)) (f := h)
    have h1 : 1 ≤ ∏ p ∈ K \ (T ∩ K), h p := by
      have hgen : ∀ R : Finset ℕ, (∀ p ∈ R, 1 ≤ h p) → 1 ≤ ∏ p ∈ R, h p := by
        intro R
        induction R using Finset.induction_on with
        | empty => intro _; simp
        | insert a s has ih =>
          intro hR
          rw [Finset.prod_insert has]
          have ha1 : 1 ≤ h a := hR a (Finset.mem_insert_self a s)
          have hs1 : 1 ≤ ∏ p ∈ s, h p := ih fun p hp => hR p (Finset.mem_insert_of_mem hp)
          nlinarith
      exact hgen (K \ (T ∩ K)) fun p hp => by
        have hpK := (Finset.mem_sdiff.mp hp).1
        simp only [h, if_pos hpK]
        exact (one_le_div hc_pos).mpr (hg_ge p hpK)
    have hnn : 0 ≤ ∏ p ∈ T ∩ K, h p := Finset.prod_nonneg fun p hp => by
      have hpK := (Finset.mem_inter.mp hp).2
      simp only [h, if_pos hpK]
      exact div_nonneg (by linarith [hg_ge p hpK]) hc_pos.le
    rw [← hsdiff]
    nlinarith
  have hK_eq : ∏ p ∈ K, h p = ∏ p ∈ K, (g p / c) :=
    Finset.prod_congr rfl fun p hpK => by simp only [h, if_pos hpK]
  calc ∏ p ∈ T, f p ≤ c ^ T.card * ∏ p ∈ T, h p := hprod_le
    _ = c ^ T.card * ∏ p ∈ T ∩ K, h p := by rw [hT_eq]
    _ ≤ c ^ T.card * ∏ p ∈ K, h p := mul_le_mul_of_nonneg_left hK_le (by positivity)
    _ = c ^ T.card * ∏ p ∈ K, (g p / c) := by rw [hK_eq]

private lemma dvd3_one_add_pow {p e : ℕ} (hp : p % 3 = 2) (he : e % 2 = 1) : 3 ∣ 1 + p ^ e := by
  have hmod : ∀ k : ℕ, p ^ (2 * k + 1) % 3 = 2 := by
    intro k
    induction k with
    | zero => simpa using hp
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, pow_add, Nat.mul_mod, ih, sq, Nat.mul_mod p p, hp]
  have h := hmod (e / 2)
  rw [show 2 * (e / 2) + 1 = e by omega] at h
  omega

private lemma subbarao_H3_aux : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n → ¬ 3 ∣ n →
    12 ≤ padicValNat 2 n ∧ Even (padicValNat 2 n) ∧ 12 ≤ (n.primeFactors.erase 2).card := by
  classical
  intro n hn ha4 h3ndvd
  obtain ⟨hn_pos, ha1, hprod⟩ := upn_basic n hn
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  set a := padicValNat 2 n
  have h2dvd : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn_pos.ne').mpr (by omega)
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn_pos.ne'⟩
  set S := n.primeFactors.erase 2
  have hsplit : (1 + 2 ^ a) * ∏ p ∈ S, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← hfac2, Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem, hprod]
  have h3not2n : ¬ 3 ∣ 2 * n := fun h => h3ndvd ((Nat.prime_three.dvd_mul.mp h).resolve_left (by decide))
  have ha_even : a % 2 = 0 := by
    by_contra hodd
    have hd3 : 3 ∣ 1 + 2 ^ a := dvd3_one_add_pow (by decide) (by omega)
    exact h3not2n (hsplit ▸ dvd_mul_of_dvd_left hd3 _)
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
  have hrhs_ge : (32 / 17 : ℚ) ≤ (2 ^ (a + 1) : ℚ) / (2 ^ a + 1 : ℚ) := by
    have h16 : (16 : ℚ) ≤ (2 : ℚ) ^ a := by
      have : 2 ^ 4 ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha4
      exact_mod_cast this
    rw [div_le_div_iff₀ (by norm_num) (by positivity), pow_succ]
    linarith
  have hratio_mono : ∀ {x y : ℕ}, 0 < x → x ≤ y → (1 + (y : ℚ)⁻¹) ≤ (1 + (x : ℚ)⁻¹) := fun {x y} hx hxy => by
    have hxQ : (0 : ℚ) < (x : ℚ) := by exact_mod_cast hx
    have hxyQ : (x : ℚ) ≤ (y : ℚ) := by exact_mod_cast hxy
    have : (y : ℚ)⁻¹ ≤ (x : ℚ)⁻¹ := inv_anti₀ hxQ hxyQ
    linarith
  have hS12 : 12 ≤ S.card := by
    by_contra hlt12
    have hcard11 : S.card ≤ 11 := by omega
    let K : Finset ℕ := {7, 13, 19}
    have hbd := prod_bound_except S K (26 / 25 : ℚ) (by norm_num)
      (fun p => 1 + (((p ^ n.factorization p : ℕ) : ℚ))⁻¹) (fun p => 1 + (p : ℚ)⁻¹)
      (fun p _ => by positivity)
      (fun p hpK => by
        simp only [K, Finset.mem_insert, Finset.mem_singleton] at hpK
        rcases hpK with rfl | rfl | rfl <;> norm_num)
      (fun p hp => by
        obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hp
        have hpp := Nat.prime_of_mem_primeFactors hpf
        have hpdvd := Nat.dvd_of_mem_primeFactors hpf
        have he1 : 1 ≤ n.factorization p := (hpp.dvd_iff_one_le_factorization hn_pos.ne').mp hpdvd
        have hp3 : p ≠ 3 := fun h => h3ndvd (h ▸ hpdvd)
        constructor
        · intro _
          exact hratio_mono hpp.pos (Nat.le_self_pow (by omega) p)
        · intro hpnotK
          have h25 : 25 ≤ p ^ n.factorization p := by
            by_cases hpm : p % 3 = 2
            · have he_even : n.factorization p % 2 = 0 := by
                by_contra hodd
                have hd3 : 3 ∣ 1 + p ^ n.factorization p := dvd3_one_add_pow hpm (by omega)
                have hdprod : 1 + p ^ n.factorization p ∣ 2 * n :=
                  hsplit ▸ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp) _
                exact h3not2n (hd3.trans hdprod)
              have he2 : 2 ≤ n.factorization p := by omega
              have hp5 : 5 ≤ p := by have := hpp.two_le; omega
              calc 25 = 5 ^ 2 := by norm_num
                _ ≤ p ^ 2 := Nat.pow_le_pow_left hp5 2
                _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hpp.pos he2
            · have hpmod1 : p % 3 = 1 := by
                have h3 : p % 3 ≠ 0 := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp (Nat.dvd_of_mod_eq_zero h)).symm
                omega
              have hp25 : 25 ≤ p := by
                by_contra hlt25
                have hne7 : p ≠ 7 := fun h => hpnotK (by simp [K, h])
                have hne13 : p ≠ 13 := fun h => hpnotK (by simp [K, h])
                have hne19 : p ≠ 19 := fun h => hpnotK (by simp [K, h])
                have : p ∈ ({1, 4, 10, 16, 22} : Finset ℕ) := by
                  simp only [Finset.mem_insert, Finset.mem_singleton]; omega
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl | rfl | rfl | rfl <;> exact absurd hpp (by decide)
              exact hp25.trans (Nat.le_self_pow (by omega) p)
          have h1 : 1 + (((p ^ n.factorization p : ℕ) : ℚ))⁻¹ ≤ 1 + (25 : ℚ)⁻¹ := hratio_mono (x := 25) (by decide) h25
          linarith)
    have hKprod : ∏ p ∈ K, ((1 + (p : ℚ)⁻¹) / (26 / 25 : ℚ)) =
        ((1 + (7 : ℚ)⁻¹) / (26 / 25)) * ((1 + (13 : ℚ)⁻¹) / (26 / 25)) * ((1 + (19 : ℚ)⁻¹) / (26 / 25)) := by
      dsimp only [K]
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    have hpow : ((26 / 25 : ℚ) ^ S.card) ≤ (26 / 25 : ℚ) ^ 11 :=
      pow_le_pow_right₀ (by norm_num) hcard11
    rw [hbalQ, hKprod] at hbd
    have hnum : (26 / 25 : ℚ) ^ 11 *
        (((1 + (7 : ℚ)⁻¹) / (26 / 25)) * ((1 + (13 : ℚ)⁻¹) / (26 / 25)) * ((1 + (19 : ℚ)⁻¹) / (26 / 25))) < 32 / 17 := by
      norm_num
    have hmul : (26 / 25 : ℚ) ^ S.card *
        (((1 + (7 : ℚ)⁻¹) / (26 / 25)) * ((1 + (13 : ℚ)⁻¹) / (26 / 25)) * ((1 + (19 : ℚ)⁻¹) / (26 / 25))) ≤
        (26 / 25 : ℚ) ^ 11 *
        (((1 + (7 : ℚ)⁻¹) / (26 / 25)) * ((1 + (13 : ℚ)⁻¹) / (26 / 25)) * ((1 + (19 : ℚ)⁻¹) / (26 / 25))) :=
      mul_le_mul_of_nonneg_right hpow (by norm_num)
    linarith
  exact ⟨by omega, ⟨a / 2, by omega⟩, hS12⟩


private lemma dvd4_one_add_pow {p e : ℕ} (hp : p % 4 = 3) (he : e % 2 = 1) : 4 ∣ 1 + p ^ e := by
  have hmod : ∀ k : ℕ, p ^ (2 * k + 1) % 4 = 3 := by
    intro k
    induction k with
    | zero => simpa using hp
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, pow_add, Nat.mul_mod, ih, sq, Nat.mul_mod p p, hp]
  have h := hmod (e / 2)
  rw [show 2 * (e / 2) + 1 = e by omega] at h
  omega

private lemma dvd8_one_add_pow {p e : ℕ} (hp : p % 8 = 7) (he : e % 2 = 1) : 8 ∣ 1 + p ^ e := by
  have hmod : ∀ k : ℕ, p ^ (2 * k + 1) % 8 = 7 := by
    intro k
    induction k with
    | zero => simpa using hp
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, pow_add, Nat.mul_mod, ih, sq, Nat.mul_mod p p, hp]
  have h := hmod (e / 2)
  rw [show 2 * (e / 2) + 1 = e by omega] at h
  omega

theorem sol : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R3.H2 := by
  classical
  intro n hn
  obtain ⟨hn_pos, ha1, hprod⟩ := upn_basic n hn
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  set a := padicValNat 2 n
  have h2dvd : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn_pos.ne').mpr (by omega)
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn_pos.ne'⟩
  set S := n.primeFactors.erase 2
  have hsplit : (1 + 2 ^ a) * ∏ p ∈ S, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← hfac2, Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem, hprod]
  have hpow_dvd : 2 ^ a ∣ n := by rw [← hfac2]; exact Nat.ordProj_dvd n 2
  have hcop : Nat.Coprime (2 ^ a + 1) (2 ^ (a + 1)) := by
    refine Nat.Coprime.pow_right _ ?_
    rw [Nat.coprime_two_right]
    obtain ⟨k, hk⟩ := dvd_pow_self 2 (by omega : a ≠ 0)
    exact ⟨k, by omega⟩
  have hseed : 2 ^ a + 1 ∣ n := by
    have heq : (2 ^ a + 1) * ∏ p ∈ S, (1 + p ^ n.factorization p) = 2 ^ (a + 1) * (n / 2 ^ a) := by
      have hdiv := Nat.mul_div_cancel' hpow_dvd
      calc (2 ^ a + 1) * ∏ p ∈ S, (1 + p ^ n.factorization p)
          = (1 + 2 ^ a) * ∏ p ∈ S, (1 + p ^ n.factorization p) := by ring
        _ = 2 * n := hsplit
        _ = 2 * (2 ^ a * (n / 2 ^ a)) := by rw [hdiv]
        _ = 2 ^ (a + 1) * (n / 2 ^ a) := by rw [pow_succ]; ring
    exact (hcop.dvd_of_dvd_mul_left ⟨_, heq.symm⟩).trans (Nat.div_dvd_of_dvd hpow_dvd)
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
  let f : ℕ → ℚ := fun p => 1 + (((p ^ n.factorization p : ℕ) : ℚ))⁻¹
  have hbalQ : ∏ p ∈ S, f p = (2 ^ (a + 1) : ℚ) / (2 ^ a + 1 : ℚ) := by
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
    have hrewrite : ∏ p ∈ S, f p =
        (∏ p ∈ S, (1 + ((p ^ n.factorization p : ℕ) : ℚ))) / ∏ p ∈ S, ((p ^ n.factorization p : ℕ) : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hne := (hq_pos p hp).ne'
      dsimp only [f]; field_simp [hne]; ring
    rw [hrewrite, div_eq_div_iff hprod_ne (by positivity)]
    linarith
  let v : ℕ → ℕ := fun p => (1 + p ^ n.factorization p).factorization 2
  have hv2_sum : ∑ p ∈ S, v p = a + 1 := by
    have hodd_a : ¬ 2 ∣ 1 + 2 ^ a := by
      obtain ⟨k, hk⟩ := dvd_pow_self 2 (by omega : a ≠ 0)
      omega
    have hv_a : (1 + 2 ^ a).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hodd_a
    have hprod_ne : (∏ p ∈ S, (1 + p ^ n.factorization p)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
    have hL := congrArg (fun x => x.factorization 2) hsplit
    rw [Nat.factorization_mul (by positivity) hprod_ne, Finsupp.add_apply, hv_a, zero_add,
      Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finset_sum_apply,
      Nat.factorization_mul (by omega) hn_pos.ne', Finsupp.add_apply, Nat.prime_two.factorization_self, hfac2] at hL
    simpa only [v, add_comm] using hL
  have hv_ge1 : ∀ p ∈ S, 1 ≤ v p := fun p hp => by
    obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hp
    have hpo := (Nat.prime_of_mem_primeFactors hpf).eq_two_or_odd.resolve_left hp2
    have h2d : 2 ∣ 1 + p ^ n.factorization p := by
      have : p ^ n.factorization p % 2 = 1 := by rw [Nat.pow_mod, hpo, one_pow]; norm_num
      omega
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp h2d
  have hratio_mono : ∀ {x y : ℕ}, 0 < x → x ≤ y → (1 + (y : ℚ)⁻¹) ≤ (1 + (x : ℚ)⁻¹) := fun {x y} hx hxy => by
    have hxQ : (0 : ℚ) < (x : ℚ) := by exact_mod_cast hx
    have hxyQ : (x : ℚ) ≤ (y : ℚ) := by exact_mod_cast hxy
    have : (y : ℚ)⁻¹ ≤ (x : ℚ)⁻¹ := inv_anti₀ hxQ hxyQ
    linarith
  have hf_le_self : ∀ p ∈ S, f p ≤ 1 + (p : ℚ)⁻¹ := fun p hp => by
    have hpf := Finset.mem_of_mem_erase hp
    have hpp := Nat.prime_of_mem_primeFactors hpf
    have he1 : 1 ≤ n.factorization p := (hpp.dvd_iff_one_le_factorization hn_pos.ne').mp (Nat.dvd_of_mem_primeFactors hpf)
    exact hratio_mono hpp.pos (Nat.le_self_pow (by omega) p)
  have hf_le_sq : ∀ p ∈ S, n.factorization p % 2 = 0 → f p ≤ 1 + ((p ^ 2 : ℕ) : ℚ)⁻¹ := fun p hp hev => by
    have hpf := Finset.mem_of_mem_erase hp
    have hpp := Nat.prime_of_mem_primeFactors hpf
    have he1 : 1 ≤ n.factorization p := (hpp.dvd_iff_one_le_factorization hn_pos.ne').mp (Nat.dvd_of_mem_primeFactors hpf)
    exact hratio_mono (pow_pos hpp.pos 2) (Nat.pow_le_pow_right hpp.pos (by omega))
  have hv_ge2 : ∀ p ∈ S, p % 4 = 3 → n.factorization p % 2 = 1 → 2 ≤ v p := fun p _ hpm hodd =>
    (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp (by simpa using dvd4_one_add_pow hpm hodd)
  have hv_ge3 : ∀ p ∈ S, p % 8 = 7 → n.factorization p % 2 = 1 → 3 ≤ v p := fun p _ hpm hodd =>
    (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp (by simpa using dvd8_one_add_pow hpm hodd)
  constructor
  · -- Case a = 4
    intro ha4
    have h3dvd : 3 ∣ n := by
      by_contra h3n
      have := (subbarao_H3_aux n hn (by omega) h3n).1
      omega
    have h17dvd : 17 ∣ n := by simpa [ha4] using hseed
    have h3mem : 3 ∈ S := Finset.mem_erase.mpr ⟨by omega, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3dvd, hn_pos.ne'⟩⟩
    have h17mem : 17 ∈ S := Finset.mem_erase.mpr ⟨by omega, Nat.mem_primeFactors.mpr ⟨by decide, h17dvd, hn_pos.ne'⟩⟩
    have h17er : 17 ∈ S.erase 3 := Finset.mem_erase.mpr ⟨by omega, h17mem⟩
    let S'' := (S.erase 3).erase 17
    have hsum_sp : v 3 + v 17 + ∑ p ∈ S'', v p = 5 := by
      have h1 := Finset.add_sum_erase S v h3mem
      have h2 := Finset.add_sum_erase (S.erase 3) v h17er
      dsimp only [S'']; omega
    have hprod_sp : f 3 * f 17 * ∏ p ∈ S'', f p = 32 / 17 := by
      have h1 := Finset.mul_prod_erase S f h3mem
      have h2 := Finset.mul_prod_erase (S.erase 3) f h17er
      have hq : (2 ^ (a + 1) : ℚ) / (2 ^ a + 1 : ℚ) = 32 / 17 := by rw [ha4]; norm_num
      dsimp only [S'']; rw [← h2] at h1; rw [← mul_assoc] at h1; linarith [h1, hbalQ, hq]
    have hcard_le : S''.card ≤ ∑ p ∈ S'', v p := by
      calc S''.card = ∑ _p ∈ S'', 1 := by simp
        _ ≤ ∑ p ∈ S'', v p := Finset.sum_le_sum fun p hp => hv_ge1 p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
    have hv17 : 1 ≤ v 17 := hv_ge1 17 h17mem
    have hf17 : f 17 ≤ 18 / 17 := by have := hf_le_self 17 h17mem; norm_num at this; exact this
    have hf3_nn : 0 ≤ f 3 := by dsimp only [f]; positivity
    have hf17_nn : 0 ≤ f 17 := by dsimp only [f]; positivity
    have hP_nn : 0 ≤ ∏ p ∈ S'', f p := Finset.prod_nonneg fun _ _ => by dsimp only [f]; positivity
    by_cases he3 : n.factorization 3 % 2 = 1
    · have hv3 : 2 ≤ v 3 := hv_ge2 3 h3mem (by decide) he3
      have hS''_sum : ∑ p ∈ S'', v p ≤ 2 := by omega
      have hS''_card : S''.card ≤ 2 := by omega
      have hf3 : f 3 ≤ 4 / 3 := by have := hf_le_self 3 h3mem; norm_num at this; exact this
      have hbd := prod_bound_except S'' {5} (12 / 11 : ℚ) (by norm_num) f (fun p => 1 + (p : ℚ)⁻¹)
        (fun _ _ => by dsimp only [f]; positivity)
        (fun p hp => by simp only [Finset.mem_singleton] at hp; subst hp; norm_num)
        (fun p hp => by
          have hpS := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
          have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hpS)
          have hp2 : p ≠ 2 := (Finset.mem_erase.mp hpS).1
          have hp3 : p ≠ 3 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp)).1
          constructor
          · intro _; exact hf_le_self p hpS
          · intro hp5
            have hp5' : p ≠ 5 := fun h => hp5 (by simp [h])
            by_cases hp7 : p = 7
            · subst hp7
              have he7_ev : n.factorization 7 % 2 = 0 := by
                by_contra hodd7
                have hv7 : 3 ≤ v 7 := hv_ge3 7 hpS (by decide) (by omega)
                have hle7 : v 7 ≤ ∑ q ∈ S'', v q := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp
                omega
              have := hf_le_sq 7 hpS he7_ev; norm_num at this; linarith
            · have hp11 : 11 ≤ p := by
                by_contra hlt11
                have : p ∈ ({0, 1, 4, 6, 8, 9, 10} : Finset ℕ) := by
                  simp only [Finset.mem_insert, Finset.mem_singleton]; omega
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hpp (by decide)
              have := (hf_le_self p hpS).trans (hratio_mono (by omega) hp11); norm_num at this; exact this)
      have hpow : (12 / 11 : ℚ) ^ S''.card ≤ (12 / 11 : ℚ) ^ 2 := pow_le_pow_right₀ (by norm_num) hS''_card
      have hP_le : ∏ p ∈ S'', f p ≤ 72 / 55 := by
        rw [Finset.prod_singleton] at hbd
        have h1 : (12 / 11 : ℚ) ^ S''.card * ((1 + (5 : ℚ)⁻¹) / (12 / 11)) ≤ (12 / 11 : ℚ) ^ 2 * ((1 + (5 : ℚ)⁻¹) / (12 / 11)) :=
          mul_le_mul_of_nonneg_right hpow (by norm_num)
        norm_num at h1; linarith
      have h12 : f 3 * f 17 ≤ (4 / 3) * (18 / 17) := mul_le_mul hf3 hf17 hf17_nn (by norm_num)
      have h123 : f 3 * f 17 * ∏ p ∈ S'', f p ≤ (4 / 3) * (18 / 17) * (72 / 55) :=
        mul_le_mul h12 hP_le hP_nn (by norm_num)
      norm_num at h123; linarith
    · have hv3 : 1 ≤ v 3 := hv_ge1 3 h3mem
      have hS''_card : S''.card ≤ 3 := by omega
      have hf3 : f 3 ≤ 10 / 9 := by have := hf_le_sq 3 h3mem (by omega); norm_num at this; exact this
      have hbd := prod_bound_except S'' {5, 7} (12 / 11 : ℚ) (by norm_num) f (fun p => 1 + (p : ℚ)⁻¹)
        (fun _ _ => by dsimp only [f]; positivity)
        (fun p hp => by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num)
        (fun p hp => by
          have hpS := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
          have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hpS)
          have hp2 : p ≠ 2 := (Finset.mem_erase.mp hpS).1
          have hp3 : p ≠ 3 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp)).1
          constructor
          · intro _; exact hf_le_self p hpS
          · intro hp57
            have hp5 : p ≠ 5 := fun h => hp57 (by simp [h])
            have hp7 : p ≠ 7 := fun h => hp57 (by simp [h])
            have hp11 : 11 ≤ p := by
              by_contra hlt11
              have : p ∈ ({0, 1, 4, 6, 8, 9, 10} : Finset ℕ) := by
                simp only [Finset.mem_insert, Finset.mem_singleton]; omega
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hpp (by decide)
            have := (hf_le_self p hpS).trans (hratio_mono (by omega) hp11); norm_num at this; exact this)
      have hpow : (12 / 11 : ℚ) ^ S''.card ≤ (12 / 11 : ℚ) ^ 3 := pow_le_pow_right₀ (by norm_num) hS''_card
      have hP_le : ∏ p ∈ S'', f p ≤ 576 / 385 := by
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hbd
        have h1 : (12 / 11 : ℚ) ^ S''.card * (((1 + (5 : ℚ)⁻¹) / (12 / 11)) * ((1 + (7 : ℚ)⁻¹) / (12 / 11))) ≤
            (12 / 11 : ℚ) ^ 3 * (((1 + (5 : ℚ)⁻¹) / (12 / 11)) * ((1 + (7 : ℚ)⁻¹) / (12 / 11))) :=
          mul_le_mul_of_nonneg_right hpow (by norm_num)
        norm_num at h1; linarith
      have h12 : f 3 * f 17 ≤ (10 / 9) * (18 / 17) := mul_le_mul hf3 hf17 hf17_nn (by norm_num)
      have h123 : f 3 * f 17 * ∏ p ∈ S'', f p ≤ (10 / 9) * (18 / 17) * (576 / 385) :=
        mul_le_mul h12 hP_le hP_nn (by norm_num)
      norm_num at h123; linarith
  · -- Case a = 5
    intro ha5
    have h33dvd : 33 ∣ n := by simpa [ha5] using hseed
    have h3dvd : 3 ∣ n := (show 3 ∣ 33 by decide).trans h33dvd
    have h11dvd : 11 ∣ n := (show 11 ∣ 33 by decide).trans h33dvd
    have h3mem : 3 ∈ S := Finset.mem_erase.mpr ⟨by omega, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3dvd, hn_pos.ne'⟩⟩
    have h11mem : 11 ∈ S := Finset.mem_erase.mpr ⟨by omega, Nat.mem_primeFactors.mpr ⟨by decide, h11dvd, hn_pos.ne'⟩⟩
    have h11er : 11 ∈ S.erase 3 := Finset.mem_erase.mpr ⟨by omega, h11mem⟩
    let S'' := (S.erase 3).erase 11
    have hsum_sp : v 3 + v 11 + ∑ p ∈ S'', v p = 6 := by
      have h1 := Finset.add_sum_erase S v h3mem
      have h2 := Finset.add_sum_erase (S.erase 3) v h11er
      dsimp only [S'']; omega
    have hprod_sp : f 3 * f 11 * ∏ p ∈ S'', f p = 64 / 33 := by
      have h1 := Finset.mul_prod_erase S f h3mem
      have h2 := Finset.mul_prod_erase (S.erase 3) f h11er
      have hq : (2 ^ (a + 1) : ℚ) / (2 ^ a + 1 : ℚ) = 64 / 33 := by rw [ha5]; norm_num
      dsimp only [S'']; rw [← h2] at h1; rw [← mul_assoc] at h1; linarith [h1, hbalQ, hq]
    have hcard_le : S''.card ≤ ∑ p ∈ S'', v p := by
      calc S''.card = ∑ _p ∈ S'', 1 := by simp
        _ ≤ ∑ p ∈ S'', v p := Finset.sum_le_sum fun p hp => hv_ge1 p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
    have hge13 : ∀ p ∈ S'', p ≠ 5 → p ≠ 7 → 13 ≤ p := fun p hp hp5 hp7 => by
      have hpS := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
      have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hpS)
      have hp2 : p ≠ 2 := (Finset.mem_erase.mp hpS).1
      have hp3 : p ≠ 3 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp)).1
      have hp11 : p ≠ 11 := (Finset.mem_erase.mp hp).1
      by_contra hlt13
      have : p ∈ ({0, 1, 4, 6, 8, 9, 10, 12} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hpp (by decide)
    have hf3_nn : 0 ≤ f 3 := by dsimp only [f]; positivity
    have hf11_nn : 0 ≤ f 11 := by dsimp only [f]; positivity
    have hP_nn : 0 ≤ ∏ p ∈ S'', f p := Finset.prod_nonneg fun _ _ => by dsimp only [f]; positivity
    by_cases he3 : n.factorization 3 % 2 = 1
    · have hv3 : 2 ≤ v 3 := hv_ge2 3 h3mem (by decide) he3
      have hf3 : f 3 ≤ 4 / 3 := by have := hf_le_self 3 h3mem; norm_num at this; exact this
      by_cases he11 : n.factorization 11 % 2 = 1
      · have hv11 : 2 ≤ v 11 := hv_ge2 11 h11mem (by decide) he11
        have hS''_sum : ∑ p ∈ S'', v p ≤ 2 := by omega
        have hS''_card : S''.card ≤ 2 := by omega
        have hf11 : f 11 ≤ 12 / 11 := by have := hf_le_self 11 h11mem; norm_num at this; exact this
        have hbd := prod_bound_except S'' {5} (14 / 13 : ℚ) (by norm_num) f (fun p => 1 + (p : ℚ)⁻¹)
          (fun _ _ => by dsimp only [f]; positivity)
          (fun p hp => by simp only [Finset.mem_singleton] at hp; subst hp; norm_num)
          (fun p hp => by
            have hpS := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
            constructor
            · intro _; exact hf_le_self p hpS
            · intro hp5
              have hp5' : p ≠ 5 := fun h => hp5 (by simp [h])
              by_cases hp7 : p = 7
              · subst hp7
                have he7_ev : n.factorization 7 % 2 = 0 := by
                  by_contra hodd7
                  have hv7 : 3 ≤ v 7 := hv_ge3 7 hpS (by decide) (by omega)
                  have hle7 : v 7 ≤ ∑ q ∈ S'', v q := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp
                  omega
                have := hf_le_sq 7 hpS he7_ev; norm_num at this; linarith
              · have := (hf_le_self p hpS).trans (hratio_mono (by omega) (hge13 p hp hp5' hp7)); norm_num at this; exact this)
        have hpow : (14 / 13 : ℚ) ^ S''.card ≤ (14 / 13 : ℚ) ^ 2 := pow_le_pow_right₀ (by norm_num) hS''_card
        have hP_le : ∏ p ∈ S'', f p ≤ 84 / 65 := by
          rw [Finset.prod_singleton] at hbd
          have h1 : (14 / 13 : ℚ) ^ S''.card * ((1 + (5 : ℚ)⁻¹) / (14 / 13)) ≤ (14 / 13 : ℚ) ^ 2 * ((1 + (5 : ℚ)⁻¹) / (14 / 13)) :=
            mul_le_mul_of_nonneg_right hpow (by norm_num)
          norm_num at h1; linarith
        have h12 : f 3 * f 11 ≤ (4 / 3) * (12 / 11) := mul_le_mul hf3 hf11 hf11_nn (by norm_num)
        have h123 : f 3 * f 11 * ∏ p ∈ S'', f p ≤ (4 / 3) * (12 / 11) * (84 / 65) :=
          mul_le_mul h12 hP_le hP_nn (by norm_num)
        norm_num at h123; linarith
      · have hv11 : 1 ≤ v 11 := hv_ge1 11 h11mem
        have hS''_sum : ∑ p ∈ S'', v p ≤ 3 := by omega
        have hS''_card : S''.card ≤ 3 := by omega
        have hf11 : f 11 ≤ 122 / 121 := by have := hf_le_sq 11 h11mem (by omega); norm_num at this; exact this
        by_cases h7odd : 7 ∈ S'' ∧ n.factorization 7 % 2 = 1
        · obtain ⟨h7S'', he7⟩ := h7odd
          have h7S : 7 ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h7S'')
          have hv7 : 3 ≤ v 7 := hv_ge3 7 h7S (by decide) he7
          have her_empty : S''.erase 7 = ∅ := by
            by_contra hne
            obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hne
            have hqS := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))
            have hvq : 1 ≤ v q := hv_ge1 q hqS
            have hsp7 := Finset.add_sum_erase S'' v h7S''
            have hqle : v q ≤ ∑ r ∈ S''.erase 7, v r := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hq
            omega
          have hS''eq : S'' = {7} := by
            ext q; simp only [Finset.mem_singleton]
            constructor
            · intro hq
              by_contra hq7
              have : q ∈ S''.erase 7 := Finset.mem_erase.mpr ⟨hq7, hq⟩
              rw [her_empty] at this; exact Finset.notMem_empty q this
            · rintro rfl; exact h7S''
          have hP_le : ∏ p ∈ S'', f p ≤ 8 / 7 := by
            rw [hS''eq, Finset.prod_singleton]
            have := hf_le_self 7 h7S; norm_num at this; exact this
          have h12 : f 3 * f 11 ≤ (4 / 3) * (122 / 121) := mul_le_mul hf3 hf11 hf11_nn (by norm_num)
          have h123 : f 3 * f 11 * ∏ p ∈ S'', f p ≤ (4 / 3) * (122 / 121) * (8 / 7) :=
            mul_le_mul h12 hP_le hP_nn (by norm_num)
          norm_num at h123; linarith
        · have hbd := prod_bound_except S'' {5} (14 / 13 : ℚ) (by norm_num) f (fun p => 1 + (p : ℚ)⁻¹)
            (fun _ _ => by dsimp only [f]; positivity)
            (fun p hp => by simp only [Finset.mem_singleton] at hp; subst hp; norm_num)
            (fun p hp => by
              have hpS := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
              constructor
              · intro _; exact hf_le_self p hpS
              · intro hp5
                have hp5' : p ≠ 5 := fun h => hp5 (by simp [h])
                by_cases hp7 : p = 7
                · subst hp7
                  have he7_ev : n.factorization 7 % 2 = 0 := by
                    by_contra hodd7; exact h7odd ⟨hp, by omega⟩
                  have := hf_le_sq 7 hpS he7_ev; norm_num at this; linarith
                · have := (hf_le_self p hpS).trans (hratio_mono (by omega) (hge13 p hp hp5' hp7)); norm_num at this; exact this)
          have hpow : (14 / 13 : ℚ) ^ S''.card ≤ (14 / 13 : ℚ) ^ 3 := pow_le_pow_right₀ (by norm_num) hS''_card
          have hP_le : ∏ p ∈ S'', f p ≤ 1176 / 845 := by
            rw [Finset.prod_singleton] at hbd
            have h1 : (14 / 13 : ℚ) ^ S''.card * ((1 + (5 : ℚ)⁻¹) / (14 / 13)) ≤ (14 / 13 : ℚ) ^ 3 * ((1 + (5 : ℚ)⁻¹) / (14 / 13)) :=
              mul_le_mul_of_nonneg_right hpow (by norm_num)
            norm_num at h1; linarith
          have h12 : f 3 * f 11 ≤ (4 / 3) * (122 / 121) := mul_le_mul hf3 hf11 hf11_nn (by norm_num)
          have h123 : f 3 * f 11 * ∏ p ∈ S'', f p ≤ (4 / 3) * (122 / 121) * (1176 / 845) :=
            mul_le_mul h12 hP_le hP_nn (by norm_num)
          norm_num at h123; linarith
    · have hv3 : 1 ≤ v 3 := hv_ge1 3 h3mem
      have hf3 : f 3 ≤ 10 / 9 := by have := hf_le_sq 3 h3mem (by omega); norm_num at this; exact this
      have hbd57 : ∏ p ∈ S'', f p ≤ (14 / 13 : ℚ) ^ S''.card *
          (((1 + (5 : ℚ)⁻¹) / (14 / 13)) * ((1 + (7 : ℚ)⁻¹) / (14 / 13))) := by
        have hbd := prod_bound_except S'' {5, 7} (14 / 13 : ℚ) (by norm_num) f (fun p => 1 + (p : ℚ)⁻¹)
          (fun _ _ => by dsimp only [f]; positivity)
          (fun p hp => by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num)
          (fun p hp => by
            have hpS := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
            constructor
            · intro _; exact hf_le_self p hpS
            · intro hp57
              have hp5 : p ≠ 5 := fun h => hp57 (by simp [h])
              have hp7 : p ≠ 7 := fun h => hp57 (by simp [h])
              have := (hf_le_self p hpS).trans (hratio_mono (by omega) (hge13 p hp hp5 hp7)); norm_num at this; exact this)
        rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hbd
        exact hbd
      by_cases he11 : n.factorization 11 % 2 = 1
      · have hv11 : 2 ≤ v 11 := hv_ge2 11 h11mem (by decide) he11
        have hS''_card : S''.card ≤ 3 := by omega
        have hf11 : f 11 ≤ 12 / 11 := by have := hf_le_self 11 h11mem; norm_num at this; exact this
        have hpow : (14 / 13 : ℚ) ^ S''.card ≤ (14 / 13 : ℚ) ^ 3 := pow_le_pow_right₀ (by norm_num) hS''_card
        have hP_le : ∏ p ∈ S'', f p ≤ 672 / 455 := by
          have h1 := mul_le_mul_of_nonneg_right hpow (by norm_num : (0 : ℚ) ≤ ((1 + (5 : ℚ)⁻¹) / (14 / 13)) * ((1 + (7 : ℚ)⁻¹) / (14 / 13)))
          norm_num at h1; linarith
        have h12 : f 3 * f 11 ≤ (10 / 9) * (12 / 11) := mul_le_mul hf3 hf11 hf11_nn (by norm_num)
        have h123 : f 3 * f 11 * ∏ p ∈ S'', f p ≤ (10 / 9) * (12 / 11) * (672 / 455) :=
          mul_le_mul h12 hP_le hP_nn (by norm_num)
        norm_num at h123; linarith
      · have hv11 : 1 ≤ v 11 := hv_ge1 11 h11mem
        have hS''_card : S''.card ≤ 4 := by omega
        have hf11 : f 11 ≤ 122 / 121 := by have := hf_le_sq 11 h11mem (by omega); norm_num at this; exact this
        have hpow : (14 / 13 : ℚ) ^ S''.card ≤ (14 / 13 : ℚ) ^ 4 := pow_le_pow_right₀ (by norm_num) hS''_card
        have hP_le : ∏ p ∈ S'', f p ≤ 9408 / 5915 := by
          have h1 := mul_le_mul_of_nonneg_right hpow (by norm_num : (0 : ℚ) ≤ ((1 + (5 : ℚ)⁻¹) / (14 / 13)) * ((1 + (7 : ℚ)⁻¹) / (14 / 13)))
          norm_num at h1; linarith
        have h12 : f 3 * f 11 ≤ (10 / 9) * (122 / 121) := mul_le_mul hf3 hf11 hf11_nn (by norm_num)
        have h123 : f 3 * f 11 * ∏ p ∈ S'', f p ≤ (10 / 9) * (122 / 121) * (9408 / 5915) :=
          mul_le_mul h12 hP_le hP_nn (by norm_num)
        norm_num at h123; linarith

end W81P_Erdos1052_R1H2R1H1R1H1R1H1R1H2R1H3R1H3R3H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R3.H2 :=
  W81P_Erdos1052_R1H2R1H1R1H1R1H1R1H2R1H3R1H3R3H2.sol
