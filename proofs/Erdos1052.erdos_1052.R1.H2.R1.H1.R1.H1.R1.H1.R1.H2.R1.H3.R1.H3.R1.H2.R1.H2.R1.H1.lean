import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1

namespace OMA.OddExponentFourPrimes

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

private theorem exists_prime_mod3_2 :
    ∀ n : ℕ, n % 3 = 2 → ∃ s : ℕ, s.Prime ∧ s ∣ n ∧ s % 3 = 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hne1 : n ≠ 1 := by omega
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hne1
    by_cases hp2 : p % 3 = 2
    · exact ⟨p, hp, hpn, hp2⟩
    · rcases hpn with ⟨k, rfl⟩
      have hpos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp at hn
        · exact hk
      have hlt : k < p * k := by
        simpa [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hpos
      have hm : (p * k) % 3 = ((p % 3) * (k % 3)) % 3 := Nat.mul_mod p k 3
      have hp3 : p % 3 < 3 := Nat.mod_lt p (by decide)
      have hk3 : k % 3 < 3 := Nat.mod_lt k (by decide)
      have hk2 : k % 3 = 2 := by
        have hpr : p % 3 = 0 ∨ p % 3 = 1 := by omega
        rcases hpr with h0 | h1
        · rw [h0, zero_mul, Nat.zero_mod] at hm; omega
        · rw [h1, one_mul, Nat.mod_mod] at hm; omega
      obtain ⟨s, hsp, hsk, hs2⟩ := ih k hlt hk2
      exact ⟨s, hsp, hsk.trans (dvd_mul_left k p), hs2⟩

private theorem neg_two_sq_mod_eight {q p : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hpodd : Odd p) (hd : q ∣ 2 ^ p + 1) : q % 8 = 1 ∨ q % 8 = 3 := by
  letI : Fact q.Prime := ⟨hq⟩
  rcases hpodd with ⟨k, rfl⟩
  have hz : ((2 ^ (2 * k + 1) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have heq : (2 : ZMod q) * ((2 : ZMod q) ^ k) ^ 2 = -1 := by
    push_cast at hz
    have hpow : (2 : ZMod q) ^ (2 * k + 1) = (2 : ZMod q) * ((2 : ZMod q) ^ k) ^ 2 := by
      rw [pow_succ, mul_comm 2 k, pow_mul]; ring
    rw [hpow] at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hsq : IsSquare (-2 : ZMod q) := by
    refine ⟨(2 : ZMod q) * (2 : ZMod q) ^ k, ?_⟩
    linear_combination 2 * heq.symm
  exact (ZMod.exists_sq_eq_neg_two_iff (p := q) hq2).mp hsq

private theorem exists_prime_mod8_3 :
    ∀ n : ℕ, n % 8 = 3 → (∀ q : ℕ, q.Prime → q ∣ n → q % 8 = 1 ∨ q % 8 = 3) →
      ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q % 8 = 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hall
    have hne1 : n ≠ 1 := by omega
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hne1
    rcases hall p hp hpn with hp1 | hp3
    · rcases hpn with ⟨k, rfl⟩
      have hpos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp at hn
        · exact hk
      have hlt : k < p * k := by
        simpa [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hpos
      have hm : (p * k) % 8 = ((p % 8) * (k % 8)) % 8 := Nat.mul_mod p k 8
      have hk8 : k % 8 = 3 := by rw [hp1, one_mul, Nat.mod_mod] at hm; omega
      obtain ⟨q, hq, hqk, hq3⟩ := ih k hlt hk8 (fun r hr hrk => hall r hr (hrk.trans (dvd_mul_left k p)))
      exact ⟨q, hq, hqk.trans (dvd_mul_left k p), hq3⟩
    · exact ⟨p, hp, hpn, hp3⟩

private theorem two_pow_add_one_dvd_odd_mul {a b : ℕ} (hb : Odd b) :
    2 ^ a + 1 ∣ 2 ^ (a * b) + 1 := by
  rw [pow_mul]
  simpa using hb.nat_add_dvd_pow_add_pow (2 ^ a) 1

private theorem three_dvd_two_pow_odd_add_one {m : ℕ} (hm : Odd m) : 3 ∣ 2 ^ m + 1 := by
  rcases hm with ⟨k, rfl⟩
  have hmod : (2 ^ (2 * k + 1) + 1) % 3 = 0 := by
    rw [Nat.add_mod, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod (2 ^ 2)]
    norm_num
  exact Nat.dvd_of_mod_eq_zero hmod

private theorem not_nine_dvd_two_pow_prime_add_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    ¬ 9 ∣ 2 ^ p + 1 := by
  have hp6 : p % 6 = 1 ∨ p % 6 = 5 := by
    have h2 : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
    have h3 : p % 3 ≠ 0 := by
      intro h0
      have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
    omega
  have hmod : (2 ^ p + 1) % 9 = (2 ^ (p % 6) + 1) % 9 := by
    rw [Nat.add_mod, ← Nat.div_add_mod p 6, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2 ^ 6)]
    norm_num
  rcases hp6 with h1 | h5
  · rw [h1] at hmod; norm_num at hmod; omega
  · rw [h5] at hmod; norm_num at hmod; omega

private theorem coprime_quot_two_pow_add_one {p1 p2 : ℕ}
    (hp1 : p1.Prime) (hp1_2 : p1 ≠ 2) (hp1_3 : p1 ≠ 3)
    (hp2 : p2.Prime) (hp2_2 : p2 ≠ 2) (hp2_3 : p2 ≠ 3)
    (hne : p1 ≠ p2) :
    ∀ q : ℕ, q.Prime → q ∣ (2 ^ p1 + 1) / 3 → q ∣ (2 ^ p2 + 1) / 3 → False := by
  intro q hq hq1 hq2
  have h3p1 : 3 ∣ 2 ^ p1 + 1 := three_dvd_two_pow_odd_add_one (hp1.odd_of_ne_two hp1_2)
  have h3p2 : 3 ∣ 2 ^ p2 + 1 := three_dvd_two_pow_odd_add_one (hp2.odd_of_ne_two hp2_2)
  have hq3 : q ≠ 3 := by
    rintro rfl
    have h9 : 9 ∣ 2 ^ p1 + 1 := by
      rw [← Nat.mul_div_cancel' h3p1]
      exact mul_dvd_mul_left 3 hq1
    exact not_nine_dvd_two_pow_prime_add_one hp1 hp1_2 hp1_3 h9
  have hd1 : q ∣ 2 ^ p1 + 1 := hq1.trans (Nat.div_dvd_of_dvd h3p1)
  have hd2 : q ∣ 2 ^ p2 + 1 := hq2.trans (Nat.div_dvd_of_dvd h3p2)
  have hq2' : q ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2 ^ p1 := dvd_pow_self 2 hp1.ne_zero
    omega
  letI : Fact q.Prime := ⟨hq⟩
  have hneg1 : (2 : ZMod q) ^ p1 = -1 := by
    have hz : ((2 ^ p1 + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd1
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hneg2 : (2 : ZMod q) ^ p2 = -1 := by
    have hz : ((2 ^ p2 + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd2
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hsq1 : (2 : ZMod q) ^ (2 * p1) = 1 := by rw [mul_comm, pow_mul, hneg1]; norm_num
  have hsq2 : (2 : ZMod q) ^ (2 * p2) = 1 := by rw [mul_comm, pow_mul, hneg2]; norm_num
  have hord1 : orderOf (2 : ZMod q) ∣ 2 * p1 := orderOf_dvd_of_pow_eq_one hsq1
  have hord2 : orderOf (2 : ZMod q) ∣ 2 * p2 := orderOf_dvd_of_pow_eq_one hsq2
  have hgcd : Nat.gcd (2 * p1) (2 * p2) = 2 := by
    rw [Nat.gcd_mul_left, (Nat.coprime_primes hp1 hp2).mpr hne, mul_one]
  have hord_dvd2 : orderOf (2 : ZMod q) ∣ 2 := hgcd ▸ Nat.dvd_gcd hord1 hord2
  have h2sq : (2 : ZMod q) ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd2
  have h3z : ((3 : ℕ) : ZMod q) = 0 := by
    have : (2 : ZMod q) ^ 2 - 1 = 0 := sub_eq_zero.mpr h2sq
    have h4 : ((3 : ℕ) : ZMod q) = (2 : ZMod q) ^ 2 - 1 := by norm_num
    rw [h4, this]
  have hd3 : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h3z
  exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hd3)

end OMA.OddExponentFourPrimes

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  classical
  intro M P hModd hP E
  have hMpos : 0 < M := by rcases hModd with ⟨k, rfl⟩; omega
  obtain ⟨S1, S2, S3, S4, _, _, _, _⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts
      (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩)
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow (e := 5) Nat.prime_three)
      E
  let B := P.filter (fun s => 3 ∣ s + 1)
  have h3_bound : ∀ k : ℕ, 3 ^ k ∣ 2 ^ M + 1 → B.card + k ≤ 5 := by
    intro k hk
    have h3B : 3 ^ B.card ∣ ∏ q ∈ P, (q + 1) := by
      have hd1 : ∏ _s ∈ B, (3 : ℕ) ∣ ∏ s ∈ B, (s + 1) :=
        Finset.prod_dvd_prod_of_dvd _ _ (fun s hs => (Finset.mem_filter.mp hs).2)
      rw [Finset.prod_const] at hd1
      exact hd1.trans (Finset.prod_dvd_prod_of_subset _ _ (fun q => q + 1) (Finset.filter_subset _ _))
    have h3LHS : 3 ^ (B.card + k) ∣ (2 ^ M + 1) * 256 * ∏ q ∈ P, (q + 1) := by
      rw [pow_add, mul_comm (3 ^ B.card)]
      have hm := mul_dvd_mul hk h3B
      have hre : (2 ^ M + 1) * 256 * ∏ q ∈ P, (q + 1) = 256 * ((2 ^ M + 1) * ∏ q ∈ P, (q + 1)) := by ring
      rw [hre]
      exact dvd_mul_of_dvd_right hm 256
    rw [E] at h3LHS
    have hcop : Nat.Coprime (3 ^ (B.card + k)) (2 ^ (M + 1) * ∏ q ∈ P, q) := by
      apply Nat.Coprime.pow_left
      apply Nat.Coprime.mul_right
      · exact (Nat.prime_three.coprime_iff_not_dvd.mpr (by decide)).pow_right _
      · exact Nat.Coprime.prod_right (fun q hq =>
          Nat.prime_three.coprime_iff_not_dvd.mpr (fun hd =>
            (hP q hq).2.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP q hq).1).mp hd).symm))
    have hre2 : 2 ^ (M + 1) * 243 * ∏ q ∈ P, q = (2 ^ (M + 1) * ∏ q ∈ P, q) * 3 ^ 5 := by ring
    rw [hre2] at h3LHS
    have hd5 : 3 ^ (B.card + k) ∣ 3 ^ 5 := hcop.dvd_of_dvd_mul_left h3LHS
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp hd5
  -- For each prime p ∈ M.primeFactors.erase 3, extract a prime q_p ∣ (2^p+1)/3 with q_p % 8 = 3, q_p ∈ P
  let A := M.primeFactors.erase 3
  have hex_q : ∀ p ∈ A, ∃ q ∈ P, q.Prime ∧ q ∣ (2 ^ p + 1) / 3 ∧ q % 8 = 3 := by
    intro p hpA
    have hp3 : p ≠ 3 := (Finset.mem_erase.mp hpA).1
    have hpM := Finset.mem_of_mem_erase hpA
    have hpp := Nat.prime_of_mem_primeFactors hpM
    have hp_dvd := Nat.dvd_of_mem_primeFactors hpM
    have hp2 : p ≠ 2 := by
      rintro rfl
      rcases hModd with ⟨k, hk⟩
      have : 2 ∣ 2 * k + 1 := hk ▸ hp_dvd
      omega
    have hpodd : Odd p := hpp.odd_of_ne_two hp2
    have h3p : 3 ∣ 2 ^ p + 1 := OMA.OddExponentFourPrimes.three_dvd_two_pow_odd_add_one hpodd
    have hp_ge5 : 5 ≤ p := by
      have := hpp.two_le
      have hp4 : p ≠ 4 := by rintro rfl; exact absurd hpp (by decide)
      omega
    let Np := (2 ^ p + 1) / 3
    have hNp_mul : 3 * Np = 2 ^ p + 1 := Nat.mul_div_cancel' h3p
    have hNp_mod8 : Np % 8 = 3 := by
      have h8 : 8 ∣ 2 ^ p := Nat.pow_dvd_pow 2 (by omega : 3 ≤ p)
      have h1 : (2 ^ p + 1) % 8 = 1 := by omega
      have h2 : (3 * Np) % 8 = 1 := hNp_mul.symm ▸ h1
      omega
    have hall : ∀ q : ℕ, q.Prime → q ∣ Np → q % 8 = 1 ∨ q % 8 = 3 := by
      intro q hq hqNp
      have hq2p : q ∣ 2 ^ p + 1 := hqNp.trans (Nat.div_dvd_of_dvd h3p)
      have hq2 : q ≠ 2 := by
        rintro rfl
        have : 2 ∣ 2 ^ p := dvd_pow_self 2 hpp.ne_zero
        omega
      exact OMA.OddExponentFourPrimes.neg_two_sq_mod_eight hq hq2 hpodd hq2p
    obtain ⟨q, hq, hqNp, hq8⟩ := OMA.OddExponentFourPrimes.exists_prime_mod8_3 Np hNp_mod8 hall
    have hq2 : q ≠ 2 := by omega
    have hq3 : q ≠ 3 := by
      rintro rfl
      have h9 : 9 ∣ 2 ^ p + 1 := by
        rw [← hNp_mul]
        exact mul_dvd_mul_left 3 hqNp
      exact OMA.OddExponentFourPrimes.not_nine_dvd_two_pow_prime_add_one hpp hp2 hp3 h9
    have hq3' : q ∉ ({3} : Finset ℕ) := by simpa using hq3
    rcases hp_dvd with ⟨u, hu⟩
    have huodd : Odd u := by
      rcases Nat.even_or_odd u with ⟨t, ht⟩ | huo
      · exfalso
        rcases hModd with ⟨k, hk⟩
        have : 2 ∣ 2 * k + 1 := ⟨p * t, by rw [← hk, hu, ht]; ring⟩
        omega
      · exact huo
    have hqM : q ∣ 2 ^ M + 1 :=
      (hqNp.trans (Nat.div_dvd_of_dvd h3p)).trans (hu ▸ OMA.OddExponentFourPrimes.two_pow_add_one_dvd_odd_mul huodd)
    have hqP : q ∈ P := S2 q hq hq2 hq3' hqM
    exact ⟨q, hqP, hq, hqNp, hq8⟩
  choose! qf hqP hqPr hqNp hq8 using hex_q
  -- Now map each p ∈ A to an element f(p) ∈ B: either qf p (if 3 ∣ qf p + 1) or a prime r ∣ (qf p + 1)/4 with r % 3 = 2
  have hex_s : ∀ p ∈ A, ∃ s ∈ B, (s = qf p ∧ s ∣ 2 ^ M + 1) ∨ (¬ s ∣ 2 ^ M + 1 ∧ s ∣ qf p + 1) := by
    intro p hpA
    have hpM := Finset.mem_of_mem_erase hpA
    have hpp := Nat.prime_of_mem_primeFactors hpM
    have hp_dvd := Nat.dvd_of_mem_primeFactors hpM
    have hp2 : p ≠ 2 := by
      rintro rfl
      rcases hModd with ⟨k, hk⟩
      have : 2 ∣ 2 * k + 1 := hk ▸ hp_dvd
      omega
    have h3p : 3 ∣ 2 ^ p + 1 := OMA.OddExponentFourPrimes.three_dvd_two_pow_odd_add_one (hpp.odd_of_ne_two hp2)
    rcases hp_dvd with ⟨u, hu⟩
    have huodd : Odd u := by
      rcases Nat.even_or_odd u with ⟨t, ht⟩ | huo
      · exfalso
        rcases hModd with ⟨k, hk⟩
        have : 2 ∣ 2 * k + 1 := ⟨p * t, by rw [← hk, hu, ht]; ring⟩
        omega
      · exact huo
    have hqM : qf p ∣ 2 ^ M + 1 :=
      ((hqNp p hpA).trans (Nat.div_dvd_of_dvd h3p)).trans
        (hu ▸ OMA.OddExponentFourPrimes.two_pow_add_one_dvd_odd_mul huodd)
    by_cases h3q : 3 ∣ qf p + 1
    · exact ⟨qf p, Finset.mem_filter.mpr ⟨hqP p hpA, h3q⟩, Or.inl ⟨rfl, hqM⟩⟩
    · have hq3 : qf p ≠ 3 := (hP (qf p) (hqP p hpA)).2.2
      have hqmod3 : qf p % 3 = 1 := by
        have hnd : ¬ 3 ∣ qf p := fun hd =>
          hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hqPr p hpA)).mp hd).symm
        omega
      have hqmod8 := hq8 p hpA
      let m := (qf p + 1) / 4
      have hm_eq : 4 * m = qf p + 1 := by dsimp [m]; omega
      have hm_odd : m % 2 = 1 := by dsimp [m]; omega
      have hm_mod3 : m % 3 = 2 := by dsimp [m]; omega
      obtain ⟨r, hrp, hrm, hr3⟩ := OMA.OddExponentFourPrimes.exists_prime_mod3_2 m hm_mod3
      have hr2 : r ≠ 2 := by
        rintro rfl
        have : m % 2 = 0 := Nat.mod_eq_zero_of_dvd hrm
        omega
      have hr_ne3 : r ≠ 3 := by omega
      have hr3' : r ∉ ({3} : Finset ℕ) := by simpa using hr_ne3
      have hr_dvd : r ∣ qf p + 1 := hrm.trans ⟨4, by rw [mul_comm, hm_eq]⟩
      have hrP : r ∈ P := S1 r hrp hr2 hr3' (qf p) (hqP p hpA) hr_dvd
      have hrNM : ¬ r ∣ 2 ^ M + 1 := fun hM => S4 r hrp hr2 hr3' hM (qf p) (hqP p hpA) hr_dvd
      exact ⟨r, Finset.mem_filter.mpr ⟨hrP, by omega⟩, Or.inr ⟨hrNM, hr_dvd⟩⟩
  choose! sf hsfB hsfSpec using hex_s
  have hinj : Set.InjOn sf (A : Set ℕ) := by
    intro p1 hp1 p2 hp2 heq
    by_contra hne
    have hq_ne : qf p1 ≠ qf p2 := by
      intro hqeq
      have hp1M := Finset.mem_of_mem_erase hp1
      have hp2M := Finset.mem_of_mem_erase hp2
      have hpp1 := Nat.prime_of_mem_primeFactors hp1M
      have hpp2 := Nat.prime_of_mem_primeFactors hp2M
      have hp1_2 : p1 ≠ 2 := by
        rintro rfl; rcases hModd with ⟨k, hk⟩
        have : 2 ∣ 2 * k + 1 := hk ▸ Nat.dvd_of_mem_primeFactors hp1M; omega
      have hp2_2 : p2 ≠ 2 := by
        rintro rfl; rcases hModd with ⟨k, hk⟩
        have : 2 ∣ 2 * k + 1 := hk ▸ Nat.dvd_of_mem_primeFactors hp2M; omega
      exact OMA.OddExponentFourPrimes.coprime_quot_two_pow_add_one
        hpp1 hp1_2 (Finset.mem_erase.mp hp1).1
        hpp2 hp2_2 (Finset.mem_erase.mp hp2).1 hne
        (qf p1) (hqPr p1 hp1) (hqNp p1 hp1) (hqeq ▸ hqNp p2 hp2)
    rcases hsfSpec p1 hp1 with ⟨h1eq, h1M⟩ | ⟨h1NM, h1dvd⟩
    · rcases hsfSpec p2 hp2 with ⟨h2eq, _⟩ | ⟨h2NM, _⟩
      · exact hq_ne (h1eq.symm.trans (heq.trans h2eq))
      · exact h2NM (heq ▸ h1M)
    · rcases hsfSpec p2 hp2 with ⟨_, h2M⟩ | ⟨_, h2dvd⟩
      · exact h1NM (heq.symm ▸ h2M)
      · have hsP : sf p1 ∈ P := (Finset.mem_filter.mp (hsfB p1 hp1)).1
        obtain ⟨hsp, hs2, hs3⟩ := hP (sf p1) hsP
        have hs3' : sf p1 ∉ ({3} : Finset ℕ) := by simpa using hs3
        exact hq_ne (S3 (sf p1) hsp hs2 hs3' (qf p1) (hqP p1 hp1) (qf p2) (hqP p2 hp2) h1dvd (heq ▸ h2dvd))
  have hA_le_B : A.card ≤ B.card := Finset.card_le_card_of_injOn sf (fun p hp => hsfB p hp) hinj
  by_cases h3M : 3 ∈ M.primeFactors
  · have h3dvd : 3 ∣ M := Nat.dvd_of_mem_primeFactors h3M
    rcases h3dvd with ⟨u, hu⟩
    have huodd : Odd u := by
      rcases Nat.even_or_odd u with ⟨t, ht⟩ | huo
      · exfalso; rcases hModd with ⟨k, hk⟩
        have : 2 ∣ 2 * k + 1 := ⟨3 * t, by rw [← hk, hu, ht]; ring⟩; omega
      · exact huo
    have h9 : 3 ^ 2 ∣ 2 ^ M + 1 := by
      simpa [hu] using OMA.OddExponentFourPrimes.two_pow_add_one_dvd_odd_mul (a := 3) huodd
    have hB3 := h3_bound 2 h9
    have hcard : A.card + 1 = M.primeFactors.card := by
      dsimp [A]
      have := Finset.card_erase_add_one h3M
      exact this
    omega
  · have h3_1 : 3 ^ 1 ∣ 2 ^ M + 1 := by
      simpa using OMA.OddExponentFourPrimes.three_dvd_two_pow_odd_add_one hModd
    have hB4 := h3_bound 1 h3_1
    have hcard : A = M.primeFactors := Finset.erase_eq_of_notMem h3M
    rw [hcard] at hA_le_B
    omega
