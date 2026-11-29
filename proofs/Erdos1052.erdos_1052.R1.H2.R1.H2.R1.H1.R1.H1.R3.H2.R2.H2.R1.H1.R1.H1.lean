import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1_H1_R1
import Mathlib

/-!
Proof of `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H2.R2.H2.R1.H1.R1.H1`:
Exact cancellation identity `M / gcd(M, 2^M + 1) = (a / gcd(a, 2^a + 1)) * ∏_{q ∈ D} q^(v_q(a))`,
support bound `D.card ≤ 516` via the `{274177, 137089}` rational ceiling, and order-divisibility
witness `∃ p ∈ G, p ∈ S ∧ 3329 ≤ p ∧ 768 * p ∣ q - 1` (hence `2556673 ≤ q`).
-/

namespace OMA.Proof_Erdos1052_Up83002_H1

open Finset
open scoped BigOperators Classical

private lemma unitary_perfect_prod_eq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  have hpos : 0 < n := hn.2
  have hproper : ∑ i ∈ Erdos1052.properUnitaryDivisors n, i = n := hn.1
  have hdiv_eq_ins : n.divisors.filter (fun d => Nat.Coprime d (n / d)) =
      insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hcop⟩
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd hpos
      have hd_le : d ≤ n := Nat.le_of_dvd hpos hdvd
      rcases eq_or_lt_of_le hd_le with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hd_pos, hlt⟩, hdvd, hcop⟩
    · rintro (hd_eq | ⟨⟨_, _⟩, hdvd, hcop⟩)
      · rw [hd_eq]; exact ⟨⟨dvd_refl n, hpos.ne'⟩, by rw [Nat.div_self hpos]; exact Nat.coprime_one_right n⟩
      · exact ⟨⟨hdvd, hpos.ne'⟩, hcop⟩
  have hn_not : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have hsum : ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), d = 2 * n := by
    rw [hdiv_eq_ins, Finset.sum_insert hn_not, hproper, two_mul]
  have hbij :
      (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) =
        ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), d := by
    have hcomm : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
        ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) :=
      Finset.prod_congr rfl fun p _ => add_comm 1 _
    rw [hcomm, Finset.prod_add]
    have hterm : ∀ S ∈ n.primeFactors.powerset,
        (∏ p ∈ S, p ^ n.factorization p) * (∏ p ∈ n.primeFactors \ S, (1 : ℕ)) =
          ∏ p ∈ S, p ^ n.factorization p := by
      intro S _; simp
    rw [Finset.sum_congr rfl hterm]
    apply Finset.sum_bij (fun S _ => ∏ p ∈ S, p ^ n.factorization p)
    · intro S hS
      rw [Finset.mem_powerset] at hS
      have hsplit : (∏ p ∈ S, p ^ n.factorization p) *
          (∏ p ∈ n.primeFactors \ S, p ^ n.factorization p) = n := by
        rw [mul_comm, Finset.prod_sdiff hS]
        exact Nat.prod_factorization_pow_eq_self hpos.ne'
      have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := ⟨_, hsplit.symm⟩
      have hd_pos : 0 < ∏ p ∈ S, p ^ n.factorization p :=
        Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (hS hp)).pos _
      have hdiv_eq : n / (∏ p ∈ S, p ^ n.factorization p) =
          ∏ p ∈ n.primeFactors \ S, p ^ n.factorization p := by
        have h1 := Nat.mul_div_cancel_left (∏ p ∈ n.primeFactors \ S, p ^ n.factorization p) hd_pos
        rwa [hsplit] at h1
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hpos.ne'⟩, ?_⟩
      rw [hdiv_eq]
      apply Nat.Coprime.prod_left; intro p hpS
      apply Nat.Coprime.prod_right; intro q hqS
      have hne : p ≠ q := fun h => (Finset.mem_sdiff.mp hqS).2 (h ▸ hpS)
      have hpp := Nat.prime_of_mem_primeFactors (hS hpS)
      have hpq := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hqS).1
      exact ((Nat.coprime_primes hpp hpq).mpr hne).pow _ _
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [Finset.mem_powerset] at hS₁ hS₂
      ext p
      constructor <;> intro hp
      · have hpp := Nat.prime_of_mem_primeFactors (hS₁ hp)
        have hvp_pos : 0 < n.factorization p :=
          Nat.Prime.factorization_pos_of_dvd hpp hpos.ne' (Nat.dvd_of_mem_primeFactors (hS₁ hp))
        have hpdvd : p ∣ ∏ q ∈ S₂, q ^ n.factorization q := by
          rw [← heq]
          exact dvd_trans (dvd_pow_self p hvp_pos.ne') (Finset.dvd_prod_of_mem _ hp)
        obtain ⟨q, hqS₂, hpq⟩ := hpp.prime.dvd_finsetProd_iff _ |>.mp hpdvd
        have hqp := Nat.prime_of_mem_primeFactors (hS₂ hqS₂)
        have : p = q := (Nat.prime_dvd_prime_iff_eq hpp hqp).mp (hpp.dvd_of_dvd_pow hpq)
        rwa [this]
      · have hpp := Nat.prime_of_mem_primeFactors (hS₂ hp)
        have hvp_pos : 0 < n.factorization p :=
          Nat.Prime.factorization_pos_of_dvd hpp hpos.ne' (Nat.dvd_of_mem_primeFactors (hS₂ hp))
        have hpdvd : p ∣ ∏ q ∈ S₁, q ^ n.factorization q := by
          rw [heq]
          exact dvd_trans (dvd_pow_self p hvp_pos.ne') (Finset.dvd_prod_of_mem _ hp)
        obtain ⟨q, hqS₁, hpq⟩ := hpp.prime.dvd_finsetProd_iff _ |>.mp hpdvd
        have hqp := Nat.prime_of_mem_primeFactors (hS₁ hqS₁)
        have : p = q := (Nat.prime_dvd_prime_iff_eq hpp hqp).mp (hpp.dvd_of_dvd_pow hpq)
        rwa [this]
    · intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdiv, hcop⟩
      rcases Nat.mem_divisors.mp hdiv with ⟨hdvd, _⟩
      have hd_ne : d ≠ 0 := fun h => hpos.ne' (zero_dvd_iff.mp (h ▸ hdvd))
      refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdvd hpos.ne'), ?_⟩
      have hfac_eq : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
        have hpnd : ¬ p ∣ n / d := fun h =>
          hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpd h)
        have hnd_ne : n / d ≠ 0 := by
          intro hz
          have := Nat.mul_div_cancel' hdvd
          rw [hz, mul_zero] at this
          exact hpos.ne' this.symm
        have hmul := Nat.mul_div_cancel' hdvd
        have h1 := congrArg (fun m => m.factorization p) hmul
        rw [Nat.factorization_mul hd_ne hnd_ne, Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hpnd, add_zero] at h1
        exact h1.symm
      rw [Finset.prod_congr rfl fun p hp => by rw [hfac_eq p hp]]
      exact Nat.prod_factorization_pow_eq_self hd_ne
    · intro _ _; rfl
  exact ⟨hpos, hbij.trans hsum⟩

/-- LTE for `2^m + 1`: if an odd prime `p` divides both `m` and `2^m + 1`, then
`m.factorization p + 1 ≤ (2^m + 1).factorization p` (in particular `p^2 ∣ 2^m + 1` and
`p^(v_p(m)) ∣ 2^m + 1`). -/
private lemma lte_two_pow_add_one {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpm : p ∣ m) (hp2m : p ∣ 2 ^ m + 1) :
    m.factorization p + 1 ≤ (2 ^ m + 1).factorization p := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hm0 : m ≠ 0 := by
    intro h0; subst h0; simp at hp2m
    exact absurd (Nat.le_of_dvd (by decide) hp2m) (by have := hp.two_le; omega)
  set k := m.factorization p
  set b := ordCompl[p] m
  have hmb : p ^ k * b = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hk1 : 1 ≤ k := hp.factorization_pos_of_dvd hm0 hpm
  have h2b_dvd : p ∣ 2 ^ b + 1 := by
    have hpow_zmod : ∀ j : ℕ, ((2 ^ b : ZMod p) ^ (p ^ j)) = (2 ^ b : ZMod p) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
    apply (ZMod.natCast_eq_zero_iff (2 ^ b + 1) p).mp
    have h0 : ((2 ^ m + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hp2m
    rw [← hmb, mul_comm, pow_mul] at h0
    push_cast at h0 ⊢
    rw [hpow_zmod k] at h0
    exact h0
  -- Prove by induction on j: (2^b + 1).factorization p + j ≤ ((2^b)^(p^j) + 1).factorization p
  have hind : ∀ j : ℕ, 1 + j ≤ ((2 ^ b) ^ (p ^ j) + 1).factorization p := by
    intro j
    induction j with
    | zero =>
      simp only [pow_zero, pow_one, add_zero]
      exact (hp.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp h2b_dvd
    | succ j ih =>
      set x := (2 ^ b) ^ (p ^ j)
      have hxp : p ∣ x + 1 :=
        (hp.dvd_iff_one_le_factorization (Nat.succ_ne_zero x)).mpr
          (Nat.le_trans (Nat.le_add_right 1 j) ih)
      have hnx : ¬ p ∣ x := fun hd =>
        hp.not_dvd_one ((Nat.dvd_add_right hd).mp hxp)
      have hodd : Odd p := hp.odd_of_ne_two hp2
      have hstep := padicValNat.pow_add_pow (p := p) (x := x) (y := 1) (n := p) hodd hxp hnx hodd
      rw [one_pow, padicValNat_self] at hstep
      have heq : (2 ^ b) ^ (p ^ (j + 1)) + 1 = x ^ p + 1 := by
        dsimp only [x]; rw [pow_succ, pow_mul]
      rw [heq, Nat.factorization_def _ hp, hstep, ← Nat.factorization_def _ hp]
      omega
  have hfin := hind k
  rw [← pow_mul, mul_comm b (p ^ k), hmb] at hfin
  omega

/-- For any odd prime `p ∣ 2^m + 1` with `64 ∣ m` and `m % 128 = 64`:
`ord_p(2) = 2 * d` where `d ∣ m`, `Odd (m / d)`, `64 ∣ d`, and `256 ∣ p - 1`. -/
private lemma half_order_of_dvd_two_pow_add_one {p m : ℕ} (hp : p.Prime)
    (hp2m : p ∣ 2 ^ m + 1) (hm64 : m % 128 = 64) :
    let d := orderOf (2 : ZMod p) / 2
    0 < d ∧ Even (orderOf (2 : ZMod p)) ∧ d ∣ m ∧ Odd (m / d) ∧
      64 ∣ d ∧ 256 ∣ p - 1 ∧
      ∀ M : ℕ, M ∣ m → Odd (m / M) → (p ∣ 2 ^ M + 1 ↔ d ∣ M) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp_ne2 : p ≠ 2 := by
    intro h2; subst h2
    have h2pow : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right h2pow).mp hp2m)
  have h2m_neg1 : (2 : ZMod p) ^ m = -1 := by
    have h0 : ((2 ^ m + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hp2m
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro hz
    have h2d : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2d
    exact hp_ne2 this
  have hord_dvd_2m : orderOf (2 : ZMod p) ∣ 2 * m := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, h2m_neg1]; norm_num
  have hord_ndvd_m : ¬ orderOf (2 : ZMod p) ∣ m := by
    intro hd
    have h1 : (2 : ZMod p) ^ m = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    rw [h2m_neg1] at h1
    have h2zero : (2 : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by linear_combination -h1
      simpa [one_add_one_eq_two] using this
    exact h2_ne0 h2zero
  have hord_pos : 0 < orderOf (2 : ZMod p) := by
    apply orderOf_pos_iff.mpr
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * m, by omega, by rw [mul_comm, pow_mul, h2m_neg1]; norm_num⟩
  have hord_even : Even (orderOf (2 : ZMod p)) := by
    by_contra hnot
    have hodd : Odd (orderOf (2 : ZMod p)) := Nat.not_even_iff_odd.mp hnot
    have hcop : Nat.Coprime (orderOf (2 : ZMod p)) 2 := by
      rw [Nat.coprime_two_right]; exact hodd
    exact hord_ndvd_m (hcop.dvd_of_dvd_mul_left hord_dvd_2m)
  obtain ⟨d0, hd0⟩ := hord_even
  have hd_eq : orderOf (2 : ZMod p) / 2 = d0 := by omega
  set d := orderOf (2 : ZMod p) / 2
  have h2d : orderOf (2 : ZMod p) = 2 * d := by omega
  have hd_pos : 0 < d := by omega
  have hd_dvd_m : d ∣ m := by
    rw [h2d] at hord_dvd_2m
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hord_dvd_2m
  have hmd_odd : Odd (m / d) := by
    rw [Nat.odd_iff]
    by_contra hev
    have h2q : 2 ∣ m / d := Nat.dvd_of_mod_eq_zero (by omega)
    have h2dm : 2 * d ∣ m := by
      obtain ⟨r, hr⟩ := h2q
      refine ⟨r, ?_⟩
      have hm := Nat.mul_div_cancel' hd_dvd_m
      rw [← hm, hr]; ring
    exact hord_ndvd_m (h2d.symm ▸ h2dm)
  have h64_d : 64 ∣ d := by
    have hm := Nat.mul_div_cancel' hd_dvd_m
    have h64m : 64 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    have hcop : Nat.Coprime 64 (m / d) := by
      have : Nat.Coprime (2 ^ 6) (m / d) :=
        (Nat.coprime_two_left.mpr hmd_odd).pow_left 6
      simpa using this
    exact hcop.dvd_of_dvd_mul_right (hm.symm ▸ h64m)
  have hord_dvd_pm1 : orderOf (2 : ZMod p) ∣ p - 1 := by
    apply orderOf_dvd_of_pow_eq_one
    exact ZMod.pow_card_sub_one_eq_one h2_ne0
  have h128_pm1 : 128 ∣ p - 1 := by
    have h1 : 128 ∣ 2 * d := by obtain ⟨t, ht⟩ := h64_d; exact ⟨t, by omega⟩
    exact dvd_trans h1 (h2d ▸ hord_dvd_pm1)
  have h256_pm1 : 256 ∣ p - 1 := by
    -- Since 8 ∣ p - 1, 2 is a square in ZMod p, so 2^((p-1)/2) = 1, hence orderOf 2 ∣ (p-1)/2!
    have hp8 : p % 8 = 1 := by
      obtain ⟨t, ht⟩ := h128_pm1
      have := hp.two_le; omega
    have hsq2 : IsSquare (2 : ZMod p) := by
      have hleg := legendreSym.at_two (p := p) hp_ne2
      have hp8Z : (p : ZMod 8) = 1 := by
        have h8 : (8 : ZMod 8) = 0 := rfl
        rw [← Nat.mod_add_div p 8, hp8]
        push_cast
        simp [h8]
      rw [hp8Z] at hleg
      have hchi : ZMod.χ₈ (1 : ZMod 8) = 1 := by decide
      rw [hchi] at hleg
      simpa using (legendreSym.eq_one_iff p (by exact_mod_cast h2_ne0)).mp hleg
    obtain ⟨u, hu⟩ := hsq2
    have hu_ne0 : u ≠ 0 := fun h => h2_ne0 (by rw [hu, h, mul_zero])
    have hev_pm1 : 2 ∣ p - 1 := dvd_trans (by decide : 2 ∣ 128) h128_pm1
    have h2_half : (2 : ZMod p) ^ ((p - 1) / 2) = 1 := by
      have hpow : (2 : ZMod p) ^ ((p - 1) / 2) = u ^ (p - 1) := by
        rw [hu, ← sq, ← pow_mul, Nat.mul_div_cancel' hev_pm1]
      rw [hpow]
      exact ZMod.pow_card_sub_one_eq_one hu_ne0
    have hord_half : orderOf (2 : ZMod p) ∣ (p - 1) / 2 := orderOf_dvd_of_pow_eq_one h2_half
    have h128_half : 128 ∣ (p - 1) / 2 :=
      dvd_trans (by obtain ⟨t, ht⟩ := h64_d; exact ⟨t, by omega⟩ : 128 ∣ 2 * d) (h2d ▸ hord_half)
    obtain ⟨t, ht⟩ := h128_half
    refine ⟨t, ?_⟩
    have := Nat.mul_div_cancel' hev_pm1
    omega
  have hiff : ∀ M : ℕ, M ∣ m → Odd (m / M) → (p ∣ 2 ^ M + 1 ↔ d ∣ M) := by
    intro M hMm hodd_mM
    constructor
    · intro hp2M
      have h2M_neg1 : (2 : ZMod p) ^ M = -1 := by
        have h0 : ((2 ^ M + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hp2M
        push_cast at h0
        exact eq_neg_of_add_eq_zero_left h0
      have h2d_2M : 2 * d ∣ 2 * M := by
        rw [← h2d]
        apply orderOf_dvd_of_pow_eq_one
        rw [mul_comm, pow_mul, h2M_neg1]; norm_num
      exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h2d_2M
    · intro hdM
      have hMd_odd : Odd (M / d) := by
        have hmul_div : (M / d) ∣ (m / d) := by
          obtain ⟨k, hk⟩ := hMm
          obtain ⟨r, hr⟩ := hdM
          refine ⟨k, ?_⟩
          have h1 : m = d * (r * k) := by rw [hk, hr]; ring
          have h2 : M / d = r := by rw [hr, Nat.mul_div_cancel_left r hd_pos]
          have h3 : m / d = r * k := by rw [h1, Nat.mul_div_cancel_left _ hd_pos]
          rw [h2, h3]
        obtain ⟨k, hk⟩ := hmul_div
        rw [Nat.odd_iff]
        by_contra hev
        have h2d1 : 2 ∣ M / d := Nat.dvd_of_mod_eq_zero (by omega)
        have h2m1 : 2 ∣ m / d := dvd_trans h2d1 ⟨k, hk⟩
        have := Nat.odd_iff.mp hmd_odd
        have := Nat.mod_eq_zero_of_dvd h2m1
        omega
      have h2d_neg1 : (2 : ZMod p) ^ d = -1 := by
        have hsq : ((2 : ZMod p) ^ d) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm d 2, ← h2d]
          exact pow_orderOf_eq_one _
        have hne1 : (2 : ZMod p) ^ d ≠ 1 := by
          intro h1
          have := orderOf_dvd_of_pow_eq_one h1
          have := Nat.le_of_dvd hd_pos this
          omega
        rcases sq_eq_one_iff.mp hsq with h1 | hm1
        · exact absurd h1 hne1
        · exact hm1
      apply (ZMod.natCast_eq_zero_iff (2 ^ M + 1) p).mp
      have hM_eq : d * (M / d) = M := Nat.mul_div_cancel' hdM
      rw [← hM_eq, pow_mul]
      push_cast
      rw [h2d_neg1, hMd_odd.neg_one_pow]
      ring
  exact ⟨hd_pos, ⟨d, by omega⟩, hd_dvd_m, hmd_odd, h64_d, h256_pm1, hiff⟩

private lemma p_ge_3329 {p a : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2)
    (hp2a : p ∣ 2 ^ a + 1) (ha64 : a % 128 = 64) : 3329 ≤ p := by
  have h256 := (half_order_of_dvd_two_pow_add_one hp hp2a ha64).2.2.2.2.2.1
  have hp_ge2 := hp.two_le
  by_contra hlt
  have hp_lt : p < 3329 := by omega
  obtain ⟨k, hk⟩ := h256
  have hk_lt : k < 13 := by omega
  -- Only k ∈ {1, 4, 7, 10} satisfy (256*k + 1) % 3 = 2, i.e., p ∈ {257, 1025, 1793, 2561}
  have hk_cases : k = 1 ∨ k = 4 ∨ k = 7 ∨ k = 10 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl
  · -- p = 257: 2^64 % 257 = 1, contradicting 2^d ≡ -1 (mod 257) with 64 ∣ d!
    have hp_eq : p = 257 := by omega
    subst hp_eq
    have h64_a : 64 ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨t, ht⟩ := h64_a
    have hmod1 : (2 ^ 64) % 257 = 1 := by decide
    have h2a_mod : (2 ^ a) % 257 = 1 := by
      rw [ht, pow_mul, Nat.pow_mod, hmod1, one_pow]; norm_num
    have h0 := Nat.mod_eq_zero_of_dvd hp2a
    rw [Nat.add_mod, h2a_mod] at h0
    omega
  · have hp_eq : p = 1025 := by omega
    subst hp_eq
    have := hp.eq_one_or_self_of_dvd 5 ⟨205, by norm_num⟩; omega
  · have hp_eq : p = 1793 := by omega
    subst hp_eq
    have := hp.eq_one_or_self_of_dvd 11 ⟨163, by norm_num⟩; omega
  · have hp_eq : p = 2561 := by omega
    subst hp_eq
    have := hp.eq_one_or_self_of_dvd 13 ⟨197, by norm_num⟩; omega

private lemma card_le_518_of_prod {S : Finset ℕ}
    (hSdom : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hSprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hanc : 274177 ∈ S ∨ 137089 ∈ S) : S.card ≤ 518 := by
  have hfactor_ge1 : ∀ z ∈ S, (1 : ℚ) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
    intro z hz
    have hz_ge := (hSdom z hz).2
    have hden : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ) := by
      have : ((S.card + 3 : ℕ) : ℚ) ≤ (z : ℚ) := Nat.cast_le.mpr hz_ge
      push_cast at this; linarith
    rw [one_le_div hden]
    have : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg _
    linarith
  have hsingle_le : ∀ z₀ ∈ S, ((z₀ : ℚ) + 1) / ((z₀ : ℚ) - 2 - (S.card : ℚ)) ≤ 2101 / 2097 := by
    intro z₀ hz₀
    have hprod_ge : ((z₀ : ℚ) + 1) / ((z₀ : ℚ) - 2 - (S.card : ℚ)) ≤
        ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
      rw [← Finset.mul_prod_erase S (fun z => ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) hz₀]
      have hrest_ge1 : ∀ U : Finset ℕ, U ⊆ S →
          (1 : ℚ) ≤ ∏ z ∈ U, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
        intro U hU
        induction U using Finset.induction_on with
        | empty => simp
        | @insert u U huU ih =>
          rw [Finset.prod_insert huU]
          have h1 := hfactor_ge1 u (hU (Finset.mem_insert_self u U))
          have h2 := ih fun x hx => hU (Finset.mem_insert_of_mem hx)
          nlinarith
      have h1 := hfactor_ge1 z₀ hz₀
      have h2 := hrest_ge1 (S.erase z₀) (Finset.erase_subset z₀ S)
      nlinarith
    exact hprod_ge.trans hSprod
  rcases hanc with h274 | h137
  · have hle := hsingle_le 274177 h274
    have hdom := (hSdom 274177 h274).2
    have hden : (0 : ℚ) < (274177 : ℚ) - 2 - (S.card : ℚ) := by
      have : ((S.card + 3 : ℕ) : ℚ) ≤ ((274177 : ℕ) : ℚ) := Nat.cast_le.mpr hdom
      rw [Nat.cast_add, Nat.cast_ofNat, Nat.cast_ofNat] at this; linarith
    have hle' : ((274177 : ℚ) + 1) / ((274177 : ℚ) - 2 - (S.card : ℚ)) ≤ 2101 / 2097 := by
      simpa using hle
    rw [div_le_div_iff₀ hden (by norm_num : (0 : ℚ) < 2097)] at hle'
    have hQ : (S.card : ℚ) < ((519 : ℕ) : ℚ) := by rw [Nat.cast_ofNat]; linarith
    have hN : S.card < 519 := Nat.cast_lt.mp hQ
    omega
  · have hle := hsingle_le 137089 h137
    have hdom := (hSdom 137089 h137).2
    have hden : (0 : ℚ) < (137089 : ℚ) - 2 - (S.card : ℚ) := by
      have : ((S.card + 3 : ℕ) : ℚ) ≤ ((137089 : ℕ) : ℚ) := Nat.cast_le.mpr hdom
      rw [Nat.cast_add, Nat.cast_ofNat, Nat.cast_ofNat] at this; linarith
    have hle' : ((137089 : ℚ) + 1) / ((137089 : ℚ) - 2 - (S.card : ℚ)) ≤ 2101 / 2097 := by
      simpa using hle
    rw [div_le_div_iff₀ hden (by norm_num : (0 : ℚ) < 2097)] at hle'
    have hQ : (S.card : ℚ) < ((519 : ℕ) : ℚ) := by rw [Nat.cast_ofNat]; linarith
    have hN : S.card < 519 := Nat.cast_lt.mp hQ
    omega

theorem solution_aux :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1_H1_R1.H1 := by
  intro n hn S hS hSdom hSprod ha64 hanc
  dsimp only
  set a := padicValNat 2 n
  set G := a.primeFactors.filter (fun p => p % 3 = 2 ∧ p ∣ 2 ^ a + 1)
  set M := ∏ p ∈ a.primeFactors \ G, p ^ a.factorization p
  set D := (a.primeFactors \ G).filter (fun q => q ∣ 2 ^ a + 1 ∧ ¬ q ∣ 2 ^ M + 1)
  have hn0 : n ≠ 0 := hn.2.ne'
  have ha_pos : 0 < a := by omega
  have ha0 : a ≠ 0 := by omega
  have hprod := (unitary_perfect_prod_eq hn).2
  have ha_eq_fac : a = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  have h2mem : 2 ∈ n.primeFactors := by
    have h2d : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr (by omega)
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hn0⟩
  have h2a_dvd_2n : 2 ^ a + 1 ∣ 2 * n := by
    rw [← hprod, ← Finset.mul_prod_erase _ _ h2mem, ha_eq_fac, add_comm]
    exact dvd_mul_right _ _
  -- M divides a and a / M is odd (since 2 ∉ G)
  have hGsub : G ⊆ a.primeFactors := Finset.filter_subset _ _
  have hM_mul : M * (∏ p ∈ G, p ^ a.factorization p) = a := by
    dsimp only [M]
    rw [Finset.prod_sdiff hGsub]
    exact Nat.prod_factorization_pow_eq_self ha0
  have hM_pos : 0 < M :=
    Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos _
  have hM_ne0 : M ≠ 0 := hM_pos.ne'
  have hM_dvd_a : M ∣ a := ⟨∏ p ∈ G, p ^ a.factorization p, hM_mul.symm⟩
  have ha_div_M : a / M = ∏ p ∈ G, p ^ a.factorization p := by
    have h1 := Nat.mul_div_cancel_left (∏ p ∈ G, p ^ a.factorization p) hM_pos
    rwa [hM_mul] at h1
  have ha_div_M_odd : Odd (a / M) := by
    rw [ha_div_M]
    have haux : ∀ U : Finset ℕ, U ⊆ G → Odd (∏ p ∈ U, p ^ a.factorization p) := by
      intro U hU
      induction U using Finset.induction_on with
      | empty => simp
      | @insert p U hpU ih =>
        rw [Finset.prod_insert hpU]
        have hpG := hU (Finset.mem_insert_self p U)
        have hp_pr := Nat.prime_of_mem_primeFactors (hGsub hpG)
        have hp2a := (Finset.mem_filter.mp hpG).2.2
        have hp_ne2 : p ≠ 2 := by
          intro h2; subst h2
          have h2p : 2 ∣ 2 ^ a := dvd_pow_self 2 ha0
          exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right h2p).mp hp2a)
        exact ((hp_pr.odd_of_ne_two hp_ne2).pow).mul (ih fun x hx => hU (Finset.mem_insert_of_mem hx))
    exact haux G (Finset.Subset.refl _)
  have h2M_dvd_2a : 2 ^ M + 1 ∣ 2 ^ a + 1 := by
    have hm := Nat.mul_div_cancel' hM_dvd_a
    conv_rhs => rw [← hm, pow_mul]
    simpa only [one_pow] using ha_div_M_odd.nat_add_dvd_pow_add_pow (2 ^ M) 1
  -- Factorization of M
  have hM_fac : ∀ p : ℕ, M.factorization p = if p ∈ a.primeFactors \ G then a.factorization p else 0 := by
    intro p
    dsimp only [M]
    rw [Nat.factorization_prod (fun r hr => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1).ne_zero),
      Finsupp.finsetSum_apply]
    by_cases hp : p ∈ a.primeFactors \ G
    · rw [if_pos hp, Finset.sum_eq_single p]
      · have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp_pr.factorization_self, mul_one]
      · intro r hr hrp
        have hr_pr := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          hr_pr.factorization, Finsupp.single_apply, if_neg hrp, mul_zero]
      · intro hnot; exact absurd hp hnot
    · rw [if_neg hp]
      refine Finset.sum_eq_zero fun r hr => ?_
      have hr_pr := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1
      have hne : r ≠ p := fun h => hp (h ▸ hr)
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        hr_pr.factorization, Finsupp.single_apply, if_neg hne, mul_zero]
  -- 1. Exact cancellation identity by prime-by-prime factorization equality
  have hid : M / Nat.gcd M (2 ^ M + 1) = (a / Nat.gcd a (2 ^ a + 1)) * ∏ q ∈ D, q ^ a.factorization q := by
    have hL_ne0 : M / Nat.gcd M (2 ^ M + 1) ≠ 0 := by
      have hg_le : Nat.gcd M (2 ^ M + 1) ≤ M := Nat.le_of_dvd hM_pos (Nat.gcd_dvd_left _ _)
      have hg_pos : 0 < Nat.gcd M (2 ^ M + 1) := Nat.gcd_pos_of_pos_left _ hM_pos
      exact (Nat.div_pos hg_le hg_pos).ne'
    have hR1_ne0 : a / Nat.gcd a (2 ^ a + 1) ≠ 0 := by
      have hg_le : Nat.gcd a (2 ^ a + 1) ≤ a := Nat.le_of_dvd ha_pos (Nat.gcd_dvd_left _ _)
      have hg_pos : 0 < Nat.gcd a (2 ^ a + 1) := Nat.gcd_pos_of_pos_left _ ha_pos
      exact (Nat.div_pos hg_le hg_pos).ne'
    have hD_ne0 : (∏ q ∈ D, q ^ a.factorization q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq =>
        pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1).ne_zero
    have hR_ne0 : (a / Nat.gcd a (2 ^ a + 1)) * (∏ q ∈ D, q ^ a.factorization q) ≠ 0 :=
      mul_ne_zero hR1_ne0 hD_ne0
    have hdiv_fac : ∀ (m : ℕ), 0 < m → ∀ p : ℕ,
        (m / Nat.gcd m (2 ^ m + 1)).factorization p =
          if p ∣ 2 ^ m + 1 then 0 else m.factorization p := by
      intro m hm0 p
      have hgdvd : Nat.gcd m (2 ^ m + 1) ∣ m := Nat.gcd_dvd_left _ _
      have hg_ne0 : Nat.gcd m (2 ^ m + 1) ≠ 0 := (Nat.gcd_pos_of_pos_left _ hm0).ne'
      have hq_ne0 : m / Nat.gcd m (2 ^ m + 1) ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd hm0 hgdvd) (Nat.gcd_pos_of_pos_left _ hm0)).ne'
      have hmul := Nat.mul_div_cancel' hgdvd
      have hfc := congrArg (fun x => x.factorization p) hmul
      rw [Nat.factorization_mul hg_ne0 hq_ne0, Finsupp.add_apply,
        Nat.factorization_gcd hm0.ne' (Nat.succ_ne_zero _), Finsupp.inf_apply] at hfc
      by_cases hp2m : p ∣ 2 ^ m + 1
      · rw [if_pos hp2m]
        by_cases hpm : p ∣ m
        · by_cases hpp : p.Prime
          · have hp_ne2 : p ≠ 2 := by
              intro h2; subst h2
              have h2p : 2 ∣ 2 ^ m := dvd_pow_self 2 hm0.ne'
              exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right h2p).mp hp2m)
            have hlte := lte_two_pow_add_one hpp hp_ne2 hpm hp2m
            have hmin : min (m.factorization p) ((2 ^ m + 1).factorization p) = m.factorization p :=
              min_eq_left (by omega)
            rw [hmin] at hfc; omega
          · rw [Nat.factorization_eq_zero_of_not_prime m hpp] at hfc; omega
        · rw [Nat.factorization_eq_zero_of_not_dvd hpm] at hfc; omega
      · rw [if_neg hp2m]
        rw [Nat.factorization_eq_zero_of_not_dvd hp2m, min_eq_right (Nat.zero_le _), zero_add] at hfc
        exact hfc
    have hD_fac : ∀ p : ℕ, (∏ q ∈ D, q ^ a.factorization q).factorization p =
        if p ∈ D then a.factorization p else 0 := by
      intro p
      rw [Nat.factorization_prod (fun q hq =>
        pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1).ne_zero),
        Finsupp.finsetSum_apply]
      by_cases hp : p ∈ D
      · rw [if_pos hp, Finset.sum_eq_single p]
        · have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp_pr.factorization_self, mul_one]
        · intro q hq hqp
          have hq_pr := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            hq_pr.factorization, Finsupp.single_apply, if_neg hqp, mul_zero]
        · intro hnot; exact absurd hp hnot
      · rw [if_neg hp]
        refine Finset.sum_eq_zero fun q hq => ?_
        have hq_pr := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1
        have hne : q ≠ p := fun h => hp (h ▸ hq)
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          hq_pr.factorization, Finsupp.single_apply, if_neg hne, mul_zero]
    apply Nat.eq_of_factorization_eq hL_ne0 hR_ne0
    intro p
    rw [hdiv_fac M hM_pos p, Nat.factorization_mul hR1_ne0 hD_ne0, Finsupp.add_apply,
      hdiv_fac a ha_pos p, hD_fac p, hM_fac p]
    by_cases hp_in : p ∈ a.primeFactors
    · by_cases hpG : p ∈ G
      · have hp_not_sdiff : p ∉ a.primeFactors \ G := fun h => (Finset.mem_sdiff.mp h).2 hpG
        have hp_not_D : p ∉ D := fun h => hp_not_sdiff (Finset.mem_filter.mp h).1
        have hp2a : p ∣ 2 ^ a + 1 := (Finset.mem_filter.mp hpG).2.2
        simp [hp_not_sdiff, hp_not_D, hp2a]
      · have hp_sdiff : p ∈ a.primeFactors \ G := Finset.mem_sdiff.mpr ⟨hp_in, hpG⟩
        by_cases hp2M : p ∣ 2 ^ M + 1
        · have hp2a : p ∣ 2 ^ a + 1 := dvd_trans hp2M h2M_dvd_2a
          have hp_not_D : p ∉ D := fun h => (Finset.mem_filter.mp h).2.2 hp2M
          simp [hp_sdiff, hp2M, hp2a, hp_not_D]
        · by_cases hp2a : p ∣ 2 ^ a + 1
          · have hpD : p ∈ D := Finset.mem_filter.mpr ⟨hp_sdiff, hp2a, hp2M⟩
            simp [hp_sdiff, hp2M, hp2a, hpD]
          · have hp_not_D : p ∉ D := fun h => hp2a (Finset.mem_filter.mp h).2.1
            simp [hp_sdiff, hp2M, hp2a, hp_not_D]
    · have hp_not_sdiff : p ∉ a.primeFactors \ G := fun h => hp_in (Finset.mem_sdiff.mp h).1
      have hp_not_D : p ∉ D := fun h => hp_not_sdiff (Finset.mem_filter.mp h).1
      have hfac0 : a.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      simp [hp_not_sdiff, hp_not_D, hfac0]
  -- Helper: any odd prime p dividing both a and 2^a + 1 belongs to S
  have hmem_S_of_shared : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ 2 ^ a + 1 → p ∈ S := by
    intro p hp hpa hp2a
    have hp_ne2 : p ≠ 2 := by
      intro h2; subst h2
      have h2p : 2 ∣ 2 ^ a := dvd_pow_self 2 ha0
      exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right h2p).mp hp2a)
    have hlte := lte_two_pow_add_one hp hp_ne2 hpa hp2a
    have hp2_2a : p ^ 2 ∣ 2 ^ a + 1 :=
      (hp.pow_dvd_iff_le_factorization (Nat.add_one_ne_zero (2 ^ a))).mpr (by
        have hpos_f := hp.factorization_pos_of_dvd ha0 hpa
        clear * - hlte hpos_f; omega)
    have hp2_2n : p ^ 2 ∣ 2 * n := dvd_trans hp2_2a h2a_dvd_2n
    have hcop : Nat.Coprime (p ^ 2) 2 := ((Nat.coprime_primes hp Nat.prime_two).mpr hp_ne2).pow_left 2
    have hp2_n : p ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hp2_2n
    exact (hS p).mpr ⟨hp, hp_ne2, hp2_n⟩
  -- 2. Structural properties of every q ∈ D
  have hD_props : ∀ q ∈ D, q ∈ S ∧ q % 3 = 1 ∧ 2556673 ≤ q ∧
      ∃ p ∈ G, p ∈ S ∧ 3329 ≤ p ∧ 768 * p ∣ q - 1 := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hq_sdiff, hq2a, hq_n2M⟩
    rcases Finset.mem_sdiff.mp hq_sdiff with ⟨hq_pf, hq_nG⟩
    have hq_pr := Nat.prime_of_mem_primeFactors hq_pf
    have hq_a := Nat.dvd_of_mem_primeFactors hq_pf
    have hqS : q ∈ S := hmem_S_of_shared q hq_pr hq_a hq2a
    have hq128 : 128 ≤ q := (hSdom q hqS).1
    have hq_mod3 : q % 3 = 1 := by
      have hne2 : q % 3 ≠ 2 := fun h2 => hq_nG (Finset.mem_filter.mpr ⟨hq_pf, h2, hq2a⟩)
      have hne0 : q % 3 ≠ 0 := by
        intro h0
        have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
        have : 3 = q := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq_pr).mp h3q
        omega
      omega
    obtain ⟨hd_pos, _, hd_dvd_a, _, h64_d, h256_qm1, hiff⟩ :=
      half_order_of_dvd_two_pow_add_one hq_pr hq2a ha64
    set d := orderOf (2 : ZMod q) / 2
    have hnd_M : ¬ d ∣ M := fun hdM => hq_n2M ((hiff M hM_dvd_a ha_div_M_odd).mpr hdM)
    -- Some prime p ∈ G must divide d!
    have hex_p : ∃ p ∈ G, p ∣ d := by
      by_contra hnone
      push Not at hnone
      -- Then every prime factor of d lies in a.primeFactors \ G with v_p(d) ≤ v_p(a) = v_p(M), so d ∣ M!
      have hd_dvd_M : d ∣ M := by
        rw [← Nat.factorization_le_iff_dvd hd_pos.ne' hM_ne0]
        intro p
        rw [hM_fac p]
        by_cases hp_d : p ∣ d
        · by_cases hpp : p.Prime
          · have hpa : p ∣ a := dvd_trans hp_d hd_dvd_a
            have hp_pf : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpa, ha0⟩
            have hp_nG : p ∉ G := fun hpG => hnone p hpG hp_d
            rw [if_pos (Finset.mem_sdiff.mpr ⟨hp_pf, hp_nG⟩)]
            exact (Nat.factorization_le_iff_dvd hd_pos.ne' ha0).mpr hd_dvd_a p
          · rw [Nat.factorization_eq_zero_of_not_prime d hpp]; exact Nat.zero_le _
        · rw [Nat.factorization_eq_zero_of_not_dvd hp_d]; exact Nat.zero_le _
      exact hnd_M hd_dvd_M
    obtain ⟨p, hpG, hpd⟩ := hex_p
    have hp_pf := (Finset.mem_filter.mp hpG).1
    have hp_pr := Nat.prime_of_mem_primeFactors hp_pf
    have hp_a := Nat.dvd_of_mem_primeFactors hp_pf
    have hp_mod3 := (Finset.mem_filter.mp hpG).2.1
    have hp2a := (Finset.mem_filter.mp hpG).2.2
    have hpS : p ∈ S := hmem_S_of_shared p hp_pr hp_a hp2a
    have hp3329 : 3329 ≤ p := p_ge_3329 hp_pr hp_mod3 hp2a ha64
    -- Show 768 * p ∣ q - 1 (since 256 ∣ q - 1, 3 ∣ q - 1, p ∣ d ∣ q - 1, and 256, 3, p are pairwise coprime!)
    have hp_qm1 : p ∣ q - 1 := by
      haveI : Fact q.Prime := ⟨hq_pr⟩
      have h2_ne0 : (2 : ZMod q) ≠ 0 := by
        intro hz
        have hq2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using hz)
        have := Nat.le_of_dvd (by decide) hq2; omega
      have hord_dvd : orderOf (2 : ZMod q) ∣ q - 1 :=
        orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2_ne0)
      have h2d_eq : 2 * d = orderOf (2 : ZMod q) := by
        obtain ⟨k, hk⟩ := (half_order_of_dvd_two_pow_add_one hq_pr hq2a ha64).2.1
        dsimp only [d]; omega
      exact dvd_trans hpd (dvd_trans (dvd_mul_left d 2) (h2d_eq.symm ▸ hord_dvd))
    have h3_qm1 : 3 ∣ q - 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have h768_qm1 : 768 ∣ q - 1 :=
      (by decide : Nat.Coprime 256 3).mul_dvd_of_dvd_of_dvd h256_qm1 h3_qm1
    have hcop_768_p : Nat.Coprime 768 p := by
      have h768 : 768 = 2 ^ 8 * 3 := by decide
      rw [h768]
      refine Nat.Coprime.mul_left ?_ ?_
      · exact ((Nat.coprime_primes Nat.prime_two hp_pr).mpr (by omega)).pow_left 8
      · exact (Nat.coprime_primes Nat.prime_three hp_pr).mpr (by omega)
    have h768p_qm1 : 768 * p ∣ q - 1 := hcop_768_p.mul_dvd_of_dvd_of_dvd h768_qm1 hp_qm1
    have hq_big : 2556673 ≤ q := by
      have hle : 768 * p ≤ q - 1 := Nat.le_of_dvd (by omega) h768p_qm1
      omega
    exact ⟨hqS, hq_mod3, hq_big, p, hpG, hpS, hp3329, h768p_qm1⟩
  -- 3. Cardinality bound D.card ≤ 516
  have hD_card : D.card ≤ 516 := by
    by_cases hDemp : D = ∅
    · rw [hDemp]; simp
    · obtain ⟨q₀, hq₀D⟩ := Finset.nonempty_iff_ne_empty.mpr hDemp
      obtain ⟨_, _, _, p₀, hp₀G, hp₀S, _, _⟩ := hD_props q₀ hq₀D
      have hS_le518 : S.card ≤ 518 := card_le_518_of_prod hSdom hSprod hanc
      -- And D ⊆ (S.erase z₀).erase p₀ where z₀ ∈ {274177, 137089} ⊆ S, p₀ ∈ G ∩ S, z₀ ≠ p₀!
      have hsub2 : ∃ z₀ ∈ S, z₀ ∉ D ∧ p₀ ∉ D ∧ z₀ ≠ p₀ := by
        have hp₀_nD : p₀ ∉ D := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hp₀G
        have hp₀_mod3 : p₀ % 3 = 2 := (Finset.mem_filter.mp hp₀G).2.1
        rcases hanc with h274 | h137
        · refine ⟨274177, h274, ?_, hp₀_nD, by clear * - hp₀_mod3; omega⟩
          intro hD274
          have hbig := (hD_props 274177 hD274).2.2.1
          clear * - hbig; omega
        · refine ⟨137089, h137, ?_, hp₀_nD, by clear * - hp₀_mod3; omega⟩
          intro hD137
          have hbig := (hD_props 137089 hD137).2.2.1
          clear * - hbig; omega
      obtain ⟨z₀, hz₀S, hz₀_nD, hp₀_nD, hne_zp⟩ := hsub2
      have hD_sub : D ⊆ (S.erase z₀).erase p₀ := by
        intro q hqD
        refine Finset.mem_erase.mpr ⟨fun h => hp₀_nD (h ▸ hqD),
          Finset.mem_erase.mpr ⟨fun h => hz₀_nD (h ▸ hqD), (hD_props q hqD).1⟩⟩
      have hcard_er : ((S.erase z₀).erase p₀).card = S.card - 2 := by
        have hp₀_er : p₀ ∈ S.erase z₀ := Finset.mem_erase.mpr ⟨Ne.symm hne_zp, hp₀S⟩
        rw [Finset.card_erase_of_mem hp₀_er, Finset.card_erase_of_mem hz₀S]
        exact Nat.sub_sub S.card 1 1
      have hle := Finset.card_le_card hD_sub
      clear * - hle hcard_er hS_le518; omega
  exact ⟨hid, hD_card, hD_props⟩

end OMA.Proof_Erdos1052_Up83002_H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1_H1_R1.H1 :=
  OMA.Proof_Erdos1052_Up83002_H1.solution_aux
