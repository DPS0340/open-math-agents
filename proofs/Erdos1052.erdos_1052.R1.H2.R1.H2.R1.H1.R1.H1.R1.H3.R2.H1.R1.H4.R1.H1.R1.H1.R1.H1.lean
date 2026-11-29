import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H4_R1_H1_R1_H1_R1

/-!
# Fourteen pairwise-coprime 2 (mod 3) divisors for m in {2975, 5^16, 19^39}

Let X0 = 2^4096. For each odd divisor d > 1 of m, the cyclotomic value
C(d) = (cyclotomic (2*d) ℤ).eval X0 satisfies:
  - prod_(k | d) C(k) = X0^d + 1, with C(1) = 2^4096 + 1,
  - C(d) % 3 = 1 (since X0 % 3 = 1 and 2*d is not a prime power),
  - C(d1) and C(d2) are coprime for distinct d1, d2 | m (since no prime dividing m divides X0^m + 1).

For each m in {2975, 5^16, 19^39}, we exhibit 7 distinct odd divisors d_i > 1 of m
and 7 verified prime witnesses p_i = 2 (mod 3) of exact multiplicative order 8192*d_i
with p_i < (8192*d_i)^2 and p_i^2 not dividing X0^(d_i) + 1. Each pair (p_i, C(d_i)/p_i)
yields 2 coprime 2 (mod 3) divisors of C(d_i), giving 14 pairwise-coprime divisors total.
-/

namespace Divs14

open Finset Polynomial

private def X0 : ℕ := 2 ^ 4096

private theorem X0_gt_one : 1 < X0 := by
  unfold X0
  exact Nat.one_lt_pow (by decide) (by decide)

private theorem X0_mod_three : X0 % 3 = 1 := by
  unfold X0
  have h : 2 ^ 4096 = 4 ^ 2048 := by
    rw [show (4096 : ℕ) = 2 * 2048 by decide, pow_mul]
    norm_num
  rw [h, Nat.pow_mod]
  norm_num

private noncomputable def Cval (d : ℕ) : ℕ :=
  ((Polynomial.cyclotomic (2 * d) ℤ).eval (X0 : ℤ)).toNat

private theorem Cval_eval_pos (d : ℕ) :
    0 < (Polynomial.cyclotomic (2 * d) ℤ).eval (X0 : ℤ) :=
  Polynomial.cyclotomic_pos' (2 * d) (by exact_mod_cast X0_gt_one)

private theorem Cval_cast (d : ℕ) :
    (Cval d : ℤ) = (Polynomial.cyclotomic (2 * d) ℤ).eval (X0 : ℤ) :=
  Int.toNat_of_nonneg (Cval_eval_pos d).le

private theorem divisors_two_mul_odd {d : ℕ} (hd : Odd d) :
    (2 * d).divisors = d.divisors ∪ d.divisors.image (2 * ·) := by
  have hd0 : d ≠ 0 := by rcases hd with ⟨k, rfl⟩; omega
  ext t
  simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image, ne_eq, mul_eq_zero,
    OfNat.ofNat_ne_zero, false_or]
  constructor
  · rintro ⟨ht, _⟩
    by_cases h2 : 2 ∣ t
    · right
      obtain ⟨s, rfl⟩ := h2
      refine ⟨s, ⟨?_, hd0⟩, rfl⟩
      exact (mul_dvd_mul_iff_left (by decide : (2 : ℕ) ≠ 0)).mp ht
    · left
      have hcop : Nat.Coprime t 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
      exact ⟨hcop.dvd_of_dvd_mul_left ht, hd0⟩
  · rintro (⟨ht, _⟩ | ⟨s, ⟨hs, _⟩, rfl⟩)
    · exact ⟨dvd_mul_of_dvd_right ht 2, hd0⟩
    · exact ⟨mul_dvd_mul_left 2 hs, hd0⟩

private theorem disjoint_divisors_odd {d : ℕ} (hd : Odd d) :
    Disjoint d.divisors (d.divisors.image (2 * ·)) := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ht2
  have h2d : 2 ∣ d := (dvd_mul_right 2 s).trans (Nat.mem_divisors.mp ht1).1
  rcases hd with ⟨k, rfl⟩
  omega

private theorem prod_cyclotomic_two_mul_eq {d : ℕ} (hd : Odd d) :
    ∏ k ∈ d.divisors, Polynomial.cyclotomic (2 * k) ℤ = Polynomial.X ^ d + 1 := by
  have hdpos : 0 < d := by rcases hd with ⟨k, rfl⟩; omega
  have h1 := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < 2 * d) ℤ
  have h2 := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hdpos ℤ
  rw [divisors_two_mul_odd hd, Finset.prod_union (disjoint_divisors_odd hd),
    Finset.prod_image (fun a _ b _ h => by omega), h2] at h1
  have hfac : (Polynomial.X : ℤ[X]) ^ (2 * d) - 1 = (Polynomial.X ^ d - 1) * (Polynomial.X ^ d + 1) := by
    rw [show 2 * d = d * 2 by ring, pow_mul]; ring
  rw [hfac] at h1
  have hne : (Polynomial.X : ℤ[X]) ^ d - 1 ≠ 0 := by
    intro h0
    have hev := congr_arg (Polynomial.eval (2 : ℤ)) h0
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_zero] at hev
    have : (1 : ℤ) < (2 : ℤ) ^ d := one_lt_pow₀ (by norm_num) hdpos.ne'
    omega
  exact mul_left_cancel₀ hne h1

private theorem prod_Cval_eq {d : ℕ} (hd : Odd d) :
    ∏ k ∈ d.divisors, Cval k = X0 ^ d + 1 := by
  have hpoly := congr_arg (Polynomial.eval (X0 : ℤ)) (prod_cyclotomic_two_mul_eq hd)
  simp only [Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one] at hpoly
  have hcast : (∏ k ∈ d.divisors, (Cval k : ℤ)) = (X0 : ℤ) ^ d + 1 := by
    simpa only [Cval_cast] using hpoly
  exact_mod_cast hcast

private theorem Cval_one : Cval 1 = 2 ^ 4096 + 1 := by
  have h := prod_Cval_eq odd_one
  simpa [X0] using h

private theorem Cval_dvd_pow_add_one {k d : ℕ} (hd : Odd d) (hkd : k ∣ d) :
    Cval k ∣ X0 ^ d + 1 := by
  have hd0 : d ≠ 0 := by rcases hd with ⟨t, rfl⟩; omega
  rw [← prod_Cval_eq hd]
  exact Finset.dvd_prod_of_mem Cval (Nat.mem_divisors.mpr ⟨hkd, hd0⟩)

private theorem Cval_mod_three {d : ℕ} (hd : Odd d) (hd1 : 1 < d) : Cval d % 3 = 1 := by
  have hnotpp : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, p ^ k ≠ 2 * d := by
    intro p hp k heq
    have h2dvd : 2 ∣ p ^ k := heq ▸ dvd_mul_right 2 d
    have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow h2dvd)).symm
    subst hp2
    have hq := Nat.minFac_prime (by omega : d ≠ 1)
    have hqd : d.minFac ∣ 2 ^ k := (Nat.minFac_dvd d).trans (heq ▸ dvd_mul_left d 2)
    have hq2 : d.minFac = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hqd)
    have h2d : 2 ∣ d := hq2 ▸ Nat.minFac_dvd d
    rcases hd with ⟨t, rfl⟩; omega
  have hev1 : (Polynomial.cyclotomic (2 * d) (ZMod 3)).eval 1 = 1 :=
    Polynomial.eval_one_cyclotomic_not_prime_pow hnotpp
  have hX3 : ((X0 : ℕ) : ZMod 3) = 1 := by
    have : X0 ≡ 1 [MOD 3] := by simpa only [Nat.ModEq] using X0_mod_three
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff X0 1 3).mpr this
  have hmap : ((Cval d : ℕ) : ZMod 3) = 1 := by
    have hm := Polynomial.eval_intCast_map (Int.castRingHom (ZMod 3)) (Polynomial.cyclotomic (2 * d) ℤ) (X0 : ℤ)
    simp only [Polynomial.map_cyclotomic_int, eq_intCast, Int.cast_natCast] at hm
    have h1 : ((Cval d : ℕ) : ZMod 3) = Polynomial.eval (X0 : ZMod 3) (Polynomial.cyclotomic (2 * d) (ZMod 3)) := by
      rw [hm, ← Cval_cast, Int.cast_natCast]
    rw [h1, hX3, hev1]
  have hmeq : Cval d ≡ 1 [MOD 3] := (ZMod.natCast_eq_natCast_iff (Cval d) 1 3).mp (by simpa using hmap)
  simpa [Nat.ModEq] using hmeq

private theorem Cval_coprime {m : ℕ} (hm : Odd m)
    (hno : ∀ r : ℕ, r.Prime → r ∣ m → ¬ r ∣ X0 ^ m + 1)
    {d₁ d₂ : ℕ} (h1 : d₁ ∈ m.divisors) (h2 : d₂ ∈ m.divisors) (hne : d₁ ≠ d₂) :
    Nat.Coprime (Cval d₁) (Cval d₂) := by
  by_contra hnc
  obtain ⟨r, hr, hr1, hr2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  haveI : Fact r.Prime := ⟨hr⟩
  have hsub : ({d₁, d₂} : Finset ℕ) ⊆ m.divisors := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hdvdP : Polynomial.cyclotomic (2 * d₁) ℤ * Polynomial.cyclotomic (2 * d₂) ℤ ∣
      Polynomial.X ^ m + 1 := by
    rw [← prod_cyclotomic_two_mul_eq hm]
    have hprod := Finset.prod_dvd_prod_of_subset ({d₁, d₂} : Finset ℕ) m.divisors
      (fun k => Polynomial.cyclotomic (2 * k) ℤ) hsub
    rwa [Finset.prod_pair hne] at hprod
  have hdvdZ : Polynomial.cyclotomic (2 * d₁) (ZMod r) * Polynomial.cyclotomic (2 * d₂) (ZMod r) ∣
      Polynomial.X ^ m + 1 := by
    have hm' := Polynomial.map_dvd (Int.castRingHom (ZMod r)) hdvdP
    simpa only [Polynomial.map_mul, Polynomial.map_cyclotomic_int, Polynomial.map_add,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one] using hm'
  have hroot : ∀ d, r ∣ Cval d → Polynomial.IsRoot (Polynomial.cyclotomic (2 * d) (ZMod r)) (X0 : ZMod r) := by
    intro d hrd
    rw [Polynomial.IsRoot.def]
    have hm' := Polynomial.eval_intCast_map (Int.castRingHom (ZMod r)) (Polynomial.cyclotomic (2 * d) ℤ) (X0 : ℤ)
    simp only [Polynomial.map_cyclotomic_int, eq_intCast, Int.cast_natCast] at hm'
    rw [hm', ← Cval_cast, Int.cast_natCast]
    exact (ZMod.natCast_eq_zero_iff (Cval d) r).mpr hrd
  have hl1 : Polynomial.X - Polynomial.C (X0 : ZMod r) ∣ Polynomial.cyclotomic (2 * d₁) (ZMod r) :=
    Polynomial.dvd_iff_isRoot.mpr (hroot d₁ hr1)
  have hl2 : Polynomial.X - Polynomial.C (X0 : ZMod r) ∣ Polynomial.cyclotomic (2 * d₂) (ZMod r) :=
    Polynomial.dvd_iff_isRoot.mpr (hroot d₂ hr2)
  have hsq : (Polynomial.X - Polynomial.C (X0 : ZMod r)) ^ 2 ∣ (Polynomial.X : (ZMod r)[X]) ^ m + 1 := by
    rw [sq]; exact (mul_dvd_mul hl1 hl2).trans hdvdZ
  obtain ⟨Q, hQ⟩ := hsq
  have hder := congr_arg Polynomial.derivative hQ
  have hderL : Polynomial.derivative ((Polynomial.X : (ZMod r)[X]) ^ m + 1) =
      Polynomial.C (m : ZMod r) * Polynomial.X ^ (m - 1) := by
    simp [Polynomial.derivative_pow]
  have hderR : Polynomial.eval (X0 : ZMod r)
      (Polynomial.derivative ((Polynomial.X - Polynomial.C (X0 : ZMod r)) ^ 2 * Q)) = 0 := by
    generalize (X0 : ZMod r) = a
    simp [Polynomial.derivative_mul, Polynomial.derivative_pow]
  have hev0 : (m : ZMod r) * (X0 : ZMod r) ^ (m - 1) = 0 := by
    have h0 := congr_arg (Polynomial.eval (X0 : ZMod r)) hder
    rw [hderL] at h0
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at h0
    exact h0.trans hderR
  rcases mul_eq_zero.mp hev0 with hm0 | hx0
  · have hrm : r ∣ m := (ZMod.natCast_eq_zero_iff m r).mp hm0
    have hrX : r ∣ X0 ^ m + 1 := hr1.trans (Cval_dvd_pow_add_one hm (Nat.mem_divisors.mp h1).1)
    exact hno r hr hrm hrX
  · have hrX0 : (X0 : ZMod r) = 0 := eq_zero_of_pow_eq_zero hx0
    have hr2pow : r ∣ 2 ^ 4096 := (ZMod.natCast_eq_zero_iff X0 r).mp hrX0
    have hr2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hr2pow)
    subst hr2
    have h2odd : 2 ∣ X0 ^ m + 1 := hr1.trans (Cval_dvd_pow_add_one hm (Nat.mem_divisors.mp h1).1)
    have h2X0 : 2 ∣ X0 ^ m := dvd_pow (dvd_pow_self 2 (by decide)) (by rcases hm with ⟨k, rfl⟩; omega)
    have h21 : 2 ∣ 1 := (Nat.dvd_add_right h2X0).mp h2odd
    omega

-- Fast modular exponentiation in kernel!
private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModFuel f ((a * a) % m) (e / 2) m
      if e % 2 = 1 then (a * half) % m else half

private theorem powModFuel_spec : ∀ f a e m, e < 2 ^ f → powModFuel f a e m = a ^ e % m
  | 0, a, e, m, h => by
    have he : e = 0 := by omega
    subst he; simp [powModFuel]
  | f + 1, a, e, m, h => by
    simp only [powModFuel]
    split_ifs with he0 hodd
    · subst he0; simp
    · have hlt : e / 2 < 2 ^ f := by
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      rw [powModFuel_spec f ((a * a) % m) (e / 2) m hlt]
      have heq : e = 2 * (e / 2) + 1 := by omega
      conv_rhs => rw [heq, pow_succ, pow_mul, mul_comm, sq]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
    · have hlt : e / 2 < 2 ^ f := by
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      rw [powModFuel_spec f ((a * a) % m) (e / 2) m hlt]
      have heq : e = 2 * (e / 2) := by omega
      conv_rhs => rw [heq, pow_mul, sq]
      rw [← Nat.pow_mod]

private def sqIter : ℕ → ℕ → ℕ → ℕ
  | 0, a, m => a % m
  | k + 1, a, m => sqIter k ((a * a) % m) m

private theorem sqIter_spec : ∀ k a m, sqIter k a m = a ^ (2 ^ k) % m
  | 0, a, m => by simp [sqIter]
  | k + 1, a, m => by
    simp only [sqIter]
    rw [sqIter_spec k ((a * a) % m) m, ← Nat.pow_mod, ← sq, ← pow_mul, ← pow_succ']

private def powQIter (q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, m => a % m
  | e + 1, a, m => powQIter q e (powModFuel 6 a q m) m

private theorem powQIter_spec (q : ℕ) (hq : q < 64) :
    ∀ e a m, powQIter q e a m = a ^ (q ^ e) % m
  | 0, a, m => by simp [powQIter]
  | e + 1, a, m => by
    simp only [powQIter]
    rw [powQIter_spec q hq e _ m, powModFuel_spec 6 a q m (by omega), ← Nat.pow_mod, ← pow_mul, ← pow_succ']

private theorem pow_4096_mul_mod (d m : ℕ) (hd : d < 1024) :
    powModFuel 10 (sqIter 12 2 m) d m = X0 ^ d % m := by
  rw [powModFuel_spec 10 _ d m (by omega), sqIter_spec 12 2 m, ← Nat.pow_mod]
  rfl

private theorem pow_4096_qpow_mod (q : ℕ) (hq : q < 64) (e m : ℕ) :
    powQIter q e (sqIter 12 2 m) m = X0 ^ (q ^ e) % m := by
  rw [powQIter_spec q hq e _ m, sqIter_spec 12 2 m, ← Nat.pow_mod]
  rfl

-- Primality + exact Cval splitting lemma!
private theorem prime_and_split_Cval {d p : ℕ} (hd : Odd d) (hd1 : 1 < d)
    (hp3 : p % 3 = 2) (hp2 : 2 < p) (hpsq : p < (8192 * d) ^ 2)
    (hdvd : X0 ^ d % p = p - 1)
    (hnotsq : X0 ^ d % (p * p) ≠ p * p - 1)
    (hprop : ∀ q : ℕ, q.Prime → q ∣ d → Nat.Coprime p (X0 ^ (d / q) + 1)) :
    p.Prime ∧ p ∣ Cval d ∧ Nat.Coprime p (Cval d / p) ∧ (Cval d / p) % 3 = 2 := by
  have hdpos : 0 < d := by omega
  have hp_dvd_X : p ∣ X0 ^ d + 1 := by
    have h1 := Nat.div_add_mod (X0 ^ d) p
    rw [hdvd] at h1
    exact ⟨X0 ^ d / p + 1, by rw [mul_add, mul_one]; omega⟩
  -- Prove every prime factor r of p satisfies 8192 * d < r
  have hr_gt : ∀ r : ℕ, r.Prime → r ∣ p → 8192 * d < r := by
    intro r hr hrp
    haveI : Fact r.Prime := ⟨hr⟩
    have hrX : r ∣ X0 ^ d + 1 := hrp.trans hp_dvd_X
    have hr_ne2 : r ≠ 2 := by
      rintro rfl
      have h2X : 2 ∣ X0 ^ d := dvd_pow (dvd_pow_self 2 (by decide)) hdpos.ne'
      have h21 : 2 ∣ 1 := (Nat.dvd_add_right h2X).mp hrX
      omega
    have hneg : (2 : ZMod r) ^ (4096 * d) = -1 := by
      have hz : ((2 ^ (4096 * d) + 1 : ℕ) : ZMod r) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]; simpa [X0, pow_mul] using hrX
      push_cast at hz; exact eq_neg_of_add_eq_zero_left hz
    have h1 : (2 : ZMod r) ^ (8192 * d) = 1 := by
      rw [show 8192 * d = (4096 * d) * 2 by ring, pow_mul, hneg]; norm_num
    have hne1 : (-1 : ZMod r) ≠ 1 := by
      intro heq
      have h20 : ((2 : ℕ) : ZMod r) = 0 := by
        have : (2 : ZMod r) = 0 := by linear_combination -heq
        exact_mod_cast this
      have h2r : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp h20
      have := Nat.le_of_dvd (by decide) h2r
      have := hr.two_le; omega
    set o := orderOf (2 : ZMod r)
    have ho_dvd : o ∣ 8192 * d := orderOf_dvd_of_pow_eq_one h1
    have ho_pos : 0 < o := Nat.pos_of_dvd_of_pos ho_dvd (by omega)
    have ho_eq : o = 8192 * d := by
      by_contra hne
      have hlt : o < 8192 * d := lt_of_le_of_ne (Nat.le_of_dvd (by omega) ho_dvd) hne
      obtain ⟨t, ht⟩ := ho_dvd
      have ht1 : 1 < t := by nlinarith
      let q := t.minFac
      have hqp : q.Prime := Nat.minFac_prime (by omega)
      have hqt : q ∣ t := Nat.minFac_dvd t
      have hqd8 : q ∣ 8192 * d := hqt.trans ⟨o, by linarith⟩
      rcases hqp.dvd_mul.mp hqd8 with hq8 | hqd
      · have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp
          (hqp.dvd_of_dvd_pow (show q ∣ 2 ^ 13 by simpa using hq8))
        have ho_dvd4 : o ∣ 4096 * d := by
          obtain ⟨u, hu⟩ := hqt
          rw [hq2] at hu
          refine ⟨u, ?_⟩
          have h2 : 2 * (4096 * d) = 2 * (o * u) := by
            calc 2 * (4096 * d) = 8192 * d := by ring
              _ = o * t := ht
              _ = o * (2 * u) := by rw [hu]
              _ = 2 * (o * u) := by ring
          omega
        have hpow1 : (2 : ZMod r) ^ (4096 * d) = 1 := orderOf_dvd_iff_pow_eq_one.mp ho_dvd4
        exact hne1 (hneg.symm.trans hpow1)
      · have ho_dvdq : o ∣ 8192 * (d / q) := by
          obtain ⟨u, hu⟩ := hqt
          have hmul : o * u * q = 8192 * (d / q) * q := by
            have hqmul : (d / q) * q = d := Nat.div_mul_cancel hqd
            calc o * u * q = o * (q * u) := by ring
              _ = o * t := by rw [← hu]
              _ = 8192 * d := ht.symm
              _ = 8192 * ((d / q) * q) := by rw [hqmul]
              _ = 8192 * (d / q) * q := by ring
          exact ⟨u, Nat.eq_of_mul_eq_mul_right hqp.pos hmul.symm⟩
        have hsq1 : ((2 : ZMod r) ^ (4096 * (d / q))) ^ 2 = 1 := by
          rw [← pow_mul, show 4096 * (d / q) * 2 = 8192 * (d / q) by ring]
          exact orderOf_dvd_iff_pow_eq_one.mp ho_dvdq
        rcases sq_eq_one_iff.mp hsq1 with hp1 | hm1
        · have hpow1 : (2 : ZMod r) ^ (4096 * d) = 1 := by
            have hmul : (d / q) * q = d := Nat.div_mul_cancel hqd
            rw [← hmul, ← mul_assoc, pow_mul, hp1, one_pow]
          exact hne1 (hneg.symm.trans hpow1)
        · have hrdq : r ∣ X0 ^ (d / q) + 1 := by
            rw [← ZMod.natCast_eq_zero_iff]
            have : ((X0 ^ (d / q) + 1 : ℕ) : ZMod r) = (2 : ZMod r) ^ (4096 * (d / q)) + 1 := by
              unfold X0; push_cast; rw [← pow_mul]
            rw [this, hm1]; ring
          have hcop := hprop q hqp hqd
          have hr1 : r ∣ 1 := Nat.dvd_gcd hrp hrdq |>.trans (by rw [hcop.gcd_eq_one])
          exact hr.not_dvd_one hr1
    have h2ne0 : (2 : ZMod r) ≠ 0 := by
      intro h0
      have h2r : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by exact_mod_cast h0)
      have := Nat.le_of_dvd (by decide) h2r; have := hr.two_le; omega
    have hflt : o ∣ r - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2ne0)
    have hle := Nat.le_of_dvd (by have := hr.two_le; omega) hflt
    omega
  have hp_prime : p.Prime := by
    by_contra hnp
    have hmin_p := Nat.minFac_prime (by omega : p ≠ 1)
    have hmin_d := Nat.minFac_dvd p
    have hgt := hr_gt p.minFac hmin_p hmin_d
    have hsq_le : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
    rw [sq] at hsq_le
    nlinarith
  have hp_dvd_C : p ∣ Cval d := by
    have hprod : p ∣ ∏ k ∈ d.divisors, Cval k := by rwa [prod_Cval_eq hd]
    obtain ⟨k, hk_mem, hpk⟩ := (hp_prime.prime.dvd_finset_prod_iff Cval).mp hprod
    have hkd : k ∣ d := (Nat.mem_divisors.mp hk_mem).1
    by_cases hkeq : k = d
    · exact hkeq ▸ hpk
    · exfalso
      have hklt : k < d := lt_of_le_of_ne (Nat.le_of_dvd hdpos hkd) hkeq
      obtain ⟨t, ht⟩ := hkd
      have ht1 : 1 < t := by nlinarith
      let q := t.minFac
      have hqp : q.Prime := Nat.minFac_prime (by omega)
      have hqt : q ∣ t := Nat.minFac_dvd t
      have hqd : q ∣ d := hqt.trans ⟨k, by linarith⟩
      have hk_dq : k ∣ d / q := by
        obtain ⟨u, hu⟩ := hqt
        have hmul : k * u * q = (d / q) * q := by
          rw [Nat.div_mul_cancel hqd]; calc k * u * q = k * (q * u) := by ring
            _ = k * t := by rw [← hu]
            _ = d := ht.symm
        exact ⟨u, Nat.eq_of_mul_eq_mul_right hqp.pos hmul.symm⟩
      have hdq_odd : Odd (d / q) := by
        rcases Nat.even_or_odd (d / q) with ⟨u, hu⟩ | ho
        · exfalso
          have hmul : d = (d / q) * q := (Nat.div_mul_cancel hqd).symm
          rw [hu] at hmul
          have hev : Even d := ⟨u * q, by rw [hmul]; ring⟩
          exact (Nat.not_even_iff_odd.mpr hd) hev
        · exact ho
      have hpk_dq : p ∣ X0 ^ (d / q) + 1 := hpk.trans (Cval_dvd_pow_add_one hdq_odd hk_dq)
      have hcop := hprop q hqp hqd
      have hp1 : p ∣ 1 := Nat.dvd_gcd dvd_rfl hpk_dq |>.trans (by rw [hcop.gcd_eq_one])
      exact hp_prime.not_dvd_one hp1
  have hp_notsq_X : ¬ p * p ∣ X0 ^ d + 1 := by
    intro hpp
    obtain ⟨k, hk⟩ := hpp
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp at hk
      · exact hpos
    have hmod : X0 ^ d % (p * p) = p * p - 1 := by
      have hpp1 : 1 ≤ p * p := by nlinarith
      have h1 : X0 ^ d = p * p * (k - 1) + (p * p - 1) := by
        have : p * p * (k - 1) + p * p = p * p * k := by
          cases k with | zero => omega | succ m => simp [mul_add]
        omega
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    exact hnotsq hmod
  have hp_cop : Nat.Coprime p (Cval d / p) := by
    rw [hp_prime.coprime_iff_not_dvd]
    intro hpd
    have hsqC : p * p ∣ Cval d := by
      obtain ⟨u, hu⟩ := hpd
      have hmul : p * (Cval d / p) = Cval d := Nat.mul_div_cancel' hp_dvd_C
      exact ⟨u, by rw [← hmul, hu]; ring⟩
    exact hp_notsq_X (hsqC.trans (Cval_dvd_pow_add_one hd dvd_rfl))
  have hq3 : (Cval d / p) % 3 = 2 := by
    have hC3 := Cval_mod_three hd hd1
    have hmul : p * (Cval d / p) = Cval d := Nat.mul_div_cancel' hp_dvd_C
    have hmod : (p % 3 * ((Cval d / p) % 3)) % 3 = 1 := by
      rw [← Nat.mul_mod, hmul, hC3]
    rw [hp3] at hmod
    omega
  exact ⟨hp_prime, hp_dvd_C, hp_cop, hq3⟩

-- Helper to assemble 14 pairwise-coprime factors from 7 distinct odd divisors d_i > 1 of m
private theorem build_14 {m : ℕ} (hm : Odd m)
    (hno : ∀ r : ℕ, r.Prime → r ∣ m → ¬ r ∣ X0 ^ m + 1)
    (ds ps : Fin 7 → ℕ)
    (hds_inj : Function.Injective ds)
    (hspec : ∀ i : Fin 7, Odd (ds i) ∧ 1 < ds i ∧ ds i ∣ m ∧
      ps i % 3 = 2 ∧ ps i ∣ Cval (ds i) ∧ Nat.Coprime (ps i) (Cval (ds i) / ps i) ∧
      (Cval (ds i) / ps i) % 3 = 2) :
    ∃ F : Fin 14 → ℕ,
      (∀ i, F i % 3 = 2 ∧ F i ∣ 2 ^ (4096 * m) + 1 ∧ (F i).Coprime (2 ^ 4096 + 1)) ∧
      ∀ i j, i ≠ j → (F i).Coprime (F j) := by
  have hm0 : m ≠ 0 := by rcases hm with ⟨k, rfl⟩; omega
  let F : Fin 14 → ℕ := fun i =>
    if hlt : i.val < 7 then ps ⟨i.val, hlt⟩
    else Cval (ds ⟨i.val - 7, by omega⟩) / ps ⟨i.val - 7, by omega⟩
  have hF_dvd_C : ∀ i : Fin 14, F i ∣ Cval (ds ⟨i.val % 7, Nat.mod_lt _ (by decide)⟩) := by
    intro i
    dsimp only [F]
    split_ifs with hlt
    · have hmod : i.val % 7 = i.val := Nat.mod_eq_of_lt hlt
      simp only [hmod]
      exact (hspec ⟨i.val, hlt⟩).2.2.2.2.1
    · have hmod : i.val % 7 = i.val - 7 := by omega
      simp only [hmod]
      exact Nat.div_dvd_of_dvd (hspec ⟨i.val - 7, by omega⟩).2.2.2.2.1
  have hC_dvd_m : ∀ k : Fin 7, Cval (ds k) ∣ 2 ^ (4096 * m) + 1 := by
    intro k
    simpa [X0, pow_mul] using Cval_dvd_pow_add_one hm (hspec k).2.2.1
  have hC_cop1 : ∀ k : Fin 7, Nat.Coprime (Cval (ds k)) (2 ^ 4096 + 1) := by
    intro k
    rw [← Cval_one]
    exact Cval_coprime hm hno
      (Nat.mem_divisors.mpr ⟨(hspec k).2.2.1, hm0⟩)
      (Nat.one_mem_divisors.mpr hm0)
      (by have := (hspec k).2.1; omega)
  refine ⟨F, fun i => ?_, fun i j hij => ?_⟩
  · refine ⟨?_, (hF_dvd_C i).trans (hC_dvd_m _), (hC_cop1 _).coprime_dvd_left (hF_dvd_C i)⟩
    dsimp only [F]
    split_ifs with hlt
    · exact (hspec ⟨i.val, hlt⟩).2.2.2.1
    · exact (hspec ⟨i.val - 7, by omega⟩).2.2.2.2.2.2
  · let ki : Fin 7 := ⟨i.val % 7, Nat.mod_lt _ (by decide)⟩
    let kj : Fin 7 := ⟨j.val % 7, Nat.mod_lt _ (by decide)⟩
    by_cases hkeq : ki = kj
    · have hval : i.val % 7 = j.val % 7 := congr_arg Fin.val hkeq
      have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
      dsimp only [F]
      by_cases hi : i.val < 7 <;> by_cases hj : j.val < 7
      · omega
      · simp only [dif_pos hi, dif_neg hj]
        have heq7 : j.val - 7 = i.val := by omega
        have hfin : (⟨j.val - 7, by omega⟩ : Fin 7) = ⟨i.val, hi⟩ := Fin.ext heq7
        rw [hfin]
        exact (hspec ⟨i.val, hi⟩).2.2.2.2.2.1
      · simp only [dif_neg hi, dif_pos hj]
        have heq7 : i.val - 7 = j.val := by omega
        have hfin : (⟨i.val - 7, by omega⟩ : Fin 7) = ⟨j.val, hj⟩ := Fin.ext heq7
        rw [hfin]
        exact (hspec ⟨j.val, hj⟩).2.2.2.2.2.1.symm
      · omega
    · have hdne : ds ki ≠ ds kj := fun h => hkeq (hds_inj h)
      have hcopC := Cval_coprime hm hno
        (Nat.mem_divisors.mpr ⟨(hspec ki).2.2.1, hm0⟩)
        (Nat.mem_divisors.mpr ⟨(hspec kj).2.2.1, hm0⟩)
        hdne
      exact (hcopC.coprime_dvd_left (hF_dvd_C i)).coprime_dvd_right (hF_dvd_C j)

-- No prime dividing 5, 7, 17, or 19 divides X0^m + 1!
private theorem not_dvd_X0_pow_add_one {m r : ℕ} (hr : r ∈ ({5, 7, 17, 19} : Finset ℕ)) :
    ¬ r ∣ X0 ^ m + 1 := by
  intro hd
  have h4096_mod : ∀ p ∈ ({5, 7, 17, 19} : Finset ℕ), X0 % p = sqIter 12 2 p := by
    intro p _; rw [sqIter_spec 12 2 p]; rfl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · have hX : X0 % 5 = 1 := by rw [h4096_mod 5 (by simp)]; decide
    have hpow : (X0 ^ m + 1) % 5 = 2 := by rw [Nat.add_mod, Nat.pow_mod, hX]; norm_num
    have := Nat.mod_eq_zero_of_dvd hd; omega
  · have hX : X0 % 7 = 2 := by rw [h4096_mod 7 (by simp)]; decide
    have hpow : X0 ^ m % 7 = 2 ^ (m % 3) % 7 := by
      rw [Nat.pow_mod, hX]
      have hdiv := (Nat.div_add_mod m 3).symm
      conv_lhs => rw [hdiv, pow_add, pow_mul]
      rw [Nat.mul_mod, Nat.pow_mod (2 ^ 3) (m / 3) 7]
      norm_num
    have hmod3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    have h0 := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod, hpow] at h0
    rcases hmod3 with h | h | h <;> rw [h] at h0 <;> norm_num at h0
  · have hX : X0 % 17 = 1 := by rw [h4096_mod 17 (by simp)]; decide
    have hpow : (X0 ^ m + 1) % 17 = 2 := by rw [Nat.add_mod, Nat.pow_mod, hX]; norm_num
    have := Nat.mod_eq_zero_of_dvd hd; omega
  · have hX : X0 % 19 = 17 := by rw [h4096_mod 19 (by simp)]; decide
    have h17_9 : 17 ^ 9 % 19 = 1 := by decide
    have hpow : X0 ^ m % 19 = 17 ^ (m % 9) % 19 := by
      rw [Nat.pow_mod, hX]
      have hdiv := (Nat.div_add_mod m 9).symm
      conv_lhs => rw [hdiv, pow_add, pow_mul]
      rw [Nat.mul_mod, Nat.pow_mod (17 ^ 9) (m / 9) 19, h17_9]
      norm_num
    have h0 := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod, hpow] at h0
    have hm9 : m % 9 < 9 := Nat.mod_lt m (by decide)
    interval_cases (m % 9) <;> norm_num at h0

-- Case 1: m = 2975
private def certs2975 : List (ℕ × ℕ × List ℕ) :=
  [(5, 14172161, [5]), (7, 6307841, [7]), (17, 159318017, [17]), (35, 1146881, [5, 7]), (119, 21446657, [7, 17]), (425, 12819251201, [5, 17]), (595, 536166401, [5, 7, 17])]

private def checkCert2975 (t : ℕ × ℕ × List ℕ) : Bool :=
  let (d, p, qs) := t
  decide (d % 2 = 1 ∧ 1 < d ∧ d < 1024 ∧ 2975 % d = 0 ∧ p % 3 = 2 ∧ 2 < p ∧ p < (8192 * d) ^ 2) &&
  decide (powModFuel 10 (sqIter 12 2 p) d p = p - 1) &&
  decide (powModFuel 10 (sqIter 12 2 (p * p)) d (p * p) ≠ p * p - 1) &&
  qs.all (fun q => decide (Nat.gcd p (powModFuel 10 (sqIter 12 2 p) (d / q) p + 1) = 1))

set_option maxHeartbeats 2000000 in
private theorem ok_2975 : certs2975.all checkCert2975 = true := by
  decide +kernel

private theorem case_2975 :
    ∃ F : Fin 14 → ℕ,
      (∀ i, F i % 3 = 2 ∧ F i ∣ 2 ^ (4096 * 2975) + 1 ∧ (F i).Coprime (2 ^ 4096 + 1)) ∧
      ∀ i j, i ≠ j → (F i).Coprime (F j) := by
  let ds : Fin 7 → ℕ := fun i => (certs2975[i.val]'(by simp [certs2975])).1
  let ps : Fin 7 → ℕ := fun i => (certs2975[i.val]'(by simp [certs2975])).2.1
  refine build_14 (by decide : Odd 2975) ?_ ds ps (by decide) ?_
  · intro r hr hrm
    have hr5 : r ∈ ({5, 7, 17, 19} : Finset ℕ) := by
      have hfac : 2975 = 5 ^ 2 * 7 * 17 := by decide
      rw [hfac] at hrm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hr.dvd_mul.mp hrm with h1 | h17
      · rcases hr.dvd_mul.mp h1 with h5 | h7
        · left; exact (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp (hr.dvd_of_dvd_pow h5)
        · right; left; exact (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp h7
      · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp h17
    exact not_dvd_X0_pow_add_one hr5
  · intro i
    have hmem : certs2975[i.val]'(by simp [certs2975]) ∈ certs2975 := List.getElem_mem _
    have hc := List.all_eq_true.mp ok_2975 _ hmem
    rcases hdef : certs2975[i.val]'(by simp [certs2975]) with ⟨d, p, qs⟩
    rw [hdef] at hc
    simp only [checkCert2975, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    obtain ⟨⟨⟨⟨hdodd, hd1, hd1024, hd2975, hp3, hp2, hpsq⟩, hpow⟩, hnotsq⟩, hqs⟩ := hc
    have hds_eq : ds i = d := by simp [ds, hdef]
    have hps_eq : ps i = p := by simp [ps, hdef]
    rw [hds_eq, hps_eq]
    have hd_odd : Odd d := Nat.odd_iff.mpr hdodd
    have hpow' : X0 ^ d % p = p - 1 := by rw [pow_4096_mul_mod d p hd1024] at hpow; exact hpow
    have hnotsq' : X0 ^ d % (p * p) ≠ p * p - 1 := by rw [pow_4096_mul_mod d (p * p) hd1024] at hnotsq; exact hnotsq
    have hprop : ∀ q : ℕ, q.Prime → q ∣ d → Nat.Coprime p (X0 ^ (d / q) + 1) := by
      intro q hqp hqd
      have hq_mem : q ∈ qs := by
        have hq2975 : q ∣ 2975 := hqd.trans (Nat.dvd_of_mod_eq_zero hd2975)
        have hq_in : q = 5 ∨ q = 7 ∨ q = 17 := by
          have hfac : 2975 = 5 ^ 2 * 7 * 17 := by decide
          rw [hfac] at hq2975
          rcases hqp.dvd_mul.mp hq2975 with h1 | h17
          · rcases hqp.dvd_mul.mp h1 with h5 | h7
            · left; exact (Nat.prime_dvd_prime_iff_eq hqp (by decide)).mp (hqp.dvd_of_dvd_pow h5)
            · right; left; exact (Nat.prime_dvd_prime_iff_eq hqp (by decide)).mp h7
          · right; right; exact (Nat.prime_dvd_prime_iff_eq hqp (by decide)).mp h17
        fin_cases i <;> simp [certs2975] at hdef <;> rcases hdef with ⟨rfl, rfl, rfl⟩ <;>
          rcases hq_in with rfl | rfl | rfl <;> (try omega) <;> (try decide)
      have hgcd := hqs q hq_mem
      have hdq_lt : d / q < 1024 := lt_of_le_of_lt (Nat.div_le_self d q) hd1024
      rw [pow_4096_mul_mod (d / q) p hdq_lt] at hgcd
      change Nat.gcd p (X0 ^ (d / q) + 1) = 1
      have hgcd_eq : Nat.gcd p (X0 ^ (d / q) + 1) = Nat.gcd p (X0 ^ (d / q) % p + 1) := by
        have hdiv := Nat.div_add_mod (X0 ^ (d / q)) p
        rw [mul_comm] at hdiv
        have heq : X0 ^ (d / q) + 1 = (X0 ^ (d / q) % p + 1) + (X0 ^ (d / q) / p) * p := by omega
        rw [heq, Nat.gcd_add_mul_right_right]
      rw [hgcd_eq]
      exact hgcd
    obtain ⟨_, h1, h2, h3⟩ := prime_and_split_Cval hd_odd hd1 hp3 hp2 hpsq hpow' hnotsq' hprop
    exact ⟨hd_odd, hd1, Nat.dvd_of_mod_eq_zero hd2975, hp3, h1, h2, h3⟩

-- Unified prime-power case for m = q ^ E (q in {5, 19})
private def checkCertQPow (q E : ℕ) (t : ℕ × ℕ) : Bool :=
  let (e, p) := t
  decide (1 ≤ e ∧ e ≤ E ∧ p % 3 = 2 ∧ 2 < p ∧ p < (8192 * q ^ e) ^ 2) &&
  (let aPrev := powQIter q (e - 1) (sqIter 12 2 p) p
   decide (Nat.gcd p (aPrev + 1) = 1 ∧ powModFuel 6 aPrev q p = p - 1)) &&
  decide (powQIter q e (sqIter 12 2 (p * p)) (p * p) ≠ p * p - 1)

private theorem case_qpow {q E : ℕ} (hq : q.Prime) (hq_odd : Odd q) (hq64 : q < 64)
    (hq_mem : q ∈ ({5, 7, 17, 19} : Finset ℕ))
    (certs : List (ℕ × ℕ)) (hlen : certs.length = 7)
    (hinj : Function.Injective (fun i : Fin 7 => (certs[i.val]'(by omega)).1))
    (hok : certs.all (checkCertQPow q E) = true) :
    ∃ F : Fin 14 → ℕ,
      (∀ i, F i % 3 = 2 ∧ F i ∣ 2 ^ (4096 * q ^ E) + 1 ∧ (F i).Coprime (2 ^ 4096 + 1)) ∧
      ∀ i j, i ≠ j → (F i).Coprime (F j) := by
  let ds : Fin 7 → ℕ := fun i => q ^ (certs[i.val]'(by omega)).1
  let ps : Fin 7 → ℕ := fun i => (certs[i.val]'(by omega)).2
  have hm_odd : Odd (q ^ E) := hq_odd.pow
  have hds_inj : Function.Injective ds := by
    intro i j hij
    exact hinj (Nat.pow_right_injective hq.two_le hij)
  refine build_14 hm_odd ?_ ds ps hds_inj ?_
  · intro r hr hrm
    have hrq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hrm)
    exact not_dvd_X0_pow_add_one (hrq ▸ hq_mem)
  · intro i
    have hmem : certs[i.val]'(by omega) ∈ certs := List.getElem_mem _
    have hc := List.all_eq_true.mp hok _ hmem
    rcases hdef : certs[i.val]'(by omega) with ⟨e, p⟩
    rw [hdef] at hc
    simp only [checkCertQPow, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨he1, heE, hp3, hp2, hpsq⟩, hgcd, hpow⟩, hnotsq⟩ := hc
    have hds_eq : ds i = q ^ e := by simp [ds, hdef]
    have hps_eq : ps i = p := by simp [ps, hdef]
    rw [hds_eq, hps_eq]
    have hd_odd : Odd (q ^ e) := hq_odd.pow
    have hd1 : 1 < q ^ e := one_lt_pow₀ hq.one_lt (by omega)
    have hpow' : X0 ^ (q ^ e) % p = p - 1 := by
      have h1 : powModFuel 6 (powQIter q (e - 1) (sqIter 12 2 p) p) q p = X0 ^ (q ^ e) % p := by
        rw [powModFuel_spec 6 _ q p (by omega), pow_4096_qpow_mod q hq64 (e - 1) p, ← Nat.pow_mod,
          ← pow_mul, ← pow_succ, show e - 1 + 1 = e by omega]
      rw [h1] at hpow
      exact hpow
    have hnotsq' : X0 ^ (q ^ e) % (p * p) ≠ p * p - 1 := by
      rw [pow_4096_qpow_mod q hq64 e (p * p)] at hnotsq
      exact hnotsq
    have hprop : ∀ r : ℕ, r.Prime → r ∣ q ^ e → Nat.Coprime p (X0 ^ (q ^ e / r) + 1) := by
      intro r hr hrd
      have hrq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hrd)
      subst r
      have hdiv_eq : q ^ e / q = q ^ (e - 1) := by
        cases e with | zero => omega | succ k => simp [pow_succ, Nat.mul_div_cancel _ hq.pos]
      rw [hdiv_eq]
      rw [pow_4096_qpow_mod q hq64 (e - 1) p] at hgcd
      change Nat.gcd p (X0 ^ (q ^ (e - 1)) + 1) = 1
      have hgcd_eq : Nat.gcd p (X0 ^ (q ^ (e - 1)) + 1) = Nat.gcd p (X0 ^ (q ^ (e - 1)) % p + 1) := by
        have hdiv := Nat.div_add_mod (X0 ^ (q ^ (e - 1))) p
        rw [mul_comm] at hdiv
        have heq : X0 ^ (q ^ (e - 1)) + 1 = (X0 ^ (q ^ (e - 1)) % p + 1) + (X0 ^ (q ^ (e - 1)) / p) * p := by omega
        rw [heq, Nat.gcd_add_mul_right_right]
      rw [hgcd_eq]; exact hgcd
    obtain ⟨_, h1, h2, h3⟩ := prime_and_split_Cval hd_odd hd1 hp3 hp2 hpsq hpow' hnotsq' hprop
    exact ⟨hd_odd, hd1, Nat.pow_dvd_pow q heE, hp3, h1, h2, h3⟩

private def certs5 : List (ℕ × ℕ) :=
  [(1, 14172161), (3, 16384001), (5, 100249600001), (6, 4754176000001), (7, 409600000001), (9, 1504000000001), (16, 2882500000000000001)]

set_option maxHeartbeats 2000000 in
private theorem ok_5 : certs5.all (checkCertQPow 5 16) = true := by
  decide +kernel

private def certs19 : List (ℕ × ℕ) :=
  [(1, 194560001), (2, 964083713), (9, 1401032538708951041), (11, 940928166081691107329), (20, 17244475503596123413118268669953), (21, 1078747873099459609962942574670184449), (30, 1163763761738043504438004455988705015006304714753)]

set_option maxHeartbeats 4000000 in
private theorem ok_19 : certs19.all (checkCertQPow 19 39) = true := by
  decide +kernel

theorem main_proof :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro m hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · exact case_2975
  · exact case_qpow (by decide) (by decide) (by decide) (by simp) certs5 rfl (by decide) ok_5
  · exact case_qpow (by decide) (by decide) (by decide) (by simp) certs19 rfl (by decide) ok_19

end Divs14

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H4_R1_H1_R1_H1_R1.H1 :=
  Divs14.main_proof
