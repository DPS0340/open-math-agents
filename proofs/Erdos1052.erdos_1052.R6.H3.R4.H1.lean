import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R4
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H3.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H3.R2
-- Unitary divisor product formula copied from the merged reduction Erdos1052.erdos_1052.R1.H2.R1 (by @adammcarter).

namespace OMA.FastOneUPN

theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

-- Balance equation: for a unitary perfect n the product of (1 + p^a) over p^a || n is 2 * n.
theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs

end OMA.FastOneUPN

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R4.H1 := by
  intro n hn ha50 hcond
  by_contra hlt
  push_neg at hlt
  have hle10 : (n.primeFactors.erase 2).card ≤ 10 := by omega
  have hn0 : n ≠ 0 := hn.2.ne'
  set S := n.primeFactors.erase 2
  set a := n.factorization 2
  have ha_eq : a = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have ha50' : 50 ≤ a := ha_eq ▸ ha50
  have h2dvd : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr (by omega)
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hins : insert 2 S = n.primeFactors := Finset.insert_erase h2mem
  have h2nS : 2 ∉ S := Finset.notMem_erase 2 n.primeFactors
  have hprod_nat : (1 + 2 ^ a) * ∏ p ∈ S, (1 + p ^ n.factorization p) = 2 * n := by
    have h1 := OMA.FastOneUPN.prod_eq_two_mul hn
    rw [← hins, Finset.prod_insert h2nS] at h1
    exact h1
  have hn_nat : 2 ^ a * ∏ p ∈ S, p ^ n.factorization p = n := by
    have h1 := Nat.prod_primeFactors_pow_factorization hn0
    rw [← hins, Finset.prod_insert h2nS] at h1
    exact h1.symm
  have hprod_q : ((1 + (2 : ℚ) ^ a) / (2 : ℚ) ^ a) *
      ∏ p ∈ S, ((1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p) = 2 := by
    rw [Finset.prod_div_distrib, ← mul_div_mul_comm]
    have hnum : (1 + (2 : ℚ) ^ a) * ∏ p ∈ S, (1 + (p : ℚ) ^ n.factorization p) = 2 * (n : ℚ) := by
      exact_mod_cast hprod_nat
    have hden : (2 : ℚ) ^ a * ∏ p ∈ S, (p : ℚ) ^ n.factorization p = (n : ℚ) := by
      exact_mod_cast hn_nat
    rw [hnum, hden]
    have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    field_simp
  let f : ℕ → ℕ := fun p => p ^ n.factorization p
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro p1 hp1 p2 hp2 heq
    dsimp only [f] at heq
    have hp1' := Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hp1)
    have hp2' := Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hp2)
    have he1 : 0 < n.factorization p1 := hp1'.1.factorization_pos_of_dvd hn0 hp1'.2.1
    have hd1 : p1 ∣ p2 ^ n.factorization p2 := heq ▸ dvd_pow_self p1 he1.ne'
    exact (Nat.prime_dvd_prime_iff_eq hp1'.1 hp2'.1).mp (hp1'.1.dvd_of_dvd_pow hd1)
  set T := S.image f
  have hT_card : T.card ≤ 10 := by
    rw [Finset.card_image_of_injOn hinj]
    exact hle10
  have hprod_T : ∏ p ∈ S, ((1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p) =
      ∏ x ∈ T, ((1 + (x : ℚ)) / (x : ℚ)) := by
    rw [Finset.prod_image (fun p1 hp1 p2 hp2 h => hinj hp1 hp2 h)]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    simp only [f, Nat.cast_pow]
  have hT_cond : ∀ x ∈ T, 7 ≤ x ∧ x % 6 = 1 := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact hcond p hp
  set A : Finset ℕ := {7, 13, 19}
  have hunionT : (T ∩ A) ∪ (T \ A) = T := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hsplit : ∏ x ∈ T, ((1 + (x : ℚ)) / (x : ℚ)) =
      (∏ x ∈ T ∩ A, ((1 + (x : ℚ)) / (x : ℚ))) * (∏ x ∈ T \ A, ((1 + (x : ℚ)) / (x : ℚ))) := by
    rw [← Finset.prod_union disjoint_inf_sdiff, hunionT]
  have h_small : ∏ x ∈ T ∩ A, ((1 + (x : ℚ)) / (x : ℚ)) ≤ (8 / 7 : ℚ) * (14 / 13) * (20 / 19) := by
    have hunionA : (T ∩ A) ∪ (A \ T) = A := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hdisjA : Disjoint (T ∩ A) (A \ T) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
    have hge1 : (1 : ℚ) ≤ ∏ x ∈ A \ T, ((1 + (x : ℚ)) / (x : ℚ)) := by
      refine Finset.one_le_prod (fun x hx => ?_)
      have hxA := (Finset.mem_sdiff.mp hx).1
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA
      rcases hxA with rfl | rfl | rfl <;> norm_num
    have hnn : 0 ≤ ∏ x ∈ T ∩ A, ((1 + (x : ℚ)) / (x : ℚ)) :=
      Finset.prod_nonneg (fun _ _ => by positivity)
    have hleA : ∏ x ∈ T ∩ A, ((1 + (x : ℚ)) / (x : ℚ)) ≤ ∏ x ∈ A, ((1 + (x : ℚ)) / (x : ℚ)) := by
      calc ∏ x ∈ T ∩ A, ((1 + (x : ℚ)) / (x : ℚ))
          = (∏ x ∈ T ∩ A, ((1 + (x : ℚ)) / (x : ℚ))) * 1 := (mul_one _).symm
        _ ≤ (∏ x ∈ T ∩ A, ((1 + (x : ℚ)) / (x : ℚ))) * (∏ x ∈ A \ T, ((1 + (x : ℚ)) / (x : ℚ))) :=
            mul_le_mul_of_nonneg_left hge1 hnn
        _ = ∏ x ∈ A, ((1 + (x : ℚ)) / (x : ℚ)) := by rw [← Finset.prod_union hdisjA, hunionA]
    have hA_val : ∏ x ∈ A, ((1 + (x : ℚ)) / (x : ℚ)) = (8 / 7 : ℚ) * (14 / 13) * (20 / 19) := by
      norm_num [A]
    linarith
  have h_big : ∏ x ∈ T \ A, ((1 + (x : ℚ)) / (x : ℚ)) ≤ (26 / 25 : ℚ) ^ 10 := by
    have h1 : ∏ x ∈ T \ A, ((1 + (x : ℚ)) / (x : ℚ)) ≤ ∏ _x ∈ T \ A, (26 / 25 : ℚ) := by
      refine Finset.prod_le_prod (fun x hx => by positivity) (fun x hx => ?_)
      have hxT := (Finset.mem_sdiff.mp hx).1
      have hxA := (Finset.mem_sdiff.mp hx).2
      have hc := hT_cond x hxT
      simp only [A, Finset.mem_insert, Finset.mem_singleton, not_or] at hxA
      have hx25 : 25 ≤ x := by omega
      have hxQ : (25 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx25
      have hxpos : (0 : ℚ) < (x : ℚ) := by linarith
      rw [div_le_div_iff₀ hxpos (by norm_num : (0 : ℚ) < 25)]
      linarith
    rw [Finset.prod_const] at h1
    have hcard : (T \ A).card ≤ 10 := (Finset.card_le_card Finset.sdiff_subset).trans hT_card
    exact h1.trans (pow_le_pow_right₀ (by norm_num) hcard)
  have h2_bound : (1 + (2 : ℚ) ^ a) / (2 : ℚ) ^ a ≤ 100 / 99 := by
    have h2pow : 100 ≤ 2 ^ a := le_trans (by norm_num : 100 ≤ 2 ^ 50) (Nat.pow_le_pow_right (by norm_num) ha50')
    have h2Q : (100 : ℚ) ≤ (2 : ℚ) ^ a := by exact_mod_cast h2pow
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
    rw [div_le_div_iff₀ h2pos (by norm_num : (0 : ℚ) < 99)]
    linarith
  have h_small_nn : 0 ≤ ∏ x ∈ T ∩ A, ((1 + (x : ℚ)) / (x : ℚ)) := Finset.prod_nonneg (fun _ _ => by positivity)
  have h_big_nn : 0 ≤ ∏ x ∈ T \ A, ((1 + (x : ℚ)) / (x : ℚ)) := Finset.prod_nonneg (fun _ _ => by positivity)
  have h_T_le : ∏ x ∈ T, ((1 + (x : ℚ)) / (x : ℚ)) ≤ ((8 / 7 : ℚ) * (14 / 13) * (20 / 19)) * (26 / 25) ^ 10 := by
    rw [hsplit]
    exact mul_le_mul h_small h_big h_big_nn (by norm_num)
  have h_all : (2 : ℚ) ≤ (100 / 99 : ℚ) * (((8 / 7 : ℚ) * (14 / 13) * (20 / 19)) * (26 / 25) ^ 10) := by
    rw [← hprod_q, hprod_T]
    exact mul_le_mul h2_bound h_T_le (Finset.prod_nonneg (fun _ _ => by positivity)) (by norm_num)
  norm_num at h_all
