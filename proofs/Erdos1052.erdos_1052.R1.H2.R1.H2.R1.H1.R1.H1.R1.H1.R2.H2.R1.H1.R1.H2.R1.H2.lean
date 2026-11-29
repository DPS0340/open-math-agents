import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1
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

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1.H3: the 2-adic balance.
-- Take the 2-adic valuation of prod_eq_two_mul (the product of 1 + p^(e_p) over the primes of n is 2n).
-- The factor at 2 is odd. Split the odd primes into F = {3, 5, 7, 19, 31, 223, 607}, the repeated set S
-- and the rest. F and S are disjoint since every prime of S is at least 2100, and every odd prime outside
-- S has exponent 1, so F contributes 2+1+3+2+5+5+5 = 23 and the rest contribute v2(1 + p).
-- The valuation split is adapted from desk-2's accepted proof of
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H1.R2.H1 and the merged
-- proofs/Erdos1052.erdos_1052.R1.H2.R2.H1.R3.H4.R3.H1.lean (DPS0340).

namespace Desk4R67904H3

theorem fact2 (k m : ℕ) (hm : ¬ 2 ∣ m) : (2 ^ k * m).factorization 2 = k := by
  have m0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero 2)
  rw [Nat.factorization_mul (by positivity) m0, Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hm, add_zero]

theorem seven : ∑ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), (1 + p).factorization 2 = 23 := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  rw [show (1 + 3 : ℕ) = 2 ^ 2 * 1 by norm_num, show (1 + 5 : ℕ) = 2 ^ 1 * 3 by norm_num,
    show (1 + 7 : ℕ) = 2 ^ 3 * 1 by norm_num, show (1 + 19 : ℕ) = 2 ^ 2 * 5 by norm_num,
    show (1 + 31 : ℕ) = 2 ^ 5 * 1 by norm_num, show (1 + 223 : ℕ) = 2 ^ 5 * 7 by norm_num,
    show (1 + 607 : ℕ) = 2 ^ 5 * 19 by norm_num]
  rw [fact2 _ _ (by decide), fact2 _ _ (by decide), fact2 _ _ (by decide), fact2 _ _ (by decide),
    fact2 _ _ (by decide), fact2 _ _ (by decide), fact2 _ _ (by decide)]
  norm_num

theorem h3 : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) → (∀ q ∈ S, 2100 ≤ q) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 1 ≤ padicValNat 2 n →
    padicValNat 2 n + 1 = 23 + ∑ z ∈ S, (1 + z ^ n.factorization z).factorization 2 +
      ∑ p ∈ n.primeFactors \ insert 2 ({3, 5, 7, 19, 31, 223, 607} ∪ S),
        (1 + p).factorization 2 := by
  intro n hn S hS low h3 h5 h7 h19 h31 h223 h607 age
  classical
  obtain ⟨F, hF⟩ : ∃ F : Finset ℕ, F = {3, 5, 7, 19, 31, 223, 607} := ⟨_, rfl⟩
  rw [← hF]
  have n0 : n ≠ 0 := hn.2.ne'
  have Fsub : F ⊆ n.primeFactors.erase 2 := by
    intro p hp
    have key : p.Prime ∧ p ∣ n ∧ p ≠ 2 := by
      simp only [hF, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by norm_num, h3, by decide⟩
      · exact ⟨by norm_num, h5, by decide⟩
      · exact ⟨by norm_num, h7, by decide⟩
      · exact ⟨by norm_num, h19, by decide⟩
      · exact ⟨by norm_num, h31, by decide⟩
      · exact ⟨by norm_num, h223, by decide⟩
      · exact ⟨by norm_num, h607, by decide⟩
    exact Finset.mem_erase.mpr ⟨key.2.2, Nat.mem_primeFactors.mpr ⟨key.1, key.2.1, n0⟩⟩
  clear h3 h5 h7 h19 h31 h223 h607
  have haeq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat age, n0⟩
  -- a prime factor outside S, other than 2, is simple
  have simple (p : ℕ) (hp : p ∈ n.primeFactors) (p2 : p ≠ 2) (pS : p ∉ S) :
      n.factorization p = 1 := by
    have pp := Nat.prime_of_mem_primeFactors hp
    have nsq : ¬ p ^ 2 ∣ n := fun sq => pS ((hS p).mpr ⟨pp, p2, sq⟩)
    have lo1 := pp.factorization_pos_of_dvd n0 (Nat.dvd_of_mem_primeFactors hp)
    have hi : ¬ 2 ≤ n.factorization p := fun le => nsq ((pp.pow_dvd_iff_le_factorization n0).mpr le)
    exact le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_le hi)) lo1
  have FlowS : ∀ p ∈ F, p ∉ S := by
    intro p hp pS
    have := low p pS
    simp only [hF, Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  have Ssub : S ⊆ n.primeFactors.erase 2 := by
    intro q hq
    obtain ⟨qp, q2, sq⟩ := (hS q).mp hq
    exact Finset.mem_erase.mpr ⟨q2, Nat.mem_primeFactors.mpr
      ⟨qp, (Dvd.intro_left _ (pow_two q).symm |>.trans sq), n0⟩⟩
  have FSdisj : Disjoint F S := Finset.disjoint_left.mpr FlowS
  have FSsub : F ∪ S ⊆ n.primeFactors.erase 2 := Finset.union_subset Fsub Ssub
  have Rset : n.primeFactors \ insert 2 (F ∪ S) = n.primeFactors.erase 2 \ (F ∪ S) := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
    tauto
  -- the valuation of the product formula
  have hv := congrArg (fun m : ℕ => m.factorization 2) (OMA.FastOneUPN.prod_eq_two_mul hn)
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by norm_num) n0, Finsupp.add_apply,
    Nat.prime_two.factorization_self, ← Finset.add_sum_erase _ _ h2mem] at hv
  have hodd2 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have h2p : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    intro hd; have : 2 ∣ 1 := (Nat.dvd_add_left h2p).mp hd; omega
  rw [hodd2, zero_add, ← Finset.sum_sdiff FSsub, Finset.sum_union FSdisj] at hv
  have hR : ∑ p ∈ n.primeFactors.erase 2 \ (F ∪ S), (1 + p ^ n.factorization p).factorization 2 =
      ∑ p ∈ n.primeFactors.erase 2 \ (F ∪ S), (1 + p).factorization 2 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hpe, hpFS⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨p2, hpf⟩ := Finset.mem_erase.mp hpe
    rw [simple p hpf p2 (fun h => hpFS (Finset.mem_union_right _ h)), pow_one]
  have hFv : ∑ p ∈ F, (1 + p ^ n.factorization p).factorization 2 = 23 := by
    rw [← seven]
    refine Finset.sum_congr hF fun p hp0 => ?_
    have hp : p ∈ F := hF ▸ hp0
    obtain ⟨p2, hpf⟩ := Finset.mem_erase.mp (Fsub hp)
    rw [simple p hpf p2 (FlowS p hp), pow_one]
  rw [hR, hFv] at hv
  rw [Rset]
  omega

end Desk4R67904H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1.H2 := Desk4R67904H3.h3
