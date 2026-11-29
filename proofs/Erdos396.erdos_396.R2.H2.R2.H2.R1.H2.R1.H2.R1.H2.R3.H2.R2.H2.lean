import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R3_H2_R2
import Mathlib

/-!
Proof of `Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R1.H2.R1.H2.R3.H2.R2.H2`:
1. Single-prime digit count (`card_bad_single_prime_le`): for prime `p > B` (`p ∤ M`) with
   `D = p ^ (d + 1) ≤ M * T`, any `t < T` with `(M * (t + 1) - 1) % p = i ≤ k` and no
   carry at positions `1..d` of `u = (M * (t + 1) - 1 - i) / p` has all `d` low base-`p`
   digits of `u` strictly below `(p + 1) / 2`. Injectivity modulo `D` via `Coprime D M`
   bounds the bad count by `2 * M * (k + 1) * T * (2 / 3) ^ d / p`.
2. Dyadic Chebyshev bound `∏_{2^j ≤ p < 2^(j+1)} p ∣ (2 * 2^j).choose (2^j) ≤ 2^(2 * 2^j)`
   yields `∑_{p prime ≤ 2^(L+1)} 1 / p ≤ ∑_{j = 1}^L (2 / j) ≤ 2 * (Nat.log 2 L + 1) = 2 * d`.
3. Combining via Bernoulli `d * (2 / 3) ^ d ≤ 4 * (5 / 6) ^ d` and `(6 / 5) ^ d ≥ 1 + d / 5`
   makes `C * E.card ≤ T` for `T ≥ 2 ^ (2 ^ (80 * C * M * (k + 1)))`.
-/

namespace OMA.Proof_Erdos396_Up81395_H2

open Finset
open scoped BigOperators Classical

private lemma mod_pow_eq_of_digits_eq (p : ℕ) (_hp : 0 < p) :
    ∀ (m a b : ℕ), (∀ r < m, (a / p ^ r) % p = (b / p ^ r) % p) → a % p ^ m = b % p ^ m := by
  intro m
  induction m with
  | zero => intro a b _; simp [Nat.mod_one]
  | succ m ih =>
    intro a b hdig
    have h0 : a % p = b % p := by simpa using hdig 0 (by omega)
    have hq : (a / p) % p ^ m = (b / p) % p ^ m := by
      apply ih
      intro r hr
      have hr' := hdig (r + 1) (by omega)
      rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hr'
    have hsplit : ∀ x : ℕ, x % p ^ (m + 1) = x % p + p * ((x / p) % p ^ m) := by
      intro x
      rw [pow_succ', ← Nat.mod_mul_right_div_self]
      have h1 := Nat.mod_add_div (x % (p * p ^ m)) p
      rw [Nat.mod_mul_right_mod] at h1
      omega
    rw [hsplit a, hsplit b, h0, hq]

private lemma digit_lt_of_no_carry (p u r : ℕ)
    (hno : ¬ p ^ (r + 1) ≤ 2 * (u % p ^ (r + 1))) :
    (u / p ^ r) % p < (p + 1) / 2 := by
  by_contra hge
  push_neg at hge
  apply hno
  have hdecomp : u % p ^ (r + 1) = u % p ^ r + p ^ r * ((u / p ^ r) % p) := by
    have h1 := Nat.mod_add_div (u % p ^ (r + 1)) (p ^ r)
    rw [pow_succ, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ← pow_succ] at h1
    exact h1.symm
  have hle1 : p ^ r * ((p + 1) / 2) ≤ u % p ^ (r + 1) := by
    rw [hdecomp]
    exact le_trans (Nat.mul_le_mul_left _ hge) (Nat.le_add_left _ _)
  have h2p : p ≤ 2 * ((p + 1) / 2) := by omega
  calc p ^ (r + 1) = p ^ r * p := by rw [pow_succ]
    _ ≤ p ^ r * (2 * ((p + 1) / 2)) := Nat.mul_le_mul_left _ h2p
    _ = 2 * (p ^ r * ((p + 1) / 2)) := by ring
    _ ≤ 2 * (u % p ^ (r + 1)) := Nat.mul_le_mul_left 2 hle1

private lemma card_bad_single_prime_le (k M T p d : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p)
    (hkp : k < p) (hkM : k + 1 < M) (hndvd : ¬ p ∣ M) (hpMT : p ^ (d + 1) ≤ M * T) :
    (((range T).filter (fun t =>
      ∃ i ≤ k, (M * (t + 1) - 1) % p = i ∧
        ¬ ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1 - i) / p % p ^ j))).card : ℚ) ≤
      (2 * (M : ℚ) * ((k : ℚ) + 1) * (T : ℚ) * ((2 : ℚ) / 3) ^ d) * ((1 : ℚ) / (p : ℚ)) := by
  let D : ℕ := p ^ (d + 1)
  have hD_pos : 0 < D := pow_pos hp.pos _
  let Q : ℕ := T / D + 1
  have hT_lt_QD : T < Q * D := by
    have hdm := Nat.div_add_mod T D
    have hlt := Nat.mod_lt T hD_pos
    dsimp only [Q]; nlinarith
  have hQD_le : Q * D ≤ 2 * M * T := by
    have hle := Nat.mul_div_le T D
    have hT_le_MT : T ≤ M * T := Nat.le_mul_of_pos_left T (by omega)
    have hD_le : D ≤ M * T := hpMT
    dsimp only [Q]; nlinarith
  let h : ℕ := (p + 1) / 2
  let S := (range T).filter (fun t =>
    ∃ i ≤ k, (M * (t + 1) - 1) % p = i ∧
      ¬ ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1 - i) / p % p ^ j))
  let B : Finset (ℕ × ℕ × (Fin d → ℕ)) :=
    (range Q) ×ˢ ((range (k + 1)) ×ˢ Fintype.piFinset (fun _ : Fin d => range h))
  let φ : ℕ → ℕ × ℕ × (Fin d → ℕ) := fun t =>
    (t / D, (M * (t + 1) - 1) % p, fun r : Fin d => ((M * (t + 1) - 1) / p ^ (r.1 + 1)) % p)
  have hcard_B : B.card = Q * (k + 1) * h ^ d := by
    dsimp only [B]
    rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range,
      Fintype.card_piFinset]
    simp only [Finset.card_range, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hcop : Nat.Coprime D M :=
    (hp.coprime_iff_not_dvd.mpr hndvd).pow_left (d + 1)
  have hS_le_B : S.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn φ
    · intro t ht
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp ht) with ⟨htT, i, hik, hmod, hno⟩
      have ht_lt : t < T := Finset.mem_range.mp htT
      refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩)
      · exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hD_pos).mpr (lt_trans ht_lt hT_lt_QD))
      · exact Finset.mem_range.mpr (by dsimp only [φ]; rw [hmod]; omega)
      · refine Fintype.mem_piFinset.mpr fun r => Finset.mem_range.mpr ?_
        dsimp only [φ, h]
        have hi_le : i ≤ M * (t + 1) - 1 := by
          have : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
          omega
        have hdiv_eq : (M * (t + 1) - 1) / p = (M * (t + 1) - 1 - i) / p := by
          have hdm := Nat.div_add_mod (M * (t + 1) - 1) p
          rw [hmod] at hdm
          have hsub : M * (t + 1) - 1 - i = p * ((M * (t + 1) - 1) / p) := by omega
          rw [hsub, Nat.mul_div_cancel_left _ hp.pos]
        have hdig_eq : ((M * (t + 1) - 1) / p ^ (r.1 + 1)) % p =
            (((M * (t + 1) - 1 - i) / p) / p ^ r.1) % p := by
          rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv_eq]
        rw [hdig_eq]
        exact digit_lt_of_no_carry p ((M * (t + 1) - 1 - i) / p) r.1
          (fun hcarry => hno ⟨r.1 + 1, by omega, hcarry⟩)
    · intro t₁ _ t₂ _ hφ
      have hdiv_eq : t₁ / D = t₂ / D := congrArg Prod.fst hφ
      have h0_eq : (M * (t₁ + 1) - 1) % p = (M * (t₂ + 1) - 1) % p :=
        congrArg (fun x => x.2.1) hφ
      have hhi_eq : ∀ r : Fin d,
          ((M * (t₁ + 1) - 1) / p ^ (r.1 + 1)) % p = ((M * (t₂ + 1) - 1) / p ^ (r.1 + 1)) % p :=
        fun r => congrFun (congrArg (fun x => x.2.2) hφ) r
      have hmodD : (M * (t₁ + 1) - 1) % D = (M * (t₂ + 1) - 1) % D := by
        apply mod_pow_eq_of_digits_eq p hp.pos (d + 1)
        intro r hr
        cases r with
        | zero => simpa using h0_eq
        | succ r' => exact hhi_eq ⟨r', by omega⟩
      have hMt_pos : ∀ t : ℕ, 1 ≤ M * (t + 1) := fun t => by
        have : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
        omega
      have hmodM : (M * (t₁ + 1)) % D = (M * (t₂ + 1)) % D := by
        have h1 : (M * (t₁ + 1) - 1 + 1) % D = (M * (t₂ + 1) - 1 + 1) % D := by
          rw [Nat.add_mod, hmodD, ← Nat.add_mod]
        rwa [Nat.sub_add_cancel (hMt_pos t₁), Nat.sub_add_cancel (hMt_pos t₂)] at h1
      have hlt_D : ∀ a b : ℕ, a ≤ b → a / D = b / D → (M * (a + 1)) % D = (M * (b + 1)) % D → a = b := by
        intro a b hab hq hm
        have hsub_dvd : D ∣ M * (b - a) := by
          have hsub : M * (b + 1) - M * (a + 1) = M * (b - a) := by
            rw [Nat.mul_sub_left_distrib]
            have : M * (b + 1) = M * b + M := by ring
            have : M * (a + 1) = M * a + M := by ring
            omega
          rw [← hsub]
          have hma := Nat.div_add_mod (M * (a + 1)) D
          have hmb := Nat.div_add_mod (M * (b + 1)) D
          have hleM : M * (a + 1) ≤ M * (b + 1) := Nat.mul_le_mul_left M (by omega)
          have hqle : M * (a + 1) / D ≤ M * (b + 1) / D := Nat.div_le_div_right hleM
          refine ⟨M * (b + 1) / D - M * (a + 1) / D, ?_⟩
          rw [Nat.mul_sub_left_distrib]
          omega
        have hdvd_ba : D ∣ b - a := hcop.dvd_of_dvd_mul_left hsub_dvd
        have hba_lt : b - a < D := by
          have ha := Nat.div_add_mod a D
          have hb := Nat.div_add_mod b D
          rw [hq] at ha
          have hma := Nat.mod_lt a hD_pos
          have hmb := Nat.mod_lt b hD_pos
          omega
        rcases eq_or_ne (b - a) 0 with h0 | hne
        · omega
        · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd_ba
          omega
      rcases le_total t₁ t₂ with hle | hle
      · exact hlt_D t₁ t₂ hle hdiv_eq hmodM
      · exact (hlt_D t₂ t₁ hle hdiv_eq.symm hmodM.symm).symm
  have hS_rat : (S.card : ℚ) ≤ (Q : ℚ) * ((k : ℚ) + 1) * (h : ℚ) ^ d := by
    exact_mod_cast (hS_le_B.trans_eq hcard_B)
  have hp_posQ : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
  have hD_posQ : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD_pos
  have hQ_rat : (Q : ℚ) ≤ (2 * (M : ℚ) * (T : ℚ)) / (D : ℚ) := by
    rw [le_div_iff₀ hD_posQ]
    exact_mod_cast hQD_le
  have hh_nat : 3 * h ≤ 2 * p := by dsimp only [h]; omega
  have hh_rat : (h : ℚ) ≤ (2 / 3 : ℚ) * (p : ℚ) := by
    have hhQ : (3 : ℚ) * (h : ℚ) ≤ 2 * (p : ℚ) := by exact_mod_cast hh_nat
    linarith
  have hhd_rat : (h : ℚ) ^ d ≤ ((2 / 3 : ℚ) * (p : ℚ)) ^ d :=
    pow_le_pow_left₀ (by positivity) hh_rat d
  have hD_eq : (D : ℚ) = (p : ℚ) ^ d * (p : ℚ) := by
    dsimp only [D]; push_cast; rw [pow_succ]
  calc (S.card : ℚ)
      ≤ (Q : ℚ) * ((k : ℚ) + 1) * (h : ℚ) ^ d := hS_rat
    _ ≤ ((2 * (M : ℚ) * (T : ℚ)) / (D : ℚ)) * ((k : ℚ) + 1) * ((2 / 3 : ℚ) * (p : ℚ)) ^ d := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right hQ_rat (by positivity)
        · exact hhd_rat
        · positivity
        · positivity
    _ = (2 * (M : ℚ) * ((k : ℚ) + 1) * (T : ℚ) * ((2 : ℚ) / 3) ^ d) * ((1 : ℚ) / (p : ℚ)) := by
        rw [hD_eq, mul_pow]
        field_simp [hp_posQ.ne']

private lemma prod_distinct_primes_dvd {P : Finset ℕ} {M : ℕ}
    (hpr : ∀ p ∈ P, p.Prime) (hdvd : ∀ p ∈ P, p ∣ M) : (∏ p ∈ P, p) ∣ M := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    rw [prod_insert hps]
    have hp_pr : p.Prime := hpr p (mem_insert_self p s)
    have hs_dvd : (∏ q ∈ s, q) ∣ M :=
      ih (fun q hq => hpr q (mem_insert_of_mem hq)) (fun q hq => hdvd q (mem_insert_of_mem hq))
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_pr : q.Prime := hpr q (mem_insert_of_mem hq)
      have hne : p ≠ q := fun h => hps (h ▸ hq)
      exact (Nat.coprime_primes hp_pr hq_pr).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (mem_insert_self p s)) hs_dvd

private lemma sum_inv_primes_dyadic (j : ℕ) (hj : 1 ≤ j) :
    ∑ p ∈ (Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℚ) / (p : ℚ) ≤ 2 / (j : ℚ) := by
  by_cases hj1 : j = 1
  · subst hj1
    have hset : (Ico (2 ^ 1) (2 ^ (1 + 1))).filter Nat.Prime = {2, 3} := by decide
    rw [hset]; norm_num
  · have hj2 : 2 ≤ j := by omega
    let m := 2 ^ j
    let P := (Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime
    have h2m : 2 ^ (j + 1) = 2 * m := by dsimp only [m]; rw [pow_succ']
    have hm_not_prime : ¬ m.Prime := by
      intro hmp
      have h2dvd : 2 ∣ m := dvd_pow_self 2 (by omega)
      have h2eq : 2 = m := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hmp).mp h2dvd
      have h4le : 4 ≤ m := by
        dsimp only [m]
        have : 2 ^ 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj2
        omega
      omega
    have hdvd_cb : ∀ p ∈ P, p ∣ (2 * m).choose m := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hpI, hp_pr⟩
      rcases mem_Ico.mp hpI with ⟨hlo, hhi⟩
      have hgt : m < p := lt_of_le_of_ne hlo (fun h => hm_not_prime (h ▸ hp_pr))
      have hle2m : p ≤ 2 * m := by omega
      have hfac := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
      rw [show 2 * m - m = m by omega] at hfac
      have hp_2m : p ∣ (2 * m).factorial := hp_pr.dvd_factorial.mpr hle2m
      rw [← hfac] at hp_2m
      have hp_not_m : ¬ p ∣ m.factorial := by rw [hp_pr.dvd_factorial]; omega
      rcases hp_pr.dvd_mul.mp hp_2m with h1 | h2
      · rcases hp_pr.dvd_mul.mp h1 with hcb | hm'
        · exact hcb
        · exact absurd hm' hp_not_m
      · exact absurd h2 hp_not_m
    have hprod_dvd : (∏ p ∈ P, p) ∣ (2 * m).choose m :=
      prod_distinct_primes_dvd (fun p hp => (mem_filter.mp hp).2) hdvd_cb
    have hcb_pos : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
    have hcb_le : (2 * m).choose m ≤ 2 ^ (2 * m) := by
      have hsum := Nat.sum_range_choose (2 * m)
      have hmem : m ∈ range (2 * m + 1) := mem_range.mpr (by omega)
      calc (2 * m).choose m ≤ ∑ k ∈ range (2 * m + 1), (2 * m).choose k :=
            single_le_sum (f := fun k => (2 * m).choose k) (fun _ _ => Nat.zero_le _) hmem
        _ = 2 ^ (2 * m) := hsum
    have hprod_le : ∏ p ∈ P, p ≤ 2 ^ (2 * m) :=
      le_trans (Nat.le_of_dvd hcb_pos hprod_dvd) hcb_le
    have hprod_ge : 2 ^ (j * P.card) ≤ ∏ p ∈ P, p := by
      calc 2 ^ (j * P.card) = (2 ^ j) ^ P.card := by rw [pow_mul]
        _ = ∏ _p ∈ P, 2 ^ j := by rw [prod_const]
        _ ≤ ∏ p ∈ P, p := prod_le_prod' fun p hp => (mem_Ico.mp (mem_filter.mp hp).1).1
    have hcard_nat : j * P.card ≤ 2 * m :=
      (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (le_trans hprod_ge hprod_le)
    have hsum_le : ∑ p ∈ P, (1 : ℚ) / (p : ℚ) ≤ (P.card : ℚ) / (m : ℚ) := by
      calc ∑ p ∈ P, (1 : ℚ) / (p : ℚ)
          ≤ ∑ _p ∈ P, (1 : ℚ) / (m : ℚ) := by
            apply sum_le_sum; intro p hp
            have hlo : m ≤ p := (mem_Ico.mp (mem_filter.mp hp).1).1
            exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hlo)
        _ = (P.card : ℚ) / (m : ℚ) := by rw [sum_const, nsmul_eq_mul, mul_one_div]
    have hcardQ : (P.card : ℚ) / (m : ℚ) ≤ 2 / (j : ℚ) := by
      have hm_pos : (0 : ℚ) < (m : ℚ) := by dsimp only [m]; positivity
      have hj_pos : (0 : ℚ) < (j : ℚ) := by exact_mod_cast (show 0 < j by omega)
      rw [div_le_div_iff₀ hm_pos hj_pos]
      have hQ : ((j * P.card : ℕ) : ℚ) ≤ ((2 * m : ℕ) : ℚ) := by exact_mod_cast hcard_nat
      push_cast at hQ; linarith
    exact hsum_le.trans hcardQ

private lemma sum_biUnion_nonneg_le {α : Type*} [DecidableEq α]
    (S : Finset ℕ) (g : ℕ → Finset α) (f : α → ℚ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ S.biUnion g, f x ≤ ∑ j ∈ S, ∑ x ∈ g j, f x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [biUnion_insert, sum_insert has]
    have hunion : ∑ x ∈ g a ∪ s.biUnion g, f x ≤ ∑ x ∈ g a, f x + ∑ x ∈ s.biUnion g, f x := by
      have h := sum_union_inter (s₁ := g a) (s₂ := s.biUnion g) (f := f)
      have hnn : 0 ≤ ∑ x ∈ g a ∩ s.biUnion g, f x := sum_nonneg fun x _ => hf x
      linarith
    linarith

private lemma sum_inv_primes_upto_le (N : ℕ) (hN : 2 ≤ N) :
    ∑ p ∈ (range (N + 1)).filter Nat.Prime, (1 : ℚ) / (p : ℚ) ≤
      2 * ((Nat.log 2 (Nat.log 2 N) + 1 : ℕ) : ℚ) := by
  let L := Nat.log 2 N
  have hL_pos : 1 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by simpa using hN)
  have hN_lt : N < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hsubP : (range (N + 1)).filter Nat.Prime ⊆
      (Icc 1 L).biUnion (fun j => (Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpN, hp_pr⟩
    have hp_le : p ≤ N := by have := mem_range.mp hpN; omega
    let j := Nat.log 2 p
    have hj1 : 1 ≤ j := Nat.le_log_of_pow_le (by norm_num) (by simpa using hp_pr.two_le)
    have hjL : j ≤ L := Nat.log_mono_right hp_le
    have hlo : 2 ^ j ≤ p := Nat.pow_log_le_self 2 hp_pr.ne_zero
    have hhi : p < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
    exact mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, hjL⟩,
      mem_filter.mpr ⟨mem_Ico.mpr ⟨hlo, hhi⟩, hp_pr⟩⟩
  have hstep1 : ∑ p ∈ (range (N + 1)).filter Nat.Prime, (1 : ℚ) / (p : ℚ) ≤
      ∑ j ∈ Icc 1 L, (2 : ℚ) / (j : ℚ) := by
    calc ∑ p ∈ (range (N + 1)).filter Nat.Prime, (1 : ℚ) / (p : ℚ)
        ≤ ∑ p ∈ (Icc 1 L).biUnion (fun j => (Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime),
            (1 : ℚ) / (p : ℚ) :=
          sum_le_sum_of_subset_of_nonneg hsubP (fun _ _ _ => by positivity)
      _ ≤ ∑ j ∈ Icc 1 L, ∑ p ∈ (Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℚ) / (p : ℚ) :=
          sum_biUnion_nonneg_le _ _ _ (fun _ => by positivity)
      _ ≤ ∑ j ∈ Icc 1 L, (2 : ℚ) / (j : ℚ) := by
          apply sum_le_sum; intro j hj
          exact sum_inv_primes_dyadic j (mem_Icc.mp hj).1
  let A := Nat.log 2 L
  have hsubJ : Icc 1 L ⊆ (range (A + 1)).biUnion (fun a => Ico (2 ^ a) (2 ^ (a + 1))) := by
    intro j hj
    rcases mem_Icc.mp hj with ⟨hj1, hjL⟩
    let a := Nat.log 2 j
    have haA : a ≤ A := Nat.log_mono_right hjL
    have hlo : 2 ^ a ≤ j := Nat.pow_log_le_self 2 (by omega)
    have hhi : j < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by norm_num) j
    exact mem_biUnion.mpr ⟨a, mem_range.mpr (by omega), mem_Ico.mpr ⟨hlo, hhi⟩⟩
  have hblock : ∀ a : ℕ, ∑ j ∈ (Ico (2 ^ a) (2 ^ (a + 1)) : Finset ℕ), (2 : ℚ) / (j : ℚ) ≤ 2 := by
    intro a
    calc ∑ j ∈ (Ico (2 ^ a) (2 ^ (a + 1)) : Finset ℕ), (2 : ℚ) / (j : ℚ)
        ≤ ∑ _j ∈ (Ico (2 ^ a) (2 ^ (a + 1)) : Finset ℕ), (2 : ℚ) / ((2 ^ a : ℕ) : ℚ) := by
          apply sum_le_sum; intro j hj
          have hlo : 2 ^ a ≤ j := (mem_Ico.mp hj).1
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (Nat.cast_le.mpr hlo)
      _ = (((2 ^ (a + 1) - 2 ^ a : ℕ) : ℚ)) * ((2 : ℚ) / ((2 ^ a : ℕ) : ℚ)) := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ = 2 := by
          have hsub : 2 ^ (a + 1) - 2 ^ a = 2 ^ a := by rw [pow_succ']; omega
          rw [hsub]
          have hpos : ((2 ^ a : ℕ) : ℚ) ≠ 0 := by positivity
          field_simp [hpos]
  calc ∑ p ∈ (range (N + 1)).filter Nat.Prime, (1 : ℚ) / (p : ℚ)
      ≤ ∑ j ∈ Icc 1 L, (2 : ℚ) / (j : ℚ) := hstep1
    _ ≤ ∑ j ∈ (range (A + 1)).biUnion (fun a => (Ico (2 ^ a) (2 ^ (a + 1)) : Finset ℕ)), (2 : ℚ) / (j : ℚ) :=
        sum_le_sum_of_subset_of_nonneg hsubJ (fun _ _ _ => by positivity)
    _ ≤ ∑ a ∈ range (A + 1), ∑ j ∈ (Ico (2 ^ a) (2 ^ (a + 1)) : Finset ℕ), (2 : ℚ) / (j : ℚ) :=
        sum_biUnion_nonneg_le _ _ _ (fun _ => by positivity)
    _ ≤ ∑ _a ∈ range (A + 1), (2 : ℚ) := sum_le_sum fun a _ => hblock a
    _ = 2 * ((A + 1 : ℕ) : ℚ) := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

theorem solution_aux :
    OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R3_H2_R2.H2 := by
  intro k B M hB hkB hkM hsmooth C hC
  let d₀ : ℕ := 80 * C * M * (k + 1) + 2
  refine ⟨2 ^ (2 ^ d₀), fun T hT => ?_⟩
  let d : ℕ := Nat.log 2 (Nat.log 2 (M * T)) + 1
  have hMT_ge : 2 ^ (2 ^ d₀) ≤ M * T := by
    have h1 : T ≤ M * T := Nat.le_mul_of_pos_left T (by omega)
    exact le_trans hT h1
  have hd_ge : d₀ + 1 ≤ d := by
    have hlog1 : 2 ^ d₀ ≤ Nat.log 2 (M * T) := Nat.le_log_of_pow_le (by norm_num) hMT_ge
    have hlog2 : d₀ ≤ Nat.log 2 (Nat.log 2 (M * T)) := Nat.le_log_of_pow_le (by norm_num) hlog1
    dsimp only [d]; omega
  let E := (range T).filter (fun t =>
    ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ (d + 1) ≤ M * T ∧
      ∃ i ≤ k, (M * (t + 1) - 1) % p = i ∧
        ¬ (p ≤ 2 * i ∨ ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1 - i) / p % p ^ j)))
  refine ⟨E, filter_subset _ _, ?_, ?_⟩
  · -- Bound C * E.card ≤ T
    let Pset := (range (M * T + 1)).filter (fun p => p.Prime ∧ B < p ∧ p ^ (d + 1) ≤ M * T)
    let Bp := fun p => (range T).filter (fun t =>
      ∃ i ≤ k, (M * (t + 1) - 1) % p = i ∧
        ¬ ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1 - i) / p % p ^ j))
    have hE_sub : E ⊆ Pset.biUnion Bp := by
      intro t ht
      rcases mem_filter.mp ht with ⟨htT, p, hp, hpB, hpd, i, hik, hmod, hnot⟩
      have hp_le : p ≤ M * T := by
        have h1 : p ≤ p ^ (d + 1) := Nat.le_self_pow (by omega) p
        omega
      refine mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hpB, hpd⟩,
        mem_filter.mpr ⟨htT, i, hik, hmod, fun h => hnot (Or.inr h)⟩⟩
    have hE_card : (E.card : ℚ) ≤ ∑ p ∈ Pset, ((Bp p).card : ℚ) := by
      have hnat : E.card ≤ ∑ p ∈ Pset, (Bp p).card :=
        (card_le_card hE_sub).trans card_biUnion_le
      exact_mod_cast hnat
    have hsum_p : ∑ p ∈ Pset, ((Bp p).card : ℚ) ≤
        (2 * (M : ℚ) * ((k : ℚ) + 1) * (T : ℚ) * ((2 : ℚ) / 3) ^ d) *
          ∑ p ∈ (range (M * T + 1)).filter Nat.Prime, (1 : ℚ) / (p : ℚ) := by
      have h1 : ∑ p ∈ Pset, ((Bp p).card : ℚ) ≤
          ∑ p ∈ Pset, (2 * (M : ℚ) * ((k : ℚ) + 1) * (T : ℚ) * ((2 : ℚ) / 3) ^ d) * ((1 : ℚ) / (p : ℚ)) := by
        apply sum_le_sum; intro p hp
        rcases mem_filter.mp hp with ⟨_, hp_pr, hpB, hpd⟩
        have hndvd : ¬ p ∣ M := fun hdvd => by have := hsmooth p hp_pr hdvd; omega
        exact card_bad_single_prime_le k M T p d hp_pr (by omega) (by omega) hkM hndvd hpd
      rw [← mul_sum] at h1
      have hsub_all : Pset ⊆ (range (M * T + 1)).filter Nat.Prime := fun p hp => by
        rcases mem_filter.mp hp with ⟨hpR, hp_pr, _, _⟩
        exact mem_filter.mpr ⟨hpR, hp_pr⟩
      exact h1.trans (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsub_all (fun _ _ _ => by positivity)) (by positivity))
    have hMT2 : 2 ≤ M * T := by
      have h1 : 2 ≤ 2 ^ (2 ^ d₀) := Nat.le_self_pow (by positivity) 2
      omega
    have hinv := sum_inv_primes_upto_le (M * T) hMT2
    have hd_bern : (d : ℚ) * ((2 : ℚ) / 3) ^ d ≤ 4 * ((5 : ℚ) / 6) ^ d := by
      have h1 : (1 : ℚ) + (d : ℚ) * (1 / 4 : ℚ) ≤ (1 + (1 / 4 : ℚ)) ^ d :=
        one_add_mul_le_pow (by norm_num : (-2 : ℚ) ≤ 1 / 4) d
      have h54 : (1 : ℚ) + (1 / 4 : ℚ) = 5 / 4 := by norm_num
      rw [h54] at h1
      have hd4 : (d : ℚ) ≤ 4 * ((5 : ℚ) / 4) ^ d := by linarith
      calc (d : ℚ) * ((2 : ℚ) / 3) ^ d
          ≤ (4 * ((5 : ℚ) / 4) ^ d) * ((2 : ℚ) / 3) ^ d :=
            mul_le_mul_of_nonneg_right hd4 (by positivity)
        _ = 4 * (((5 : ℚ) / 4) * ((2 : ℚ) / 3)) ^ d := by rw [mul_pow]; ring
        _ = 4 * ((5 : ℚ) / 6) ^ d := by norm_num
    have h65_ge : 16 * (C : ℚ) * (M : ℚ) * ((k : ℚ) + 1) ≤ ((6 : ℚ) / 5) ^ d := by
      have h1 : (1 : ℚ) + (d : ℚ) * (1 / 5 : ℚ) ≤ (1 + (1 / 5 : ℚ)) ^ d :=
        one_add_mul_le_pow (by norm_num : (-2 : ℚ) ≤ 1 / 5) d
      have h65 : (1 : ℚ) + (1 / 5 : ℚ) = 6 / 5 := by norm_num
      rw [h65] at h1
      have hdQ : 80 * (C : ℚ) * (M : ℚ) * ((k : ℚ) + 1) ≤ (d : ℚ) := by
        have : 80 * C * M * (k + 1) ≤ d := by dsimp only [d₀] at hd_ge; omega
        exact_mod_cast this
      linarith
    have hE_final : (C : ℚ) * (E.card : ℚ) ≤ (T : ℚ) := by
      have h1 : (E.card : ℚ) ≤ (4 * (M : ℚ) * ((k : ℚ) + 1) * (T : ℚ)) * ((d : ℚ) * ((2 : ℚ) / 3) ^ d) := by
        calc (E.card : ℚ)
            ≤ (2 * (M : ℚ) * ((k : ℚ) + 1) * (T : ℚ) * ((2 : ℚ) / 3) ^ d) *
                (2 * (d : ℚ)) :=
              (hE_card.trans hsum_p).trans (mul_le_mul_of_nonneg_left hinv (by positivity))
          _ = (4 * (M : ℚ) * ((k : ℚ) + 1) * (T : ℚ)) * ((d : ℚ) * ((2 : ℚ) / 3) ^ d) := by ring
      have h2 : (C : ℚ) * (E.card : ℚ) ≤
          (16 * (C : ℚ) * (M : ℚ) * ((k : ℚ) + 1)) * ((5 : ℚ) / 6) ^ d * (T : ℚ) := by
        calc (C : ℚ) * (E.card : ℚ)
            ≤ (C : ℚ) * ((4 * (M : ℚ) * ((k : ℚ) + 1) * (T : ℚ)) * (4 * ((5 : ℚ) / 6) ^ d)) :=
              mul_le_mul_of_nonneg_left
                (h1.trans (mul_le_mul_of_nonneg_left hd_bern (by positivity))) (by positivity)
          _ = (16 * (C : ℚ) * (M : ℚ) * ((k : ℚ) + 1)) * ((5 : ℚ) / 6) ^ d * (T : ℚ) := by ring
      have h3 : (16 * (C : ℚ) * (M : ℚ) * ((k : ℚ) + 1)) * ((5 : ℚ) / 6) ^ d ≤ 1 := by
        calc (16 * (C : ℚ) * (M : ℚ) * ((k : ℚ) + 1)) * ((5 : ℚ) / 6) ^ d
            ≤ ((6 : ℚ) / 5) ^ d * ((5 : ℚ) / 6) ^ d :=
              mul_le_mul_of_nonneg_right h65_ge (by positivity)
          _ = (((6 : ℚ) / 5) * ((5 : ℚ) / 6)) ^ d := (mul_pow _ _ _).symm
          _ = 1 := by norm_num
      calc (C : ℚ) * (E.card : ℚ)
          ≤ (16 * (C : ℚ) * (M : ℚ) * ((k : ℚ) + 1)) * ((5 : ℚ) / 6) ^ d * (T : ℚ) := h2
        _ ≤ 1 * (T : ℚ) := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = (T : ℚ) := one_mul _
    exact_mod_cast hE_final
  · -- Outside E, the carry mask holds
    intro t ht htE p hp hpB hpd i hik hmod
    by_contra hnot
    exact htE (mem_filter.mpr ⟨mem_range.mpr ht, p, hp, hpB, hpd, i, hik, hmod, hnot⟩)

end OMA.Proof_Erdos396_Up81395_H2

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R3_H2_R2.H2 :=
  OMA.Proof_Erdos396_Up81395_H2.solution_aux
