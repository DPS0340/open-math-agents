import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R1
import Mathlib

/-!
Proof of `Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R1.H1.R1.H1`:
Unordered prime pairs in `(Q, Q^2]` satisfy `1 ≤ 8 * ∑_{a < b} 1 / (a * b)` for all
sufficiently large `Q`.
Proved completely elementarily via Legendre's factorial recurrence `v_p(N!) = N/p + v_p((N/p)!)`,
Chebyshev's central-binomial bound `∑_{p ≤ N} log p ≤ 4 * N`, Mertens' first estimate
`log N - 7 ≤ ∑_{p ≤ N} (log p) / p ≤ log N + 4`, and a 2-interval split at `Q * √Q` giving
`∑_{Q < p ≤ Q^2} 1 / p ≥ 1/3 + 1/4 - o(1) = 7/12 - o(1) > 1/2`.
-/

namespace OMA.Proof_Erdos396_Up82020_H1

open Finset Real
open scoped BigOperators Classical

private lemma fact_val_rec (p : ℕ) (hp : p.Prime) :
    ∀ n : ℕ, (n.factorial).factorization p = n / p + ((n / p).factorial).factorization p := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n),
      Finsupp.add_apply, ih]
    by_cases hd : p ∣ n + 1
    · obtain ⟨q, hq⟩ := hd
      have hq_pos : 0 < q := by
        rcases Nat.eq_zero_or_pos q with rfl | hpos
        · omega
        · exact hpos
      have hdiv1 : (n + 1) / p = q := by rw [hq, Nat.mul_div_cancel_left q hp.pos]
      have hdiv0 : n / p = q - 1 := by
        have hlt : n < p * q := by omega
        have hge : p * (q - 1) ≤ n := by
          have : p * (q - 1) + p = p * q := by
            calc p * (q - 1) + p = p * (q - 1 + 1) := by ring
              _ = p * q := by rw [Nat.sub_add_cancel hq_pos]
          have := hp.two_le
          omega
        have h1 := Nat.div_le_div_right (c := p) hge
        rw [Nat.mul_div_cancel_left _ hp.pos] at h1
        have h2 : n / p < q := Nat.div_lt_of_lt_mul (by omega)
        omega
      have hfac_n1 : (n + 1).factorization p = 1 + q.factorization p := by
        rw [hq, Nat.factorization_mul hp.ne_zero hq_pos.ne', Finsupp.add_apply,
          hp.factorization_self]
      have hq_fact : q.factorial = q * (q - 1).factorial := by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq_pos.ne'
        exact Nat.factorial_succ r
      rw [hdiv1, hdiv0, hfac_n1, hq_fact,
        Nat.factorization_mul hq_pos.ne' (Nat.factorial_ne_zero _), Finsupp.add_apply]
      omega
    · have hdiv_eq : (n + 1) / p = n / p := by
        have hmod : (n + 1) % p ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
        have h1 := Nat.div_add_mod n p
        have h2 := Nat.div_add_mod (n + 1) p
        have hm1 := Nat.mod_lt n hp.pos
        have hm2 := Nat.mod_lt (n + 1) hp.pos
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hstep : p * ((n + 1) / p) + p ≤ p * (n / p) := by
            rw [← Nat.mul_add_one]
            exact Nat.mul_le_mul_left p (by omega)
          omega
        · have hstep : p * (n / p) + p ≤ p * ((n + 1) / p) := by
            rw [← Nat.mul_add_one]
            exact Nat.mul_le_mul_left p (by omega)
          omega
      rw [Nat.factorization_eq_zero_of_not_dvd hd, hdiv_eq]
      omega

private lemma fact_val_ge_div (p n : ℕ) (hp : p.Prime) :
    n / p ≤ (n.factorial).factorization p := by
  rw [fact_val_rec p hp n]
  exact Nat.le_add_right _ _

private lemma fact_val_mul_pred_le (p : ℕ) (hp : p.Prime) :
    ∀ n : ℕ, (p - 1) * (n.factorial).factorization p ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [fact_val_rec p hp n]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · have hlt : n / p < n := Nat.div_lt_self hpos hp.one_lt
      have hrec := ih (n / p) hlt
      have hmul : (p - 1) * (n / p) + n / p = p * (n / p) := by
        have hp1 : 1 ≤ p := hp.one_lt.le
        calc (p - 1) * (n / p) + n / p = (p - 1 + 1) * (n / p) := by ring
          _ = p * (n / p) := by rw [Nat.sub_add_cancel hp1]
      have hle : p * (n / p) ≤ n := Nat.mul_div_le n p
      calc (p - 1) * (n / p + ((n / p).factorial).factorization p)
          = (p - 1) * (n / p) + (p - 1) * ((n / p).factorial).factorization p := by ring
        _ ≤ (p - 1) * (n / p) + n / p := Nat.add_le_add_left hrec _
        _ = p * (n / p) := hmul
        _ ≤ n := hle

private lemma prod_primes_dyadic_le (j : ℕ) :
    ∏ p ∈ (Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, p ≤ 2 ^ (2 * 2 ^ j) := by
  rcases Nat.lt_trichotomy j 1 with hj0 | rfl | hj2
  · have : j = 0 := by omega
    subst this; decide
  · decide
  · set m := 2 ^ j
    have hm_pos : 0 < m := Nat.pow_pos (by decide)
    have hm_not_prime : ¬ m.Prime := by
      intro hpr
      have h2m : 2 ∣ m := dvd_pow_self 2 (by omega)
      have h2eq : 2 = m := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp h2m
      have h4le : 4 ≤ m := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hdvd : (∏ p ∈ (Ico m (2 * m)).filter Nat.Prime, p) ∣ (2 * m).choose m := by
      set Pm := (Ico m (2 * m)).filter Nat.Prime
      have haux : ∀ U : Finset ℕ, U ⊆ Pm → (∏ p ∈ U, p) ∣ (2 * m).choose m := by
        intro U hU
        induction U using Finset.induction_on with
        | empty => simp
        | @insert p U hpU ih =>
          rw [Finset.prod_insert hpU]
          have hpM : p ∈ Pm := hU (Finset.mem_insert_self p U)
          have hUsub : U ⊆ Pm := fun x hx => hU (Finset.mem_insert_of_mem hx)
          rcases mem_filter.mp hpM with ⟨hpI, hp_pr⟩
          rcases mem_Ico.mp hpI with ⟨hlo, hhi⟩
          have hp_ne_m : p ≠ m := fun h => hm_not_prime (h ▸ hp_pr)
          have hcop : Nat.Coprime p (∏ q ∈ U, q) := by
            refine Nat.Coprime.prod_right fun q hqU => ?_
            have hq_pr := (mem_filter.mp (hUsub hqU)).2
            exact (Nat.coprime_primes hp_pr hq_pr).mpr (fun h => hpU (h ▸ hqU))
          have hp_dvd : p ∣ (2 * m).choose m := by
            have h1 : p ∣ (2 * m).factorial := hp_pr.dvd_factorial.mpr (by omega)
            have h2 : ¬ p ∣ m.factorial := by
              intro hd
              have := hp_pr.dvd_factorial.mp hd
              omega
            have h3 : (2 * m).choose m * (m.factorial * m.factorial) = (2 * m).factorial := by
              have hc := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
              have hsub : 2 * m - m = m := by omega
              rw [hsub] at hc
              linarith
            rw [← h3] at h1
            rcases hp_pr.dvd_mul.mp h1 with hch | hff
            · exact hch
            · rcases hp_pr.dvd_mul.mp hff with h | h <;> exact absurd h h2
          exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd (ih hUsub)
      exact haux Pm (Finset.Subset.refl _)
    have hch_le : (2 * m).choose m ≤ 2 ^ (2 * m) := by
      have hmem : m ∈ range (2 * m + 1) := mem_range.mpr (by omega)
      calc (2 * m).choose m ≤ ∑ k ∈ range (2 * m + 1), (2 * m).choose k :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
        _ = 2 ^ (2 * m) := Nat.sum_range_choose (2 * m)
    have h2m : 2 ^ (j + 1) = 2 * m := by dsimp only [m]; rw [pow_succ']
    rw [h2m]
    exact le_trans (Nat.le_of_dvd (Nat.choose_pos (by omega)) hdvd) hch_le

private lemma sum_log_primes_le (N : ℕ) (hN : 2 ≤ N) :
    ∑ p ∈ (range (N + 1)).filter Nat.Prime, Real.log (p : ℝ) ≤ 4 * (N : ℝ) := by
  let L := Nat.log 2 N
  have hL1 : 1 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by simpa using hN)
  have h2L : 2 ^ L ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hsub : (range (N + 1)).filter Nat.Prime ⊆
      (Icc 1 L).biUnion (fun j => (Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpN, hp_pr⟩
    have hp_le : p ≤ N := by have := mem_range.mp hpN; omega
    let j := Nat.log 2 p
    have hj1 : 1 ≤ j := Nat.le_log_of_pow_le (by norm_num) (by simpa using hp_pr.two_le)
    have hjL : j ≤ L := Nat.log_mono_right hp_le
    exact mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, hjL⟩,
      mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hp_pr.ne_zero,
        Nat.lt_pow_succ_log_self (by norm_num) p⟩, hp_pr⟩⟩
  have hbiUnion_le : ∀ (s : Finset ℕ) (t : ℕ → Finset ℕ) (f : ℕ → ℝ),
      (∀ x, 0 ≤ f x) → ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
    intro s t f hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hu : ∑ x ∈ t a ∪ s.biUnion t, f x + ∑ x ∈ t a ∩ s.biUnion t, f x =
          ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := Finset.sum_union_inter
      have hi : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
      linarith
  have hdyad : ∀ j : ℕ,
      ∑ p ∈ (Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ) ≤
        ((2 * 2 ^ j : ℕ) : ℝ) := by
    intro j
    set Pj := (Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime
    have hlog_prod : ∑ p ∈ Pj, Real.log (p : ℝ) = Real.log ((∏ p ∈ Pj, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod]
      intro p hp
      exact Nat.cast_ne_zero.mpr (mem_filter.mp hp).2.ne_zero
    rw [hlog_prod]
    have hpos : (0 : ℝ) < ((∏ p ∈ Pj, p : ℕ) : ℝ) := by
      have hnat_pos : 0 < ∏ p ∈ Pj, p := Finset.prod_pos fun p hp => by
        have hp_pr : p.Prime := (mem_filter.mp hp).2
        exact hp_pr.pos
      exact_mod_cast hnat_pos
    have hle : ((∏ p ∈ Pj, p : ℕ) : ℝ) ≤ ((2 ^ (2 * 2 ^ j) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (prod_primes_dyadic_le j)
    have hlog2 : Real.log 2 ≤ 1 := by
      have h1 : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    calc Real.log ((∏ p ∈ Pj, p : ℕ) : ℝ)
        ≤ Real.log ((2 ^ (2 * 2 ^ j) : ℕ) : ℝ) := Real.log_le_log hpos hle
      _ = ((2 * 2 ^ j : ℕ) : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Real.log_pow]; norm_num
      _ ≤ ((2 * 2 ^ j : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 (by positivity)
      _ = ((2 * 2 ^ j : ℕ) : ℝ) := mul_one _
  have hgeom : ∑ j ∈ Icc 1 L, (2 * 2 ^ j : ℕ) ≤ 4 * 2 ^ L := by
    have hsum_all : ∀ k : ℕ, ∑ j ∈ range (k + 1), 2 ^ j = 2 ^ (k + 1) - 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
        rw [pow_succ']
        omega
    have hsubR : Icc 1 L ⊆ range (L + 1) := fun j hj => mem_range.mpr (by have := (mem_Icc.mp hj).2; omega)
    calc ∑ j ∈ Icc 1 L, (2 * 2 ^ j) = 2 * ∑ j ∈ Icc 1 L, 2 ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ∑ j ∈ range (L + 1), 2 ^ j := Nat.mul_le_mul_left 2 (Finset.sum_le_sum_of_subset hsubR)
      _ = 2 * (2 ^ (L + 1) - 1) := by rw [hsum_all L]
      _ ≤ 4 * 2 ^ L := by rw [pow_succ']; omega
  have hgeomR : ∑ j ∈ Icc 1 L, ((2 * 2 ^ j : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by
    have h1 : ((∑ j ∈ Icc 1 L, (2 * 2 ^ j : ℕ) : ℕ) : ℝ) ≤ (4 * 2 ^ L : ℝ) := by
      exact_mod_cast hgeom
    rw [Nat.cast_sum] at h1
    have h2 : (4 * 2 ^ L : ℝ) ≤ 4 * (N : ℝ) := by
      have : ((2 ^ L : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr h2L
      push_cast at this ⊢; linarith
    exact h1.trans h2
  calc ∑ p ∈ (range (N + 1)).filter Nat.Prime, Real.log (p : ℝ)
      ≤ ∑ p ∈ (Icc 1 L).biUnion (fun j => (Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime),
          Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by
          rcases Nat.eq_zero_or_pos p with rfl | hp
          · simp
          · exact Real.log_nonneg (by exact_mod_cast hp))
    _ ≤ ∑ j ∈ Icc 1 L, ∑ p ∈ (Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ) :=
        hbiUnion_le _ _ _ (fun p => by
          rcases Nat.eq_zero_or_pos p with rfl | hp
          · simp
          · exact Real.log_nonneg (by exact_mod_cast hp))
    _ ≤ ∑ j ∈ Icc 1 L, ((2 * 2 ^ j : ℕ) : ℝ) := Finset.sum_le_sum fun j _ => hdyad j
    _ ≤ 4 * (N : ℝ) := hgeomR

private lemma sum_log_div_mul_pred_le (N : ℕ) (hN : 2 ≤ N) :
    ∑ p ∈ (range (N + 1)).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 6 := by
  let L := Nat.log 2 N
  have hsub : (range (N + 1)).filter Nat.Prime ⊆
      (Icc 1 L).biUnion (fun j => (Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpN, hp_pr⟩
    have hp_le : p ≤ N := by have := mem_range.mp hpN; omega
    let j := Nat.log 2 p
    have hj1 : 1 ≤ j := Nat.le_log_of_pow_le (by norm_num) (by simpa using hp_pr.two_le)
    have hjL : j ≤ L := Nat.log_mono_right hp_le
    exact mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, hjL⟩,
      mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hp_pr.ne_zero,
        Nat.lt_pow_succ_log_self (by norm_num) p⟩, hp_pr⟩⟩
  have hbiUnion_le : ∀ (s : Finset ℕ) (t : ℕ → Finset ℕ) (f : ℕ → ℝ),
      (∀ x, 0 ≤ f x) → ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
    intro s t f hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hu : ∑ x ∈ t a ∪ s.biUnion t, f x + ∑ x ∈ t a ∩ s.biUnion t, f x =
          ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := Finset.sum_union_inter
      have hi : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
      linarith
  have hnonneg : ∀ p : ℕ, 0 ≤ Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    intro p
    rcases le_or_gt 2 p with hp2 | hp1
    · have h1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
      have h2 : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
        linarith
      exact div_nonneg (Real.log_nonneg h1) (by positivity)
    · have : p = 0 ∨ p = 1 := by omega
      rcases this with rfl | rfl <;> simp
  have hblock : ∀ j : ℕ, 1 ≤ j →
      ∑ p ∈ (Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 2 * (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j) := by
    intro j hj1
    set Pj := (Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime
    have hcard : Pj.card ≤ 2 ^ j := by
      calc Pj.card ≤ (Ico (2 ^ j) (2 ^ (j + 1))).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ (j + 1) - 2 ^ j := Nat.card_Ico _ _
        _ = 2 ^ j := by rw [pow_succ']; omega
    have hterm : ∀ p ∈ Pj,
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
          ((j + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ j * (2 : ℝ) ^ (j - 1)) := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hpI, hp_pr⟩
      rcases mem_Ico.mp hpI with ⟨hlo, hhi⟩
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
      have hlog_le : Real.log (p : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
        have h1 : (p : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hhi.le
        have h2 := Real.log_le_log hp_pos h1
        rw [Nat.cast_pow, Real.log_pow] at h2
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
        calc Real.log (p : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * Real.log (2 : ℝ) := by simpa using h2
          _ ≤ ((j + 1 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 (by positivity)
          _ = ((j + 1 : ℕ) : ℝ) := mul_one _
      have hden_ge : (2 : ℝ) ^ j * (2 : ℝ) ^ (j - 1) ≤ (p : ℝ) * ((p : ℝ) - 1) := by
        have hloR : (2 : ℝ) ^ j ≤ (p : ℝ) := by exact_mod_cast hlo
        have h2jm1 : (2 : ℝ) ^ (j - 1) ≤ (p : ℝ) - 1 := by
          have hpow : 2 * 2 ^ (j - 1) = 2 ^ j := by
            rw [← pow_succ', Nat.sub_add_cancel hj1]
          have h1 : 1 ≤ 2 ^ (j - 1) := Nat.one_le_pow _ _ (by decide)
          have hnat : 2 ^ (j - 1) + 1 ≤ p := by omega
          have hnatR : ((2 ^ (j - 1) : ℕ) : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hnat
          push_cast at hnatR; linarith
        exact mul_le_mul hloR h2jm1 (by positivity) (by positivity)
      exact div_le_div₀ (by positivity) hlog_le (by positivity) hden_ge
    calc ∑ p ∈ Pj, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
        ≤ ∑ _p ∈ Pj, ((j + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ j * (2 : ℝ) ^ (j - 1)) :=
          Finset.sum_le_sum hterm
      _ = (Pj.card : ℝ) * (((j + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ j * (2 : ℝ) ^ (j - 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ j * (((j + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ j * (2 : ℝ) ^ (j - 1))) := by
          have hcardR : (Pj.card : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hcard
          exact mul_le_mul_of_nonneg_right hcardR (by positivity)
      _ = 2 * (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j) := by
          have hpow : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hj1]
          have hne1 : (2 : ℝ) ^ j ≠ 0 := by positivity
          have hne2 : (2 : ℝ) ^ (j - 1) ≠ 0 := by positivity
          rw [hpow] at hne1 ⊢
          field_simp [hne2]
  have hsum_k : ∀ k : ℕ, ∑ j ∈ Icc 1 k, (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j) =
      3 - (((k + 3 : ℕ) : ℝ) / (2 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hnot : k + 1 ∉ Icc 1 k := by simp
      rw [hIcc, Finset.sum_insert hnot, ih]
      have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
      rw [pow_succ']
      push_cast
      field_simp [hne]
      ring
  calc ∑ p ∈ (range (N + 1)).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ p ∈ (Icc 1 L).biUnion (fun j => (Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime),
          Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hnonneg p)
    _ ≤ ∑ j ∈ Icc 1 L, ∑ p ∈ (Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime,
          Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) :=
        hbiUnion_le _ _ _ hnonneg
    _ ≤ ∑ j ∈ Icc 1 L, (2 * (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j)) :=
        Finset.sum_le_sum fun j hj => hblock j (mem_Icc.mp hj).1
    _ = 2 * ∑ j ∈ Icc 1 L, (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j) := (Finset.mul_sum _ _ _).symm
    _ = 2 * (3 - (((L + 3 : ℕ) : ℝ) / (2 : ℝ) ^ L)) := by rw [hsum_k L]
    _ ≤ 6 := by
        have : (0 : ℝ) ≤ ((L + 3 : ℕ) : ℝ) / (2 : ℝ) ^ L := by positivity
        linarith

private lemma log_factorial_le (N : ℕ) (hN : 1 ≤ N) :
    Real.log (N.factorial : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
  have hle : N.factorial ≤ N ^ N := Nat.factorial_le_pow N
  have hpos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have h1 : Real.log (N.factorial : ℝ) ≤ Real.log ((N ^ N : ℕ) : ℝ) :=
    Real.log_le_log hpos (Nat.cast_le.mpr hle)
  simpa [Nat.cast_pow, Real.log_pow] using h1

private lemma log_factorial_ge (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) ≤ Real.log (N.factorial : ℝ) := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hih := ih hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hlog_step : Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ 1 / (k : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
        have hsub : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
          push_cast; field_simp [hk_pos.ne']; ring
        linarith
      rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hlog_step
      have hmul : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hlog_step hk_pos.le
        have hrhs : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp [hk_pos.ne']
        linarith
      have hfact : Real.log ((k + 1).factorial : ℝ) =
          Real.log ((k + 1 : ℕ) : ℝ) + Real.log (k.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul,
          Real.log_mul hk1_pos.ne' (by exact_mod_cast (Nat.factorial_pos k).ne')]
      rw [hfact]
      push_cast at hmul ⊢
      linarith

private lemma log_factorial_eq_sum_primes (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ (range (N + 1)).filter Nat.Prime,
        ((N.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
  have hpf_sub : N.factorial.factorization.support ⊆ (range (N + 1)).filter Nat.Prime := by
    intro p hp
    rw [Nat.support_factorization] at hp
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp_le := hp_pr.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hp_pr⟩
  rw [Real.log_nat_eq_sum_factorization]
  refine Finset.sum_subset hpf_sub fun p _ hp_not => ?_
  simp [Finsupp.notMem_support_iff.mp hp_not]

private lemma mertens_upper (N : ℕ) (hN : 2 ≤ N) :
    ∑ p ∈ (range (N + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (N : ℝ) + 4 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hmul_le : (N : ℝ) * ∑ p ∈ (range (N + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
      (N : ℝ) * (Real.log (N : ℝ) + 4) := by
    rw [Finset.mul_sum]
    have h1 : ∑ p ∈ (range (N + 1)).filter Nat.Prime, (N : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) ≤
        ∑ p ∈ (range (N + 1)).filter Nat.Prime,
          (((N.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) + Real.log (p : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp_pr := (mem_filter.mp hp).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
      have hdiv : (N : ℝ) / (p : ℝ) ≤ ((N / p : ℕ) : ℝ) + 1 := by
        have hnat : N < p * (N / p + 1) := by
          have := Nat.div_add_mod N p
          have := Nat.mod_lt N hp_pr.pos
          nlinarith
        have hR : (N : ℝ) < (p : ℝ) * (((N / p : ℕ) : ℝ) + 1) := by exact_mod_cast hnat
        rw [div_le_iff₀ hp_pos]; linarith
      have hge : ((N / p : ℕ) : ℝ) ≤ ((N.factorial.factorization p : ℕ) : ℝ) :=
        Nat.cast_le.mpr (fact_val_ge_div p N hp_pr)
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)
      calc (N : ℝ) * (Real.log (p : ℝ) / (p : ℝ))
          = ((N : ℝ) / (p : ℝ)) * Real.log (p : ℝ) := by ring
        _ ≤ (((N.factorial.factorization p : ℕ) : ℝ) + 1) * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) hlog_nn
        _ = ((N.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) + Real.log (p : ℝ) := by ring
    rw [Finset.sum_add_distrib, ← log_factorial_eq_sum_primes N] at h1
    have h2 := log_factorial_le N (by omega)
    have h3 := sum_log_primes_le N hN
    linarith
  exact le_of_mul_le_mul_left hmul_le hN_pos

private lemma mertens_lower (N : ℕ) (hN : 2 ≤ N) :
    Real.log (N : ℝ) - 7 ≤ ∑ p ∈ (range (N + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hmul_ge : (N : ℝ) * (Real.log (N : ℝ) - 7) ≤
      (N : ℝ) * ∑ p ∈ (range (N + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
    have h1 : Real.log (N.factorial : ℝ) ≤
        (N : ℝ) * ∑ p ∈ (range (N + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) +
        (N : ℝ) * ∑ p ∈ (range (N + 1)).filter Nat.Prime,
          Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      rw [log_factorial_eq_sum_primes N, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      have hp_pr := (mem_filter.mp hp).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
        linarith
      have hv_le : ((N.factorial.factorization p : ℕ) : ℝ) ≤ (N : ℝ) / ((p : ℝ) - 1) := by
        rw [le_div_iff₀ hp1_pos]
        have hnat := fact_val_mul_pred_le p hp_pr N
        have hR : (((p - 1 : ℕ) : ℝ)) * ((N.factorial.factorization p : ℕ) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_sub hp_pr.one_lt.le, Nat.cast_one] at hR
        linarith
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)
      have hid : (N : ℝ) * (Real.log (p : ℝ) / (p : ℝ) + Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) =
          ((N : ℝ) / ((p : ℝ) - 1)) * Real.log (p : ℝ) := by
        field_simp [hp_pos.ne', hp1_pos.ne']; ring
      rw [hid]
      exact mul_le_mul_of_nonneg_right hv_le hlog_nn
    have h2 := log_factorial_ge N (by omega)
    have h3 := sum_log_div_mul_pred_le N hN
    nlinarith
  exact le_of_mul_le_mul_left hmul_ge hN_pos

private lemma sum_inv_Ioc_ge (A B : ℕ) (hA : 2 ≤ A) (hAB : A ≤ B) :
    (Real.log (B : ℝ) - Real.log (A : ℝ) - 11) / Real.log (B : ℝ) ≤
      ∑ p ∈ (Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  have hB : 2 ≤ B := le_trans hA hAB
  have hlogB_pos : 0 < Real.log (B : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  rw [div_le_iff₀ hlogB_pos]
  have hdisj : Disjoint ((range (A + 1)).filter Nat.Prime) ((Ioc A B).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := mem_range.mp (mem_filter.mp hp1).1
    have h2 := (mem_Ioc.mp (mem_filter.mp hp2).1).1
    omega
  have hunion : (range (A + 1)).filter Nat.Prime ∪ (Ioc A B).filter Nat.Prime =
      (range (B + 1)).filter Nat.Prime := by
    ext p
    simp only [mem_union, mem_filter, mem_range, mem_Ioc]
    constructor
    · rintro (⟨h1, hp⟩ | ⟨⟨_, h2⟩, hp⟩) <;> exact ⟨by omega, hp⟩
    · rintro ⟨h1, hp⟩
      rcases le_or_gt p A with hle | hgt
      · exact Or.inl ⟨by omega, hp⟩
      · exact Or.inr ⟨⟨hgt, by omega⟩, hp⟩
  have hdiff : Real.log (B : ℝ) - Real.log (A : ℝ) - 11 ≤
      ∑ p ∈ (Ioc A B).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
    have hlow := mertens_lower B hB
    have hup := mertens_upper A hA
    rw [← hunion, Finset.sum_union hdisj] at hlow
    linarith
  calc Real.log (B : ℝ) - Real.log (A : ℝ) - 11
      ≤ ∑ p ∈ (Ioc A B).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := hdiff
    _ ≤ ∑ p ∈ (Ioc A B).filter Nat.Prime, Real.log (B : ℝ) / (p : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        rcases mem_filter.mp hp with ⟨hpI, hp_pr⟩
        have hpB : (p : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr (mem_Ioc.mp hpI).2
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
        exact div_le_div_of_nonneg_right (Real.log_le_log hp_pos hpB) hp_pos.le
    _ = (∑ p ∈ (Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) * Real.log (B : ℝ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => by ring

private lemma sum_inv_sq_Ioc_le (A B : ℕ) (hA : 2 ≤ A) :
    ∑ p ∈ (Ioc A B).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / (A : ℝ) := by
  have htele : ∀ n : ℕ, A ≤ n →
      ∑ k ∈ Ioc A n, ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) = 1 / (A : ℝ) - 1 / (n : ℝ) := by
    intro n hAn
    induction n with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hAn with hEq | hlt
      · have hEq' : k + 1 = A := hEq.symm
        rw [hEq', Finset.Ioc_self]; simp
      · have hAk : A ≤ k := by omega
        have hIoc : Ioc A (k + 1) = insert (k + 1) (Ioc A k) := by
          ext x; simp only [mem_Ioc, mem_insert]; omega
        have hnot : k + 1 ∉ Ioc A k := by simp
        rw [hIoc, Finset.sum_insert hnot, ih hAk]
        push_cast; ring
  rcases le_or_gt A B with hAB | hBA
  · calc ∑ p ∈ (Ioc A B).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2)
        ≤ ∑ k ∈ Ioc A B, (1 : ℝ) / ((k : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ ∑ k ∈ Ioc A B, ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
          apply Finset.sum_le_sum
          intro k hk
          have hkA : A < k := (mem_Ioc.mp hk).1
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
          have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
            linarith
          have hid : (1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
            field_simp [hk_pos.ne', hk1_pos.ne']; ring
          rw [hid]
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      _ = 1 / (A : ℝ) - 1 / (B : ℝ) := htele B hAB
      _ ≤ 1 / (A : ℝ) := by
          have : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
          linarith
  · have hemp : Ioc A B = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp]; simp

private lemma two_mul_pairs_eq_sq_sub (P : Finset ℕ) :
    2 * ∑ a ∈ P, ∑ b ∈ P.filter (a < ·), (1 : ℝ) / ((a : ℝ) * (b : ℝ)) =
      (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ 2 - ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2) := by
  have hsq : (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ 2 =
      ∑ a ∈ P, ∑ b ∈ P, (1 : ℝ) / ((a : ℝ) * (b : ℝ)) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  have hsplit : ∀ a ∈ P,
      ∑ b ∈ P, (1 : ℝ) / ((a : ℝ) * (b : ℝ)) =
        (∑ b ∈ P.filter (a < ·), (1 : ℝ) / ((a : ℝ) * (b : ℝ))) +
        (∑ b ∈ P.filter (· < a), (1 : ℝ) / ((a : ℝ) * (b : ℝ))) +
        (1 : ℝ) / ((a : ℝ) ^ 2) := by
    intro a ha
    have h1 : P = P.filter (a < ·) ∪ P.filter (· < a) ∪ {a} := by
      ext b
      simp only [mem_union, mem_filter, mem_singleton]
      constructor
      · intro hb
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact Or.inl (Or.inl ⟨hb, hlt⟩)
        · exact Or.inr rfl
        · exact Or.inl (Or.inr ⟨hb, hgt⟩)
      · rintro ((⟨hb, _⟩ | ⟨hb, _⟩) | rfl) <;> assumption
    have hd1 : Disjoint (P.filter (a < ·)) (P.filter (· < a)) := by
      rw [Finset.disjoint_left]; intro b h1 h2
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hd2 : Disjoint (P.filter (a < ·) ∪ P.filter (· < a)) {a} := by
      rw [Finset.disjoint_right]; intro b hb hmem
      rw [mem_singleton.mp hb] at hmem
      simp only [mem_union, mem_filter] at hmem
      rcases hmem with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    conv_lhs => rw [h1]
    rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton, sq]
  have hsymm : ∑ a ∈ P, ∑ b ∈ P.filter (· < a), (1 : ℝ) / ((a : ℝ) * (b : ℝ)) =
      ∑ a ∈ P, ∑ b ∈ P.filter (a < ·), (1 : ℝ) / ((a : ℝ) * (b : ℝ)) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  rw [hsq, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib, hsymm]
  ring

theorem solution_aux :
    OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R1.H1 := by
  refine ⟨2 ^ 2000, fun Q hQ => ?_⟩
  dsimp only
  set P := (Ioc Q (Q ^ 2)).filter Nat.Prime
  have h100 : 100 ≤ Q :=
    le_trans (le_trans (by decide : 100 ≤ 2 ^ 7) (Nat.pow_le_pow_right (by decide) (by decide : 7 ≤ 2000))) hQ
  have hlogQ_ge : (1000 : ℝ) ≤ Real.log (Q : ℝ) := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hpow_pos : (0 : ℝ) < ((2 ^ 2000 : ℕ) : ℝ) := by positivity
    have h1 := Real.log_le_log hpow_pos (Nat.cast_le (α := ℝ).mpr hQ)
    rw [Nat.cast_pow, Real.log_pow] at h1
    norm_num at h1
    linarith
  let M : ℕ := Q * Nat.sqrt Q
  have hsqrt10 : 10 ≤ Nat.sqrt Q := Nat.le_sqrt.mpr (by omega)
  have hsqrt_le : Nat.sqrt Q ≤ Q := Nat.sqrt_le_self Q
  have hQM : Q ≤ M := Nat.le_mul_of_pos_right Q (by omega)
  have hMQ2 : M ≤ Q ^ 2 := by
    have : M = Q * Nat.sqrt Q := rfl
    rw [this, sq]
    exact Nat.mul_le_mul_left Q hsqrt_le
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hlogM_le : Real.log (M : ℝ) ≤ (3 / 2 : ℝ) * Real.log (Q : ℝ) := by
    have hnat : M ^ 2 ≤ Q ^ 3 := by
      have hsq : (Nat.sqrt Q) ^ 2 ≤ Q := by rw [sq]; exact Nat.sqrt_le Q
      have hM2 : M ^ 2 = Q ^ 2 * (Nat.sqrt Q) ^ 2 := by dsimp only [M]; ring
      have hQ3 : Q ^ 3 = Q ^ 2 * Q := by ring
      rw [hM2, hQ3]
      exact Nat.mul_le_mul_left (Q ^ 2) hsq
    have hR := Real.log_le_log (by positivity : (0 : ℝ) < ((M ^ 2 : ℕ) : ℝ)) (Nat.cast_le (α := ℝ).mpr hnat)
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow] at hR
    push_cast at hR
    linarith
  have hlogM_ge : (3 / 2 : ℝ) * Real.log (Q : ℝ) - 1 ≤ Real.log (M : ℝ) := by
    have hnat : Q ^ 3 ≤ 4 * M ^ 2 := by
      have hlt : Q < (Nat.sqrt Q + 1) ^ 2 := by
        have := Nat.lt_succ_sqrt Q
        rw [sq]; exact this
      have h4 : (Nat.sqrt Q + 1) ^ 2 ≤ 4 * (Nat.sqrt Q) ^ 2 := by
        have h1 : Nat.sqrt Q + 1 ≤ 2 * Nat.sqrt Q := by omega
        calc
          (Nat.sqrt Q + 1) ^ 2 ≤ (2 * Nat.sqrt Q) ^ 2 := Nat.pow_le_pow_left h1 2
          _ = 4 * (Nat.sqrt Q) ^ 2 := by ring
      have hQ4 : Q ≤ 4 * (Nat.sqrt Q) ^ 2 := by omega
      have hM2 : 4 * M ^ 2 = Q ^ 2 * (4 * (Nat.sqrt Q) ^ 2) := by dsimp only [M]; ring
      have hQ3 : Q ^ 3 = Q ^ 2 * Q := by ring
      rw [hM2, hQ3]
      exact Nat.mul_le_mul_left (Q ^ 2) hQ4
    have hR := Real.log_le_log (by positivity : (0 : ℝ) < ((Q ^ 3 : ℕ) : ℝ)) (Nat.cast_le (α := ℝ).mpr hnat)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at hR
    have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
      have h4eq : (4 : ℝ) = 2 ^ 2 := by norm_num
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      rw [h4eq, Real.log_pow]; norm_num; linarith
    push_cast at hR
    linarith
  have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith
  have hlogQ_pos : 0 < Real.log (Q : ℝ) := by linarith
  have hS1 : (1 / 3 : ℝ) - 8 / 1000 ≤ ∑ p ∈ (Ioc Q M).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    have h1 := sum_inv_Ioc_ge Q M (by omega) hQM
    have hnum_ge : (1 / 2 : ℝ) * Real.log (Q : ℝ) - 12 ≤ Real.log (M : ℝ) - Real.log (Q : ℝ) - 11 := by
      linarith
    have hnum_pos : (0 : ℝ) ≤ (1 / 2 : ℝ) * Real.log (Q : ℝ) - 12 := by linarith
    have hstep : ((1 / 2 : ℝ) * Real.log (Q : ℝ) - 12) / ((3 / 2 : ℝ) * Real.log (Q : ℝ)) ≤
        (Real.log (M : ℝ) - Real.log (Q : ℝ) - 11) / Real.log (M : ℝ) :=
      div_le_div₀ (by linarith) hnum_ge hlogM_pos hlogM_le
    have hfin : (1 / 3 : ℝ) - 8 / 1000 ≤
        ((1 / 2 : ℝ) * Real.log (Q : ℝ) - 12) / ((3 / 2 : ℝ) * Real.log (Q : ℝ)) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    linarith
  have hS2 : (1 / 4 : ℝ) - 11 / 2000 ≤ ∑ p ∈ (Ioc M (Q ^ 2)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    have h1 := sum_inv_Ioc_ge M (Q ^ 2) (by omega) hMQ2
    have hlogQ2 : Real.log ((Q ^ 2 : ℕ) : ℝ) = 2 * Real.log (Q : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]; norm_num
    rw [hlogQ2] at h1
    have hfin : (1 / 4 : ℝ) - 11 / 2000 ≤
        (2 * Real.log (Q : ℝ) - Real.log (M : ℝ) - 11) / (2 * Real.log (Q : ℝ)) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    linarith
  have hdisj : Disjoint ((Ioc Q M).filter Nat.Prime) ((Ioc M (Q ^ 2)).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have := (mem_Ioc.mp (mem_filter.mp h1).1).2
    have := (mem_Ioc.mp (mem_filter.mp h2).1).1
    omega
  have hunion : (Ioc Q M).filter Nat.Prime ∪ (Ioc M (Q ^ 2)).filter Nat.Prime = P := by
    ext p
    simp only [mem_union, mem_filter, mem_Ioc, P]
    constructor
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩
      rcases le_or_gt p M with hle | hgt
      · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
      · exact Or.inr ⟨⟨hgt, h2⟩, hp⟩
  have hS_ge : (11 / 20 : ℝ) ≤ ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := by
    rw [← hunion, Finset.sum_union hdisj]
    linarith
  have hS2_le : ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / 100 := by
    have h1 := sum_inv_sq_Ioc_le Q (Q ^ 2) (by omega)
    have h2 : (1 : ℝ) / (Q : ℝ) ≤ 1 / 100 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast h100)
    exact h1.trans h2
  have hR_main : (1 : ℝ) ≤ 8 * ∑ a ∈ P, ∑ b ∈ P.filter (a < ·), (1 : ℝ) / ((a : ℝ) * (b : ℝ)) := by
    have hid := two_mul_pairs_eq_sq_sub P
    have hsq : (11 / 20 : ℝ) ^ 2 ≤ (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ 2 := by nlinarith
    nlinarith
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact hR_main

end OMA.Proof_Erdos396_Up82020_H1

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R1.H1 :=
  OMA.Proof_Erdos396_Up82020_H1.solution_aux
