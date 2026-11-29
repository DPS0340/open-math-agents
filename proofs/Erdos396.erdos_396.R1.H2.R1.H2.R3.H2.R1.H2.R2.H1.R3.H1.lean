import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R3
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R2.H1.R3.H1

Elementary Chebyshev + Legendre lower bound on `∑_{2Y < p ≤ Y^2} 1 / p` paired with a
36-way round-robin partition of the sorted prime list `P.sort (· ≤ ·)`:
1. By Legendre's recursion `v_p(n!) = n / p + v_p((n / p)!)`, we have `n / p ≤ v_p(n!)` and
   `(p - 1) * v_p(n!) ≤ n`.
2. Combining `n^n ≤ 3^n * n!` (proved via `(1 + 1/n)^n ≤ 3`) and a dyadic shell bound
   `∑_{p ≤ n} log p / (p * (p - 1)) ≤ 6 * log 2` yields
   `∑_{p ≤ Y^2} log p / p ≥ 2 * log Y - log 3 - 6 * log 2`.
3. Combining `∏_{p ≤ n} p ≤ 4^n` (Erdős's binomial induction) with `n! ≤ n^n` yields
   `∑_{p ≤ 2Y} log p / p ≤ log (2Y) + log 4 = log Y + 3 * log 2`.
4. Subtracting gives `∑_{2Y < p ≤ Y^2} 1 / p ≥ 1 / 4` for all `Y ≥ 1536 ^ 2`.
5. Partitioning `P.sort (· ≤ ·)` by index modulo `36` shifts consecutive buckets by at most
   `1 / (2 * Y)`, so every bucket satisfies `288 * ∑_{q ∈ S j} 1 / q ≥ 1`.
-/

namespace OMA.Proof_Erdos396_Up96023_H1

open Finset
open scoped BigOperators Classical

private lemma two_pow_pred_le_fact (k : ℕ) (hk : 1 ≤ k) : 2 ^ (k - 1) ≤ k.factorial := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      have h1 := ih (by omega)
      change 2 ^ (m + 1) ≤ (m + 2).factorial
      rw [pow_succ', Nat.factorial_succ]
      exact Nat.mul_le_mul (by omega) h1

private lemma geom_half_sum_le (n : ℕ) : ∑ k ∈ range n, ((1 : ℚ) / 2) ^ k ≤ 2 := by
  have hid : ∀ m : ℕ, ∑ k ∈ range m, ((1 : ℚ) / 2) ^ k = 2 - 2 * ((1 : ℚ) / 2) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih, pow_succ]; ring
  rw [hid n]
  have hnn : (0 : ℚ) ≤ 2 * ((1 : ℚ) / 2) ^ n := by positivity
  linarith

private lemma succ_pow_le_three_mul (n : ℕ) (hn : 1 ≤ n) : (n + 1) ^ n ≤ 3 * n ^ n := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
  have hdiv : ((n + 1 : ℚ) / (n : ℚ)) ^ n ≤ 3 := by
    have hsplit : (n + 1 : ℚ) / (n : ℚ) = 1 + 1 / (n : ℚ) := by
      field_simp [hn_pos.ne']
    rw [hsplit, add_pow]
    have hterm : ∀ k ∈ range (n + 1),
        (1 : ℚ) ^ k * (1 / (n : ℚ)) ^ (n - k) * (n.choose k : ℚ) =
          (n.choose (n - k) : ℚ) / (n : ℚ) ^ (n - k) := by
      intro k hk
      have hkn : k ≤ n := by have := mem_range.mp hk; omega
      rw [one_pow, one_mul, one_div_pow, Nat.choose_symm hkn]
      ring
    have hrew : ∑ k ∈ range (n + 1), (1 : ℚ) ^ k * (1 / (n : ℚ)) ^ (n - k) * (n.choose k : ℚ) =
        ∑ j ∈ range (n + 1), (n.choose j : ℚ) / (n : ℚ) ^ j := by
      rw [sum_congr rfl hterm]
      exact Finset.sum_range_reflect (fun j => (n.choose j : ℚ) / (n : ℚ) ^ j) (n + 1)
    rw [hrew]
    have hchoose_le : ∀ j : ℕ, (n.choose j : ℚ) / (n : ℚ) ^ j ≤ 1 / (j.factorial : ℚ) := by
      intro j
      have hj_pos : (0 : ℚ) < (j.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
      have hnj_pos : (0 : ℚ) < (n : ℚ) ^ j := pow_pos hn_pos j
      rw [div_le_div_iff₀ hnj_pos hj_pos, one_mul]
      have hnat : n.choose j * j.factorial ≤ n ^ j := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow n j
      exact_mod_cast hnat
    have hsum_le : ∑ j ∈ range (n + 1), (n.choose j : ℚ) / (n : ℚ) ^ j ≤
        ∑ j ∈ range (n + 1), (1 : ℚ) / (j.factorial : ℚ) :=
      sum_le_sum fun j _ => hchoose_le j
    have hsplit0 : ∑ j ∈ range (n + 1), (1 : ℚ) / (j.factorial : ℚ) =
        1 + ∑ k ∈ range n, (1 : ℚ) / ((k + 1).factorial : ℚ) := by
      rw [sum_range_succ']
      norm_num
      ring
    have htail : ∑ k ∈ range n, (1 : ℚ) / ((k + 1).factorial : ℚ) ≤ 2 := by
      calc ∑ k ∈ range n, (1 : ℚ) / ((k + 1).factorial : ℚ)
          ≤ ∑ k ∈ range n, ((1 : ℚ) / 2) ^ k := by
            refine sum_le_sum fun k _ => ?_
            rw [one_div_pow]
            refine one_div_le_one_div_of_le (by positivity) ?_
            exact_mod_cast two_pow_pred_le_fact (k + 1) (by omega)
        _ ≤ 2 := geom_half_sum_le n
    linarith
  have hmul : ((n + 1 : ℕ) : ℚ) ^ n ≤ 3 * (n : ℚ) ^ n := by
    rw [div_pow, div_le_iff₀ (pow_pos hn_pos n)] at hdiv
    push_cast
    exact hdiv
  exact_mod_cast hmul

private lemma pow_le_three_pow_mul_fact (n : ℕ) : n ^ n ≤ 3 ^ n * n.factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hstep := succ_pow_le_three_mul (m + 1) hm1
      calc (m + 2) ^ (m + 2)
          = (m + 2) * (m + 2) ^ (m + 1) := pow_succ' (m + 2) (m + 1)
        _ ≤ (m + 2) * (3 * (m + 1) ^ (m + 1)) := Nat.mul_le_mul_left _ hstep
        _ ≤ (m + 2) * (3 * (3 ^ (m + 1) * (m + 1).factorial)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 ih)
        _ = 3 ^ (m + 2) * (m + 2).factorial := by
            conv_rhs => rw [pow_succ', show m + 2 = (m + 1) + 1 by omega, Nat.factorial_succ]
            ring

private lemma factorial_le_pow (n : ℕ) : n.factorial ≤ n ^ n := by
  have h : ∀ k ≤ n, k.factorial ≤ n ^ k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul hk (ih (by omega))
  exact h n le_rfl

private lemma fact_factorization_rec {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n.factorial.factorization p = n / p + (n / p).factorial.factorization p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero n),
      Finsupp.add_apply, ih]
    by_cases hd : p ∣ n + 1
    · obtain ⟨k, hk⟩ := hd
      have hk_pos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hk
        omega
      have hdiv1 : (n + 1) / p = k := by rw [hk, Nat.mul_div_cancel_left k hp.pos]
      have hdiv0 : n / p = k - 1 := by
        have hp1 : 1 ≤ p := hp.pos
        have h1 : p * (k - 1) ≤ n := by
          have : p * (k - 1) + p = p * k := by
            rw [← Nat.mul_succ, show (k - 1).succ = k by omega]
          omega
        have h2 : n < p * k := by omega
        have hge : k - 1 ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [mul_comm])
        have hlt : n / p < k := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by rwa [mul_comm])
        omega
      have hfac_n1 : (n + 1).factorization p = 1 + k.factorization p := by
        rw [hk, Nat.factorization_mul hp.ne_zero hk_pos.ne', Finsupp.add_apply,
          hp.factorization_self]
      have hfac_k : k.factorial.factorization p = k.factorization p + (k - 1).factorial.factorization p := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ]
        rw [Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _), Finsupp.add_apply,
          show k - 1 + 1 = k by omega]
      rw [hdiv1, hdiv0, hfac_n1, hfac_k]
      omega
    · have hdiv_eq : (n + 1) / p = n / p := by
        have hmod := Nat.div_add_mod n p
        have hrem_lt : n % p < p := Nat.mod_lt n hp.pos
        have hrem_ne : n % p + 1 ≠ p := by
          intro heq
          apply hd
          refine ⟨n / p + 1, ?_⟩
          have : p * (n / p + 1) = p * (n / p) + p := Nat.mul_succ p (n / p)
          omega
        have h1 : n + 1 = p * (n / p) + (n % p + 1) := by omega
        rw [h1, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega : n % p + 1 < p), add_zero]
      rw [Nat.factorization_eq_zero_of_not_dvd hd, hdiv_eq, zero_add]

private lemma fact_factorization_bounds {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n / p ≤ n.factorial.factorization p ∧ (p - 1) * n.factorial.factorization p ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [fact_factorization_rec hp n]
    constructor
    · omega
    · by_cases h0 : n = 0
      · subst h0; simp
      · have hlt : n / p < n := Nat.div_lt_self (by omega) hp.one_lt
        have hsub := (ih (n / p) hlt).2
        have hmul : (p - 1) * (n / p) + (n / p) = p * (n / p) := by
          have hp1 : 1 ≤ p := hp.pos
          calc (p - 1) * (n / p) + (n / p) = ((p - 1) + 1) * (n / p) := by ring
            _ = p * (n / p) := by rw [Nat.sub_add_cancel hp1]
        have hple : p * (n / p) ≤ n := Nat.mul_div_le n p
        rw [Nat.mul_add]
        omega

private lemma primorial_le_four_pow (n : ℕ) :
    ∏ p ∈ (Icc 1 n).filter Nat.Prime, p ≤ 4 ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn2 : n ≤ 2
    · interval_cases n <;> decide
    · rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hm2 : 2 ≤ m := by omega
        have hnot : ¬ Nat.Prime (m + m) := by
          intro hp
          have h2 : 2 ∣ m + m := ⟨m, by omega⟩
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
          omega
        have heq : (Icc 1 (m + m)).filter Nat.Prime = (Icc 1 (m + m - 1)).filter Nat.Prime := by
          ext p
          simp only [mem_filter, mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            refine ⟨⟨h1, ?_⟩, hp⟩
            by_contra hgt
            have : p = m + m := by omega
            exact hnot (this ▸ hp)
          · rintro ⟨⟨h1, h2⟩, hp⟩
            exact ⟨⟨h1, by omega⟩, hp⟩
        rw [heq]
        calc ∏ p ∈ (Icc 1 (m + m - 1)).filter Nat.Prime, p
            ≤ 4 ^ (m + m - 1) := ih (m + m - 1) (by omega)
          _ ≤ 4 ^ (m + m) := Nat.pow_le_pow_right (by decide) (by omega)
      · have hm1 : 1 ≤ m := by omega
        let A := (Icc 1 (m + 1)).filter Nat.Prime
        let B := (Ioc (m + 1) (2 * m + 1)).filter Nat.Prime
        have hdisj : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro p hpA hpB
          have := (mem_Icc.mp (mem_filter.mp hpA).1).2
          have := (mem_Ioc.mp (mem_filter.mp hpB).1).1
          omega
        have hunion : (Icc 1 (2 * m + 1)).filter Nat.Prime = A ∪ B := by
          ext p
          simp only [A, B, mem_union, mem_filter, mem_Icc, mem_Ioc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            by_cases hle : p ≤ m + 1
            · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
            · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
          · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
        have hB_dvd : (∏ p ∈ B, p) ∣ (2 * m + 1).choose m := by
          refine Finset.prod_primes_dvd _ (fun p hpB => (mem_filter.mp hpB).2.prime) fun p hpB => ?_
          rcases mem_filter.mp hpB with ⟨hpIoc, hp⟩
          rcases mem_Ioc.mp hpIoc with ⟨hlo, hhi⟩
          have hid : (2 * m + 1).choose m * (m.factorial * (m + 1).factorial) = (2 * m + 1).factorial := by
            have := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m + 1 by omega)
            rw [show 2 * m + 1 - m = m + 1 by omega] at this
            linarith
          have hdvd_tot : p ∣ (2 * m + 1).choose m * (m.factorial * (m + 1).factorial) :=
            hid ▸ hp.dvd_factorial.mpr hhi
          have hnd1 : ¬ p ∣ m.factorial := by rw [hp.dvd_factorial]; omega
          have hnd2 : ¬ p ∣ (m + 1).factorial := by rw [hp.dvd_factorial]; omega
          exact (hp.dvd_mul.mp hdvd_tot).resolve_right fun h =>
            (hp.dvd_mul.mp h).elim hnd1 hnd2
        have hchoose_le : (2 * m + 1).choose m ≤ 4 ^ m := by
          have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
            rw [← Nat.choose_symm (show m ≤ 2 * m + 1 by omega)]
            congr 1; omega
          have hsub : ({m, m + 1} : Finset ℕ) ⊆ range (2 * m + 2) := by
            intro x hx; simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact mem_range.mpr (by omega)
          have h2le : 2 * (2 * m + 1).choose m ≤ ∑ k ∈ range (2 * m + 2), (2 * m + 1).choose k := by
            calc 2 * (2 * m + 1).choose m
                = (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) := by rw [hsym]; ring
              _ = ∑ k ∈ ({m, m + 1} : Finset ℕ), (2 * m + 1).choose k := by
                  rw [sum_pair (by omega : m ≠ m + 1)]
              _ ≤ ∑ k ∈ range (2 * m + 2), (2 * m + 1).choose k := sum_le_sum_of_subset hsub
          rw [Nat.sum_range_choose] at h2le
          have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
            rw [pow_succ', pow_mul]; norm_num
          omega
        have hB_le : ∏ p ∈ B, p ≤ 4 ^ m :=
          (Nat.le_of_dvd (Nat.choose_pos (by omega)) hB_dvd).trans hchoose_le
        have hA_le : ∏ p ∈ A, p ≤ 4 ^ (m + 1) := ih (m + 1) (by omega)
        rw [hunion, prod_union hdisj]
        calc (∏ p ∈ A, p) * (∏ p ∈ B, p) ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul hA_le hB_le
          _ = 4 ^ (2 * m + 1) := by rw [← pow_add]; congr 1; omega

private lemma dyadic_linear_sum (R : ℕ) :
    ∑ r ∈ range R, ((r + 2 : ℝ) / (2 : ℝ) ^ r) = 6 - (2 * (R : ℝ) + 6) / (2 : ℝ) ^ R := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ, ih, pow_succ]
    push_cast
    have hne : (2 : ℝ) ^ R ≠ 0 := by positivity
    field_simp [hne]
    ring

private lemma prime_power_tail_le (n : ℕ) :
    ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      6 * Real.log 2 := by
  let S := (Icc 1 n).filter Nat.Prime
  let R := Nat.log 2 n + 1
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  let shell (r : ℕ) : Finset ℕ := S.filter (fun p => Nat.log 2 p = r + 1)
  have hpart : S = (range R).biUnion shell := by
    ext p
    simp only [shell, mem_biUnion, mem_range, mem_filter]
    constructor
    · intro hpS
      have hp := (mem_filter.mp hpS).2
      have hpn := (mem_Icc.mp (mem_filter.mp hpS).1).2
      have hlog_ge : 1 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide) (by simpa using hp.two_le)
      have hlog_le : Nat.log 2 p ≤ Nat.log 2 n := Nat.log_mono_right hpn
      exact ⟨Nat.log 2 p - 1, by omega, hpS, by omega⟩
    · rintro ⟨_, _, hpS, _⟩; exact hpS
  have hdisj : (range R : Set ℕ).PairwiseDisjoint shell := by
    intro r₁ _ r₂ _ hne
    change Disjoint (shell r₁) (shell r₂)
    rw [Finset.disjoint_left]
    intro p h1 h2
    have e1 := (mem_filter.mp h1).2
    have e2 := (mem_filter.mp h2).2
    omega
  change ∑ p ∈ S, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 6 * Real.log 2
  rw [hpart, Finset.sum_biUnion hdisj]
  have hshell_le : ∀ r ∈ range R,
      ∑ p ∈ shell r, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        ((r + 2 : ℝ) / (2 : ℝ) ^ r) * Real.log 2 := by
    intro r _
    have hsub : shell r ⊆ Ico (2 ^ (r + 1)) (2 ^ (r + 2)) := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hpS, hlog⟩
      have hp_pr := (mem_filter.mp hpS).2
      have hlo : 2 ^ (r + 1) ≤ p := hlog ▸ Nat.pow_log_le_self 2 hp_pr.ne_zero
      have hhi : p < 2 ^ (r + 2) := by
        simpa only [hlog] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
      exact mem_Ico.mpr ⟨hlo, hhi⟩
    have hcard : ((shell r).card : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
      have hc : (shell r).card ≤ (Ico (2 ^ (r + 1)) (2 ^ (r + 2))).card := card_le_card hsub
      rw [Nat.card_Ico] at hc
      have hdiff : 2 ^ (r + 2) - 2 ^ (r + 1) = 2 ^ (r + 1) := by
        rw [show r + 2 = (r + 1) + 1 by omega, pow_succ]; omega
      rw [hdiff] at hc
      exact_mod_cast hc
    have hterm : ∀ p ∈ shell r,
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
          ((r + 2 : ℝ) * Real.log 2) / ((2 : ℝ) ^ (r + 1) * (2 : ℝ) ^ r) := by
      intro p hp
      have hp_pr := (mem_filter.mp (mem_filter.mp hp).1).2
      have hIco := mem_Ico.mp (hsub hp)
      have hp_lo : (2 : ℝ) ^ (r + 1) ≤ (p : ℝ) := by exact_mod_cast hIco.1
      have hp_hi : (p : ℝ) ≤ (2 : ℝ) ^ (r + 2) := by exact_mod_cast hIco.2.le
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
      have hlog_le : Real.log (p : ℝ) ≤ (r + 2 : ℝ) * Real.log 2 := by
        calc Real.log (p : ℝ) ≤ Real.log ((2 : ℝ) ^ (r + 2)) := Real.log_le_log hp_pos hp_hi
          _ = ((r + 2 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (r + 2)
          _ = (r + 2 : ℝ) * Real.log 2 := by push_cast; ring
      have hp1_lo : (2 : ℝ) ^ r ≤ (p : ℝ) - 1 := by
        have h2r : 2 ^ r + 1 ≤ 2 ^ (r + 1) := by
          have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
          rw [pow_succ]; omega
        have hnat : 2 ^ r + 1 ≤ p := h2r.trans hIco.1
        have hR : (2 : ℝ) ^ r + 1 ≤ (p : ℝ) := by exact_mod_cast hnat
        linarith
      have hden_le : (2 : ℝ) ^ (r + 1) * (2 : ℝ) ^ r ≤ (p : ℝ) * ((p : ℝ) - 1) :=
        mul_le_mul hp_lo hp1_lo (by positivity) hp_pos.le
      exact div_le_div₀ (by positivity) hlog_le (by positivity) hden_le
    calc ∑ p ∈ shell r, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
        ≤ ∑ _p ∈ shell r, (((r + 2 : ℝ) * Real.log 2) / ((2 : ℝ) ^ (r + 1) * (2 : ℝ) ^ r)) :=
          sum_le_sum hterm
      _ = ((shell r).card : ℝ) * (((r + 2 : ℝ) * Real.log 2) / ((2 : ℝ) ^ (r + 1) * (2 : ℝ) ^ r)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (r + 1) * (((r + 2 : ℝ) * Real.log 2) / ((2 : ℝ) ^ (r + 1) * (2 : ℝ) ^ r)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ((r + 2 : ℝ) / (2 : ℝ) ^ r) * Real.log 2 := by
          have hne : (2 : ℝ) ^ (r + 1) ≠ 0 := by positivity
          field_simp [hne]
  calc ∑ r ∈ range R, ∑ p ∈ shell r, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ r ∈ range R, (((r + 2 : ℝ) / (2 : ℝ) ^ r) * Real.log 2) := sum_le_sum hshell_le
    _ = (∑ r ∈ range R, ((r + 2 : ℝ) / (2 : ℝ) ^ r)) * Real.log 2 := (sum_mul _ _ _).symm
    _ = (6 - (2 * (R : ℝ) + 6) / (2 : ℝ) ^ R) * Real.log 2 := by rw [dyadic_linear_sum]
    _ ≤ 6 * Real.log 2 := by
        refine mul_le_mul_of_nonneg_right ?_ hlog2_nn
        have hnn : (0 : ℝ) ≤ (2 * (R : ℝ) + 6) / (2 : ℝ) ^ R := by positivity
        linarith

private lemma log_factorial_eq_sum (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ (Icc 1 n).filter Nat.Prime, (n.factorial.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hpf : n.factorial.primeFactors = (Icc 1 n).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primeFactors, mem_filter, mem_Icc, ne_eq, Nat.factorial_ne_zero,
      not_false_eq_true, and_true]
    constructor
    · rintro ⟨hp, hd⟩
      exact ⟨⟨hp.pos, hp.dvd_factorial.mp hd⟩, hp⟩
    · rintro ⟨⟨_, hpn⟩, hp⟩
      exact ⟨hp, hp.dvd_factorial.mpr hpn⟩
  have hprod : (n.factorial : ℝ) =
      ∏ p ∈ (Icc 1 n).filter Nat.Prime, (p : ℝ) ^ n.factorial.factorization p := by
    rw [← hpf]
    exact_mod_cast (Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n)).symm
  rw [hprod, Real.log_prod]
  · refine sum_congr rfl fun p _ => Real.log_pow (p : ℝ) _
  · intro p hp
    exact (pow_pos (Nat.cast_pos.mpr (mem_filter.mp hp).2.pos) _).ne'

private lemma prime_recip_sum_ge_quarter {Y : ℕ} (hY : 1536 ^ 2 ≤ Y) :
    (1 : ℚ) / 4 ≤ ∑ p ∈ (Ioc (2 * Y) (Y ^ 2)).filter Nat.Prime, (1 : ℚ) / (p : ℚ) := by
  suffices hR : (1 : ℝ) / 4 ≤ ∑ p ∈ (Ioc (2 * Y) (Y ^ 2)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) by
    have hq : (((1 : ℚ) / 4 : ℚ) : ℝ) ≤
        ((∑ p ∈ (Ioc (2 * Y) (Y ^ 2)).filter Nat.Prime, (1 : ℚ) / (p : ℚ) : ℚ) : ℝ) := by
      push_cast; exact hR
    exact Rat.cast_le.mp hq
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hY2_pos : (0 : ℝ) < ((Y ^ 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  have h2Y_pos : (0 : ℝ) < ((2 * Y : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Lower bound on ∑_{p ≤ Y^2} log p / p
  have hlo_all : 2 * Real.log (Y : ℝ) - Real.log 3 - 6 * Real.log 2 ≤
      ∑ p ∈ (Icc 1 (Y ^ 2)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
    have hfac_lb : ((Y ^ 2 : ℕ) : ℝ) * (2 * Real.log (Y : ℝ) - Real.log 3) ≤
        Real.log ((Y ^ 2).factorial : ℝ) := by
      have hpow : ((Y ^ 2 : ℕ) : ℝ) ^ (Y ^ 2) ≤ (3 : ℝ) ^ (Y ^ 2) * ((Y ^ 2).factorial : ℝ) := by
        exact_mod_cast pow_le_three_pow_mul_fact (Y ^ 2)
      have hlog := Real.log_le_log (pow_pos hY2_pos _) hpow
      rw [Real.log_pow, Real.log_mul (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne',
        Real.log_pow] at hlog
      have hlogY2 : Real.log ((Y ^ 2 : ℕ) : ℝ) = 2 * Real.log (Y : ℝ) := by
        push_cast; rw [Real.log_pow]; norm_num
      rw [hlogY2] at hlog
      linarith
    have hfac_ub : Real.log ((Y ^ 2).factorial : ℝ) ≤
        ((Y ^ 2 : ℕ) : ℝ) * (∑ p ∈ (Icc 1 (Y ^ 2)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) +
        ((Y ^ 2 : ℕ) : ℝ) * (6 * Real.log 2) := by
      rw [log_factorial_eq_sum (Y ^ 2) (by nlinarith)]
      have hsplit : ∑ p ∈ (Icc 1 (Y ^ 2)).filter Nat.Prime,
            ((Y ^ 2).factorial.factorization p : ℝ) * Real.log (p : ℝ) ≤
          ∑ p ∈ (Icc 1 (Y ^ 2)).filter Nat.Prime,
            (((Y ^ 2 : ℕ) : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
              ((Y ^ 2 : ℕ) : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))) := by
        refine sum_le_sum fun p hp => ?_
        have hpr := (mem_filter.mp hp).2
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
        have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
        have hvb : ((p - 1 : ℕ) : ℝ) * ((Y ^ 2).factorial.factorization p : ℝ) ≤ ((Y ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast (fact_factorization_bounds hpr (Y ^ 2)).2
        have hp1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub hpr.pos]; simp
        rw [hp1_cast] at hvb
        have hv_le : ((Y ^ 2).factorial.factorization p : ℝ) ≤ ((Y ^ 2 : ℕ) : ℝ) / ((p : ℝ) - 1) :=
          (le_div_iff₀ (by linarith)).mpr (by linarith)
        have hfrac : ((Y ^ 2 : ℕ) : ℝ) / ((p : ℝ) - 1) * Real.log (p : ℝ) =
            ((Y ^ 2 : ℕ) : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
              ((Y ^ 2 : ℕ) : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
          field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
          ring
        calc ((Y ^ 2).factorial.factorization p : ℝ) * Real.log (p : ℝ)
            ≤ (((Y ^ 2 : ℕ) : ℝ) / ((p : ℝ) - 1)) * Real.log (p : ℝ) :=
              mul_le_mul_of_nonneg_right hv_le hlogp_nn
          _ = _ := hfrac
      rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsplit
      have htail := mul_le_mul_of_nonneg_left (prime_power_tail_le (Y ^ 2)) hY2_pos.le
      linarith
    have hcomb : ((Y ^ 2 : ℕ) : ℝ) * (2 * Real.log (Y : ℝ) - Real.log 3 - 6 * Real.log 2) ≤
        ((Y ^ 2 : ℕ) : ℝ) * ∑ p ∈ (Icc 1 (Y ^ 2)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
      linarith
    exact le_of_mul_le_mul_left hcomb hY2_pos
  -- Upper bound on ∑_{p ≤ 2Y} log p / p
  have hhi_small : ∑ p ∈ (Icc 1 (2 * Y)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
      Real.log (Y : ℝ) + 3 * Real.log 2 := by
    have hprim : ∑ p ∈ (Icc 1 (2 * Y)).filter Nat.Prime, Real.log (p : ℝ) ≤
        ((2 * Y : ℕ) : ℝ) * (2 * Real.log 2) := by
      have h4 : (∏ p ∈ (Icc 1 (2 * Y)).filter Nat.Prime, (p : ℝ)) ≤ (4 : ℝ) ^ (2 * Y) := by
        have h4' : (((∏ p ∈ (Icc 1 (2 * Y)).filter Nat.Prime, p : ℕ) : ℝ)) ≤ (((4 ^ (2 * Y) : ℕ) : ℝ)) :=
          Nat.cast_le.mpr (primorial_le_four_pow (2 * Y))
        simpa only [Nat.cast_prod, Nat.cast_pow, Nat.cast_ofNat] using h4'
      have hprod_pos : (0 : ℝ) < ∏ p ∈ (Icc 1 (2 * Y)).filter Nat.Prime, (p : ℝ) :=
        prod_pos fun p hp => Nat.cast_pos.mpr (mem_filter.mp hp).2.pos
      have hlog := Real.log_le_log hprod_pos h4
      rw [Real.log_prod (fun p hp => (Nat.cast_pos.mpr (mem_filter.mp hp).2.pos).ne'),
        Real.log_pow] at hlog
      have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      rw [hlog4] at hlog
      exact hlog
    have hfac_ub : Real.log ((2 * Y).factorial : ℝ) ≤
        ((2 * Y : ℕ) : ℝ) * (Real.log (Y : ℝ) + Real.log 2) := by
      have hle : ((2 * Y).factorial : ℝ) ≤ ((2 * Y : ℕ) : ℝ) ^ (2 * Y) := by
        exact_mod_cast factorial_le_pow (2 * Y)
      have hlog := Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos _)) hle
      rw [Real.log_pow] at hlog
      have hlog2Y : Real.log ((2 * Y : ℕ) : ℝ) = Real.log (Y : ℝ) + Real.log 2 := by
        push_cast; rw [Real.log_mul (by norm_num) hY_pos.ne']; ring
      rw [hlog2Y] at hlog
      exact hlog
    have hfac_lb : ((2 * Y : ℕ) : ℝ) *
          (∑ p ∈ (Icc 1 (2 * Y)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) -
          (∑ p ∈ (Icc 1 (2 * Y)).filter Nat.Prime, Real.log (p : ℝ)) ≤
        Real.log ((2 * Y).factorial : ℝ) := by
      rw [log_factorial_eq_sum (2 * Y) (by omega), mul_sum, ← sum_sub_distrib]
      refine sum_le_sum fun p hp => ?_
      have hpr := (mem_filter.mp hp).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
      have hdiv_ge : ((2 * Y : ℕ) : ℝ) / (p : ℝ) - 1 ≤ (((2 * Y) / p : ℕ) : ℝ) := by
        have hnat : 2 * Y < p * ((2 * Y) / p + 1) := by
          have hmod := Nat.div_add_mod (2 * Y) p
          have hlt := Nat.mod_lt (2 * Y) hpr.pos
          rw [Nat.mul_succ]; omega
        have hR : ((2 * Y : ℕ) : ℝ) ≤ (p : ℝ) * ((((2 * Y) / p : ℕ) : ℝ) + 1) := by
          exact_mod_cast hnat.le
        have hdiv : ((2 * Y : ℕ) : ℝ) / (p : ℝ) ≤ (((2 * Y) / p : ℕ) : ℝ) + 1 :=
          (div_le_iff₀ hp_pos).mpr (by linarith)
        linarith
      have hv_ge : (((2 * Y) / p : ℕ) : ℝ) ≤ ((2 * Y).factorial.factorization p : ℝ) := by
        exact_mod_cast (fact_factorization_bounds hpr (2 * Y)).1
      have hmul := mul_le_mul_of_nonneg_right (hdiv_ge.trans hv_ge) hlogp_nn
      have hlhs : ((2 * Y : ℕ) : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ) =
          (((2 * Y : ℕ) : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) := by ring
      linarith
    have hcomb : ((2 * Y : ℕ) : ℝ) *
          (∑ p ∈ (Icc 1 (2 * Y)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) ≤
        ((2 * Y : ℕ) : ℝ) * (Real.log (Y : ℝ) + 3 * Real.log 2) := by
      linarith
    exact le_of_mul_le_mul_left hcomb h2Y_pos
  -- Subtract to isolate Ioc (2*Y) (Y^2)
  have hsplit_Icc : (Icc 1 (Y ^ 2)).filter Nat.Prime =
      (Icc 1 (2 * Y)).filter Nat.Prime ∪ (Ioc (2 * Y) (Y ^ 2)).filter Nat.Prime := by
    ext p
    simp only [mem_union, mem_filter, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hle : p ≤ 2 * Y
      · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, by nlinarith⟩, hp⟩
      · exact ⟨⟨by omega, h2⟩, hp⟩
  have hdisj_Icc : Disjoint ((Icc 1 (2 * Y)).filter Nat.Prime) ((Ioc (2 * Y) (Y ^ 2)).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have := (mem_Icc.mp (mem_filter.mp h1).1).2
    have := (mem_Ioc.mp (mem_filter.mp h2).1).1
    omega
  rw [hsplit_Icc, sum_union hdisj_Icc] at hlo_all
  have hdiff : Real.log (Y : ℝ) - Real.log 3 - 9 * Real.log 2 ≤
      ∑ p ∈ (Ioc (2 * Y) (Y ^ 2)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by linarith
  have h1536 : Real.log 3 + 9 * Real.log 2 = Real.log 1536 := by
    have h1 : (1536 : ℝ) = 3 * (2 : ℝ) ^ (9 : ℕ) := by norm_num
    rw [h1, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
  have hlogY_ge : 2 * Real.log 1536 ≤ Real.log (Y : ℝ) := by
    have hle : (1536 : ℝ) ^ (2 : ℕ) ≤ (Y : ℝ) := by exact_mod_cast hY
    calc 2 * Real.log 1536 = Real.log ((1536 : ℝ) ^ (2 : ℕ)) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log (Y : ℝ) := Real.log_le_log (by positivity) hle
  have hhalf_log : (1 / 2 : ℝ) * Real.log (Y : ℝ) ≤
      ∑ p ∈ (Ioc (2 * Y) (Y ^ 2)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
    linarith
  have hub_log : ∑ p ∈ (Ioc (2 * Y) (Y ^ 2)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
      (2 * Real.log (Y : ℝ)) * ∑ p ∈ (Ioc (2 * Y) (Y ^ 2)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hpr := (mem_filter.mp hp).2
    have hp_le : (p : ℝ) ≤ (Y : ℝ) ^ (2 : ℕ) := by
      have := (mem_Ioc.mp (mem_filter.mp hp).1).2
      exact_mod_cast this
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    have hlogp : Real.log (p : ℝ) ≤ 2 * Real.log (Y : ℝ) := by
      calc Real.log (p : ℝ) ≤ Real.log ((Y : ℝ) ^ (2 : ℕ)) := Real.log_le_log hp_pos hp_le
        _ = 2 * Real.log (Y : ℝ) := by rw [Real.log_pow]; norm_num
    calc Real.log (p : ℝ) / (p : ℝ)
        ≤ (2 * Real.log (Y : ℝ)) / (p : ℝ) := div_le_div_of_nonneg_right hlogp hp_pos.le
      _ = 2 * Real.log (Y : ℝ) * (1 / (p : ℝ)) := by ring
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
  have hmul : (2 * Real.log (Y : ℝ)) * ((1 : ℝ) / 4) ≤
      (2 * Real.log (Y : ℝ)) * ∑ p ∈ (Ioc (2 * Y) (Y ^ 2)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    linarith
  exact le_of_mul_le_mul_left hmul (by linarith)

theorem solution_aux :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R3.H1 := by
  refine ⟨288, 1536 ^ 2, by decide, fun Y hY => ?_⟩
  dsimp only
  let P := (Ioc (2 * Y) (Y ^ 2)).filter Nat.Prime
  let L := P.sort (· ≤ ·)
  have hL_nodup : L.Nodup := P.sort_nodup (· ≤ ·)
  have hL_sorted : L.Pairwise (· ≤ ·) := P.pairwise_sort (· ≤ ·)
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ P := fun x => Finset.mem_sort (· ≤ ·)
  have hL_mono : ∀ i j : Fin L.length, i.val ≤ j.val → L[i.val] ≤ L[j.val] := by
    intro i j hij
    rcases eq_or_lt_of_le hij with heq | hlt
    · exact le_of_eq (congrArg (fun k => L[k]!) (by omega) |> fun _ => by simp [heq])
    · exact List.pairwise_iff_getElem.mp hL_sorted i.val j.val i.isLt j.isLt hlt
  have hL_inj : Set.InjOn (fun i : Fin L.length => L[i.val]) (Set.univ : Set (Fin L.length)) := by
    intro i _ j _ heq
    exact (List.nodup_iff_injective_getElem.mp hL_nodup) heq
  let idx (j : Fin 18 × Bool) : ℕ := 2 * j.1.val + if j.2 then 1 else 0
  have hidx_lt : ∀ j : Fin 18 × Bool, idx j < 36 := by
    intro ⟨a, b⟩; cases b <;> dsimp [idx] <;> omega
  have hidx_inj : Function.Injective idx := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    change 2 * a₁.val + (if b₁ then 1 else 0) = 2 * a₂.val + (if b₂ then 1 else 0) at h
    cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h
    · exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
    · omega
    · omega
    · exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
  let I (r : ℕ) : Finset (Fin L.length) := Finset.univ.filter (fun i : Fin L.length => i.val % 36 = r)
  let B (r : ℕ) : Finset ℕ := (I r).image (fun i : Fin L.length => L[i.val])
  refine ⟨fun j => B (idx j), ?_, ?_, ?_⟩
  · intro j q hq
    rcases mem_image.mp hq with ⟨i, _, rfl⟩
    exact (hL_mem _).mp (List.getElem_mem i.isLt)
  · intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro q h1 h2
    rcases mem_image.mp h1 with ⟨i₁, hi1, rfl⟩
    rcases mem_image.mp h2 with ⟨i₂, hi2, heq⟩
    have hi_eq : i₁ = i₂ := hL_inj (Set.mem_univ i₁) (Set.mem_univ i₂) heq.symm
    subst hi_eq
    have hr1 : i₁.val % 36 = idx j₁ := (mem_filter.mp hi1).2
    have hr2 : i₁.val % 36 = idx j₂ := (mem_filter.mp hi2).2
    exact hne (hidx_inj (hr1.symm.trans hr2))
  · intro j
    have htot : (1 : ℚ) / 4 ≤ ∑ p ∈ P, (1 : ℚ) / (p : ℚ) := prime_recip_sum_ge_quarter hY
    have hP_eq : P = (range 36).biUnion B := by
      ext q
      simp only [mem_biUnion, mem_range, B, I, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · intro hqP
        have hqL : q ∈ L := (hL_mem q).mpr hqP
        obtain ⟨k, hk, hqk⟩ := List.mem_iff_getElem.mp hqL
        exact ⟨k % 36, Nat.mod_lt k (by decide), ⟨k, hk⟩, rfl, hqk⟩
      · rintro ⟨_, _, i, _, rfl⟩
        exact (hL_mem _).mp (List.getElem_mem i.isLt)
    have hB_disj : (range 36 : Set ℕ).PairwiseDisjoint B := by
      intro r₁ _ r₂ _ hne
      change Disjoint (B r₁) (B r₂)
      rw [Finset.disjoint_left]
      intro q h1 h2
      rcases mem_image.mp h1 with ⟨i₁, hi1, rfl⟩
      rcases mem_image.mp h2 with ⟨i₂, hi2, heq⟩
      have hi_eq : i₁ = i₂ := hL_inj (Set.mem_univ i₁) (Set.mem_univ i₂) heq.symm
      subst hi_eq
      exact hne ((mem_filter.mp hi1).2.symm.trans (mem_filter.mp hi2).2)
    have hsum_P : ∑ p ∈ P, (1 : ℚ) / (p : ℚ) = ∑ r ∈ range 36, ∑ q ∈ B r, (1 : ℚ) / (q : ℚ) := by
      rw [hP_eq, Finset.sum_biUnion hB_disj]
    have hbucket_cmp : ∀ r₁ ∈ range 36,
        ∑ q ∈ B r₁, (1 : ℚ) / (q : ℚ) ≤
          (1 : ℚ) / (2 * (Y : ℚ)) + ∑ q ∈ B (idx j), (1 : ℚ) / (q : ℚ) := by
      intro r₁ hr1
      have hr1_lt : r₁ < 36 := mem_range.mp hr1
      have hr2_lt : idx j < 36 := hidx_lt j
      have hBr1 : ∑ q ∈ B r₁, (1 : ℚ) / (q : ℚ) = ∑ i ∈ I r₁, (1 : ℚ) / (L[i.val] : ℚ) :=
        Finset.sum_image (hL_inj.mono fun _ _ => Set.mem_univ _)
      have hBr2 : ∑ q ∈ B (idx j), (1 : ℚ) / (q : ℚ) = ∑ i ∈ I (idx j), (1 : ℚ) / (L[i.val] : ℚ) :=
        Finset.sum_image (hL_inj.mono fun _ _ => Set.mem_univ _)
      rw [hBr1, hBr2]
      let I_lo := (I r₁).filter (fun i : Fin L.length => i.val < 36)
      let I_hi := (I r₁).filter (fun i : Fin L.length => ¬ i.val < 36)
      have hsplit_I : ∑ i ∈ I r₁, (1 : ℚ) / (L[i.val] : ℚ) =
          (∑ i ∈ I_lo, (1 : ℚ) / (L[i.val] : ℚ)) + (∑ i ∈ I_hi, (1 : ℚ) / (L[i.val] : ℚ)) :=
        (Finset.sum_filter_add_sum_filter_not (I r₁) (fun i : Fin L.length => i.val < 36) _).symm
      rw [hsplit_I]
      have hlo_le : ∑ i ∈ I_lo, (1 : ℚ) / (L[i.val] : ℚ) ≤ (1 : ℚ) / (2 * (Y : ℚ)) := by
        have hcard1 : I_lo.card ≤ 1 := by
          refine Finset.card_le_one.mpr fun i₁ h1 i₂ h2 => ?_
          have hm1 : i₁.val % 36 = r₁ := (mem_filter.mp (mem_filter.mp h1).1).2
          have hm2 : i₂.val % 36 = r₁ := (mem_filter.mp (mem_filter.mp h2).1).2
          have hl1 : i₁.val < 36 := (mem_filter.mp h1).2
          have hl2 : i₂.val < 36 := (mem_filter.mp h2).2
          exact Fin.ext (by omega)
        have hterm : ∀ i ∈ I_lo, (1 : ℚ) / (L[i.val] : ℚ) ≤ (1 : ℚ) / (2 * (Y : ℚ)) := by
          intro i _
          have hmemP : L[i.val] ∈ P := (hL_mem _).mp (List.getElem_mem i.isLt)
          have hgt : 2 * Y < L[i.val] := (mem_Ioc.mp (mem_filter.mp hmemP).1).1
          refine one_div_le_one_div_of_le (by positivity) ?_
          exact_mod_cast hgt.le
        calc ∑ i ∈ I_lo, (1 : ℚ) / (L[i.val] : ℚ)
            ≤ ∑ _i ∈ I_lo, ((1 : ℚ) / (2 * (Y : ℚ))) := sum_le_sum hterm
          _ = (I_lo.card : ℚ) * ((1 : ℚ) / (2 * (Y : ℚ))) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ 1 * ((1 : ℚ) / (2 * (Y : ℚ))) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard1) (by positivity)
          _ = (1 : ℚ) / (2 * (Y : ℚ)) := one_mul _
      have hhi_le : ∑ i ∈ I_hi, (1 : ℚ) / (L[i.val] : ℚ) ≤
          ∑ i ∈ I (idx j), (1 : ℚ) / (L[i.val] : ℚ) := by
        let g (i : Fin L.length) : Fin L.length :=
          if h : 36 ≤ i.val then ⟨36 * (i.val / 36 - 1) + idx j, by omega⟩ else i
        have hg_mem : ∀ i ∈ I_hi, g i ∈ I (idx j) := by
          intro i hi
          have hge : 36 ≤ i.val := by have := (mem_filter.mp hi).2; omega
          simp only [g, dif_pos hge, I, mem_filter, mem_univ, true_and]
          omega
        have hg_inj : Set.InjOn g ((I_hi : Finset (Fin L.length)) : Set (Fin L.length)) := by
          intro i₁ h1 i₂ h2 heq
          have hge1 : 36 ≤ i₁.val := by have := (mem_filter.mp h1).2; omega
          have hge2 : 36 ≤ i₂.val := by have := (mem_filter.mp h2).2; omega
          have hm1 : i₁.val % 36 = r₁ := (mem_filter.mp (mem_filter.mp h1).1).2
          have hm2 : i₂.val % 36 = r₁ := (mem_filter.mp (mem_filter.mp h2).1).2
          simp only [g, dif_pos hge1, dif_pos hge2] at heq
          have hval : 36 * (i₁.val / 36 - 1) + idx j = 36 * (i₂.val / 36 - 1) + idx j :=
            congrArg Fin.val heq
          exact Fin.ext (by omega)
        have hg_le : ∀ i ∈ I_hi, (1 : ℚ) / (L[i.val] : ℚ) ≤ (1 : ℚ) / (L[(g i).val] : ℚ) := by
          intro i hi
          have hge : 36 ≤ i.val := by have := (mem_filter.mp hi).2; omega
          have hlt : (g i).val ≤ i.val := by simp only [g, dif_pos hge]; omega
          have hmemP : L[(g i).val] ∈ P := (hL_mem _).mp (List.getElem_mem (g i).isLt)
          have hpos : (0 : ℚ) < (L[(g i).val] : ℚ) :=
            Nat.cast_pos.mpr (mem_filter.mp hmemP).2.pos
          exact one_div_le_one_div_of_le hpos (by exact_mod_cast hL_mono (g i) i hlt)
        calc ∑ i ∈ I_hi, (1 : ℚ) / (L[i.val] : ℚ)
            ≤ ∑ i ∈ I_hi, (1 : ℚ) / (L[(g i).val] : ℚ) := sum_le_sum hg_le
          _ = ∑ k ∈ I_hi.image g, (1 : ℚ) / (L[k.val] : ℚ) :=
              (Finset.sum_image (f := fun k : Fin L.length => (1 : ℚ) / (L[k.val] : ℚ)) hg_inj).symm
          _ ≤ ∑ k ∈ I (idx j), (1 : ℚ) / (L[k.val] : ℚ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hg_mem) fun _ _ _ => by positivity
      linarith
    have hsum_ub : ∑ r ∈ range 36, ∑ q ∈ B r, (1 : ℚ) / (q : ℚ) ≤
        36 * ((1 : ℚ) / (2 * (Y : ℚ)) + ∑ q ∈ B (idx j), (1 : ℚ) / (q : ℚ)) := by
      calc ∑ r ∈ range 36, ∑ q ∈ B r, (1 : ℚ) / (q : ℚ)
          ≤ ∑ _r ∈ range 36, ((1 : ℚ) / (2 * (Y : ℚ)) + ∑ q ∈ B (idx j), (1 : ℚ) / (q : ℚ)) :=
            sum_le_sum hbucket_cmp
        _ = 36 * ((1 : ℚ) / (2 * (Y : ℚ)) + ∑ q ∈ B (idx j), (1 : ℚ) / (q : ℚ)) := by
            rw [sum_const, card_range, nsmul_eq_mul]; norm_num
    have h36Y : 36 * ((1 : ℚ) / (2 * (Y : ℚ))) ≤ 1 / 8 := by
      have hY_big : (144 : ℚ) ≤ (Y : ℚ) := by exact_mod_cast (show 144 ≤ Y by omega)
      have h2Y_pos : (0 : ℚ) < 2 * (Y : ℚ) := by linarith
      rw [show (36 : ℚ) * (1 / (2 * (Y : ℚ))) = 36 / (2 * (Y : ℚ)) by ring,
        div_le_div_iff₀ h2Y_pos (by norm_num : (0 : ℚ) < 8)]
      linarith
    have hfinal : (1 : ℚ) / 8 ≤ 36 * ∑ q ∈ B (idx j), (1 : ℚ) / (q : ℚ) := by linarith
    change (1 : ℚ) ≤ (288 : ℚ) * ∑ q ∈ B (idx j), (1 : ℚ) / (q : ℚ)
    linarith

end OMA.Proof_Erdos396_Up96023_H1

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R3.H1 :=
  OMA.Proof_Erdos396_Up96023_H1.solution_aux
