import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H1_R1_H2_R1

/-!
# Proof of Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R3.H1.R1.H2.R1.H2

For a unitary perfect number `n = 2 ^ m * s` with `s` odd and squarefree, `4 ∣ m`, and `3 ∣ n`:
1. `m ≠ 0` (since `3 ∣ n` forces `4 ∣ 3 + 1 ∣ 2 * n`, so `2 ∣ n`), hence `4 ≤ m`.
2. If `m = 4`, then `2 ^ 4 + 1 = 17 ∣ s`, so `9 ∣ 18 = 17 + 1 ∣ 2 ^ 5 * s`, giving `9 ∣ s`,
   contradicting `Squarefree s`. Thus `8 ≤ m`.
3. Since `m` is even, `2 ^ m + 1 ≡ 2 (mod 3)`, so some prime `r ∣ 2 ^ m + 1` satisfies `r ≡ 2 (mod 3)`.
   Then `r ∣ s` and `3 ∣ r + 1`. Because `v_3(s) = 1` and `3 ∤ 2 ^ m + 1`, `r` is the unique prime of `s`
   with `3 ∣ r + 1`, `9 ∤ r + 1`, and `r ∤ p + 1` for every `p ∈ s.primeFactors`.
4. Since `4 ∣ m`, `16 ^ (m / 4) ≡ -1 (mod r)` rules out `r ∈ {5, 11, 23, 29}`, and `9 ∤ r + 1` rules out
   `r = 17`, so `30 ≤ r`.
5. Every `p ∈ T := (s.primeFactors.erase 3).erase r` satisfies `p ≡ 1 (mod 3)` and `3, r ∤ p + 1`, so `T`
   partitions into disjoint chains rooted at odd-exponent Mersenne primes `2 ^ (2j + 1) - 1`, giving
   `2 = ((2 ^ m + 1) / 2 ^ m) * (4 / 3) * ((r + 1) / r) * ∏_{p ∈ T} (p + 1) / p
      ≤ (257 / 256) * (4 / 3) * (31 / 30) * (4 / 3) * (16 / 15) * (64 / 63) * (3072 / 3071) < 2`,
   contradiction.
-/

namespace OMA.Proof_Erdos1052_Up97797_H2

open Finset
open scoped Classical

private lemma prod_eq_two_mul_up {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  have hn_pos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hn_pos.ne'
  have hsum_prop : ∑ d ∈ (Finset.Ico 1 n).filter (fun d => d ∣ n ∧ Nat.Coprime d (n / d)), d = n := hn.1
  let U := insert n ((Finset.Ico 1 n).filter (fun d => d ∣ n ∧ Nat.Coprime d (n / d)))
  have hn_not_mem : n ∉ (Finset.Ico 1 n).filter (fun d => d ∣ n ∧ Nat.Coprime d (n / d)) := by
    intro hm
    have hlt := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2
    omega
  have hU_sum : ∑ d ∈ U, d = 2 * n := by
    rw [Finset.sum_insert hn_not_mem, hsum_prop]; omega
  let g : Finset ℕ → ℕ := fun T => ∏ p ∈ T, p ^ n.factorization p
  have hg_pos : ∀ T ⊆ n.primeFactors, 0 < g T := fun T hT =>
    Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (hT hp)).pos _
  have hg_mul : ∀ T ⊆ n.primeFactors, g T * g (n.primeFactors \ T) = n := by
    intro T hT
    dsimp only [g]
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hT]
    exact Nat.prod_factorization_pow_eq_self hn0
  have hprime_dvd_g : ∀ T ⊆ n.primeFactors, ∀ p : ℕ, p.Prime → (p ∣ g T ↔ p ∈ T) := by
    intro T hT p hp
    constructor
    · intro hdvd
      obtain ⟨r, hrT, hpr⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
      have hrp : r.Prime := Nat.prime_of_mem_primeFactors (hT hrT)
      have heq : p = r := (Nat.prime_dvd_prime_iff_eq hp hrp).mp (hp.dvd_of_dvd_pow hpr)
      exact heq ▸ hrT
    · intro hpT
      have hpos : 0 < n.factorization p :=
        Nat.Prime.factorization_pos_of_dvd hp hn0 (Nat.dvd_of_mem_primeFactors (hT hpT))
      exact (dvd_pow_self p hpos.ne').trans (Finset.dvd_prod_of_mem _ hpT)
  have hbij : ∑ T ∈ n.primeFactors.powerset, g T = ∑ d ∈ U, d := by
    refine Finset.sum_bij (fun T _ => g T) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro T hT
      have hTsub : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
      have hprod_eq := hg_mul T hTsub
      have hdvd : g T ∣ n := ⟨g (n.primeFactors \ T), hprod_eq.symm⟩
      have hdiv_eq : n / g T = g (n.primeFactors \ T) := by
        conv_lhs => rw [← hprod_eq]
        exact Nat.mul_div_cancel_left _ (hg_pos T hTsub)
      have hcop : Nat.Coprime (g T) (n / g T) := by
        rw [hdiv_eq]
        refine Nat.coprime_of_dvd' fun p hp h1 h2 => ?_
        have hp1 : p ∈ T := (hprime_dvd_g T hTsub p hp).mp h1
        have hp2 : p ∈ n.primeFactors \ T :=
          (hprime_dvd_g (n.primeFactors \ T) Finset.sdiff_subset p hp).mp h2
        exact absurd hp1 (Finset.mem_sdiff.mp hp2).2
      have hle : g T ≤ n := Nat.le_of_dvd hn_pos hdvd
      by_cases heq : g T = n
      · exact Finset.mem_insert.mpr (Or.inl heq)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨hg_pos T hTsub, by omega⟩, hdvd, hcop⟩))
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 : T₁ ⊆ n.primeFactors := Finset.mem_powerset.mp hT₁
      have h2 : T₂ ⊆ n.primeFactors := Finset.mem_powerset.mp hT₂
      ext p
      by_cases hp : p.Prime
      · rw [← hprime_dvd_g T₁ h1 p hp, ← hprime_dvd_g T₂ h2 p hp, heq]
      · exact ⟨fun h => absurd (Nat.prime_of_mem_primeFactors (h1 h)) hp,
               fun h => absurd (Nat.prime_of_mem_primeFactors (h2 h)) hp⟩
    · intro d hd
      have hd_props : 0 < d ∧ d ∣ n ∧ Nat.Coprime d (n / d) := by
        rcases Finset.mem_insert.mp hd with hd_eq | hd_prop
        · rw [hd_eq]
          refine ⟨hn_pos, dvd_rfl, ?_⟩
          rw [Nat.div_self hn_pos]; exact Nat.coprime_one_right n
        · rcases Finset.mem_filter.mp hd_prop with ⟨hIco, hdvd, hcop⟩
          exact ⟨(Finset.mem_Ico.mp hIco).1, hdvd, hcop⟩
      rcases hd_props with ⟨hd_pos, hd_dvd, hd_cop⟩
      have hd0 : d ≠ 0 := hd_pos.ne'
      have hTsub : d.primeFactors ⊆ n.primeFactors := by
        intro p hp
        obtain ⟨hp_pr, hpd, _⟩ := Nat.mem_primeFactors.mp hp
        exact Nat.mem_primeFactors.mpr ⟨hp_pr, hpd.trans hd_dvd, hn0⟩
      refine ⟨d.primeFactors, Finset.mem_powerset.mpr hTsub, ?_⟩
      have hfac_eq : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
        intro p hp
        obtain ⟨hp_pr, hpd, _⟩ := Nat.mem_primeFactors.mp hp
        have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd_dvd).symm
        have hdiv0 : n / d ≠ 0 := fun h0 => hn0 (by rw [h0, mul_zero] at hnd; exact hnd)
        have hndvd : ¬ p ∣ n / d := fun h =>
          hp_pr.ne_one (Nat.dvd_one.mp (hd_cop.gcd_eq_one ▸ Nat.dvd_gcd hpd h))
        conv_lhs => rw [hnd]
        rw [Nat.factorization_mul hd0 hdiv0, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
      calc g d.primeFactors = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
            Finset.prod_congr rfl fun p hp => by rw [hfac_eq p hp]
        _ = d := Nat.prod_factorization_pow_eq_self hd0
  calc ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)
      = ∑ T ∈ n.primeFactors.powerset, g T := Finset.prod_one_add _
    _ = ∑ d ∈ U, d := hbij
    _ = 2 * n := hU_sum

private lemma bonferroni (L : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ q ∈ L, 0 ≤ f q ∧ f q ≤ 1) :
    1 - ∑ q ∈ L, f q ≤ ∏ q ∈ L, (1 - f q) := by
  induction L using Finset.induction_on with
  | empty => simp
  | insert q L hq ih =>
    have hq0 := hf q (mem_insert_self q L)
    have hL : ∀ x ∈ L, 0 ≤ f x ∧ f x ≤ 1 := fun x hx => hf x (mem_insert_of_mem hx)
    have hsum_nn : 0 ≤ ∑ x ∈ L, f x := sum_nonneg fun x hx => (hL x hx).1
    have hstep := mul_le_mul_of_nonneg_left (ih hL) (sub_nonneg.mpr hq0.2)
    rw [sum_insert hq, prod_insert hq]
    nlinarith [mul_nonneg hq0.1 hsum_nn]

private lemma geom_quarter_tail (N : ℕ) :
    ∑ j ∈ Ico 6 N, ((1 : ℚ) / 4) ^ j ≤ (1 : ℚ) / 3072 := by
  have hid : ∀ M : ℕ, ∑ j ∈ range M, ((1 : ℚ) / 4) ^ j ≤ 4 / 3 := by
    intro M
    have h : (3 / 4 : ℚ) * ∑ j ∈ range M, ((1 : ℚ) / 4) ^ j = 1 - ((1 : ℚ) / 4) ^ M := by
      induction M with
      | zero => simp
      | succ M ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring
    have hnn : (0 : ℚ) ≤ ((1 : ℚ) / 4) ^ M := by positivity
    linarith
  by_cases hN : N ≤ 6
  · have : Ico 6 N = ∅ := by ext x; simp only [mem_Ico, notMem_empty, iff_false]; omega
    rw [this, sum_empty]; norm_num
  · have hbij : ∑ j ∈ Ico 6 N, ((1 : ℚ) / 4) ^ j =
        ((1 : ℚ) / 4) ^ 6 * ∑ k ∈ range (N - 6), ((1 : ℚ) / 4) ^ k := by
      rw [mul_sum]
      refine (Finset.sum_bij (fun k _ => k + 6) ?_ ?_ ?_ ?_).symm
      · intro k hk; exact mem_Ico.mpr ⟨by omega, by have := mem_range.mp hk; omega⟩
      · intro _ _ _ _ h; omega
      · intro j hj; rcases mem_Ico.mp hj with ⟨h1, h2⟩; exact ⟨j - 6, mem_range.mpr (by omega), by omega⟩
      · intro k _; rw [pow_add, mul_comm]
    rw [hbij]
    have h := mul_le_mul_of_nonneg_left (hid (N - 6)) (by positivity : (0 : ℚ) ≤ ((1 : ℚ) / 4) ^ 6)
    linarith

private lemma one_le_prod_rat (s : Finset ℕ) (f : ℕ → ℚ) (h : ∀ x ∈ s, (1 : ℚ) ≤ f x) :
    (1 : ℚ) ≤ ∏ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    rw [Finset.prod_insert ha]
    have hfa : (1 : ℚ) ≤ f a := h a (Finset.mem_insert_self a u)
    have ihu : (1 : ℚ) ≤ ∏ x ∈ u, f x := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    nlinarith

private lemma prod_le_prod_subset_ge1 {s t : Finset ℕ} (f : ℕ → ℚ) (hst : s ⊆ t)
    (h1 : ∀ x ∈ t, (1 : ℚ) ≤ f x) : ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  have hsplit : ∏ x ∈ t, f x = (∏ x ∈ s, f x) * (∏ x ∈ t \ s, f x) := by
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hst]
  have hs_nn : (0 : ℚ) ≤ ∏ x ∈ s, f x := Finset.prod_nonneg fun x hx => by linarith [h1 x (hst hx)]
  have hd_ge1 : (1 : ℚ) ≤ ∏ x ∈ t \ s, f x := one_le_prod_rat (t \ s) f fun x hx => h1 x (Finset.sdiff_subset hx)
  rw [hsplit]
  nlinarith

private lemma tail_mersenne_prod_le (K : Finset ℕ) (hK : ∀ j ∈ K, 6 ≤ j) :
    ∏ j ∈ K, ((4 : ℚ) ^ j / ((4 : ℚ) ^ j - 1)) ≤ 3072 / 3071 := by
  let N := K.sup id + 7
  have hsub : K ⊆ Ico 6 N := by
    intro j hj
    exact mem_Ico.mpr ⟨hK j hj, by have hle : j ≤ K.sup id := Finset.le_sup (f := id) hj; dsimp [N]; omega⟩
  have hge1 : ∀ j ∈ Ico 6 N, (1 : ℚ) ≤ (4 : ℚ) ^ j / ((4 : ℚ) ^ j - 1) := by
    intro j hj
    have hj6 : 6 ≤ j := (mem_Ico.mp hj).1
    have h4 : (4 : ℚ) ≤ (4 : ℚ) ^ j := by
      calc (4 : ℚ) = (4 : ℚ) ^ 1 := (pow_one 4).symm
        _ ≤ (4 : ℚ) ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [one_le_div (by linarith)]
    linarith
  have hmono : ∏ j ∈ K, ((4 : ℚ) ^ j / ((4 : ℚ) ^ j - 1)) ≤
      ∏ j ∈ Ico 6 N, ((4 : ℚ) ^ j / ((4 : ℚ) ^ j - 1)) :=
    prod_le_prod_subset_ge1 _ hsub hge1
  have hinv_eq : ∀ j ∈ Ico 6 N, (1 - ((1 : ℚ) / 4) ^ j) * ((4 : ℚ) ^ j / ((4 : ℚ) ^ j - 1)) = 1 := by
    intro j hj
    have hj6 : 6 ≤ j := (mem_Ico.mp hj).1
    have h4 : (4 : ℚ) ≤ (4 : ℚ) ^ j := by
      calc (4 : ℚ) = (4 : ℚ) ^ 1 := (pow_one 4).symm
        _ ≤ (4 : ℚ) ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [one_div_pow]
    field_simp [show (4 : ℚ) ^ j ≠ 0 by positivity, show (4 : ℚ) ^ j - 1 ≠ 0 by linarith]
  have hbonf : (3071 : ℚ) / 3072 ≤ ∏ j ∈ Ico 6 N, (1 - ((1 : ℚ) / 4) ^ j) := by
    have hb := bonferroni (Ico 6 N) (fun j => ((1 : ℚ) / 4) ^ j) fun j _ =>
      ⟨by positivity, pow_le_one₀ (by positivity) (by norm_num)⟩
    linarith [geom_quarter_tail N]
  have hprod_mul : (∏ j ∈ Ico 6 N, (1 - ((1 : ℚ) / 4) ^ j)) *
      (∏ j ∈ Ico 6 N, ((4 : ℚ) ^ j / ((4 : ℚ) ^ j - 1))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one hinv_eq
  have hpos_prod : (0 : ℚ) < ∏ j ∈ Ico 6 N, ((4 : ℚ) ^ j / ((4 : ℚ) ^ j - 1)) :=
    Finset.prod_pos fun j hj => by linarith [hge1 j hj]
  have hstep : ((3071 : ℚ) / 3072) * (∏ j ∈ Ico 6 N, ((4 : ℚ) ^ j / ((4 : ℚ) ^ j - 1))) ≤ 1 := by
    calc ((3071 : ℚ) / 3072) * (∏ j ∈ Ico 6 N, ((4 : ℚ) ^ j / ((4 : ℚ) ^ j - 1)))
        ≤ (∏ j ∈ Ico 6 N, (1 - ((1 : ℚ) / 4) ^ j)) *
            (∏ j ∈ Ico 6 N, ((4 : ℚ) ^ j / ((4 : ℚ) ^ j - 1))) :=
          mul_le_mul_of_nonneg_right hbonf hpos_prod.le
      _ = 1 := hprod_mul
  linarith

private lemma chain_step_bound {q p : ℕ} (hq : 3 ≤ q) (hp : 2 * q - 1 ≤ p) :
    (((q : ℚ) + 1) / (q : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
      ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
  have hq_pos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr (by omega)
  have hqm1 : (0 : ℚ) < (q : ℚ) - 1 := by
    have : (3 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
    linarith
  have hpm1 : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (show 5 ≤ p by omega)
    linarith
  have hpq : 2 * (q : ℚ) - 1 ≤ (p : ℚ) := by
    have : 2 * q ≤ p + 1 := by omega
    have hQ : ((2 * q : ℕ) : ℚ) ≤ ((p + 1 : ℕ) : ℚ) := by exact_mod_cast this
    push_cast at hQ
    linarith
  have hmul : (((q : ℚ) + 1) * ((p : ℚ) + 1)) * ((q : ℚ) - 1) ≤
      ((q : ℚ) + 1) * ((q : ℚ) * ((p : ℚ) - 1)) := by
    have hdiff : ((q : ℚ) + 1) * ((q : ℚ) * ((p : ℚ) - 1)) -
        (((q : ℚ) + 1) * ((p : ℚ) + 1)) * ((q : ℚ) - 1) =
        ((q : ℚ) + 1) * ((p : ℚ) - (2 * (q : ℚ) - 1)) := by ring
    have hnn : (0 : ℚ) ≤ ((q : ℚ) + 1) * ((p : ℚ) - (2 * (q : ℚ) - 1)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hq_pos hpm1) hqm1]
  exact hmul

private lemma forest_chain_prod_le (T : Finset ℕ) (isRoot : ℕ → Prop) (par : ℕ → ℕ)
    (hT3 : ∀ p ∈ T, 3 ≤ p)
    (hpar_mem : ∀ p ∈ T, ¬ isRoot p → par p ∈ T ∧ 2 * par p - 1 ≤ p)
    (hpar_inj : ∀ p₁ ∈ T, ∀ p₂ ∈ T, ¬ isRoot p₁ → ¬ isRoot p₂ → par p₁ = par p₂ → p₁ = p₂) :
    ∏ p ∈ T, (((p : ℚ) + 1) / (p : ℚ)) ≤
      ∏ r ∈ T.filter isRoot, (((r : ℚ) + 1) / ((r : ℚ) - 1)) := by
  have hgen : ∀ (n : ℕ) (S : Finset ℕ), S.card = n → S ⊆ T →
      (∀ p ∈ S, ¬ isRoot p → par p ∈ S) →
      ∏ p ∈ S, (if ∃ c ∈ S, ¬ isRoot c ∧ par c = p then ((p : ℚ) + 1) / (p : ℚ)
                else ((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
        ∏ r ∈ S.filter isRoot, (((r : ℚ) + 1) / ((r : ℚ) - 1)) := by
    intro n
    induction n with
    | zero =>
      intro S hSc _ _
      rw [Finset.card_eq_zero.mp hSc]; simp
    | succ n ih =>
      intro S hSc hST hclosed
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      let m := S.max' hSne
      have hmS : m ∈ S := S.max'_mem hSne
      have hmT : m ∈ T := hST hmS
      have hm_no_child : ¬ ∃ c ∈ S, ¬ isRoot c ∧ par c = m := by
        rintro ⟨c, hcS, hcnr, hcm⟩
        have hle := S.le_max' c hcS
        have hstep := (hpar_mem c (hST hcS) hcnr).2
        have hm3 := hT3 m hmT
        omega
      let S' := S.erase m
      have hS'card : S'.card = n := by rw [Finset.card_erase_of_mem hmS, hSc]; omega
      have hS'T : S' ⊆ T := (erase_subset m S).trans hST
      have hS'closed : ∀ p ∈ S', ¬ isRoot p → par p ∈ S' := by
        intro p hpS' hpnr
        rcases mem_erase.mp hpS' with ⟨hpm, hpS⟩
        refine mem_erase.mpr ⟨?_, hclosed p hpS hpnr⟩
        intro heq
        exact hm_no_child ⟨p, hpS, hpnr, heq⟩
      have hih := ih S' hS'card hS'T hS'closed
      by_cases hmR : isRoot m
      · have hfilt : S.filter isRoot = insert m (S'.filter isRoot) := by
          ext x; simp only [S', mem_filter, mem_insert, mem_erase]
          constructor
          · rintro ⟨hxS, hxR⟩; by_cases h : x = m <;> [exact Or.inl h; exact Or.inr ⟨⟨h, hxS⟩, hxR⟩]
          · rintro (rfl | ⟨⟨_, hxS⟩, hxR⟩) <;> [exact ⟨hmS, hmR⟩; exact ⟨hxS, hxR⟩]
        have hm_not : m ∉ S'.filter isRoot := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
        rw [hfilt, prod_insert hm_not, ← Finset.mul_prod_erase S _ hmS, if_neg hm_no_child]
        have hcongr : ∏ p ∈ S', (if ∃ c ∈ S, ¬ isRoot c ∧ par c = p then ((p : ℚ) + 1) / (p : ℚ)
              else ((p : ℚ) + 1) / ((p : ℚ) - 1)) =
            ∏ p ∈ S', (if ∃ c ∈ S', ¬ isRoot c ∧ par c = p then ((p : ℚ) + 1) / (p : ℚ)
              else ((p : ℚ) + 1) / ((p : ℚ) - 1)) := by
          refine Finset.prod_congr rfl fun p _ => ?_
          have hiff : (∃ c ∈ S, ¬ isRoot c ∧ par c = p) ↔ (∃ c ∈ S', ¬ isRoot c ∧ par c = p) := by
            constructor
            · rintro ⟨c, hcS, hcnr, hcp⟩
              exact ⟨c, mem_erase.mpr ⟨fun h => hcnr (h ▸ hmR), hcS⟩, hcnr, hcp⟩
            · rintro ⟨c, hcS', hcnr, hcp⟩
              exact ⟨c, mem_of_mem_erase hcS', hcnr, hcp⟩
          by_cases h : ∃ c ∈ S', ¬ isRoot c ∧ par c = p
          · rw [if_pos (hiff.mpr h), if_pos h]
          · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
        rw [hcongr]
        have hm_pos : (0 : ℚ) ≤ ((m : ℚ) + 1) / ((m : ℚ) - 1) := by
          have : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hT3 m hmT
          exact div_nonneg (by linarith) (by linarith)
        exact mul_le_mul_of_nonneg_left hih hm_pos
      · let q := par m
        have hqS' : q ∈ S' := by
          refine mem_erase.mpr ⟨?_, hclosed m hmS hmR⟩
          have hstep := (hpar_mem m hmT hmR).2
          have hq3 := hT3 q (hpar_mem m hmT hmR).1
          omega
        have hqT : q ∈ T := hS'T hqS'
        have hq_no_child_S' : ¬ ∃ c ∈ S', ¬ isRoot c ∧ par c = q := by
          rintro ⟨c, hcS', hcnr, hcq⟩
          rcases mem_erase.mp hcS' with ⟨hcm, hcS⟩
          exact hcm (hpar_inj c (hST hcS) m hmT hcnr hmR hcq)
        have hfilt : S.filter isRoot = S'.filter isRoot := by
          ext x; simp only [S', mem_filter, mem_erase]
          constructor
          · rintro ⟨hxS, hxR⟩; exact ⟨⟨fun h => hmR (h ▸ hxR), hxS⟩, hxR⟩
          · rintro ⟨⟨_, hxS⟩, hxR⟩; exact ⟨hxS, hxR⟩
        rw [hfilt]
        let fS (p : ℕ) : ℚ := if ∃ c ∈ S, ¬ isRoot c ∧ par c = p then ((p : ℚ) + 1) / (p : ℚ)
          else ((p : ℚ) + 1) / ((p : ℚ) - 1)
        let fS' (p : ℕ) : ℚ := if ∃ c ∈ S', ¬ isRoot c ∧ par c = p then ((p : ℚ) + 1) / (p : ℚ)
          else ((p : ℚ) + 1) / ((p : ℚ) - 1)
        have hfS_m : fS m = ((m : ℚ) + 1) / ((m : ℚ) - 1) := if_neg hm_no_child
        have hfS_q : fS q = ((q : ℚ) + 1) / (q : ℚ) := if_pos ⟨m, hmS, hmR, rfl⟩
        have hfS'_q : fS' q = ((q : ℚ) + 1) / ((q : ℚ) - 1) := if_neg hq_no_child_S'
        have hf_rest : ∀ p ∈ S'.erase q, fS p = fS' p := by
          intro p hp
          rcases mem_erase.mp hp with ⟨hpq, _⟩
          have hiff : (∃ c ∈ S, ¬ isRoot c ∧ par c = p) ↔ (∃ c ∈ S', ¬ isRoot c ∧ par c = p) := by
            constructor
            · rintro ⟨c, hcS, hcnr, hcp⟩
              refine ⟨c, mem_erase.mpr ⟨?_, hcS⟩, hcnr, hcp⟩
              intro hcm; exact hpq (hcp.symm.trans (hcm ▸ rfl))
            · rintro ⟨c, hcS', hcnr, hcp⟩
              exact ⟨c, mem_of_mem_erase hcS', hcnr, hcp⟩
          dsimp only [fS, fS']
          by_cases h : ∃ c ∈ S', ¬ isRoot c ∧ par c = p
          · rw [if_pos (hiff.mpr h), if_pos h]
          · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
        have hstep_le : fS m * fS q ≤ fS' q := by
          rw [hfS_m, hfS_q, hfS'_q, mul_comm]
          exact chain_step_bound (hT3 q hqT) (hpar_mem m hmT hmR).2
        have hrest_nn : (0 : ℚ) ≤ ∏ p ∈ S'.erase q, fS' p := by
          refine Finset.prod_nonneg fun p hp => ?_
          have hp3 : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hT3 p (hS'T (mem_of_mem_erase hp))
          dsimp only [fS']; split_ifs <;> exact div_nonneg (by linarith) (by linarith)
        have hprod_le : ∏ p ∈ S, fS p ≤ ∏ p ∈ S', fS' p := by
          rw [← Finset.mul_prod_erase S fS hmS, ← Finset.mul_prod_erase S' fS hqS',
            ← Finset.mul_prod_erase S' fS' hqS', ← mul_assoc, Finset.prod_congr rfl hf_rest]
          exact mul_le_mul_of_nonneg_right hstep_le hrest_nn
        exact hprod_le.trans hih
  have h1 : ∏ p ∈ T, (((p : ℚ) + 1) / (p : ℚ)) ≤
      ∏ p ∈ T, (if ∃ c ∈ T, ¬ isRoot c ∧ par c = p then ((p : ℚ) + 1) / (p : ℚ)
                else ((p : ℚ) + 1) / ((p : ℚ) - 1)) := by
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
    · have hp3 : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hT3 p hp
      exact div_nonneg (by linarith) (by linarith)
    · have hp3 : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hT3 p hp
      split_ifs
      · exact le_rfl
      · exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  exact h1.trans (hgen T.card T rfl Subset.rfl fun p hp hnr => (hpar_mem p hp hnr).1)

private lemma two_pow_mod3_even (k : ℕ) : 2 ^ (2 * k) % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, Nat.mul_mod, ih]
    decide

private lemma sixteen_pow_mod_periodic (r d : ℕ) (hr : 2 ≤ r) (hper : 16 ^ d % r = 1) (k : ℕ) :
    16 ^ k % r = 16 ^ (k % d) % r := by
  have hdiv := Nat.div_add_mod k d
  have h1m : 1 % r = 1 := Nat.mod_eq_of_lt (by omega)
  conv_lhs => rw [← hdiv, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hper, one_pow, h1m,
    one_mul, Nat.mod_mod]

private lemma not_dvd_sixteen_pow_add_one {r d : ℕ} (hd : 0 < d) (hper : 16 ^ d % r = 1)
    (hne : ∀ j < d, 16 ^ j % r ≠ r - 1) (hr : 2 ≤ r) (k : ℕ) :
    ¬ r ∣ 16 ^ k + 1 := by
  intro hdvd
  have h0 : (16 ^ k + 1) % r = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hlt : 16 ^ k % r < r := Nat.mod_lt _ (by omega)
  have hmod : 16 ^ k % r = r - 1 := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < r)] at h0
    by_cases h : 16 ^ k % r + 1 < r
    · rw [Nat.mod_eq_of_lt h] at h0; omega
    · omega
  rw [sixteen_pow_mod_periodic r d hr hper k] at hmod
  exact hne (k % d) (Nat.mod_lt k hd) hmod

private lemma exists_prime_mod3_two (a : ℕ) (ha : a % 3 = 2) :
    ∃ r : ℕ, r.Prime ∧ r ∣ a ∧ r % 3 = 2 := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    have ha2 : 2 ≤ a := by omega
    let p := a.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpa : p ∣ a := Nat.minFac_dvd a
    have hp3 : p % 3 ≠ 0 := by
      intro h0
      have h3p : 3 ∣ p := by omega
      have h3a : 3 ∣ a := h3p.trans hpa
      omega
    by_cases hp2 : p % 3 = 2
    · exact ⟨p, hp, hpa, hp2⟩
    · have hp1 : p % 3 = 1 := by omega
      let b := a / p
      have hmul : p * b = a := Nat.mul_div_cancel' hpa
      have hb_lt : b < a := Nat.div_lt_self (by omega) hp.one_lt
      have hb_mod : b % 3 = 2 := by
        have hm : (p * b) % 3 = 2 := hmul.symm ▸ ha
        rw [Nat.mul_mod, hp1] at hm
        omega
      obtain ⟨r, hr, hrb, hr2⟩ := ih b hb_lt hb_mod
      exact ⟨r, hr, hrb.trans (Nat.div_dvd_of_dvd hpa), hr2⟩

theorem solution_aux :
    OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H1_R1_H2_R1.H2 := by
  intro n hn hsq h4m h3n
  have hn_pos : 0 < n := hn.2
  let m := n.factorization 2
  have hm_ne0 : m ≠ 0 := by
    intro hm0
    have h2nd : ¬ 2 ∣ n := by
      intro h2
      have hpos := Nat.prime_two.factorization_pos_of_dvd hn_pos.ne' h2
      dsimp [m] at hm0; omega
    have hup := prod_eq_two_mul_up hn
    have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn_pos.ne'⟩
    have h3fac : n.factorization 3 = 1 := by
      have hsq_n : Squarefree n := by simpa [m, hm0] using hsq
      have hpos := Nat.prime_three.factorization_pos_of_dvd hn_pos.ne' h3n
      have hle1 : n.factorization 3 ≤ 1 := by
        by_contra hgt
        have h9 : 3 ^ 2 ∣ n := (Nat.prime_three.pow_dvd_iff_le_factorization hn_pos.ne').mpr (by omega)
        exact absurd (Nat.isUnit_iff.mp (hsq_n 3 (by simpa [sq] using h9))) (by decide)
      omega
    have h4dvd : 4 ∣ 2 * n := by
      have h1 : 1 + 3 ^ n.factorization 3 ∣ 2 * n := hup ▸ Finset.dvd_prod_of_mem _ h3mem
      rw [h3fac, pow_one] at h1
      exact h1
    have h2n : 2 ∣ n := by omega
    exact h2nd h2n
  obtain ⟨t, ht⟩ := h4m
  have ht_pos : 1 ≤ t := by dsimp [m] at hm_ne0; omega
  have hm_eq4t : m = 4 * t := ht
  let s := n / 2 ^ m
  have h2m_dvd : 2 ^ m ∣ n := Nat.ordProj_dvd n 2
  have hn_eq : 2 ^ m * s = n := Nat.mul_div_cancel' h2m_dvd
  have hs_pos : 0 < s := Nat.div_pos (Nat.le_of_dvd hn_pos h2m_dvd) (pow_pos (by decide) m)
  have hs_odd : ¬ 2 ∣ s := by
    intro h2s
    have hfac : n.factorization 2 = m + s.factorization 2 := by
      rw [← hn_eq, Nat.factorization_mul (pow_pos (by decide) m).ne' hs_pos.ne',
        Finsupp.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
    have hpos := Nat.prime_two.factorization_pos_of_dvd hs_pos.ne' h2s
    omega
  have h2_mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, (dvd_pow_self 2 hm_ne0).trans h2m_dvd, hn_pos.ne'⟩
  have hpf_eq : n.primeFactors.erase 2 = s.primeFactors := by
    ext p
    simp only [mem_erase, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp2, hp, hpn, _⟩
      have hps : p ∣ s := by
        have hcop : Nat.Coprime p (2 ^ m) :=
          (Nat.coprime_primes hp Nat.prime_two |>.mpr hp2).pow_right m
        exact hcop.dvd_of_dvd_mul_left (hn_eq.symm ▸ hpn)
      exact ⟨hp, hps, hs_pos.ne'⟩
    · rintro ⟨hp, hps, _⟩
      refine ⟨fun h => hs_odd (h ▸ hps), hp, hn_eq ▸ dvd_mul_of_dvd_right hps _, hn_pos.ne'⟩
  have hs_val_le1 : ∀ q : ℕ, q.Prime → s.factorization q ≤ 1 := by
    intro q hq
    by_contra hgt
    have hq2 : q ^ 2 ∣ s := (hq.pow_dvd_iff_le_factorization hs_pos.ne').mpr (by omega)
    exact hq.ne_one (Nat.isUnit_iff.mp (hsq q (by simpa [sq] using hq2)))
  have hfac_s : ∀ p ∈ s.primeFactors, n.factorization p = 1 := by
    intro p hp
    rcases Nat.mem_primeFactors.mp hp with ⟨hpr, hps, _⟩
    have hp2 : p ≠ 2 := fun h => hs_odd (h ▸ hps)
    have hns : n.factorization p = s.factorization p := by
      rw [← hn_eq, Nat.factorization_mul (pow_pos (by decide) m).ne' hs_pos.ne',
        Finsupp.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hp2, zero_add]
    have hpos : 1 ≤ s.factorization p := hpr.factorization_pos_of_dvd hs_pos.ne' hps
    have hle1 := hs_val_le1 p hpr
    omega
  have hfund : (2 ^ m + 1) * ∏ p ∈ s.primeFactors, (p + 1) = 2 ^ (m + 1) * s := by
    have hup := prod_eq_two_mul_up hn
    rw [← Finset.mul_prod_erase _ _ h2_mem, hpf_eq] at hup
    have hprod_eq : ∏ p ∈ s.primeFactors, (1 + p ^ n.factorization p) = ∏ p ∈ s.primeFactors, (p + 1) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [hfac_s p hp, pow_one]; ring
    rw [hprod_eq] at hup
    have h1 : 1 + 2 ^ m = 2 ^ m + 1 := by ring
    have h2 : 2 * n = 2 ^ (m + 1) * s := by rw [← hn_eq, pow_succ']; ring
    dsimp [m] at h1 h2 ⊢
    linarith
  have hval_eq : ∀ q : ℕ, q.Prime → q ≠ 2 →
      (2 ^ m + 1).factorization q + ∑ p ∈ s.primeFactors, (p + 1).factorization q = s.factorization q := by
    intro q hq hq2
    have hprod_ne : (∏ p ∈ s.primeFactors, (p + 1)) ≠ 0 :=
      (Finset.prod_pos fun p _ => Nat.succ_pos p).ne'
    have hL := congrArg (fun x => x.factorization q) hfund
    rw [Nat.factorization_mul (by positivity) hprod_ne, Finsupp.add_apply,
      Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),
      Nat.factorization_mul (pow_pos (by decide) (m + 1)).ne' hs_pos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hq2, zero_add] at hL
    exact hL
  -- Rule out m = 4 (2^4 + 1 = 17 | s => 9 | 17 + 1 | s)
  have hm_ge8 : 8 ≤ m := by
    by_contra hlt8
    have hm4 : m = 4 := by omega
    have h17_rhs : 17 ∣ 2 ^ 5 * s := by
      have := hfund; rw [hm4] at this
      exact this ▸ dvd_mul_of_dvd_left (by decide : 17 ∣ 2 ^ 4 + 1) _
    have h17_s : 17 ∣ s := by
      have hcop : Nat.Coprime 17 (2 ^ 5) := by decide
      exact hcop.dvd_of_dvd_mul_left h17_rhs
    have h17_mem : 17 ∈ s.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h17_s, hs_pos.ne'⟩
    have h18_dvd : 18 ∣ 2 ^ 5 * s := by
      have h1 := Finset.dvd_prod_of_mem (fun p => p + 1) h17_mem
      have h2 := dvd_mul_of_dvd_right h1 (2 ^ 4 + 1)
      rw [hm4] at hfund
      exact hfund ▸ h2
    have h9_s : 9 ∣ s := by
      have h9 : 9 ∣ 2 ^ 5 * s := (by decide : 9 ∣ 18).trans h18_dvd
      have hcop : Nat.Coprime 9 (2 ^ 5) := by decide
      exact hcop.dvd_of_dvd_mul_left h9
    exact absurd (Nat.isUnit_iff.mp (hsq 3 (by simpa [sq] using h9_s))) (by decide)
  -- 3 | s, 3 ∤ 2^m + 1, and some prime r | 2^m + 1 has r % 3 = 2
  have h3s : 3 ∣ s := by
    have hcop : Nat.Coprime 3 (2 ^ m) := (by decide : Nat.Coprime 3 2).pow_right m
    exact hcop.dvd_of_dvd_mul_left (hn_eq.symm ▸ h3n)
  have h3_mem_s : 3 ∈ s.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3s, hs_pos.ne'⟩
  have h2m1_mod3 : (2 ^ m + 1) % 3 = 2 := by
    have hev : 2 ^ m % 3 = 1 := by
      rw [show m = 2 * (2 * t) by omega, two_pow_mod3_even]
    omega
  obtain ⟨r, hr_pr, hr_dvd_2m1, hr_mod3⟩ := exists_prime_mod3_two (2 ^ m + 1) h2m1_mod3
  have hr_ne2 : r ≠ 2 := by
    intro h2
    have hodd : (2 ^ m + 1) % 2 = 1 := by
      have : 2 ∣ 2 ^ m := dvd_pow_self 2 hm_ne0
      omega
    rw [h2] at hr_dvd_2m1; omega
  have hr_ne3 : r ≠ 3 := by omega
  have hr_s_val := hval_eq r hr_pr hr_ne2
  have hr_2m1_pos : 1 ≤ (2 ^ m + 1).factorization r :=
    hr_pr.factorization_pos_of_dvd (by positivity) hr_dvd_2m1
  have hr_s_le1 : s.factorization r ≤ 1 := hs_val_le1 r hr_pr
  have hr_mem_s : r ∈ s.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr_pr, Nat.dvd_of_factorization_pos (by omega), hs_pos.ne'⟩
  have hr_ndvd_p1 : ∀ p ∈ s.primeFactors, ¬ r ∣ p + 1 := by
    intro p hp hrp
    have hpos : 1 ≤ (p + 1).factorization r := hr_pr.factorization_pos_of_dvd (Nat.succ_ne_zero p) hrp
    have hle : (p + 1).factorization r ≤ ∑ x ∈ s.primeFactors, (x + 1).factorization r :=
      Finset.single_le_sum (f := fun x => (x + 1).factorization r) (fun _ _ => Nat.zero_le _) hp
    omega
  -- Check v_3: 3 | r + 1, so r is the unique prime of s with 3 | p + 1, and 9 ∤ r + 1
  have h3_s_le1 : s.factorization 3 ≤ 1 := hs_val_le1 3 Nat.prime_three
  have h3_val := hval_eq 3 Nat.prime_three (by decide)
  have h3_dvd_r1 : 3 ∣ r + 1 := by omega
  have h3_r1_pos : 1 ≤ (r + 1).factorization 3 :=
    Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero r) h3_dvd_r1
  have h9_ndvd_r1 : ¬ 9 ∣ r + 1 := by
    intro h9
    have h2 : 2 ≤ (r + 1).factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mp h9
    have hle : (r + 1).factorization 3 ≤ ∑ x ∈ s.primeFactors, (x + 1).factorization 3 :=
      Finset.single_le_sum (f := fun x => (x + 1).factorization 3) (fun _ _ => Nat.zero_le _) hr_mem_s
    omega
  have h3_ndvd_other : ∀ p ∈ s.primeFactors, p ≠ r → ¬ 3 ∣ p + 1 := by
    intro p hp hpr h3p
    have h1 : 1 ≤ (p + 1).factorization 3 :=
      Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p) h3p
    have hsub : ({p, r} : Finset ℕ) ⊆ s.primeFactors := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum2 : (p + 1).factorization 3 + (r + 1).factorization 3 ≤
        ∑ x ∈ s.primeFactors, (x + 1).factorization 3 := by
      calc (p + 1).factorization 3 + (r + 1).factorization 3
          = ∑ x ∈ ({p, r} : Finset ℕ), (x + 1).factorization 3 := (Finset.sum_pair (f := fun x => (x + 1).factorization 3) hpr).symm
        _ ≤ ∑ x ∈ s.primeFactors, (x + 1).factorization 3 := Finset.sum_le_sum_of_subset hsub
    omega
  -- Rule out r < 30 using r | 16^t + 1 and 9 ∤ r + 1
  have hr_dvd_16 : r ∣ 16 ^ t + 1 := by
    have h16 : 2 ^ m = 16 ^ t := by rw [hm_eq4t, pow_mul]; norm_num
    rwa [h16] at hr_dvd_2m1
  have hr_ge30 : 30 ≤ r := by
    by_contra hlt30
    have hcases : r = 5 ∨ r = 11 ∨ r = 17 ∨ r = 23 ∨ r = 29 := by
      have : r < 30 := by omega
      have : r % 3 = 2 := hr_mod3
      have : r ≠ 2 := hr_ne2
      have hodd_r : r % 2 = 1 := by
        rcases hr_pr.eq_two_or_odd with h2 | ho
        · exact (hr_ne2 h2).elim
        · exact ho
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact not_dvd_sixteen_pow_add_one (by decide : 0 < 1) (by decide : 16 ^ 1 % 5 = 1)
        (fun j hj => by interval_cases j <;> decide) (by decide) t hr_dvd_16
    · exact not_dvd_sixteen_pow_add_one (by decide : 0 < 5) (by decide : 16 ^ 5 % 11 = 1)
        (fun j hj => by interval_cases j <;> decide) (by decide) t hr_dvd_16
    · exact h9_ndvd_r1 (by decide)
    · exact not_dvd_sixteen_pow_add_one (by decide : 0 < 11) (by decide : 16 ^ 11 % 23 = 1)
        (fun j hj => by interval_cases j <;> decide) (by decide) t hr_dvd_16
    · exact not_dvd_sixteen_pow_add_one (by decide : 0 < 7) (by decide : 16 ^ 7 % 29 = 1)
        (fun j hj => by interval_cases j <;> decide) (by decide) t hr_dvd_16
  -- Now T = (s.primeFactors.erase 3).erase r consists solely of primes ≡ 1 (mod 3), closed under par!
  let T := (s.primeFactors.erase 3).erase r
  have hT_sub_s : T ⊆ s.primeFactors := (erase_subset _ _).trans (erase_subset _ _)
  have hT_prop : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ r ∧ p % 3 = 1 ∧ 7 ≤ p := by
    intro p hpT
    rcases mem_erase.mp hpT with ⟨hpr, hp3s⟩
    rcases mem_erase.mp hp3s with ⟨hp3, hps⟩
    have hprim := Nat.prime_of_mem_primeFactors hps
    have hp2 : p ≠ 2 := fun h => hs_odd (h ▸ Nat.dvd_of_mem_primeFactors hps)
    have h3nd : ¬ 3 ∣ p + 1 := h3_ndvd_other p hps hpr
    have h3np : ¬ 3 ∣ p := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hprim).mp h).symm
    have hmod3 : p % 3 = 1 := by omega
    have hge7 : 7 ≤ p := by
      by_contra hlt
      have : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by have := hprim.two_le; omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exact hp2 rfl
      · exact hp3 rfl
      · exact absurd hprim (by decide)
      · omega
      · exact absurd hprim (by decide)
    exact ⟨hprim, hp2, hp3, hpr, hmod3, hge7⟩
  let isRoot (p : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ∣ p + 1
  let par (p : ℕ) : ℕ := ((p + 1) / 2 ^ (p + 1).factorization 2).minFac
  have hpar_mem : ∀ p ∈ T, ¬ isRoot p → par p ∈ T ∧ 2 * par p - 1 ≤ p := by
    intro p hpT hnr
    have hp_spec := hT_prop p hpT
    have hps : p ∈ s.primeFactors := hT_sub_s hpT
    let u := (p + 1) / 2 ^ (p + 1).factorization 2
    have hu_dvd : u ∣ p + 1 := Nat.div_dvd_of_dvd (Nat.ordProj_dvd (p + 1) 2)
    have hu_odd : ¬ 2 ∣ u := by
      intro h2u
      have hmul : 2 ^ (p + 1).factorization 2 * u = p + 1 :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd (p + 1) 2)
      have hu_pos : 0 < u := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (p + 1) 2)) (by positivity)
      have hfac : (p + 1).factorization 2 = (p + 1).factorization 2 + u.factorization 2 := by
        conv_lhs => rw [← hmul]
        rw [Nat.factorization_mul (by positivity) hu_pos.ne', Finsupp.add_apply,
          Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
      have hpos := Nat.prime_two.factorization_pos_of_dvd hu_pos.ne' h2u
      omega
    have hu_ne1 : u ≠ 1 := by
      intro hu1
      apply hnr
      intro q hq hq2 hqp
      have hmul : 2 ^ (p + 1).factorization 2 * u = p + 1 :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd (p + 1) 2)
      rw [hu1, mul_one] at hmul
      have hq2p : q ∣ 2 ^ (p + 1).factorization 2 := hmul.symm ▸ hqp
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hq2p))
    have hq_pr : (par p).Prime := Nat.minFac_prime hu_ne1
    have hq_dvd_u : par p ∣ u := Nat.minFac_dvd u
    have hq_dvd_p1 : par p ∣ p + 1 := hq_dvd_u.trans hu_dvd
    have hq_ne2 : par p ≠ 2 := fun h => hu_odd (h ▸ hq_dvd_u)
    have hq_ne3 : par p ≠ 3 := fun h => h3_ndvd_other p hps hp_spec.2.2.2.1 (h ▸ hq_dvd_p1)
    have hq_ner : par p ≠ r := fun h => hr_ndvd_p1 p hps (h ▸ hq_dvd_p1)
    have hq_val_pos : 1 ≤ (p + 1).factorization (par p) :=
      hq_pr.factorization_pos_of_dvd (Nat.succ_ne_zero p) hq_dvd_p1
    have hq_sum := hval_eq (par p) hq_pr hq_ne2
    have hq_s_pos : 1 ≤ s.factorization (par p) := by
      have hle : (p + 1).factorization (par p) ≤ ∑ x ∈ s.primeFactors, (x + 1).factorization (par p) :=
        Finset.single_le_sum (f := fun x => (x + 1).factorization (par p)) (fun _ _ => Nat.zero_le _) hps
      omega
    have hq_mem_T : par p ∈ T :=
      mem_erase.mpr ⟨hq_ner, mem_erase.mpr ⟨hq_ne3,
        Nat.mem_primeFactors.mpr ⟨hq_pr, Nat.dvd_of_factorization_pos (by omega), hs_pos.ne'⟩⟩⟩
    have h2q_dvd : 2 * par p ∣ p + 1 := by
      have h2p : 2 ∣ p + 1 := by
        rcases hp_spec.1.eq_two_or_odd with h2 | ho
        · exact (hp_spec.2.1 h2).elim
        · omega
      exact (Nat.coprime_primes Nat.prime_two hq_pr |>.mpr (Ne.symm hq_ne2)).mul_dvd_of_dvd_of_dvd h2p hq_dvd_p1
    have hle : 2 * par p ≤ p + 1 := Nat.le_of_dvd (by omega) h2q_dvd
    exact ⟨hq_mem_T, by omega⟩
  have hpar_inj : ∀ p₁ ∈ T, ∀ p₂ ∈ T, ¬ isRoot p₁ → ¬ isRoot p₂ → par p₁ = par p₂ → p₁ = p₂ := by
    intro p₁ hp1 p₂ hp2 hnr1 hnr2 heq
    by_contra hne
    let q := par p₁
    have hqT : q ∈ T := (hpar_mem p₁ hp1 hnr1).1
    have hq_spec := hT_prop q hqT
    have hq_d1 : q ∣ p₁ + 1 := (Nat.minFac_dvd _).trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd (p₁ + 1) 2))
    have hq_d2 : q ∣ p₂ + 1 := by
      dsimp only [q]; rw [heq]; exact (Nat.minFac_dvd _).trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd (p₂ + 1) 2))
    have hv1 : 1 ≤ (p₁ + 1).factorization q := hq_spec.1.factorization_pos_of_dvd (Nat.succ_ne_zero _) hq_d1
    have hv2 : 1 ≤ (p₂ + 1).factorization q := hq_spec.1.factorization_pos_of_dvd (Nat.succ_ne_zero _) hq_d2
    have hsub : ({p₁, p₂} : Finset ℕ) ⊆ s.primeFactors := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact hT_sub_s ‹_›
    have hsum2 : (p₁ + 1).factorization q + (p₂ + 1).factorization q ≤
        ∑ x ∈ s.primeFactors, (x + 1).factorization q := by
      calc (p₁ + 1).factorization q + (p₂ + 1).factorization q
          = ∑ x ∈ ({p₁, p₂} : Finset ℕ), (x + 1).factorization q := (Finset.sum_pair (f := fun r => (r + 1).factorization q) hne).symm
        _ ≤ ∑ x ∈ s.primeFactors, (x + 1).factorization q := Finset.sum_le_sum_of_subset hsub
    have hq_sum := hval_eq q hq_spec.1 hq_spec.2.1
    have hq_le1 := hs_val_le1 q hq_spec.1
    omega
  -- Bound roots R = T.filter isRoot exactly as in H1
  let R := T.filter isRoot
  have hR_mers : ∀ q ∈ R, ∃ j : ℕ, 1 ≤ j ∧ j ≠ 4 ∧ j ≠ 5 ∧ q + 1 = 2 ^ (2 * j + 1) := by
    intro q hqR
    rcases mem_filter.mp hqR with ⟨hqT, hqRoot⟩
    have hq_spec := hT_prop q hqT
    let k := (q + 1).factorization 2
    have hq1_eq : q + 1 = 2 ^ k := by
      let u := (q + 1) / 2 ^ k
      have hmul : 2 ^ k * u = q + 1 := Nat.mul_div_cancel' (Nat.ordProj_dvd (q + 1) 2)
      have hu1 : u = 1 := by
        by_contra hne1
        have hp_pr := Nat.minFac_prime hne1
        have hpu : u.minFac ∣ u := Nat.minFac_dvd u
        have hpq : u.minFac ∣ q + 1 := hpu.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd (q + 1) 2))
        have hp2 : u.minFac ≠ 2 := by
          intro h2
          have h2u : 2 ∣ u := h2 ▸ hpu
          have hu_pos : 0 < u := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (q + 1) 2)) (by positivity)
          have hfac : k = k + u.factorization 2 := by
            dsimp [k]; conv_lhs => rw [← hmul]
            rw [Nat.factorization_mul (by positivity) hu_pos.ne', Finsupp.add_apply,
              Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
          have := Nat.prime_two.factorization_pos_of_dvd hu_pos.ne' h2u
          omega
        exact hqRoot u.minFac hp_pr hp2 hpq
      rw [hu1, mul_one] at hmul
      exact hmul.symm
    have hk_odd : k % 2 = 1 := by
      by_contra hev
      have h2k : k = 2 * (k / 2) := by omega
      have hmod : (q + 1) % 3 = 1 := by rw [hq1_eq, h2k, two_pow_mod3_even]
      have := hq_spec.2.2.2.2.1
      omega
    have hk_ge3 : 3 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      rw [hk1] at hq1_eq
      have := hq_spec.2.2.2.2.2
      omega
    refine ⟨k / 2, by omega, ?_, ?_, by rw [hq1_eq]; congr 1; omega⟩
    · intro h4
      have hk9 : k = 9 := by omega
      have hq511 : q = 511 := by rw [hk9] at hq1_eq; omega
      have h7 : 7 ∣ q := by rw [hq511]; decide
      rcases (Nat.dvd_prime hq_spec.1).mp h7 with h | h <;> omega
    · intro h5
      have hk11 : k = 11 := by omega
      have hq2047 : q = 2047 := by rw [hk11] at hq1_eq; omega
      have h23 : 23 ∣ q := by rw [hq2047]; decide
      rcases (Nat.dvd_prime hq_spec.1).mp h23 with h | h <;> omega
  have hR_prod_le : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (4 / 3 : ℚ) * (16 / 15) * (64 / 63) * (3072 / 3071) := by
    let idx (q : ℕ) : ℕ := (q + 1).factorization 2 / 2
    have hidx_eq : ∀ q ∈ R, 1 ≤ idx q ∧ idx q ≠ 4 ∧ idx q ≠ 5 ∧
        ((q : ℚ) + 1) / ((q : ℚ) - 1) = (4 : ℚ) ^ (idx q) / ((4 : ℚ) ^ (idx q) - 1) := by
      intro q hqR
      obtain ⟨j, hj1, hj4, hj5, hq_eq⟩ := hR_mers q hqR
      have hfac2 : (q + 1).factorization 2 = 2 * j + 1 := by
        rw [hq_eq, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
      have hidx_j : idx q = j := by dsimp [idx]; rw [hfac2]; omega
      rw [hidx_j]
      refine ⟨hj1, hj4, hj5, ?_⟩
      have h4j : (q : ℚ) + 1 = 2 * (4 : ℚ) ^ j := by
        have hnat : q + 1 = 2 * 4 ^ j := by rw [hq_eq, pow_succ', pow_mul]; norm_num
        have hQ : ((q + 1 : ℕ) : ℚ) = ((2 * 4 ^ j : ℕ) : ℚ) := by exact_mod_cast hnat
        push_cast at hQ; exact hQ
      have h4ge : (4 : ℚ) ≤ (4 : ℚ) ^ j := by
        calc (4 : ℚ) = (4 : ℚ) ^ 1 := (pow_one 4).symm
          _ ≤ (4 : ℚ) ^ j := pow_le_pow_right₀ (by norm_num) hj1
      have hq1 : (q : ℚ) - 1 = 2 * ((4 : ℚ) ^ j - 1) := by linarith
      rw [h4j, hq1]
      field_simp [show (4 : ℚ) ^ j - 1 ≠ 0 by linarith]
    have hidx_inj : Set.InjOn idx (R : Set ℕ) := by
      intro q₁ h1 q₂ h2 heq
      obtain ⟨j₁, _, _, _, he1⟩ := hR_mers q₁ h1
      obtain ⟨j₂, _, _, _, he2⟩ := hR_mers q₂ h2
      have hf1 : idx q₁ = j₁ := by
        dsimp [idx]; rw [he1, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]; omega
      have hf2 : idx q₂ = j₂ := by
        dsimp [idx]; rw [he2, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]; omega
      have hj : j₁ = j₂ := hf1.symm.trans (heq.trans hf2)
      rw [hj] at he1
      omega
    let J := R.image idx
    have hprod_J : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) =
        ∏ j ∈ J, ((4 : ℚ) ^ j / ((4 : ℚ) ^ j - 1)) := by
      rw [Finset.prod_image hidx_inj]
      exact Finset.prod_congr rfl fun q hq => (hidx_eq q hq).2.2.2
    rw [hprod_J]
    let J_lo := J.filter (fun j => j < 6)
    let J_hi := J.filter (fun j => ¬ j < 6)
    have hsplit : ∏ j ∈ J, ((4 : ℚ) ^ j / ((4 : ℚ) ^ j - 1)) =
        (∏ j ∈ J_lo, ((4 : ℚ) ^ j / ((4 : ℚ) ^ j - 1))) *
          (∏ j ∈ J_hi, ((4 : ℚ) ^ j / ((4 : ℚ) ^ j - 1))) :=
      (Finset.prod_filter_mul_prod_filter_not J (fun j => j < 6) _).symm
    rw [hsplit]
    have hJlo_sub : J_lo ⊆ ({1, 2, 3} : Finset ℕ) := by
      intro j hj
      rcases mem_filter.mp hj with ⟨hjJ, hj6⟩
      rcases mem_image.mp hjJ with ⟨q, hqR, rfl⟩
      obtain ⟨h1, h4, h5, _⟩ := hidx_eq q hqR
      simp only [mem_insert, mem_singleton]; omega
    have hJlo_le : ∏ j ∈ J_lo, ((4 : ℚ) ^ j / ((4 : ℚ) ^ j - 1)) ≤
        (4 / 3 : ℚ) * (16 / 15) * (64 / 63) := by
      have hge1 : ∀ j ∈ ({1, 2, 3} : Finset ℕ), (1 : ℚ) ≤ (4 : ℚ) ^ j / ((4 : ℚ) ^ j - 1) := by
        intro j hj; simp only [mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> norm_num
      have h1 := prod_le_prod_subset_ge1 _ hJlo_sub hge1
      have hval : ∏ j ∈ ({1, 2, 3} : Finset ℕ), ((4 : ℚ) ^ j / ((4 : ℚ) ^ j - 1)) =
          (4 / 3 : ℚ) * (16 / 15) * (64 / 63) := by norm_num
      linarith
    have hJhi_le : ∏ j ∈ J_hi, ((4 : ℚ) ^ j / ((4 : ℚ) ^ j - 1)) ≤ 3072 / 3071 :=
      tail_mersenne_prod_le J_hi fun j hj => by have := (mem_filter.mp hj).2; omega
    have hJhi_nn : (0 : ℚ) ≤ ∏ j ∈ J_hi, ((4 : ℚ) ^ j / ((4 : ℚ) ^ j - 1)) :=
      Finset.prod_nonneg fun j hj => by
        have hj6 : 6 ≤ j := by have := (mem_filter.mp hj).2; omega
        have h4 : (4 : ℚ) ≤ (4 : ℚ) ^ j := by
          calc (4 : ℚ) = (4 : ℚ) ^ 1 := (pow_one 4).symm
            _ ≤ (4 : ℚ) ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
        exact div_nonneg (by positivity) (by linarith)
    calc (∏ j ∈ J_lo, ((4 : ℚ) ^ j / ((4 : ℚ) ^ j - 1))) *
            (∏ j ∈ J_hi, ((4 : ℚ) ^ j / ((4 : ℚ) ^ j - 1)))
        ≤ ((4 / 3 : ℚ) * (16 / 15) * (64 / 63)) * (3072 / 3071) :=
          mul_le_mul hJlo_le hJhi_le hJhi_nn (by norm_num)
      _ = (4 / 3 : ℚ) * (16 / 15) * (64 / 63) * (3072 / 3071) := by ring
  -- Final contradiction
  have hs_prod_eq : ∏ p ∈ s.primeFactors, p = s := by
    have h := Nat.prod_factorization_pow_eq_self hs_pos.ne'
    have h1 : ∏ p ∈ s.primeFactors, p ^ s.factorization p = ∏ p ∈ s.primeFactors, p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpos := hpr.factorization_pos_of_dvd hs_pos.ne' (Nat.dvd_of_mem_primeFactors hp)
      have hle1 := hs_val_le1 p hpr
      rw [show s.factorization p = 1 by omega, pow_one]
    exact h1.symm.trans h
  have hr_mem_er3 : r ∈ s.primeFactors.erase 3 := mem_erase.mpr ⟨hr_ne3, hr_mem_s⟩
  have hprod_2 : (((2 : ℚ) ^ m + 1) / (2 : ℚ) ^ m) * (4 / 3 : ℚ) *
      (((r : ℚ) + 1) / (r : ℚ)) * (∏ p ∈ T, (((p : ℚ) + 1) / (p : ℚ))) = 2 := by
    have hfundQ : (((2 : ℚ) ^ m + 1) * ∏ p ∈ s.primeFactors, ((p : ℚ) + 1)) =
        2 * (2 : ℚ) ^ m * (s : ℚ) := by
      have hQ : (((2 ^ m + 1) * ∏ p ∈ s.primeFactors, (p + 1) : ℕ) : ℚ) =
          ((2 ^ (m + 1) * s : ℕ) : ℚ) := by exact_mod_cast hfund
      push_cast at hQ; rw [pow_succ'] at hQ; linarith
    have hsQ : (∏ p ∈ s.primeFactors, (p : ℚ)) = (s : ℚ) := by
      rw [← Nat.cast_prod, hs_prod_eq]
    have hsplit_num : ∏ p ∈ s.primeFactors, ((p : ℚ) + 1) =
        4 * ((r : ℚ) + 1) * ∏ p ∈ T, ((p : ℚ) + 1) := by
      dsimp only [T]
      rw [← Finset.mul_prod_erase _ _ h3_mem_s, ← Finset.mul_prod_erase _ _ hr_mem_er3]
      ring
    have hsplit_den : ∏ p ∈ s.primeFactors, (p : ℚ) =
        3 * (r : ℚ) * ∏ p ∈ T, (p : ℚ) := by
      dsimp only [T]
      rw [← Finset.mul_prod_erase _ _ h3_mem_s, ← Finset.mul_prod_erase _ _ hr_mem_er3]
      ring
    have hT_den_ne : (∏ p ∈ T, (p : ℚ)) ≠ 0 :=
      (Finset.prod_pos fun p hp => Nat.cast_pos.mpr (hT_prop p hp).1.pos).ne'
    have hr_ne0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pr.ne_zero
    rw [Finset.prod_div_distrib]
    have hs_eq : 3 * (r : ℚ) * (∏ p ∈ T, (p : ℚ)) = (s : ℚ) := hsplit_den.symm.trans hsQ
    rw [hsplit_num, ← hs_eq] at hfundQ
    field_simp [show (2 : ℚ) ^ m ≠ 0 by positivity, hr_ne0, hT_den_ne]
    linear_combination hfundQ
  have h2m_le : ((2 : ℚ) ^ m + 1) / (2 : ℚ) ^ m ≤ 257 / 256 := by
    have h256 : (256 : ℚ) ≤ (2 : ℚ) ^ m := by
      calc (256 : ℚ) = (2 : ℚ) ^ 8 := by norm_num
        _ ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm_ge8
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℚ) < 256)]
    linarith
  have hr_le : ((r : ℚ) + 1) / (r : ℚ) ≤ 31 / 30 := by
    have hr30 : (30 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr_ge30
    rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℚ) < 30)]
    linarith
  have hT_prod_le : ∏ p ∈ T, (((p : ℚ) + 1) / (p : ℚ)) ≤
      (4 / 3 : ℚ) * (16 / 15) * (64 / 63) * (3072 / 3071) :=
    (forest_chain_prod_le T isRoot par (fun p hp => by have := (hT_prop p hp).2.2.2.2.2; omega)
      hpar_mem hpar_inj).trans hR_prod_le
  have hT_nn : (0 : ℚ) ≤ ∏ p ∈ T, (((p : ℚ) + 1) / (p : ℚ)) :=
    Finset.prod_nonneg fun p hp => by
      have : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr (hT_prop p hp).1.pos
      positivity
  have hprod_lt2 : (((2 : ℚ) ^ m + 1) / (2 : ℚ) ^ m) * (4 / 3 : ℚ) *
      (((r : ℚ) + 1) / (r : ℚ)) * (∏ p ∈ T, (((p : ℚ) + 1) / (p : ℚ))) < 2 := by
    have h1 : (((2 : ℚ) ^ m + 1) / (2 : ℚ) ^ m) * (4 / 3 : ℚ) ≤ (257 / 256 : ℚ) * (4 / 3 : ℚ) :=
      mul_le_mul_of_nonneg_right h2m_le (by norm_num)
    have h2 : (((2 : ℚ) ^ m + 1) / (2 : ℚ) ^ m) * (4 / 3 : ℚ) * (((r : ℚ) + 1) / (r : ℚ)) ≤
        (257 / 256 : ℚ) * (4 / 3 : ℚ) * (31 / 30 : ℚ) :=
      mul_le_mul h1 hr_le (by positivity) (by norm_num)
    calc (((2 : ℚ) ^ m + 1) / (2 : ℚ) ^ m) * (4 / 3 : ℚ) *
            (((r : ℚ) + 1) / (r : ℚ)) * (∏ p ∈ T, (((p : ℚ) + 1) / (p : ℚ)))
        ≤ ((257 / 256 : ℚ) * (4 / 3 : ℚ) * (31 / 30 : ℚ)) *
            ((4 / 3 : ℚ) * (16 / 15) * (64 / 63) * (3072 / 3071)) :=
          mul_le_mul h2 hT_prod_le hT_nn (by norm_num)
      _ < 2 := by norm_num
  linarith

end OMA.Proof_Erdos1052_Up97797_H2

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H1_R1_H2_R1.H2 :=
  OMA.Proof_Erdos1052_Up97797_H2.solution_aux
