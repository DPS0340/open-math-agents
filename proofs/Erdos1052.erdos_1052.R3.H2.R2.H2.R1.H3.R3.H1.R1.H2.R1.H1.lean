import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H1_R1_H2_R1

/-!
# Proof of Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R3.H1.R1.H2.R1.H1

For a unitary perfect number `n = 2 ^ m * s` with `s` odd and squarefree and `m` odd (`¬ 2 ∣ m`),
suppose `m ≥ 3`. From `(2 ^ m + 1) * ∏_{p ∈ s.primeFactors} (p + 1) = 2 ^ (m + 1) * s`:
1. Since `m` is odd, `3 ∣ 2 ^ m + 1`. If `m = 3`, `9 ∣ 2 ^ 3 + 1 ∣ s`, contradicting `Squarefree s`.
   Hence `m ≥ 5`, `3 ∣ s`, and `3 ∤ p + 1` for every `p ∈ s.primeFactors`, so every `p ∈ T := s.primeFactors.erase 3`
   satisfies `p ≡ 1 (mod 3)`.
2. For each `p ∈ T`, either `p + 1` is a power of `2` (so `p = 2 ^ k - 1` is an odd-exponent Mersenne prime,
   since `p + 1 ≡ 2 (mod 3)` forces `k` odd) or `p + 1` has an odd prime divisor `q ∈ T` (`q < p`, `2 * q - 1 ≤ p`).
3. Because `s` is squarefree, each `q ∈ T` divides `p + 1` for at most one `p ∈ T`, so choosing a parent
   `q ∣ p + 1` whenever `p + 1` has an odd prime factor partitions `T` into vertex-disjoint chains
   rooted at distinct Mersenne primes `q₀ = 2 ^ k - 1` (`k ≥ 3` odd).
4. Each chain from `q₀` satisfies `∏_{p ∈ chain} (p + 1) / p ≤ (q₀ + 1) / (q₀ - 1) = 2 ^ (k - 1) / (2 ^ (k - 1) - 1)`.
   Since `k = 9` (`511 = 7 * 73`) and `k = 11` (`2047 = 23 * 89`) are composite, the product over all
   Mersenne roots is at most `(4/3) * (16/15) * (64/63) * (3072/3071)`, giving
   `2 = ((2 ^ m + 1) / 2 ^ m) * (4 / 3) * ∏_{p ∈ T} (p + 1) / p ≤ (33/32) * (4/3) * (4/3) * (16/15) * (64/63) * (3072/3071) < 2`,
   contradiction.
-/

namespace OMA.Proof_Erdos1052_Up97797_H1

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

/-- Any finite set `T` of integers `≥ 3` equipped with a partial parent map `par` such that
`par p ∈ T`, `2 * par p - 1 ≤ p`, and `par` is injective on non-roots has
`∏ p ∈ T, (p + 1) / p ≤ ∏ r ∈ roots, (r + 1) / (r - 1)`. -/
private lemma forest_chain_prod_le (T : Finset ℕ) (isRoot : ℕ → Prop) (par : ℕ → ℕ)
    (hT3 : ∀ p ∈ T, 3 ≤ p)
    (hpar_mem : ∀ p ∈ T, ¬ isRoot p → par p ∈ T ∧ 2 * par p - 1 ≤ p)
    (hpar_inj : ∀ p₁ ∈ T, ∀ p₂ ∈ T, ¬ isRoot p₁ → ¬ isRoot p₂ → par p₁ = par p₂ → p₁ = p₂) :
    ∏ p ∈ T, (((p : ℚ) + 1) / (p : ℚ)) ≤
      ∏ r ∈ T.filter isRoot, (((r : ℚ) + 1) / ((r : ℚ) - 1)) := by
  -- Strong induction on T.card: prove the stronger bound replacing leaves by (p+1)/(p-1)
  suffices hstrong : ∀ (S : Finset ℕ), S ⊆ T →
      (∀ p ∈ S, ¬ isRoot p → par p ∈ S) →
      ∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ)) ≤
        ∏ r ∈ S.filter isRoot, (((r : ℚ) + 1) / ((r : ℚ) - 1)) by
    exact hstrong T Subset.rfl fun p hp hnr => (hpar_mem p hp hnr).1
  -- Stronger invariant by induction on S.card: maintain a map `val` on sinks of S,
  -- or simpler: induct on S.card removing a MAXIMAL element `p` of `S` (no child in `S`)!
  -- Wait: if we peel a root `r` AND its entire chain `C(r)` at once, `S \ C(r)` is STILL closed under `par`!
  -- Let's prove the single-chain bound first, then induct on `S.card` by peeling `max' S`...
  -- Wait: peeling `max' S` changes the weight of `par (max' S)` from `(q+1)/q` to `(q+1)/(q-1)`!
  -- That gives an even simpler invariant: for ANY `S ⊆ T` closed under `par` and ANY `w : ℕ → ℚ`
  -- with `w p = (p+1)/p` if `p` has a child in `S` and `w p ≤ (p+1)/(p-1)` if `p` has NO child in `S`!
  have hgen : ∀ (n : ℕ) (S : Finset ℕ), S.card = n → S ⊆ T →
      (∀ p ∈ S, ¬ isRoot p → par p ∈ S) →
      ∏ p ∈ S, (if ∃ c ∈ S, ¬ isRoot c ∧ par c = p then ((p : ℚ) + 1) / (p : ℚ)
                else ((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
        ∏ r ∈ S.filter isRoot, (((r : ℚ) + 1) / ((r : ℚ) - 1)) := by
    intro n
    induction n with
    | zero =>
      intro S hSc _ _
      rw [Finset.card_eq_zero.mp hSc]
      simp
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
      · -- m is a root with no children: factors out cleanly from both sides!
        have hfilt : S.filter isRoot = insert m (S'.filter isRoot) := by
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
      · -- m is NOT a root: let q = par m ∈ S'; absorb m into q!
        let q := par m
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
  intro S hST hclosed
  have h1 : ∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ)) ≤
      ∏ p ∈ S, (if ∃ c ∈ S, ¬ isRoot c ∧ par c = p then ((p : ℚ) + 1) / (p : ℚ)
                else ((p : ℚ) + 1) / ((p : ℚ) - 1)) := by
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
    · have hp3 : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hT3 p (hST hp)
      exact div_nonneg (by linarith) (by linarith)
    · have hp3 : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hT3 p (hST hp)
      split_ifs
      · exact le_rfl
      · exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  exact h1.trans (hgen S.card S rfl hST hclosed)

private lemma two_pow_mod3_odd (k : ℕ) : 2 ^ (2 * k + 1) % 3 = 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, pow_add, Nat.mul_mod, ih]
    decide

private lemma two_pow_mod3_even (k : ℕ) : 2 ^ (2 * k) % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, Nat.mul_mod, ih]
    decide

theorem solution_aux :
    OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H1_R1_H2_R1.H1 := by
  intro n hn hsq hodd_m
  by_contra hgt1
  push Not at hgt1
  let m := n.factorization 2
  have hm_ge3 : 3 ≤ m := by
    have : m % 2 = 1 := by omega
    dsimp [m] at *; omega
  have hn_pos : 0 < n := hn.2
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
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, (dvd_pow_self 2 (by omega)).trans h2m_dvd, hn_pos.ne'⟩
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
  have hfac_s : ∀ p ∈ s.primeFactors, n.factorization p = 1 := by
    intro p hp
    rcases Nat.mem_primeFactors.mp hp with ⟨hpr, hps, _⟩
    have hp2 : p ≠ 2 := fun h => hs_odd (h ▸ hps)
    have hns : n.factorization p = s.factorization p := by
      rw [← hn_eq, Nat.factorization_mul (pow_pos (by decide) m).ne' hs_pos.ne',
        Finsupp.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hp2, zero_add]
    have hpos : 1 ≤ s.factorization p := hpr.factorization_pos_of_dvd hs_pos.ne' hps
    have hle1 : s.factorization p ≤ 1 := by
      by_contra hgt
      have hp2dvd : p ^ 2 ∣ s := (hpr.pow_dvd_iff_le_factorization hs_pos.ne').mpr (by omega)
      have hunit : IsUnit p := hsq p (by simpa [sq] using hp2dvd)
      exact hpr.ne_one (Nat.isUnit_iff.mp hunit)
    omega
  -- Fundamental identity: (2^m + 1) * ∏_{p ∈ s.primeFactors} (p + 1) = 2^(m + 1) * s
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
  -- Step 1: 3 ∣ 2^m + 1, hence 3 ∣ s, and 3 ∤ p + 1 for all p ∈ s.primeFactors
  have h3_dvd_2m1 : 3 ∣ 2 ^ m + 1 := by
    have hm_odd : m = 2 * (m / 2) + 1 := by omega
    have hmod : 2 ^ m % 3 = 2 := by rw [hm_odd, two_pow_mod3_odd]
    omega
  have hm_ge5 : 5 ≤ m := by
    by_contra hlt5
    have hm3 : m = 3 := by omega
    have h9 : 9 ∣ 2 ^ m + 1 := by rw [hm3]; decide
    have h9_rhs : 9 ∣ 2 ^ (m + 1) * s := hfund ▸ dvd_mul_of_dvd_left h9 _
    have hcop : Nat.Coprime 9 (2 ^ (m + 1)) := by
      have : Nat.Coprime 9 2 := by decide
      exact this.pow_right (m + 1)
    have h9s : 9 ∣ s := hcop.dvd_of_dvd_mul_left h9_rhs
    exact absurd (Nat.isUnit_iff.mp (hsq 3 (by simpa [sq] using h9s))) (by decide)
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
  have hs_val_le1 : ∀ q : ℕ, q.Prime → s.factorization q ≤ 1 := by
    intro q hq
    by_contra hgt
    have hq2 : q ^ 2 ∣ s := (hq.pow_dvd_iff_le_factorization hs_pos.ne').mpr (by omega)
    exact hq.ne_one (Nat.isUnit_iff.mp (hsq q (by simpa [sq] using hq2)))
  have h3_val := hval_eq 3 Nat.prime_three (by decide)
  have h3_2m1_pos : 1 ≤ (2 ^ m + 1).factorization 3 :=
    Nat.prime_three.factorization_pos_of_dvd (by positivity) h3_dvd_2m1
  have h3_s_le1 : s.factorization 3 ≤ 1 := hs_val_le1 3 Nat.prime_three
  have h3_mem_s : 3 ∈ s.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_three, ?_, hs_pos.ne'⟩
    exact Nat.dvd_of_factorization_pos (by omega)
  have h3_ndvd_p1 : ∀ p ∈ s.primeFactors, ¬ 3 ∣ p + 1 := by
    intro p hp h3p
    have hpos : 1 ≤ (p + 1).factorization 3 :=
      Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p) h3p
    have hle : (p + 1).factorization 3 ≤ ∑ r ∈ s.primeFactors, (r + 1).factorization 3 :=
      Finset.single_le_sum (f := fun r => (r + 1).factorization 3) (fun _ _ => Nat.zero_le _) hp
    omega
  -- Step 2: Set T = s.primeFactors.erase 3; every p ∈ T has p % 3 = 1 and p ≥ 7
  let T := s.primeFactors.erase 3
  have hT_prop : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p % 3 = 1 ∧ 7 ≤ p := by
    intro p hpT
    rcases mem_erase.mp hpT with ⟨hp3, hps⟩
    have hpr := Nat.prime_of_mem_primeFactors hps
    have hp2 : p ≠ 2 := fun h => hs_odd (h ▸ Nat.dvd_of_mem_primeFactors hps)
    have h3nd : ¬ 3 ∣ p + 1 := h3_ndvd_p1 p hps
    have h3np : ¬ 3 ∣ p := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp h).symm
    have hmod3 : p % 3 = 1 := by omega
    have hge7 : 7 ≤ p := by
      by_contra hlt
      have : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by have := hpr.two_le; omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exact hp2 rfl
      · exact hp3 rfl
      · exact absurd hpr (by decide)
      · omega
      · exact absurd hpr (by decide)
    exact ⟨hpr, hp2, hmod3, hge7⟩
  -- Step 3: Classify roots (p + 1 is a power of 2) vs non-roots (some q ∈ T divides p + 1)
  let isRoot (p : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ∣ p + 1
  let par (p : ℕ) : ℕ := ((p + 1) / 2 ^ (p + 1).factorization 2).minFac
  have hpar_mem : ∀ p ∈ T, ¬ isRoot p → par p ∈ T ∧ 2 * par p - 1 ≤ p := by
    intro p hpT hnr
    have hp_spec := hT_prop p hpT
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
    have hq_ne3 : par p ≠ 3 := fun h => h3_ndvd_p1 p (mem_of_mem_erase hpT) (h ▸ hq_dvd_p1)
    have hq_val_pos : 1 ≤ (p + 1).factorization (par p) :=
      hq_pr.factorization_pos_of_dvd (Nat.succ_ne_zero p) hq_dvd_p1
    have hq_sum := hval_eq (par p) hq_pr hq_ne2
    have hq_s_pos : 1 ≤ s.factorization (par p) := by
      have hle : (p + 1).factorization (par p) ≤ ∑ r ∈ s.primeFactors, (r + 1).factorization (par p) :=
        Finset.single_le_sum (f := fun r => (r + 1).factorization (par p)) (fun _ _ => Nat.zero_le _)
          (mem_of_mem_erase hpT)
      omega
    have hq_mem_T : par p ∈ T :=
      mem_erase.mpr ⟨hq_ne3, Nat.mem_primeFactors.mpr ⟨hq_pr, Nat.dvd_of_factorization_pos (by omega), hs_pos.ne'⟩⟩
    have h2q_dvd : 2 * par p ∣ p + 1 := by
      have h2p : 2 ∣ p + 1 := by
        have : p % 2 = 1 := by
          rcases hp_spec.1.eq_two_or_odd with h2 | hodd
          · exact (hp_spec.2.1 h2).elim
          · exact hodd
        omega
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
      rcases hx with rfl | rfl <;> exact mem_of_mem_erase ‹_›
    have hsum2 : (p₁ + 1).factorization q + (p₂ + 1).factorization q ≤
        ∑ r ∈ s.primeFactors, (r + 1).factorization q := by
      calc (p₁ + 1).factorization q + (p₂ + 1).factorization q
          = ∑ r ∈ ({p₁, p₂} : Finset ℕ), (r + 1).factorization q := (Finset.sum_pair (f := fun r => (r + 1).factorization q) hne).symm
        _ ≤ ∑ r ∈ s.primeFactors, (r + 1).factorization q := Finset.sum_le_sum_of_subset hsub
    have hq_sum := hval_eq q hq_spec.1 hq_spec.2.1
    have hq_le1 := hs_val_le1 q hq_spec.1
    omega
  -- Step 4: Every root r ∈ T.filter isRoot is a Mersenne prime 2^(2j + 1) - 1 with j ≥ 1, j ∉ {4, 5}
  let R := T.filter isRoot
  have hR_mers : ∀ r ∈ R, ∃ j : ℕ, 1 ≤ j ∧ j ≠ 4 ∧ j ≠ 5 ∧ r + 1 = 2 ^ (2 * j + 1) := by
    intro r hrR
    rcases mem_filter.mp hrR with ⟨hrT, hrRoot⟩
    have hr_spec := hT_prop r hrT
    let k := (r + 1).factorization 2
    have hr1_eq : r + 1 = 2 ^ k := by
      let u := (r + 1) / 2 ^ k
      have hmul : 2 ^ k * u = r + 1 := Nat.mul_div_cancel' (Nat.ordProj_dvd (r + 1) 2)
      have hu1 : u = 1 := by
        by_contra hne1
        have hq := Nat.minFac_prime hne1
        have hqu : u.minFac ∣ u := Nat.minFac_dvd u
        have hqr : u.minFac ∣ r + 1 := hqu.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd (r + 1) 2))
        have hq2 : u.minFac ≠ 2 := by
          intro h2
          have h2u : 2 ∣ u := h2 ▸ hqu
          have hu_pos : 0 < u := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (r + 1) 2)) (by positivity)
          have hfac : k = k + u.factorization 2 := by
            dsimp [k]; conv_lhs => rw [← hmul]
            rw [Nat.factorization_mul (by positivity) hu_pos.ne', Finsupp.add_apply,
              Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
          have := Nat.prime_two.factorization_pos_of_dvd hu_pos.ne' h2u
          omega
        exact hrRoot u.minFac hq hq2 hqr
      rw [hu1, mul_one] at hmul
      exact hmul.symm
    have hk_odd : k % 2 = 1 := by
      by_contra hev
      have h2k : k = 2 * (k / 2) := by omega
      have hmod : (r + 1) % 3 = 1 := by rw [hr1_eq, h2k, two_pow_mod3_even]
      omega
    have hk_ge3 : 3 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      rw [hk1] at hr1_eq
      omega
    refine ⟨k / 2, by omega, ?_, ?_, by rw [hr1_eq]; congr 1; omega⟩
    · intro h4
      have hk9 : k = 9 := by omega
      have hr511 : r = 511 := by rw [hk9] at hr1_eq; omega
      have h7 : 7 ∣ r := by rw [hr511]; decide
      rcases (Nat.dvd_prime hr_spec.1).mp h7 with h | h <;> omega
    · intro h5
      have hk11 : k = 11 := by omega
      have hr2047 : r = 2047 := by rw [hk11] at hr1_eq; omega
      have h23 : 23 ∣ r := by rw [hr2047]; decide
      rcases (Nat.dvd_prime hr_spec.1).mp h23 with h | h <;> omega
  -- Step 5: Bound ∏ r ∈ R, (r + 1) / (r - 1) ≤ (4/3) * (16/15) * (64/63) * (3072/3071)
  have hR_prod_le : ∏ r ∈ R, (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤
      (4 / 3 : ℚ) * (16 / 15) * (64 / 63) * (3072 / 3071) := by
    let idx (r : ℕ) : ℕ := (r + 1).factorization 2 / 2
    have hidx_eq : ∀ r ∈ R, 1 ≤ idx r ∧ idx r ≠ 4 ∧ idx r ≠ 5 ∧
        ((r : ℚ) + 1) / ((r : ℚ) - 1) = (4 : ℚ) ^ (idx r) / ((4 : ℚ) ^ (idx r) - 1) := by
      intro r hrR
      obtain ⟨j, hj1, hj4, hj5, hr_eq⟩ := hR_mers r hrR
      have hfac2 : (r + 1).factorization 2 = 2 * j + 1 := by
        rw [hr_eq, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
      have hidx_j : idx r = j := by dsimp [idx]; rw [hfac2]; omega
      rw [hidx_j]
      refine ⟨hj1, hj4, hj5, ?_⟩
      have h4j : (r : ℚ) + 1 = 2 * (4 : ℚ) ^ j := by
        have hnat : r + 1 = 2 * 4 ^ j := by
          rw [hr_eq, pow_succ', pow_mul]; norm_num
        have hQ : ((r + 1 : ℕ) : ℚ) = ((2 * 4 ^ j : ℕ) : ℚ) := by exact_mod_cast hnat
        push_cast at hQ; exact hQ
      have h4ge : (4 : ℚ) ≤ (4 : ℚ) ^ j := by
        calc (4 : ℚ) = (4 : ℚ) ^ 1 := (pow_one 4).symm
          _ ≤ (4 : ℚ) ^ j := pow_le_pow_right₀ (by norm_num) hj1
      have hr1 : (r : ℚ) - 1 = 2 * ((4 : ℚ) ^ j - 1) := by linarith
      rw [h4j, hr1]
      field_simp [show (4 : ℚ) ^ j - 1 ≠ 0 by linarith]
    have hidx_inj : Set.InjOn idx (R : Set ℕ) := by
      intro r₁ h1 r₂ h2 heq
      obtain ⟨j₁, _, _, _, he1⟩ := hR_mers r₁ h1
      obtain ⟨j₂, _, _, _, he2⟩ := hR_mers r₂ h2
      have hf1 : idx r₁ = j₁ := by
        dsimp [idx]; rw [he1, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]; omega
      have hf2 : idx r₂ = j₂ := by
        dsimp [idx]; rw [he2, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]; omega
      have hj : j₁ = j₂ := hf1.symm.trans (heq.trans hf2)
      rw [hj] at he1
      omega
    let J := R.image idx
    have hprod_J : ∏ r ∈ R, (((r : ℚ) + 1) / ((r : ℚ) - 1)) =
        ∏ j ∈ J, ((4 : ℚ) ^ j / ((4 : ℚ) ^ j - 1)) := by
      rw [Finset.prod_image hidx_inj]
      exact Finset.prod_congr rfl fun r hr => (hidx_eq r hr).2.2.2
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
      rcases mem_image.mp hjJ with ⟨r, hrR, rfl⟩
      obtain ⟨h1, h4, h5, _⟩ := hidx_eq r hrR
      simp only [mem_insert, mem_singleton]
      omega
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
    have hJlo_nn : (0 : ℚ) ≤ ∏ j ∈ J_lo, ((4 : ℚ) ^ j / ((4 : ℚ) ^ j - 1)) :=
      Finset.prod_nonneg fun j hj => by
        have := hJlo_sub hj; simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl | rfl <;> norm_num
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
  -- Step 6: Contradiction with fundamental product identity = 2
  have hs_prod_eq : ∏ p ∈ s.primeFactors, p = s := by
    have h := Nat.prod_factorization_pow_eq_self hs_pos.ne'
    have h1 : ∏ p ∈ s.primeFactors, p ^ s.factorization p = ∏ p ∈ s.primeFactors, p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpos := hpr.factorization_pos_of_dvd hs_pos.ne' (Nat.dvd_of_mem_primeFactors hp)
      have hle1 := hs_val_le1 p hpr
      rw [show s.factorization p = 1 by omega, pow_one]
    exact h1.symm.trans h
  have hprod_2 : (((2 : ℚ) ^ m + 1) / (2 : ℚ) ^ m) * (4 / 3 : ℚ) *
      (∏ p ∈ T, (((p : ℚ) + 1) / (p : ℚ))) = 2 := by
    have hfundQ : (((2 : ℚ) ^ m + 1) * ∏ p ∈ s.primeFactors, ((p : ℚ) + 1)) =
        2 * (2 : ℚ) ^ m * (s : ℚ) := by
      have hQ : (((2 ^ m + 1) * ∏ p ∈ s.primeFactors, (p + 1) : ℕ) : ℚ) =
          ((2 ^ (m + 1) * s : ℕ) : ℚ) := by exact_mod_cast hfund
      push_cast at hQ
      rw [pow_succ'] at hQ
      linarith
    have hsQ : (∏ p ∈ s.primeFactors, (p : ℚ)) = (s : ℚ) := by
      rw [← Nat.cast_prod, hs_prod_eq]
    have hs_posQ : (0 : ℚ) < (s : ℚ) := Nat.cast_pos.mpr hs_pos
    have hsplit_num : ∏ p ∈ s.primeFactors, ((p : ℚ) + 1) =
        4 * ∏ p ∈ T, ((p : ℚ) + 1) := by
      dsimp only [T]
      rw [← Finset.mul_prod_erase _ _ h3_mem_s]; norm_num
    have hsplit_den : ∏ p ∈ s.primeFactors, (p : ℚ) =
        3 * ∏ p ∈ T, (p : ℚ) := by
      dsimp only [T]
      rw [← Finset.mul_prod_erase _ _ h3_mem_s]; norm_num
    have hT_den_ne : (∏ p ∈ T, (p : ℚ)) ≠ 0 :=
      (Finset.prod_pos fun p hp => Nat.cast_pos.mpr (hT_prop p hp).1.pos).ne'
    rw [Finset.prod_div_distrib]
    have h3T : 3 * (∏ p ∈ T, (p : ℚ)) = (s : ℚ) := hsplit_den.symm.trans hsQ
    rw [hsplit_num, ← h3T] at hfundQ
    field_simp [show (2 : ℚ) ^ m ≠ 0 by positivity, hT_den_ne]
    linear_combination hfundQ
  have h2m_le : ((2 : ℚ) ^ m + 1) / (2 : ℚ) ^ m ≤ 33 / 32 := by
    have h32 : (32 : ℚ) ≤ (2 : ℚ) ^ m := by
      calc (32 : ℚ) = (2 : ℚ) ^ 5 := by norm_num
        _ ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm_ge5
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℚ) < 32)]
    linarith
  have hT_prod_le : ∏ p ∈ T, (((p : ℚ) + 1) / (p : ℚ)) ≤
      (4 / 3 : ℚ) * (16 / 15) * (64 / 63) * (3072 / 3071) :=
    (forest_chain_prod_le T isRoot par (fun p hp => by have := (hT_prop p hp).2.2.2; omega)
      hpar_mem hpar_inj).trans hR_prod_le
  have hT_nn : (0 : ℚ) ≤ ∏ p ∈ T, (((p : ℚ) + 1) / (p : ℚ)) :=
    Finset.prod_nonneg fun p hp => by
      have : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr (hT_prop p hp).1.pos
      positivity
  have hprod_lt2 : (((2 : ℚ) ^ m + 1) / (2 : ℚ) ^ m) * (4 / 3 : ℚ) *
      (∏ p ∈ T, (((p : ℚ) + 1) / (p : ℚ))) < 2 := by
    calc (((2 : ℚ) ^ m + 1) / (2 : ℚ) ^ m) * (4 / 3 : ℚ) *
            (∏ p ∈ T, (((p : ℚ) + 1) / (p : ℚ)))
        ≤ (33 / 32 : ℚ) * (4 / 3 : ℚ) * ((4 / 3 : ℚ) * (16 / 15) * (64 / 63) * (3072 / 3071)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right h2m_le (by norm_num)) hT_prod_le hT_nn (by norm_num)
      _ < 2 := by norm_num
  linarith

end OMA.Proof_Erdos1052_Up97797_H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H1_R1_H2_R1.H1 :=
  OMA.Proof_Erdos1052_Up97797_H1.solution_aux
