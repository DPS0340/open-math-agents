import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1

/-!
Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.
For k in {3, 4}, every solution of `(2^p+1) * ∏ (r+1) = 2^(p-3k) * 9^k * ∏ r`
over primes `r > 3` avoiding `{7, 17, 67, 83, 331, 661}` satisfies `5 ∈ T`.
Uses `master_gen` with sharpened path weights on `11, 23, 47`, `mersenne_bound` starting at `31`,
and the 3-adic valuation ledger `∑ v_3(r+1) ≤ 2k - 1` on `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R1.H2.R1.H2.R1`.
Credit: @adammcarter (`master_gen`, `mersenne_bound`, `facts`) and @Katsurado.
-/

namespace OMA.E1052_K34_Five

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open Finset

private lemma ge_of_dvd11 {p : ℕ} (hp : p.Prime) (h : 11 ∣ p + 1) : 43 ≤ p := by
  by_contra hlt
  have h' : p = 10 ∨ p = 21 ∨ p = 32 := by omega
  rcases h' with rfl | rfl | rfl <;> norm_num at hp

private lemma ge_of_dvd23 {p : ℕ} (hp : p.Prime) (h : 23 ∣ p + 1) : 137 ≤ p := by
  by_contra hlt
  have h' : p = 22 ∨ p = 45 ∨ p = 68 ∨ p = 91 ∨ p = 114 := by omega
  rcases h' with rfl | rfl | rfl | rfl | rfl <;> norm_num at hp

private lemma ge_of_dvd47 {p : ℕ} (hp : p.Prime) (h : 47 ∣ p + 1) : 281 ≤ p := by
  by_contra hlt
  have h' : p = 46 ∨ p = 93 ∨ p = 140 ∨ p = 187 ∨ p = 234 := by omega
  rcases h' with rfl | rfl | rfl | rfl | rfl <;> norm_num at hp

private lemma sum_v3_le {p k : ℕ} {T S : Finset ℕ}
    (hodd : p % 2 = 1) (hq : ∀ q ∈ T, q.Prime ∧ 3 < q) (hST : S ⊆ T)
    (E : (2 ^ p + 1) * (∏ r ∈ T, (r + 1)) = 2 ^ (p - 3 * k) * 9 ^ k * (∏ r ∈ T, r)) :
    ∑ r ∈ S, (r + 1).factorization 3 ≤ 2 * k - 1 := by
  have hprod_ne : ∀ r ∈ T, r + 1 ≠ 0 := fun _ _ => by omega
  have h3_dvd_prod : 3 ^ (∑ r ∈ T, (r + 1).factorization 3) ∣ ∏ r ∈ T, (r + 1) := by
    have hf : (∏ r ∈ T, (r + 1)).factorization 3 = ∑ r ∈ T, (r + 1).factorization 3 := by
      rw [Nat.factorization_prod hprod_ne, Finsupp.finsetSum_apply]
    rw [← hf]
    exact Nat.ordProj_dvd _ 3
  have hd := mul_dvd_mul (three_dvd_two_pow_add_one hodd) h3_dvd_prod
  have hd' : 3 ^ ((∑ r ∈ T, (r + 1).factorization 3) + 1) ∣ 2 ^ (p - 3 * k) * 9 ^ k * (∏ r ∈ T, r) := by
    rw [← E, pow_succ, Nat.mul_comm (3 ^ _) 3]
    exact hd
  have hc : (3 ^ ((∑ r ∈ T, (r + 1).factorization 3) + 1)).Coprime (∏ q ∈ T, q) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.prod_right
    exact fun q h => (Nat.coprime_primes Nat.prime_three (hq q h).1).mpr (by have := (hq q h).2; omega)
  have c2 : (3 ^ ((∑ r ∈ T, (r + 1).factorization 3) + 1)).Coprime (2 ^ (p - 3 * k)) :=
    ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  have rd := c2.dvd_of_dvd_mul_left (hc.dvd_of_dvd_mul_right hd')
  rw [show (9 : ℕ) = 3 ^ 2 by decide, ← pow_mul] at rd
  have hT_le := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp rd
  have hS_le : ∑ r ∈ S, (r + 1).factorization 3 ≤ ∑ r ∈ T, (r + 1).factorization 3 :=
    Finset.sum_le_sum_of_subset hST
  omega

private lemma leaf_small_bound {q : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (h5 : q ≠ 5) (h7 : q ≠ 7) (h11 : q ≠ 11) (h17 : q ≠ 17) (h23 : q ≠ 23) (h47 : q ≠ 47)
    (h3 : 3 ∣ q + 1)
    (hleaf : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({3} : Finset ℕ)) :
    ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ (65 / 64 : ℚ) ^ (q + 1).factorization 3 := by
  by_cases h191 : 191 ≤ q
  · have hfv : 1 ≤ (q + 1).factorization 3 :=
      Nat.prime_three.factorization_pos_of_dvd (by omega) h3
    have h1 : ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ 65 / 64 :=
      (B_anti (by decide : 2 ≤ 191) h191).trans (by norm_num)
    have h2 : (65 / 64 : ℚ) ≤ (65 / 64 : ℚ) ^ (q + 1).factorization 3 := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 65 / 64) hfv
    exact h1.trans h2
  · have hlt : q < 191 := by omega
    have hcases : q = 53 ∨ q = 71 ∨ q = 107 := by
      have hqodd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
      obtain ⟨m, hqm⟩ : ∃ m, q = 6 * m + 5 := ⟨q / 6, by omega⟩
      have hm31 : m < 31 := by omega
      have hmem : m ∈ (Finset.range 31).filter (fun k => (6 * k + 5).Prime) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm31, hqm ▸ hq⟩
      have hset : (Finset.range 31).filter (fun k => (6 * k + 5).Prime) =
          ({0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 13, 14, 16, 17, 18, 21, 22, 24, 27, 28, 29} : Finset ℕ) := by
        decide +kernel
      rw [hset] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        subst hqm
      · exact absurd rfl h5
      · exact absurd rfl h11
      · exact absurd rfl h17
      · exact absurd rfl h23
      · exfalso; have := hleaf 5 (by norm_num) (by decide) (by decide); simp at this
      · exfalso; have := hleaf 7 (by norm_num) (by decide) (by decide); simp at this
      · exact absurd rfl h47
      · exact Or.inl rfl
      · exfalso; have := hleaf 5 (by norm_num) (by decide) (by decide); simp at this
      · exact Or.inr (Or.inl rfl)
      · exfalso; have := hleaf 7 (by norm_num) (by decide) (by decide); simp at this
      · exfalso; have := hleaf 5 (by norm_num) (by decide) (by decide); simp at this
      · exfalso; have := hleaf 17 (by norm_num) (by decide) (by decide); simp at this
      · exact Or.inr (Or.inr rfl)
      · exfalso; have := hleaf 19 (by norm_num) (by decide) (by decide); simp at this
      · exfalso; have := hleaf 11 (by norm_num) (by decide) (by decide); simp at this
      · exfalso; have := hleaf 23 (by norm_num) (by decide) (by decide); simp at this
      · exfalso; have := hleaf 5 (by norm_num) (by decide) (by decide); simp at this
      · exfalso; have := hleaf 7 (by norm_num) (by decide) (by decide); simp at this
      · exfalso; have := hleaf 29 (by norm_num) (by decide) (by decide); simp at this
      · exfalso; have := hleaf 5 (by norm_num) (by decide) (by decide); simp at this
    rcases hcases with rfl | rfl | rfl
    · have hf : (54 : ℕ).factorization 3 = 3 := by
        have h1 : (54 : ℕ) = 2 * 3 ^ 3 := by decide
        rw [h1, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by decide), zero_add]
      rw [show (53 + 1 : ℕ) = 54 by rfl, hf]; norm_num
    · have hf : (72 : ℕ).factorization 3 = 2 := by
        have h1 : (72 : ℕ) = 8 * 3 ^ 2 := by decide
        rw [h1, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by decide), zero_add]
      rw [show (71 + 1 : ℕ) = 72 by rfl, hf]; norm_num
    · have hf : (108 : ℕ).factorization 3 = 3 := by
        have h1 : (108 : ℕ) = 4 * 3 ^ 3 := by decide
        rw [h1, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by decide), zero_add]
      rw [show (107 + 1 : ℕ) = 108 by rfl, hf]; norm_num

private theorem five_mem_of_k34 (p : ℕ) (hp : p.Prime) (h400 : 400 < p) (_ : p % 3 = 2)
    (k : ℕ) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ))
    (E : (2 ^ p + 1) * (∏ r ∈ T, (r + 1)) = 2 ^ (p - 3 * k) * 9 ^ k * (∏ r ∈ T, r)) :
    5 ∈ T := by
  classical
  by_contra h5nT
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have primes : ∀ q ∈ T, q.Prime ∧ q ≠ 2 := fun q h =>
    ⟨(hT q h).1, by have := (hT q h).2.1; omega⟩
  have exc : ∀ c : ℕ, c.Prime → c ∣ 9 ^ k → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    rw [show (9 : ℕ) = 3 ^ 2 by decide, ← pow_mul] at hd
    exact prime_dvd_prime_pow Nat.prime_three c hc hd
  have E' : (2 ^ p + 1) * 2 ^ (3 * k + 1) * (∏ r ∈ T, (r + 1)) = 2 ^ (p + 1) * 9 ^ k * (∏ r ∈ T, r) := by
    calc _ = 2 ^ (3 * k + 1) * ((2 ^ p + 1) * (∏ r ∈ T, (r + 1))) := by ring
      _ = _ := by
        rw [E, ← Nat.mul_assoc, ← Nat.mul_assoc, ← pow_add]
        congr 3
        omega
  let β : ℕ → ℚ := fun r =>
    if r = 11 then 8 / 7
    else if r = 23 then 18 / 17
    else if r = 47 then 36 / 35
    else ((r : ℚ) + 1) / ((r : ℚ) - 1)
  have hB : ∀ r ∈ T, 1 + 1 / (r : ℚ) ≤ β r ∧ β r ≤ ((r : ℚ) + 1) / ((r : ℚ) - 1) := by
    intro r hr
    by_cases h11 : r = 11
    · subst h11; dsimp [β]; norm_num
    · by_cases h23 : r = 23
      · subst h23; dsimp [β]; norm_num
      · by_cases h47 : r = 47
        · subst h47; dsimp [β]; norm_num
        · dsimp [β]; simp only [if_neg h11, if_neg h23, if_neg h47]
          exact ⟨one_add_le_B (hT r hr).1.two_le, le_rfl⟩
  have hstep : ∀ q ∈ T, ∀ c ∈ T, c ∣ q + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({3} : Finset ℕ) → c' ∣ q + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β q ≤ β c := by
    intro q hq c hc hdvd _ hne
    have hqB : β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := (hB q hq).2
    have h1c : (0 : ℚ) ≤ 1 + 1 / (c : ℚ) := by positivity
    by_cases h11 : c = 11
    · subst h11
      have h43 : 43 ≤ q := ge_of_dvd11 (hT q hq).1 hdvd
      have hqb : β q ≤ (44 / 42 : ℚ) := (hqB.trans (B_anti (by decide : 2 ≤ 43) h43)).trans (by norm_num)
      conv_rhs => dsimp [β]
      norm_num; nlinarith
    · by_cases h23 : c = 23
      · subst h23
        have h137 : 137 ≤ q := ge_of_dvd23 (hT q hq).1 hdvd
        have hqb : β q ≤ (138 / 136 : ℚ) := (hqB.trans (B_anti (by decide : 2 ≤ 137) h137)).trans (by norm_num)
        conv_rhs => dsimp [β]
        norm_num; nlinarith
      · by_cases h47 : c = 47
        · subst h47
          have h281 : 281 ≤ q := ge_of_dvd47 (hT q hq).1 hdvd
          have hqb : β q ≤ (282 / 280 : ℚ) := (hqB.trans (B_anti (by decide : 2 ≤ 281) h281)).trans (by norm_num)
          conv_rhs => dsimp [β]
          norm_num; nlinarith
        · exfalso
          exact hne (by dsimp [β]; simp only [if_neg h11, if_neg h23, if_neg h47])
  obtain ⟨L, hLT, leaf, abundance⟩ := master_gen primes exc (by positivity) E' β hB hstep
  have hβ0 : ∀ r ∈ T, 0 ≤ β r := by
    intro r hr
    exact le_trans (by positivity : (0 : ℚ) ≤ 1 + 1 / (r : ℚ)) (hB r hr).1
  let M := L.filter (fun r => ¬ 3 ∣ r + 1)
  let S := L.filter (fun r => 3 ∣ r + 1)
  have mers : ∀ q ∈ M, ∃ j, q + 1 = 2 ^ j := by
    intro q hq
    apply two_pow_of_no_odd_prime
    intro c hc h2 hd
    have h3 := leaf q (mem_filter.mp hq).1 c hc h2 hd
    exact (mem_filter.mp hq).2 ((mem_singleton.mp h3) ▸ hd)
  have hM31 : ∀ q ∈ M, 31 ≤ q := by
    intro q hq
    by_contra! hlt
    obtain ⟨j, hj⟩ := mers q hq
    have hqt := hT q (hLT (mem_filter.mp hq).1)
    have hh := mersenne_small hqt.1 hj (by omega)
    have h7 : q ≠ 7 := fun he => hqt.2.2 (he ▸ (by decide : 7 ∈ ({7, 17, 67, 83, 331, 661} : Finset ℕ)))
    omega
  have hM_prod : ∏ q ∈ M, β q ≤ (32 / 30 : ℚ) * (128 / 126) * (2048 / 2047) := by
    let βM : ℕ → ℚ := fun q => if q = 3 ∨ q = 7 then 1 else ((q : ℚ) + 1) / ((q : ℚ) - 1)
    have h1 : ∏ q ∈ M, β q ≤ ∏ q ∈ M, βM q := by
      refine Finset.prod_le_prod (fun q hq => hβ0 q (hLT (mem_filter.mp hq).1)) (fun q hq => ?_)
      have h31 := hM31 q hq
      have hne : ¬ (q = 3 ∨ q = 7) := by omega
      dsimp [βM]; rw [if_neg hne]
      exact (hB q (hLT (mem_filter.mp hq).1)).2
    have h2 : ∏ q ∈ M, βM q ≤ (βM 3 * βM 7 * βM 31 * βM 127) * (2048 / 2047) :=
      mersenne_bound βM M
        (fun q hq => (hT q (hLT (mem_filter.mp hq).1)).1) mers
        (fun q hq => by
          have h31 := hM31 q hq
          have hne : ¬ (q = 3 ∨ q = 7) := by omega
          dsimp [βM]; rw [if_neg hne]
          have hqQ : (31 : ℚ) ≤ q := by exact_mod_cast h31
          exact ⟨div_pos (by linarith) (by linarith), le_rfl⟩)
        (by dsimp [βM]; norm_num)
    have h3 : (βM 3 * βM 7 * βM 31 * βM 127) * (2048 / 2047) = (32 / 30 : ℚ) * (128 / 126) * (2048 / 2047) := by
      dsimp [βM]; norm_num
    linarith [h1.trans h2]
  let K3 : Finset ℕ := {11, 23, 47}
  let S_sm := S.filter (fun q => q ∈ K3)
  let S_bg := S.filter (fun q => q ∉ K3)
  have hS_sub : S ⊆ T := (filter_subset _ _).trans hLT
  have hsum_v3 : ∑ r ∈ S, (r + 1).factorization 3 ≤ 2 * k - 1 :=
    sum_v3_le hodd (fun q h => ⟨(hT q h).1, (hT q h).2.1⟩) hS_sub E
  have hS_split : ∑ r ∈ S_sm, (r + 1).factorization 3 + ∑ r ∈ S_bg, (r + 1).factorization 3 =
      ∑ r ∈ S, (r + 1).factorization 3 :=
    Finset.sum_filter_add_sum_filter_not S (fun q => q ∈ K3) (fun r => (r + 1).factorization 3)
  have hSm_v3 : S_sm.card ≤ ∑ r ∈ S_sm, (r + 1).factorization 3 := by
    calc S_sm.card = ∑ _r ∈ S_sm, 1 := by simp
      _ ≤ ∑ r ∈ S_sm, (r + 1).factorization 3 := Finset.sum_le_sum (fun r hr =>
          Nat.prime_three.factorization_pos_of_dvd (by omega) (mem_filter.mp (mem_filter.mp hr).1).2)
  have hSm_each : ∀ q ∈ S_sm, β q / (65 / 64 : ℚ) ^ (q + 1).factorization 3 ≤
      if q = 11 then (8 / 7) / (65 / 64) else if q = 23 then (18 / 17) / (65 / 64) else (36 / 35) / (65 / 64) := by
    intro q hq
    have hqK := (mem_filter.mp hq).2
    simp only [K3, mem_insert, mem_singleton] at hqK
    rcases hqK with rfl | rfl | rfl
    · have hf : (12 : ℕ).factorization 3 = 1 := by
        rw [show (12 : ℕ) = 4 * 3 ^ 1 by decide, Nat.factorization_mul (by decide) (by decide),
          Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by decide), zero_add]
      dsimp [β]; rw [hf]; norm_num
    · have hf : (24 : ℕ).factorization 3 = 1 := by
        rw [show (24 : ℕ) = 8 * 3 ^ 1 by decide, Nat.factorization_mul (by decide) (by decide),
          Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by decide), zero_add]
      dsimp [β]; rw [hf]; norm_num
    · have hf : (48 : ℕ).factorization 3 = 1 := by
        rw [show (48 : ℕ) = 16 * 3 ^ 1 by decide, Nat.factorization_mul (by decide) (by decide),
          Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by decide), zero_add]
      dsimp [β]; rw [hf]; norm_num
  -- Bound prod (β q / (65/64)^v3(q+1)) over q in S directly!
  have hS_ratio : ∏ q ∈ S, (β q / (65 / 64 : ℚ) ^ (q + 1).factorization 3) ≤
      ((8 / 7 : ℚ) / (65 / 64)) * ((18 / 17 : ℚ) / (65 / 64)) * ((36 / 35 : ℚ) / (65 / 64)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun q => q ∈ K3)]
    have hbg1 : ∏ q ∈ S_bg, (β q / (65 / 64 : ℚ) ^ (q + 1).factorization 3) ≤ 1 := by
      refine Finset.prod_le_one (fun q hq => by
        exact div_nonneg (hβ0 q (hS_sub (mem_filter.mp hq).1)) (by positivity)) (fun q hq => ?_)
      have hqS := (mem_filter.mp hq).1
      have hqL := (mem_filter.mp hqS).1
      have hq3d := (mem_filter.mp hqS).2
      have hqT := hT q (hS_sub hqS)
      have hqNK := (mem_filter.mp hq).2
      have hq11 : q ≠ 11 := fun h => hqNK (h ▸ (by decide : 11 ∈ K3))
      have hq23 : q ≠ 23 := fun h => hqNK (h ▸ (by decide : 23 ∈ K3))
      have hq47 : q ≠ 47 := fun h => hqNK (h ▸ (by decide : 47 ∈ K3))
      have hq5 : q ≠ 5 := fun h => h5nT (h ▸ hS_sub hqS)
      have hq7 : q ≠ 7 := fun h => hqT.2.2 (h ▸ (by decide : 7 ∈ ({7, 17, 67, 83, 331, 661} : Finset ℕ)))
      have hq17 : q ≠ 17 := fun h => hqT.2.2 (h ▸ (by decide : 17 ∈ ({7, 17, 67, 83, 331, 661} : Finset ℕ)))
      have hβeq : β q = ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
        dsimp [β]; simp only [if_neg hq11, if_neg hq23, if_neg hq47]
      rw [hβeq, div_le_one (by positivity)]
      exact leaf_small_bound hqT.1 hqT.2.1 hq5 hq7 hq11 hq17 hq23 hq47 hq3d (leaf q hqL)
    have hsm_le : ∏ q ∈ S_sm, (β q / (65 / 64 : ℚ) ^ (q + 1).factorization 3) ≤
        ((8 / 7 : ℚ) / (65 / 64)) * ((18 / 17 : ℚ) / (65 / 64)) * ((36 / 35 : ℚ) / (65 / 64)) := by
      let g : ℕ → ℚ := fun q =>
        if q = 11 then (8 / 7 : ℚ) / (65 / 64)
        else if q = 23 then (18 / 17 : ℚ) / (65 / 64)
        else (36 / 35 : ℚ) / (65 / 64)
      have h1 : ∏ q ∈ S_sm, (β q / (65 / 64 : ℚ) ^ (q + 1).factorization 3) ≤ ∏ q ∈ S_sm, g q :=
        Finset.prod_le_prod (fun q hq => div_nonneg (hβ0 q (hS_sub (mem_filter.mp hq).1)) (by positivity)) hSm_each
      have hsubK : S_sm ⊆ K3 := fun q hq => (mem_filter.mp hq).2
      have hge1 : ∀ q ∈ K3, (1 : ℚ) ≤ g q := by
        intro q hq; simp only [K3, mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl | rfl <;> dsimp [g] <;> norm_num
      have h2 : ∏ q ∈ S_sm, g q ≤ ∏ q ∈ K3, g q := by
        rw [← Finset.prod_sdiff hsubK]
        have hrest : (1 : ℚ) ≤ ∏ q ∈ K3 \ S_sm, g q :=
          Finset.prod_induction g (fun x => (1 : ℚ) ≤ x)
            (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
            (fun q hq => hge1 q (mem_sdiff.mp hq).1)
        have h0 : (0 : ℚ) ≤ ∏ q ∈ S_sm, g q := Finset.prod_nonneg (fun q hq => by linarith [hge1 q (hsubK hq)])
        nlinarith
      have hK_val : ∏ q ∈ K3, g q = ((8 / 7 : ℚ) / (65 / 64)) * ((18 / 17 : ℚ) / (65 / 64)) * ((36 / 35 : ℚ) / (65 / 64)) := by
        dsimp [K3, g]; norm_num
      linarith
    have h0sm : (0 : ℚ) ≤ ∏ q ∈ S_sm, (β q / (65 / 64 : ℚ) ^ (q + 1).factorization 3) :=
      Finset.prod_nonneg (fun q hq => div_nonneg (hβ0 q (hS_sub (mem_filter.mp hq).1)) (by positivity))
    have h0bg : (0 : ℚ) ≤ ∏ q ∈ S_bg, (β q / (65 / 64 : ℚ) ^ (q + 1).factorization 3) :=
      Finset.prod_nonneg (fun q hq => div_nonneg (hβ0 q (hS_sub (mem_filter.mp hq).1)) (by positivity))
    calc _ ≤ (∏ q ∈ S_sm, (β q / (65 / 64 : ℚ) ^ (q + 1).factorization 3)) * 1 :=
          mul_le_mul_of_nonneg_left hbg1 h0sm
      _ = ∏ q ∈ S_sm, (β q / (65 / 64 : ℚ) ^ (q + 1).factorization 3) := mul_one _
      _ ≤ _ := hsm_le
  have hS_prod : ∏ q ∈ S, β q ≤
      (((8 / 7 : ℚ) / (65 / 64)) * ((18 / 17 : ℚ) / (65 / 64)) * ((36 / 35 : ℚ) / (65 / 64))) *
        (65 / 64 : ℚ) ^ (2 * k - 1) := by
    have hden_eq : ∏ q ∈ S, (65 / 64 : ℚ) ^ (q + 1).factorization 3 =
        (65 / 64 : ℚ) ^ (∑ q ∈ S, (q + 1).factorization 3) := by
      rw [Finset.prod_pow_eq_pow_sum]
    have hden_pos : (0 : ℚ) < (65 / 64 : ℚ) ^ (∑ q ∈ S, (q + 1).factorization 3) := by positivity
    have hdiv_eq : (∏ q ∈ S, β q) / (65 / 64 : ℚ) ^ (∑ q ∈ S, (q + 1).factorization 3) =
        ∏ q ∈ S, (β q / (65 / 64 : ℚ) ^ (q + 1).factorization 3) := by
      rw [← hden_eq, Finset.prod_div_distrib]
    have hmul : ∏ q ∈ S, β q ≤
        (((8 / 7 : ℚ) / (65 / 64)) * ((18 / 17 : ℚ) / (65 / 64)) * ((36 / 35 : ℚ) / (65 / 64))) *
          (65 / 64 : ℚ) ^ (∑ q ∈ S, (q + 1).factorization 3) := by
      rw [← div_le_iff₀ hden_pos, hdiv_eq]
      exact hS_ratio
    have hpow : (65 / 64 : ℚ) ^ (∑ q ∈ S, (q + 1).factorization 3) ≤ (65 / 64 : ℚ) ^ (2 * k - 1) :=
      pow_le_pow_right₀ (by norm_num) hsum_v3
    exact hmul.trans (mul_le_mul_of_nonneg_left hpow (by norm_num))
  have hL_prod : ∏ r ∈ L, β r ≤
      ((32 / 30 : ℚ) * (128 / 126) * (2048 / 2047)) *
      ((((8 / 7 : ℚ) / (65 / 64)) * ((18 / 17 : ℚ) / (65 / 64)) * ((36 / 35 : ℚ) / (65 / 64))) *
        (65 / 64 : ℚ) ^ (2 * k - 1)) := by
    rw [← prod_filter_mul_prod_filter_not L (fun r => 3 ∣ r + 1) β, mul_comm]
    exact mul_le_mul hM_prod hS_prod (prod_nonneg (fun q h => hβ0 q (hS_sub h))) (by norm_num)
  have den : (4096 : ℚ) ≤ 2 ^ p := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 12 ≤ p))
  have ratio : 1 + 1 / (2 : ℚ) ^ p ≤ 1 + 1 / 4096 := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 4096) den]
  push_cast at abundance
  have upper := mul_le_mul (mul_le_mul_of_nonneg_right ratio
    (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ (3 * k + 1) / 9 ^ k)) hL_prod
    (prod_nonneg (fun q h => hβ0 q (hLT h))) (by positivity)
  have lim := abundance.trans upper
  interval_cases k <;> norm_num at lim

end OMA.E1052_K34_Five

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 :=
  OMA.E1052_K34_Five.five_mem_of_k34
