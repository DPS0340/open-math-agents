import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1

namespace OMA.SmallThreeModPrimeLeaf

open Finset

private theorem leaf_product (T E : Finset ℕ) (sub : E ⊆ T)
    (large : ∀ r ∈ T, 1 < r)
    (child : ∀ i ∈ T \ E, ∃ r ∈ T, r ∣ i + 1)
    (uniq : ∀ r ∈ T, ∀ i ∈ T, ∀ j ∈ T, r ∣ i + 1 → r ∣ j + 1 → i = j)
    (grow : ∀ r ∈ T, ∀ i ∈ T, r ∣ i + 1 → 2 * r ≤ i + 1) :
    ∏ r ∈ T, (((r : ℚ) + 1) / r) ≤ ∏ r ∈ E, (((r : ℚ) + 1) / (r - 1)) := by
  classical
  let I := T \ E
  let u (r : ℕ) : ℚ := (r + 1) / r
  let v (r : ℕ) : ℚ := (r + 1) / (r - 1)
  let w (r : ℕ) : ℚ := r / (r - 1)
  choose! f hf using child
  have inj : Set.InjOn f (I : Set ℕ) := by
    intro i hi j hj he
    exact uniq _ (hf i hi).1 _ (mem_sdiff.mp hi).1 _ (mem_sdiff.mp hj).1
      (hf i hi).2 (he ▸ (hf j hj).2)
  have inc : I.image f ⊆ T := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hr
    exact (hf i hi).1
  have pos {r : ℕ} (hr : r ∈ T) : (1 : ℚ) < r := by exact_mod_cast large r hr
  have wone {r : ℕ} (hr : r ∈ T) : 1 ≤ w r := by
    have h := pos hr
    exact (le_div_iff₀ (by linarith : 0 < (r : ℚ) - 1)).mpr (by linarith)
  have bound (i : ℕ) (hi : i ∈ I) : v i ≤ w (f i) := by
    have h1 := pos (hf i hi).1
    have h2 := pos (mem_sdiff.mp hi).1
    have h3 : 2 * (f i : ℚ) ≤ (i : ℚ) + 1 := by
      exact_mod_cast grow _ (hf i hi).1 _ (mem_sdiff.mp hi).1 (hf i hi).2
    apply (div_le_div_iff₀ (by linarith : 0 < (i : ℚ) - 1)
      (by linarith : 0 < (f i : ℚ) - 1)).mpr
    nlinarith
  have paid : ∏ i ∈ I, v i ≤ ∏ r ∈ T, w r := calc
    _ ≤ ∏ i ∈ I, w (f i) := Finset.prod_le_prod (fun i hi => by
      have h := pos (mem_sdiff.mp hi).1; dsimp [v]; positivity) bound
    _ = ∏ r ∈ I.image f, w r := (Finset.prod_image inj).symm
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le inc
      (fun r hr => (wone (inc hr)).trans' zero_le_one) (fun r hr _ => wone hr)
  have eq : (∏ r ∈ T, w r) * (∏ r ∈ T, u r) = ∏ r ∈ T, v r := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun r hr => ?_)
    have h := pos hr
    dsimp [u, v, w]
    field_simp
  have hu : 0 ≤ ∏ r ∈ T, u r := by
    apply Finset.prod_nonneg; intro r hr; dsimp [u]; positivity
  have total := mul_le_mul_of_nonneg_right paid hu
  rw [eq] at total
  have split : (∏ r ∈ I, v r) * (∏ r ∈ E, v r) = ∏ r ∈ T, v r := Finset.prod_sdiff sub
  rw [← split] at total
  have vi : 0 < ∏ r ∈ I, v r := by
    apply Finset.prod_pos
    intro r hr
    have h := pos (mem_sdiff.mp hr).1
    dsimp [v]; positivity
  exact le_of_mul_le_mul_left total vi

private theorem pow2_tail_lb (N : ℕ) :
    (7 : ℚ) / 8 + 1 / (8 * (2 : ℚ) ^ N) ≤ ∏ m ∈ Finset.range N, (1 - 1 / ((2 : ℚ) ^ (m + 4))) := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ]
    have h2p : (1 : ℚ) ≤ (2 : ℚ) ^ n := one_le_pow₀ (by norm_num)
    have hpos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
    have hfac : (0 : ℚ) ≤ 1 - 1 / ((2 : ℚ) ^ (n + 4)) := by
      have : (1 : ℚ) ≤ (2 : ℚ) ^ (n + 4) := one_le_pow₀ (by norm_num)
      rw [sub_nonneg, div_le_one (by positivity)]
      exact this
    have hstep := mul_le_mul_of_nonneg_right ih hfac
    refine le_trans ?_ hstep
    set u : ℚ := 1 / (16 * (2 : ℚ) ^ n)
    have hu_pos : 0 < u := by positivity
    have hu_le : u ≤ 1 / 16 := by
      dsimp [u]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h1 : 1 / (8 * (2 : ℚ) ^ (n + 1)) = u := by
      dsimp [u]; rw [pow_succ]; ring
    have h2 : 1 / (8 * (2 : ℚ) ^ n) = 2 * u := by
      dsimp [u]; ring
    have h3 : 1 / ((2 : ℚ) ^ (n + 4)) = u := by
      dsimp [u]; rw [pow_add]; norm_num; ring
    rw [h1, h2, h3]
    nlinarith

private theorem pow2_tail_prod_le (N : ℕ) :
    ∏ m ∈ Finset.range N, (((2 : ℚ) ^ (m + 5)) / ((2 : ℚ) ^ (m + 5) - 2)) ≤ 8 / 7 := by
  have hlb := pow2_tail_lb N
  have hlb' : (7 : ℚ) / 8 < ∏ m ∈ Finset.range N, (1 - 1 / ((2 : ℚ) ^ (m + 4))) := by
    have : (0 : ℚ) < 1 / (8 * (2 : ℚ) ^ N) := by positivity
    linarith
  have hprod :
      (∏ m ∈ Finset.range N, (((2 : ℚ) ^ (m + 5)) / ((2 : ℚ) ^ (m + 5) - 2))) *
      (∏ m ∈ Finset.range N, (1 - 1 / ((2 : ℚ) ^ (m + 4)))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one (fun m _ => ?_)
    have h2m : (1 : ℚ) ≤ (2 : ℚ) ^ m := one_le_pow₀ (by norm_num)
    have hden2 : (2 : ℚ) ^ (m + 4) ≠ 0 := by positivity
    have hbig : (16 : ℚ) ≤ (2 : ℚ) ^ (m + 4) := by rw [pow_add]; norm_num; linarith
    have hden1 : (2 : ℚ) ^ (m + 4) - 1 ≠ 0 := by linarith
    rw [show (2 : ℚ) ^ (m + 5) = 2 * (2 : ℚ) ^ (m + 4) by rw [pow_succ]; ring]
    have hsimp : (2 * (2 : ℚ) ^ (m + 4)) / (2 * (2 : ℚ) ^ (m + 4) - 2) =
        (2 : ℚ) ^ (m + 4) / ((2 : ℚ) ^ (m + 4) - 1) := by
      rw [div_eq_div_iff (by linarith) hden1]; ring
    rw [hsimp]
    field_simp [hden1, hden2]
  have hpos : (0 : ℚ) < ∏ m ∈ Finset.range N, (1 - 1 / ((2 : ℚ) ^ (m + 4))) := by linarith
  have hmul :
      (∏ m ∈ Finset.range N, (((2 : ℚ) ^ (m + 5)) / ((2 : ℚ) ^ (m + 5) - 2))) * (7 / 8) ≤ 1 := by
    calc _ ≤ (∏ m ∈ Finset.range N, (((2 : ℚ) ^ (m + 5)) / ((2 : ℚ) ^ (m + 5) - 2))) *
              (∏ m ∈ Finset.range N, (1 - 1 / ((2 : ℚ) ^ (m + 4)))) := by
            apply mul_le_mul_of_nonneg_left hlb'.le
            apply Finset.prod_nonneg; intro m _
            have h2m : (1 : ℚ) ≤ (2 : ℚ) ^ m := one_le_pow₀ (by norm_num)
            have : (32 : ℚ) ≤ (2 : ℚ) ^ (m + 5) := by rw [pow_add]; norm_num; linarith
            apply div_nonneg (by positivity) (by linarith)
      _ = 1 := hprod
  linarith

private theorem is_pow_two_of_only_two {n : ℕ} (hn : 0 < n) (h : ∀ q : ℕ, q.Prime → q ∣ n → q = 2) :
    n = 2 ^ (n.factorization 2) := by
  have hpf : n.factorization.support ⊆ {2} := by
    intro q hq
    rw [Nat.support_factorization] at hq
    exact Finset.mem_singleton.mpr (h q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq))
  have hprod : (n.factorization.prod fun p k => p ^ k) = n := Nat.prod_factorization_pow_eq_self hn.ne'
  calc n = (n.factorization.prod fun p k => p ^ k) := hprod.symm
    _ = ∏ p ∈ ({2} : Finset ℕ), p ^ n.factorization p :=
      Finsupp.prod_of_support_subset n.factorization hpf (fun p k => p ^ k) (fun _ _ => pow_zero _)
    _ = 2 ^ n.factorization 2 := Finset.prod_singleton _ _

end OMA.SmallThreeModPrimeLeaf

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1.H1 := by
  classical
  intro p hp h400 hp3 k hk2 hk4 T hT E
  by_contra hno
  push Not at hno
  obtain ⟨hno5, hno11, hno23, hno47, hno53⟩ := hno
  have hcop_const : ∀ q : ℕ, q.Prime → 3 < q → Nat.Coprime q (2 ^ (p - 3 * k) * 9 ^ k) := by
    intro q hq hq3
    apply Nat.Coprime.mul_right
    · exact (hq.coprime_iff_not_dvd.mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd; omega)).pow_right _
    · rw [show (9 : ℕ) ^ k = 3 ^ (2 * k) by rw [show (9 : ℕ) = 3 ^ 2 from by decide, ← pow_mul]]
      exact (hq.coprime_iff_not_dvd.mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hd; omega)).pow_right _
  have hmem_succ : ∀ q : ℕ, q.Prime → 3 < q → ∀ i ∈ T, q ∣ i + 1 → q ∈ T := by
    intro q hq hq3 i hi hqi
    have hdL : q ∣ (2 ^ p + 1) * ∏ r ∈ T, (r + 1) :=
      dvd_mul_of_dvd_right (hqi.trans (Finset.dvd_prod_of_mem (fun r => r + 1) hi)) _
    rw [E] at hdL
    have hdP : q ∣ ∏ r ∈ T, r := (hcop_const q hq hq3).dvd_of_dvd_mul_left hdL
    obtain ⟨r, hrT, hqr⟩ := (hq.prime.dvd_finsetProd_iff (fun r => r)).mp hdP
    have heq := (Nat.prime_dvd_prime_iff_eq hq (hT r hrT).1).mp hqr
    exact heq ▸ hrT
  have huniq : ∀ r ∈ T, ∀ i ∈ T, ∀ j ∈ T, r ∣ i + 1 → r ∣ j + 1 → i = j := by
    intro r hr i hi j hj hri hrj
    by_contra hij
    have hpair : ({i, j} : Finset ℕ) ⊆ T := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hi
      · rw [Finset.mem_singleton.mp hx]; exact hj
    have hdsub : (i + 1) * (j + 1) ∣ ∏ x ∈ T, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hpair
      rwa [Finset.prod_pair hij] at this
    have hsqL : r * r ∣ (2 ^ p + 1) * ∏ x ∈ T, (x + 1) :=
      dvd_mul_of_dvd_right ((mul_dvd_mul hri hrj).trans hdsub) _
    rw [E] at hsqL
    have hcop2 : Nat.Coprime (r * r) (2 ^ (p - 3 * k) * 9 ^ k) :=
      (hcop_const r (hT r hr).1 (hT r hr).2.1).mul_left (hcop_const r (hT r hr).1 (hT r hr).2.1)
    have hsqP : r * r ∣ ∏ x ∈ T, x := hcop2.dvd_of_dvd_mul_left hsqL
    rw [← Finset.mul_prod_erase T (fun x => x) hr] at hsqP
    have hdE : r ∣ ∏ x ∈ T.erase r, x :=
      (mul_dvd_mul_iff_left (hT r hr).1.ne_zero).mp hsqP
    obtain ⟨x, hxE, hrx⟩ := ((hT r hr).1.prime.dvd_finsetProd_iff (fun x => x)).mp hdE
    have heq := (Nat.prime_dvd_prime_iff_eq (hT r hr).1 (hT x (Finset.mem_of_mem_erase hxE)).1).mp hrx
    exact (Finset.mem_erase.mp hxE).1 heq.symm
  have hgrow : ∀ r ∈ T, ∀ i ∈ T, r ∣ i + 1 → 2 * r ≤ i + 1 := by
    intro r hr i hi hri
    have hrodd : r % 2 = 1 := by
      have := (hT r hr).1.eq_two_or_odd; have := (hT r hr).2.1; omega
    have hiodd : i % 2 = 1 := by
      have := (hT i hi).1.eq_two_or_odd; have := (hT i hi).2.1; omega
    have h2 : 2 ∣ i + 1 := by omega
    have hcop2r : Nat.Coprime 2 r := by
      exact (Nat.prime_two.coprime_iff_not_dvd).mpr (fun hd => by omega)
    exact Nat.le_of_dvd (by omega) (hcop2r.mul_dvd_of_dvd_of_dvd h2 hri)
  let L := T.filter (fun i => ∀ r ∈ T, ¬ r ∣ i + 1)
  have hLP := OMA.SmallThreeModPrimeLeaf.leaf_product T L (Finset.filter_subset _ _)
    (fun r hr => by have := (hT r hr).2.1; omega)
    (fun i hi => by
      have hiT := (Finset.mem_sdiff.mp hi).1
      have hniL := (Finset.mem_sdiff.mp hi).2
      simp only [L, Finset.mem_filter, hiT, true_and] at hniL
      push Not at hniL
      exact hniL)
    huniq hgrow
  let L0 := L.filter (fun l => ¬ 3 ∣ l + 1)
  let L3 := L.filter (fun l => 3 ∣ l + 1)
  have hsplit : ∏ r ∈ L, (((r : ℚ) + 1) / (r - 1)) =
      (∏ r ∈ L0, (((r : ℚ) + 1) / (r - 1))) * (∏ r ∈ L3, (((r : ℚ) + 1) / (r - 1))) := by
    rw [mul_comm]
    exact (Finset.prod_filter_mul_prod_filter_not L (fun l => 3 ∣ l + 1)
      (fun r => (((r : ℚ) + 1) / (r - 1)))).symm
  -- Bound L0 by 8/7
  have hL0_pow2 : ∀ l ∈ L0, 5 ≤ (l + 1).factorization 2 ∧ l + 1 = 2 ^ ((l + 1).factorization 2) := by
    intro l hl
    have hlL := (Finset.mem_filter.mp hl).1
    have hnd3 : ¬ 3 ∣ l + 1 := (Finset.mem_filter.mp hl).2
    have hlT := (Finset.mem_filter.mp hlL).1
    have hleaf := (Finset.mem_filter.mp hlL).2
    have honly2 : ∀ q : ℕ, q.Prime → q ∣ l + 1 → q = 2 := by
      intro q hq hql
      by_contra hq2
      have hq3 : q ≠ 3 := fun h => hnd3 (h ▸ hql)
      have hqgt3 : 3 < q := by have := hq.two_le; omega
      exact hleaf q (hmem_succ q hq hqgt3 l hlT hql) hql
    have heq := OMA.SmallThreeModPrimeLeaf.is_pow_two_of_only_two (by omega : 0 < l + 1) honly2
    refine ⟨?_, heq⟩
    by_contra hlt
    have hle4 : (l + 1).factorization 2 ≤ 4 := by omega
    have hlp := (hT l hlT).1
    have hl3 := (hT l hlT).2.1
    have hl7 : l ≠ 7 := fun h => (hT l hlT).2.2 (by simp [h])
    interval_cases g : (l + 1).factorization 2
    · omega
    · omega
    · omega
    · have : l = 7 := by omega
      exact hl7 this
    · have : l = 15 := by omega
      rw [this] at hlp
      exact absurd hlp (by decide)
  have hL0_le : ∏ l ∈ L0, (((l : ℚ) + 1) / (l - 1)) ≤ 8 / 7 := by
    let gFn : ℕ → ℕ := fun l => (l + 1).factorization 2 - 5
    have hinj : Set.InjOn gFn (L0 : Set ℕ) := by
      intro a ha b hb hab
      obtain ⟨ha5, haeq⟩ := hL0_pow2 a ha
      obtain ⟨hb5, hbeq⟩ := hL0_pow2 b hb
      have hfeq : (a + 1).factorization 2 = (b + 1).factorization 2 := by dsimp [gFn] at hab; omega
      rw [hfeq] at haeq
      omega
    have hrew : ∏ l ∈ L0, (((l : ℚ) + 1) / (l - 1)) =
        ∏ m ∈ L0.image gFn, (((2 : ℚ) ^ (m + 5)) / ((2 : ℚ) ^ (m + 5) - 2)) := by
      rw [Finset.prod_image hinj]
      refine Finset.prod_congr rfl (fun l hl => ?_)
      obtain ⟨hl5, hleq⟩ := hL0_pow2 l hl
      have hlgt : 1 < l := by have := (hT l (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1).2.1; omega
      have hgm : gFn l + 5 = (l + 1).factorization 2 := by dsimp [gFn]; omega
      rw [hgm]
      have hcast1 : (l : ℚ) + 1 = (2 : ℚ) ^ ((l + 1).factorization 2) := by exact_mod_cast hleq
      have hcast2 : (l : ℚ) - 1 = (2 : ℚ) ^ ((l + 1).factorization 2) - 2 := by linarith
      rw [hcast1, hcast2]
    rw [hrew]
    let N := (L0.image gFn).sup id + 1
    have hsub : L0.image gFn ⊆ Finset.range N := by
      intro m hm
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm))
    have hstep1 :
        ∏ m ∈ L0.image gFn, (((2 : ℚ) ^ (m + 5)) / ((2 : ℚ) ^ (m + 5) - 2)) ≤
        ∏ m ∈ Finset.range N, (((2 : ℚ) ^ (m + 5)) / ((2 : ℚ) ^ (m + 5) - 2)) := by
      refine Finset.prod_le_prod_of_subset_of_one_le hsub ?_ ?_
      · intro m _
        have h2m : (1 : ℚ) ≤ (2 : ℚ) ^ m := one_le_pow₀ (by norm_num)
        have : (32 : ℚ) ≤ (2 : ℚ) ^ (m + 5) := by rw [pow_add]; norm_num; linarith
        apply div_nonneg (by positivity) (by linarith)
      · intro m _ _
        have h2m : (1 : ℚ) ≤ (2 : ℚ) ^ m := one_le_pow₀ (by norm_num)
        have : (32 : ℚ) ≤ (2 : ℚ) ^ (m + 5) := by rw [pow_add]; norm_num; linarith
        rw [one_le_div (by linarith)]
        linarith
    exact hstep1.trans (OMA.SmallThreeModPrimeLeaf.pow2_tail_prod_le N)
  -- Bound L3.card ≤ 2*k - 1 and each l ∈ L3 has 59 ≤ l
  have hL3_card : L3.card ≤ 2 * k - 1 := by
    have hpodd : p % 2 = 1 := by
      have := hp.eq_two_or_odd; omega
    have h3seed : 3 ∣ 2 ^ p + 1 := by
      have hmod : (2 ^ p + 1) % 3 = 0 := by
        rw [Nat.add_mod, ← Nat.div_add_mod p 2, hpodd, pow_add, pow_mul,
          Nat.mul_mod, Nat.pow_mod (2 ^ 2)]
        norm_num
      exact Nat.dvd_of_mod_eq_zero hmod
    have h3L3 : 3 ^ L3.card ∣ ∏ r ∈ T, (r + 1) := by
      have hsub : L3 ⊆ T := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have hd1 : ∏ _l ∈ L3, (3 : ℕ) ∣ ∏ l ∈ L3, (l + 1) :=
        Finset.prod_dvd_prod_of_dvd _ _ (fun l hl => (Finset.mem_filter.mp hl).2)
      rw [Finset.prod_const] at hd1
      exact hd1.trans (Finset.prod_dvd_prod_of_subset _ _ (fun r => r + 1) hsub)
    have h3LHS : 3 ^ (L3.card + 1) ∣ (2 ^ p + 1) * ∏ r ∈ T, (r + 1) := by
      rw [pow_succ']
      exact mul_dvd_mul h3seed h3L3
    rw [E, show (9 : ℕ) ^ k = 3 ^ (2 * k) by rw [show (9 : ℕ) = 3 ^ 2 from by decide, ← pow_mul]] at h3LHS
    have hcop3 : Nat.Coprime (3 ^ (L3.card + 1)) (2 ^ (p - 3 * k) * ∏ r ∈ T, r) := by
      apply Nat.Coprime.pow_left
      apply Nat.Coprime.mul_right
      · exact (Nat.prime_three.coprime_iff_not_dvd.mpr (by decide)).pow_right _
      · exact Nat.Coprime.prod_right (fun r hr =>
          Nat.prime_three.coprime_iff_not_dvd.mpr (fun hd => by
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hT r hr).1).mp hd
            have := (hT r hr).2.1; omega))
    have h3pow : 3 ^ (L3.card + 1) ∣ 3 ^ (2 * k) := by
      have hre : 2 ^ (p - 3 * k) * 3 ^ (2 * k) * ∏ r ∈ T, r =
          (2 ^ (p - 3 * k) * ∏ r ∈ T, r) * 3 ^ (2 * k) := by ring
      rw [hre] at h3LHS
      exact hcop3.dvd_of_dvd_mul_left h3LHS
    have hle := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp h3pow
    omega
  have hL3_ge59 : ∀ l ∈ L3, 59 ≤ l := by
    intro l hl
    have hlL := (Finset.mem_filter.mp hl).1
    have h3l : 3 ∣ l + 1 := (Finset.mem_filter.mp hl).2
    have hlT := (Finset.mem_filter.mp hlL).1
    obtain ⟨hlp, hl3, hlexcl⟩ := hT l hlT
    by_contra hlt
    have hlt59 : l < 59 := by omega
    have hne7 : l ≠ 7 := fun h => hlexcl (by simp [h])
    have hne17 : l ≠ 17 := fun h => hlexcl (by simp [h])
    have hne5 : l ≠ 5 := fun h => hno5 (h ▸ hlT)
    have hne11 : l ≠ 11 := fun h => hno11 (h ▸ hlT)
    have hne23 : l ≠ 23 := fun h => hno23 (h ▸ hlT)
    have hne47 : l ≠ 47 := fun h => hno47 (h ▸ hlT)
    have hne53 : l ≠ 53 := fun h => hno53 (h ▸ hlT)
    have hne29 : l ≠ 29 := fun h =>
      hno5 (hmem_succ 5 (by decide) (by decide) l hlT (by rw [h]; decide))
    have hne41 : l ≠ 41 := fun h =>
      (hT 7 (hmem_succ 7 (by decide) (by decide) l hlT (by rw [h]; decide))).2.2 (by simp)
    have hsmall : ∀ x < 59, x.Prime → 3 < x → 3 ∣ x + 1 →
        x ∈ ({5, 11, 17, 23, 29, 41, 47, 53} : Finset ℕ) := by decide
    have hmem := hsmall l hlt59 hlp hl3 h3l
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact hne5 rfl | exact hne11 rfl | exact hne17 rfl | exact hne23 rfl |
        exact hne29 rfl | exact hne41 rfl | exact hne47 rfl | exact hne53 rfl
  have hL3_le : ∏ l ∈ L3, (((l : ℚ) + 1) / (l - 1)) ≤ (30 / 29 : ℚ) ^ (2 * k - 1) := by
    calc ∏ l ∈ L3, (((l : ℚ) + 1) / (l - 1))
        ≤ ∏ _l ∈ L3, (30 / 29 : ℚ) := by
          refine Finset.prod_le_prod ?_ ?_
          · intro l hl
            have h59 : (59 : ℚ) ≤ l := by exact_mod_cast hL3_ge59 l hl
            apply div_nonneg (by linarith) (by linarith)
          · intro l hl
            have h59 : (59 : ℚ) ≤ l := by exact_mod_cast hL3_ge59 l hl
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]
            linarith
      _ = (30 / 29 : ℚ) ^ L3.card := Finset.prod_const _
      _ ≤ (30 / 29 : ℚ) ^ (2 * k - 1) := pow_le_pow_right₀ (by norm_num) hL3_card
  -- Combine lower bound from balance equation E with upper bound (8/7) * (30/29)^(2k-1)
  have hEqQ : ((2 : ℚ) ^ p + 1) * (∏ r ∈ T, ((r : ℚ) + 1)) =
      (2 : ℚ) ^ (p - 3 * k) * (9 : ℚ) ^ k * (∏ r ∈ T, (r : ℚ)) := by
    have h := congrArg (fun x : ℕ => (x : ℚ)) E
    push_cast at h
    exact h
  have hprodT_pos : (0 : ℚ) < ∏ r ∈ T, (r : ℚ) :=
    Finset.prod_pos (fun r hr => by have := (hT r hr).2.1; exact_mod_cast (by omega : 0 < r))
  have hLHS_eq : ∏ r ∈ T, (((r : ℚ) + 1) / r) =
      (9 / 8 : ℚ) ^ k * ((2 : ℚ) ^ p / ((2 : ℚ) ^ p + 1)) := by
    rw [Finset.prod_div_distrib]
    have h2split : (2 : ℚ) ^ (p - 3 * k) * (8 : ℚ) ^ k = (2 : ℚ) ^ p := by
      rw [show (8 : ℚ) ^ k = (2 : ℚ) ^ (3 * k) by rw [show (8 : ℚ) = 2 ^ 3 from by norm_num, ← pow_mul]]
      rw [← pow_add, Nat.sub_add_cancel (by omega : 3 * k ≤ p)]
    have h2p1_ne : (2 : ℚ) ^ p + 1 ≠ 0 := by positivity
    have h8k_ne : (8 : ℚ) ^ k ≠ 0 := by positivity
    rw [div_pow, div_mul_div_comm, div_eq_div_iff hprodT_pos.ne' (mul_ne_zero h8k_ne h2p1_ne)]
    calc (∏ r ∈ T, ((r : ℚ) + 1)) * ((8 : ℚ) ^ k * ((2 : ℚ) ^ p + 1))
        = ((2 : ℚ) ^ p + 1) * (∏ r ∈ T, ((r : ℚ) + 1)) * (8 : ℚ) ^ k := by ring
      _ = (2 : ℚ) ^ (p - 3 * k) * (9 : ℚ) ^ k * (∏ r ∈ T, (r : ℚ)) * (8 : ℚ) ^ k := by rw [hEqQ]
      _ = (9 : ℚ) ^ k * ((2 : ℚ) ^ (p - 3 * k) * (8 : ℚ) ^ k) * (∏ r ∈ T, (r : ℚ)) := by ring
      _ = (9 : ℚ) ^ k * (2 : ℚ) ^ p * (∏ r ∈ T, (r : ℚ)) := by rw [h2split]
  have h2p_lb : (2 : ℚ) ^ 20 / ((2 : ℚ) ^ 20 + 1) ≤ (2 : ℚ) ^ p / ((2 : ℚ) ^ p + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hle : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ p := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hmain : (9 / 8 : ℚ) ^ k * ((2 : ℚ) ^ 20 / ((2 : ℚ) ^ 20 + 1)) ≤
      (8 / 7 : ℚ) * (30 / 29 : ℚ) ^ (2 * k - 1) := by
    calc (9 / 8 : ℚ) ^ k * ((2 : ℚ) ^ 20 / ((2 : ℚ) ^ 20 + 1))
        ≤ (9 / 8 : ℚ) ^ k * ((2 : ℚ) ^ p / ((2 : ℚ) ^ p + 1)) :=
          mul_le_mul_of_nonneg_left h2p_lb (by positivity)
      _ = ∏ r ∈ T, (((r : ℚ) + 1) / r) := hLHS_eq.symm
      _ ≤ ∏ r ∈ L, (((r : ℚ) + 1) / (r - 1)) := hLP
      _ = (∏ r ∈ L0, (((r : ℚ) + 1) / (r - 1))) * (∏ r ∈ L3, (((r : ℚ) + 1) / (r - 1))) := hsplit
      _ ≤ (8 / 7 : ℚ) * (30 / 29 : ℚ) ^ (2 * k - 1) :=
          mul_le_mul hL0_le hL3_le (Finset.prod_nonneg (fun l hl => by
            have h59 : (59 : ℚ) ≤ l := by exact_mod_cast hL3_ge59 l hl
            apply div_nonneg (by linarith) (by linarith))) (by norm_num)
  interval_cases k <;> norm_num at hmain
