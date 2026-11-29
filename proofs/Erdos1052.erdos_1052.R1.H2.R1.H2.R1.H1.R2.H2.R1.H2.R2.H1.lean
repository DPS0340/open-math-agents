import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R2.H1

Signed Euler product lower bound for deleting simple S-smooth leaves `L ⊆ n.primeFactors`:
1. Since `n` is unitary perfect, `∏ p ∈ n.primeFactors, (1 + 1 / p^{v_p(n)}) = 2`, so by
   Bonferroni's inequality
   `∏ p ∈ n.primeFactors \ L, (1 + 1 / p^{v_p(n)}) = 2 * ∏ q ∈ L, (1 - 1 / (q + 1))
     ≥ 2 - ∑ q ∈ L, 2 / (q + 1)`.
2. Grouping `q ∈ L` by the odd S-smooth cofactor `m = (q + 1) / 2^{v_2(q+1)} > 1`, the congruence
   `q % 3 = 1` forces `v_2(q+1)` to be odd when `m % 3 = 1` (geometric sum `≤ 4/3`) and positive
   even when `m % 3 = 2` (geometric sum `≤ 2/3`), so each fiber sums to at most
   `(1 + (1/3) * χ₃(m)) / m`.
3. Embedding `insert 1 M` into the finite S-smooth box with an odd exponent cap `2 * t + 1`
   (ensuring `0 ≤ ∑_{j=0}^{2t+1} (χ₃(p)/p)^j ≤ p / (p - χ₃(p))` for every `p ∈ S`) yields
   `∑ q ∈ L, 2 / (q + 1) ≤ E_+(S) + (1/3) * E_-(S) - 4/3`.
-/

namespace OMA.Proof_Erdos1052_Up95817_H1

open Finset
open scoped BigOperators Classical

private lemma prod_eq_two_mul_up {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hsum, hn_pos⟩ := hn
  have hn0 : n ≠ 0 := hn_pos.ne'
  let U : Finset ℕ := insert n (Erdos1052.properUnitaryDivisors n)
  have hn_not_mem : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have hU_sum : ∑ d ∈ U, d = 2 * n := by
    rw [Finset.sum_insert hn_not_mem, hsum]; ring
  let g (T : Finset ℕ) : ℕ := ∏ p ∈ T, p ^ n.factorization p
  have hg_pos : ∀ T : Finset ℕ, T ⊆ n.primeFactors → 0 < g T := fun T hT =>
    Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (hT hp)).pos _
  have hg_mul : ∀ T : Finset ℕ, T ⊆ n.primeFactors → g T * g (n.primeFactors \ T) = n := by
    intro T hT
    dsimp only [g]
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hT]
    exact Nat.prod_factorization_pow_eq_self hn0
  have hprime_dvd_g : ∀ (T : Finset ℕ), T ⊆ n.primeFactors →
      ∀ p : ℕ, p.Prime → (p ∣ g T ↔ p ∈ T) := by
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

private def chi3 (m : ℕ) : ℚ :=
  if m % 3 = 1 then 1 else if m % 3 = 2 then -1 else 0

private lemma chi3_one : chi3 1 = 1 := by decide

private lemma chi3_mul (a b : ℕ) : chi3 (a * b) = chi3 a * chi3 b := by
  dsimp only [chi3]
  rw [Nat.mul_mod]
  have ha : a % 3 < 3 := Nat.mod_lt a (by decide)
  have hb : b % 3 < 3 := Nat.mod_lt b (by decide)
  interval_cases (a % 3) <;> interval_cases (b % 3) <;> norm_num

private lemma chi3_pow (a k : ℕ) : chi3 (a ^ k) = (chi3 a) ^ k := by
  induction k with
  | zero => simp [chi3_one]
  | succ k ih => rw [pow_succ, pow_succ, chi3_mul, ih]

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

private lemma geom_id (r : ℚ) (N : ℕ) :
    (1 - r) * ∑ j ∈ range N, r ^ j = 1 - r ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    ring

private lemma geom_quarter_sum_le (R : ℕ) :
    ∑ k ∈ range R, ((1 : ℚ) / 4) ^ k ≤ 4 / 3 := by
  have h := geom_id ((1 : ℚ) / 4) R
  have hnn : (0 : ℚ) ≤ ((1 : ℚ) / 4) ^ R := by positivity
  linarith

private lemma two_pow_mod3_even (k : ℕ) : 2 ^ (2 * k) % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, Nat.mul_mod, ih]
    decide

private lemma two_pow_mod3_odd (k : ℕ) : 2 ^ (2 * k + 1) % 3 = 2 := by
  rw [pow_succ, Nat.mul_mod, two_pow_mod3_even k]

private lemma smooth_box (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 3) (K : ℕ) :
    ∃ U : Finset ℕ,
      (∀ m : ℕ, 0 < m → (∀ r : ℕ, r.Prime → r ∣ m → r ∈ S) →
        (∀ r ∈ S, m.factorization r ≤ K) → m ∈ U) ∧
      (∀ m ∈ U, 0 < m ∧ ¬ 3 ∣ m ∧ ∀ r : ℕ, r.Prime → r ∣ m → r ∈ S) ∧
      (∑ m ∈ U, (1 : ℚ) / (m : ℚ) = ∏ p ∈ S, ∑ j ∈ range (K + 1), (1 / (p : ℚ)) ^ j) ∧
      (∑ m ∈ U, chi3 m / (m : ℚ) = ∏ p ∈ S, ∑ j ∈ range (K + 1), (chi3 p / (p : ℚ)) ^ j) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨{1}, ?_, ?_, by simp, by simp [chi3_one]⟩
    · intro m hm hpf _
      have hm1 : m = 1 := by
        by_contra hne
        have hpr := Nat.minFac_prime hne
        have hmem := hpf m.minFac hpr (Nat.minFac_dvd m)
        exact notMem_empty _ hmem
      simp [hm1]
    · intro m hm
      rw [mem_singleton.mp hm]
      refine ⟨by decide, by decide, fun r hr hd => ?_⟩
      have := Nat.le_of_dvd (by decide) hd
      exact absurd hr.two_le (by omega)
  | insert p S hpS ih =>
    have hp_spec := hS p (mem_insert_self p S)
    have hp : p.Prime := hp_spec.1
    have hp3 : p ≠ 3 := hp_spec.2
    have hS' : ∀ q ∈ S, q.Prime ∧ q ≠ 3 := fun q hq => hS q (mem_insert_of_mem hq)
    obtain ⟨U, hU_cov, hU_prop, hU_sum1, hU_sumc⟩ := ih hS'
    let f : ℕ × ℕ → ℕ := fun jm => p ^ jm.1 * jm.2
    let U' := (range (K + 1) ×ˢ U).image f
    have hnot_dvd : ∀ m ∈ U, ¬ p ∣ m := fun m hm hd =>
      hpS ((hU_prop m hm).2.2 p hp hd)
    have hinj : Set.InjOn f ((range (K + 1) ×ˢ U : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨j₁, m₁⟩ h1 ⟨j₂, m₂⟩ h2 heq
      rcases mem_product.mp h1 with ⟨_, hm1⟩
      rcases mem_product.mp h2 with ⟨_, hm2⟩
      dsimp only [f] at heq
      have hm1_pos : 0 < m₁ := (hU_prop m₁ hm1).1
      have hm2_pos : 0 < m₂ := (hU_prop m₂ hm2).1
      have hfac1 : (p ^ j₁ * m₁).factorization p = j₁ := by
        rw [Nat.factorization_mul (pow_pos hp.pos j₁).ne' hm1_pos.ne', Finsupp.add_apply,
          hp.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (hnot_dvd m₁ hm1), add_zero]
      have hfac2 : (p ^ j₂ * m₂).factorization p = j₂ := by
        rw [Nat.factorization_mul (pow_pos hp.pos j₂).ne' hm2_pos.ne', Finsupp.add_apply,
          hp.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (hnot_dvd m₂ hm2), add_zero]
      have hj : j₁ = j₂ := hfac1.symm.trans (congrArg (fun x => x.factorization p) heq |>.trans hfac2)
      subst hj
      have hm_eq : m₁ = m₂ := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos j₁) heq
      exact Prod.ext rfl hm_eq
    refine ⟨U', ?_, ?_, ?_, ?_⟩
    · intro m hm_pos hpf hcap
      let j := m.factorization p
      have hjK : j ≤ K := hcap p (mem_insert_self p S)
      have hpj_dvd : p ^ j ∣ m := Nat.ordProj_dvd m p
      let m₀ := m / p ^ j
      have hm_eq : p ^ j * m₀ = m := Nat.mul_div_cancel' hpj_dvd
      have hm0_pos : 0 < m₀ :=
        Nat.div_pos (Nat.le_of_dvd hm_pos hpj_dvd) (pow_pos hp.pos j)
      have hnot_p : ¬ p ∣ m₀ := by
        intro hd
        have hfac : m.factorization p = j + m₀.factorization p := by
          rw [← hm_eq, Nat.factorization_mul (pow_pos hp.pos j).ne' hm0_pos.ne',
            Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same]
        have hpos := hp.factorization_pos_of_dvd hm0_pos.ne' hd
        omega
      have hm0_U : m₀ ∈ U := by
        refine hU_cov m₀ hm0_pos ?_ ?_
        · intro r hr hrd
          have hrm : r ∣ m := hm_eq ▸ dvd_mul_of_dvd_right hrd (p ^ j)
          have hmem := hpf r hr hrm
          rcases mem_insert.mp hmem with rfl | hrS
          · exact absurd hrd hnot_p
          · exact hrS
        · intro r hrS
          have hle : m₀.factorization r ≤ m.factorization r :=
            (Nat.factorization_le_iff_dvd hm0_pos.ne' hm_pos.ne').mpr
              (hm_eq ▸ dvd_mul_left m₀ (p ^ j)) r
          exact hle.trans (hcap r (mem_insert_of_mem hrS))
      exact mem_image.mpr ⟨(j, m₀), mem_product.mpr ⟨mem_range.mpr (by omega), hm0_U⟩, hm_eq⟩
    · intro x hx
      rcases mem_image.mp hx with ⟨⟨j, m⟩, hjm, rfl⟩
      rcases mem_product.mp hjm with ⟨_, hmU⟩
      rcases hU_prop m hmU with ⟨hm_pos, hm3, hmpf⟩
      refine ⟨Nat.mul_pos (pow_pos hp.pos j) hm_pos, ?_, ?_⟩
      · intro h3
        rcases Nat.prime_three.dvd_mul.mp h3 with h3p | h3m
        · have h3p' := Nat.prime_three.dvd_of_dvd_pow h3p
          exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p').symm
        · exact hm3 h3m
      · intro r hr hrd
        rcases hr.dvd_mul.mp hrd with hrp | hrm
        · have hrp' := hr.dvd_of_dvd_pow hrp
          rw [(Nat.prime_dvd_prime_iff_eq hr hp).mp hrp']
          exact mem_insert_self p S
        · exact mem_insert_of_mem (hmpf r hr hrm)
    · rw [Finset.sum_image hinj, Finset.sum_product, prod_insert hpS, ← hU_sum1]
      have hterm : ∀ j ∈ range (K + 1),
          ∑ m ∈ U, (1 : ℚ) / ((f (j, m) : ℕ) : ℚ) =
            (1 / (p : ℚ)) ^ j * ∑ m ∈ U, (1 : ℚ) / (m : ℚ) := by
        intro j _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        dsimp only [f]
        push_cast
        rw [one_div_pow]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    · rw [Finset.sum_image hinj, Finset.sum_product, prod_insert hpS, ← hU_sumc]
      have hterm : ∀ j ∈ range (K + 1),
          ∑ m ∈ U, chi3 (f (j, m)) / ((f (j, m) : ℕ) : ℚ) =
            (chi3 p / (p : ℚ)) ^ j * ∑ m ∈ U, chi3 m / (m : ℚ) := by
        intro j _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        dsimp only [f]
        rw [chi3_mul, chi3_pow]
        push_cast
        rw [div_pow]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]

private lemma odd_geom_bound {p : ℕ} (hp : p.Prime) (r : ℚ) (hr : r = 1 ∨ r = -1) (t : ℕ) :
    0 ≤ ∑ j ∈ range (2 * t + 2), (r / (p : ℚ)) ^ j ∧
      ∑ j ∈ range (2 * t + 2), (r / (p : ℚ)) ^ j ≤ (p : ℚ) / ((p : ℚ) - r) := by
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
  have hden_pos : (0 : ℚ) < (p : ℚ) - r := by rcases hr with rfl | rfl <;> linarith
  have h1r_pos : (0 : ℚ) < 1 - r / (p : ℚ) := by
    have : 1 - r / (p : ℚ) = ((p : ℚ) - r) / (p : ℚ) := by field_simp
    rw [this]
    exact div_pos hden_pos hp_pos
  have hid := geom_id (r / (p : ℚ)) (2 * t + 2)
  have hpow_eq : (r / (p : ℚ)) ^ (2 * t + 2) = ((r / (p : ℚ)) ^ 2) ^ (t + 1) := by
    rw [← pow_mul, show 2 * (t + 1) = 2 * t + 2 by omega]
  have hr2 : (r / (p : ℚ)) ^ 2 = 1 / (p : ℚ) ^ 2 := by
    rcases hr with rfl | rfl <;> ring
  have hpow_nn : 0 ≤ (r / (p : ℚ)) ^ (2 * t + 2) := by
    rw [hpow_eq]; positivity
  have hpow_le1 : (r / (p : ℚ)) ^ (2 * t + 2) ≤ 1 := by
    rw [hpow_eq, hr2]
    have hle : 1 / (p : ℚ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    exact pow_le_one₀ (by positivity) hle
  constructor
  · have hmul : 0 ≤ (1 - r / (p : ℚ)) * ∑ j ∈ range (2 * t + 2), (r / (p : ℚ)) ^ j := by linarith
    exact nonneg_of_mul_nonneg_right hmul h1r_pos
  · have hmul : (1 - r / (p : ℚ)) * ∑ j ∈ range (2 * t + 2), (r / (p : ℚ)) ^ j ≤ 1 := by linarith
    have hmul' : ((p : ℚ) - r) / (p : ℚ) * ∑ j ∈ range (2 * t + 2), (r / (p : ℚ)) ^ j ≤
        ((p : ℚ) - r) / (p : ℚ) * ((p : ℚ) / ((p : ℚ) - r)) := by
      have h1 : 1 - r / (p : ℚ) = ((p : ℚ) - r) / (p : ℚ) := by field_simp
      have h2 : ((p : ℚ) - r) / (p : ℚ) * ((p : ℚ) / ((p : ℚ) - r)) = 1 := by
        field_simp [hp_pos.ne', hden_pos.ne']
      rw [h1] at hmul
      linarith
    exact le_of_mul_le_mul_left hmul' (div_pos hden_pos hp_pos)

theorem solution_aux :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R2.H1 := by
  intro n hn S L hS hLn hLfac hLleaf
  have hn_pos : 0 < n := hn.2
  -- Step 1: ∏_{p ∈ n.primeFactors} (1 + 1/p^{v_p(n)}) = 2
  have hfull_prod : ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ n.factorization p) = 2 := by
    have hnum : ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) = 2 * (n : ℚ) := by
      exact_mod_cast prod_eq_two_mul_up hn
    have hden : ∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) = (n : ℚ) := by
      exact_mod_cast Nat.prod_factorization_pow_eq_self hn_pos.ne'
    have hden_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hrew : ∀ p ∈ n.primeFactors,
        (1 + 1 / (p : ℚ) ^ n.factorization p) =
          (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p := by
      intro p hp
      have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
      have hne : (p : ℚ) ^ n.factorization p ≠ 0 := (pow_pos hp_pos _).ne'
      field_simp [hne]; ring
    rw [Finset.prod_congr rfl hrew, Finset.prod_div_distrib, hnum, hden]
    field_simp [hden_ne]
  -- Step 2: Express remaining product via L and apply Bonferroni
  have hrem_eq : ∏ p ∈ n.primeFactors \ L, (1 + 1 / (p : ℚ) ^ n.factorization p) =
      2 * ∏ q ∈ L, (1 - 1 / ((q : ℚ) + 1)) := by
    have hsplit : (∏ p ∈ n.primeFactors \ L, (1 + 1 / (p : ℚ) ^ n.factorization p)) *
        (∏ q ∈ L, (1 + 1 / (q : ℚ) ^ n.factorization q)) = 2 := by
      rw [← Finset.prod_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hLn]
      exact hfull_prod
    have hinv : (∏ q ∈ L, (1 + 1 / (q : ℚ) ^ n.factorization q)) *
        (∏ q ∈ L, (1 - 1 / ((q : ℚ) + 1))) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun q hq => ?_
      have hq_pos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (hLn hq)).pos
      rw [hLfac q hq, pow_one]
      field_simp [hq_pos.ne', (show (q : ℚ) + 1 ≠ 0 by linarith)]
      ring
    calc ∏ p ∈ n.primeFactors \ L, (1 + 1 / (p : ℚ) ^ n.factorization p)
        = (∏ p ∈ n.primeFactors \ L, (1 + 1 / (p : ℚ) ^ n.factorization p)) *
            ((∏ q ∈ L, (1 + 1 / (q : ℚ) ^ n.factorization q)) *
              (∏ q ∈ L, (1 - 1 / ((q : ℚ) + 1)))) := by rw [hinv, mul_one]
      _ = ((∏ p ∈ n.primeFactors \ L, (1 + 1 / (p : ℚ) ^ n.factorization p)) *
            (∏ q ∈ L, (1 + 1 / (q : ℚ) ^ n.factorization q))) *
            (∏ q ∈ L, (1 - 1 / ((q : ℚ) + 1))) := by ring
      _ = 2 * ∏ q ∈ L, (1 - 1 / ((q : ℚ) + 1)) := by rw [hsplit]
  have hbonf : 2 - ∑ q ∈ L, (2 : ℚ) / ((q : ℚ) + 1) ≤
      ∏ p ∈ n.primeFactors \ L, (1 + 1 / (p : ℚ) ^ n.factorization p) := by
    rw [hrem_eq]
    have hb := bonferroni L (fun q => 1 / ((q : ℚ) + 1)) fun q hq => by
      have hq_nn : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg q
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by linarith)]
      linarith
    have hmul : 2 * (1 - ∑ q ∈ L, 1 / ((q : ℚ) + 1)) = 2 - ∑ q ∈ L, (2 : ℚ) / ((q : ℚ) + 1) := by
      rw [mul_sub, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun q _ => by ring
    linarith
  -- Step 3: Group L by odd S-smooth cofactor m = (q + 1) / 2^{v_2(q+1)}
  let oddPart (q : ℕ) : ℕ := (q + 1) / 2 ^ (q + 1).factorization 2
  let M : Finset ℕ := L.image oddPart
  have hsum_L_le : ∑ q ∈ L, (2 : ℚ) / ((q : ℚ) + 1) ≤
      ∑ m ∈ M, (1 + (1 / 3 : ℚ) * chi3 m) / (m : ℚ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := L) (t := M) (g := oddPart)
      (fun q hq => mem_image_of_mem oddPart hq)]
    refine Finset.sum_le_sum fun m hmM => ?_
    rcases mem_image.mp hmM with ⟨q₀, hq₀L, rfl⟩
    let m := oddPart q₀
    change ∑ q ∈ L.filter (fun q => oddPart q = m), (2 : ℚ) / ((q : ℚ) + 1) ≤
      (1 + (1 / 3 : ℚ) * chi3 m) / (m : ℚ)
    have hm_gt1 : 1 < m := (hLleaf q₀ hq₀L).2.2.1
    have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (by omega)
    have hm_not3 : ¬ 3 ∣ m := fun h3 => by
      have h3S := (hLleaf q₀ hq₀L).2.2.2 3 Nat.prime_three h3
      exact (hS 3 h3S).2 rfl
    let Fm := L.filter (fun q => oddPart q = m)
    let Em := Fm.image (fun q => (q + 1).factorization 2)
    have hinj_e : Set.InjOn (fun q => (q + 1).factorization 2) (Fm : Set ℕ) := by
      intro q₁ hq1 q₂ hq2 heq
      dsimp only at heq
      have h1 : oddPart q₁ = m := (mem_filter.mp hq1).2
      have h2 : oddPart q₂ = m := (mem_filter.mp hq2).2
      have hd1 : 2 ^ (q₁ + 1).factorization 2 * oddPart q₁ = q₁ + 1 :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd (q₁ + 1) 2)
      have hd2 : 2 ^ (q₂ + 1).factorization 2 * oddPart q₂ = q₂ + 1 :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd (q₂ + 1) 2)
      rw [h1] at hd1; rw [h2, ← heq] at hd2
      omega
    have hfib_eq : ∑ q ∈ Fm, (2 : ℚ) / ((q : ℚ) + 1) =
        (∑ e ∈ Em, (2 : ℚ) / (2 : ℚ) ^ e) / (m : ℚ) := by
      rw [Finset.sum_div]
      have hrew : ∑ q ∈ Fm, (2 : ℚ) / ((q : ℚ) + 1) =
          ∑ q ∈ Fm, ((2 : ℚ) / (2 : ℚ) ^ (q + 1).factorization 2) / (m : ℚ) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have hm_q : oddPart q = m := (mem_filter.mp hq).2
        have hmul : 2 ^ (q + 1).factorization 2 * m = q + 1 := by
          rw [← hm_q]; exact Nat.mul_div_cancel' (Nat.ordProj_dvd (q + 1) 2)
        have hmulQ : (2 : ℚ) ^ (q + 1).factorization 2 * (m : ℚ) = (q : ℚ) + 1 := by
          exact_mod_cast hmul
        rw [← hmulQ, div_div]
      rw [hrew, Finset.sum_image hinj_e]
    rw [hfib_eq]
    refine div_le_div_of_nonneg_right ?_ hm_pos.le
    let R := Em.sup id + 1
    have he_prop : ∀ e ∈ Em, 1 ≤ e ∧ (2 ^ e * m) % 3 = 2 := by
      intro e he
      rcases mem_image.mp he with ⟨q, hqF, rfl⟩
      rcases mem_filter.mp hqF with ⟨hqL, hqm⟩
      have h2dvd : 2 ∣ q + 1 := (hLleaf q hqL).1
      have hqmod3 : q % 3 = 1 := (hLleaf q hqL).2.1
      have he1 : 1 ≤ (q + 1).factorization 2 :=
        Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega) h2dvd
      have hmul : 2 ^ (q + 1).factorization 2 * m = q + 1 := by
        rw [← hqm]; exact Nat.mul_div_cancel' (Nat.ordProj_dvd (q + 1) 2)
      refine ⟨he1, ?_⟩
      rw [hmul]; omega
    have hm3_cases : m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hm3_cases with hm1 | hm2
    · have hchi : 1 + (1 / 3 : ℚ) * chi3 m = 4 / 3 := by
        dsimp only [chi3]; rw [if_pos hm1]; norm_num
      rw [hchi]
      have hEm_sub : Em ⊆ (range R).image (fun k => 2 * k + 1) := by
        intro e he
        obtain ⟨he1, hmod⟩ := he_prop e he
        have hodd : e % 2 = 1 := by
          by_contra hne
          have hev : e = 2 * (e / 2) := by omega
          rw [hev, Nat.mul_mod, two_pow_mod3_even, hm1] at hmod
          omega
        have hk_lt : e / 2 < R := by
          have hle : e ≤ Em.sup id := Finset.le_sup (f := id) he
          dsimp [R]; omega
        exact mem_image.mpr ⟨e / 2, mem_range.mpr hk_lt, by omega⟩
      have hinj_odd : Set.InjOn (fun k : ℕ => 2 * k + 1) ((range R : Finset ℕ) : Set ℕ) :=
        fun _ _ _ _ h => by dsimp only at h; omega
      calc ∑ e ∈ Em, (2 : ℚ) / (2 : ℚ) ^ e
          ≤ ∑ e ∈ (range R).image (fun k => 2 * k + 1), (2 : ℚ) / (2 : ℚ) ^ e :=
            Finset.sum_le_sum_of_subset_of_nonneg hEm_sub fun _ _ _ => by positivity
        _ = ∑ k ∈ range R, (2 : ℚ) / (2 : ℚ) ^ (2 * k + 1) := Finset.sum_image hinj_odd
        _ = ∑ k ∈ range R, ((1 : ℚ) / 4) ^ k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [pow_succ, pow_mul, one_div_pow, show (2 : ℚ) ^ 2 = 4 by norm_num]
            rw [div_eq_div_iff (by positivity) (by positivity)]
            ring
        _ ≤ 4 / 3 := geom_quarter_sum_le R
    · have hchi : 1 + (1 / 3 : ℚ) * chi3 m = 2 / 3 := by
        dsimp only [chi3]; rw [if_neg (by omega), if_pos hm2]; norm_num
      rw [hchi]
      have hEm_sub : Em ⊆ (range R).image (fun k => 2 * k + 2) := by
        intro e he
        obtain ⟨he1, hmod⟩ := he_prop e he
        have heven : e % 2 = 0 := by
          by_contra hne
          have hod : e = 2 * (e / 2) + 1 := by omega
          rw [hod, Nat.mul_mod, two_pow_mod3_odd, hm2] at hmod
          omega
        have hk_lt : (e - 2) / 2 < R := by
          have hle : e ≤ Em.sup id := Finset.le_sup (f := id) he
          dsimp [R]; omega
        exact mem_image.mpr ⟨(e - 2) / 2, mem_range.mpr hk_lt, by omega⟩
      have hinj_ev : Set.InjOn (fun k : ℕ => 2 * k + 2) ((range R : Finset ℕ) : Set ℕ) :=
        fun _ _ _ _ h => by dsimp only at h; omega
      calc ∑ e ∈ Em, (2 : ℚ) / (2 : ℚ) ^ e
          ≤ ∑ e ∈ (range R).image (fun k => 2 * k + 2), (2 : ℚ) / (2 : ℚ) ^ e :=
            Finset.sum_le_sum_of_subset_of_nonneg hEm_sub fun _ _ _ => by positivity
        _ = ∑ k ∈ range R, (2 : ℚ) / (2 : ℚ) ^ (2 * k + 2) := Finset.sum_image hinj_ev
        _ = (1 / 2 : ℚ) * ∑ k ∈ range R, ((1 : ℚ) / 4) ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [pow_add, pow_mul, one_div_pow, show (2 : ℚ) ^ 2 = 4 by norm_num]
            rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
            ring
        _ ≤ (1 / 2 : ℚ) * (4 / 3) := mul_le_mul_of_nonneg_left (geom_quarter_sum_le R) (by norm_num)
        _ = 2 / 3 := by norm_num
  -- Step 4: Embed insert 1 M into smooth_box S (2 * t + 1)
  let t : ℕ := M.sup (fun m => S.sup (fun p => m.factorization p))
  obtain ⟨U, hU_cov, hU_prop, hU_sum1, hU_sumc⟩ := smooth_box S hS (2 * t + 1)
  have h1_notM : (1 : ℕ) ∉ M := by
    intro h1
    rcases mem_image.mp h1 with ⟨q, hqL, hq1⟩
    dsimp only [oddPart] at hq1
    have := (hLleaf q hqL).2.2.1
    omega
  have hsub_U : insert 1 M ⊆ U := by
    intro m hm
    rcases mem_insert.mp hm with rfl | hmM
    · refine hU_cov 1 (by decide) (fun r hr hd => ?_) (fun r _ => by simp)
      have := Nat.le_of_dvd (by decide) hd
      exact absurd hr.two_le (by omega)
    · rcases mem_image.mp hmM with ⟨q, hqL, rfl⟩
      refine hU_cov (oddPart q) (by dsimp only [oddPart]; have := (hLleaf q hqL).2.2.1; omega)
        (hLleaf q hqL).2.2.2 fun p hpS => ?_
      have h1 : (oddPart q).factorization p ≤ S.sup (fun r => (oddPart q).factorization r) :=
        Finset.le_sup (f := fun r => (oddPart q).factorization r) hpS
      have h2 : S.sup (fun r => (oddPart q).factorization r) ≤ t :=
        Finset.le_sup (f := fun m => S.sup (fun r => m.factorization r)) hmM
      omega
  have hU_nn : ∀ m ∈ U, (0 : ℚ) ≤ (1 + (1 / 3 : ℚ) * chi3 m) / (m : ℚ) := by
    intro m hm
    have hnot3 := (hU_prop m hm).2.1
    have hnum : (0 : ℚ) ≤ 1 + (1 / 3 : ℚ) * chi3 m := by
      dsimp only [chi3]
      split_ifs <;> norm_num
    exact div_nonneg hnum (Nat.cast_nonneg m)
  have hsum_M_le : ∑ m ∈ M, (1 + (1 / 3 : ℚ) * chi3 m) / (m : ℚ) ≤
      (∑ m ∈ U, (1 : ℚ) / (m : ℚ)) + (1 / 3 : ℚ) * (∑ m ∈ U, chi3 m / (m : ℚ)) - 4 / 3 := by
    have h1_val : (1 + (1 / 3 : ℚ) * chi3 1) / ((1 : ℕ) : ℚ) = 4 / 3 := by
      rw [chi3_one]; norm_num
    have hins : (4 / 3 : ℚ) + ∑ m ∈ M, (1 + (1 / 3 : ℚ) * chi3 m) / (m : ℚ) =
        ∑ m ∈ insert 1 M, (1 + (1 / 3 : ℚ) * chi3 m) / (m : ℚ) := by
      rw [Finset.sum_insert h1_notM, h1_val]
    have hle_U : ∑ m ∈ insert 1 M, (1 + (1 / 3 : ℚ) * chi3 m) / (m : ℚ) ≤
        ∑ m ∈ U, (1 + (1 / 3 : ℚ) * chi3 m) / (m : ℚ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_U fun m hm _ => hU_nn m hm
    have hsplit_U : ∑ m ∈ U, (1 + (1 / 3 : ℚ) * chi3 m) / (m : ℚ) =
        (∑ m ∈ U, (1 : ℚ) / (m : ℚ)) + (1 / 3 : ℚ) * (∑ m ∈ U, chi3 m / (m : ℚ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    linarith
  -- Step 5: Bound both finite Euler products by their infinite limits (2*t+2 is even!)
  have hprod1 : ∏ p ∈ S, ∑ j ∈ range (2 * t + 1 + 1), (1 / (p : ℚ)) ^ j ≤
      ∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1) := by
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
    · exact (odd_geom_bound (hS p hp).1 1 (Or.inl rfl) t).1
    · exact (odd_geom_bound (hS p hp).1 1 (Or.inl rfl) t).2
  have hprodc : ∏ p ∈ S, ∑ j ∈ range (2 * t + 1 + 1), (chi3 p / (p : ℚ)) ^ j ≤
      ∏ p ∈ S, (p : ℚ) / ((p : ℚ) - (if p % 3 = 1 then (1 : ℚ) else if p % 3 = 2 then -1 else 0)) := by
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
    · have hpm : p % 3 = 1 ∨ p % 3 = 2 := by
        have hpr := (hS p hp).1
        have hp3 := (hS p hp).2
        by_contra hnot
        have h3 : 3 ∣ p := by omega
        exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp h3).symm
      have hcr : chi3 p = 1 ∨ chi3 p = -1 := by
        rcases hpm with h1 | h2
        · left; dsimp [chi3]; rw [if_pos h1]
        · right; dsimp [chi3]; rw [if_neg (by omega), if_pos h2]
      exact (odd_geom_bound (hS p hp).1 (chi3 p) hcr t).1
    · have hpm : p % 3 = 1 ∨ p % 3 = 2 := by
        have hpr := (hS p hp).1
        have hp3 := (hS p hp).2
        by_contra hnot
        have h3 : 3 ∣ p := by omega
        exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp h3).symm
      have hcr : chi3 p = 1 ∨ chi3 p = -1 := by
        rcases hpm with h1 | h2
        · left; dsimp [chi3]; rw [if_pos h1]
        · right; dsimp [chi3]; rw [if_neg (by omega), if_pos h2]
      exact (odd_geom_bound (hS p hp).1 (chi3 p) hcr t).2
  rw [hU_sum1, hU_sumc] at hsum_M_le
  linarith

end OMA.Proof_Erdos1052_Up95817_H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R2.H1 :=
  OMA.Proof_Erdos1052_Up95817_H1.solution_aux
