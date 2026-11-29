import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.SumPrimeReciprocals

open Finset

private def stepK (k : ℕ) : ℕ := max k ((4 ^ (k.primesBelow.card + 1)).succ)

private def iterK : ℕ → ℕ
  | 0 => 3
  | m + 1 => stepK (iterK m)

private lemma sum_recip_iterK (m : ℕ) :
    (m : ℝ) / 2 ≤ ∑ p ∈ (iterK m).primesBelow, (1 / (p : ℝ)) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_div]
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  | succ m ih =>
    set k := iterK m
    have hsub1 : k.primesBelow ⊆ (stepK k).primesBelow :=
      Nat.primesBelow_mono (le_max_left _ _)
    have hsub2 : (4 ^ (k.primesBelow.card + 1)).succ.primesBelow \ k.primesBelow ⊆
        (stepK k).primesBelow \ k.primesBelow := by
      intro p hp
      rw [mem_sdiff] at hp ⊢
      exact ⟨Nat.primesBelow_mono (le_max_right _ _) hp.1, hp.2⟩
    have hstep : (1 / 2 : ℝ) ≤ ∑ p ∈ (stepK k).primesBelow \ k.primesBelow, (1 / (p : ℝ)) :=
      (one_half_le_sum_primes_ge_one_div k).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => by positivity))
    have hsplit : ∑ p ∈ (stepK k).primesBelow, (1 / (p : ℝ)) =
        ∑ p ∈ k.primesBelow, (1 / (p : ℝ)) + ∑ p ∈ (stepK k).primesBelow \ k.primesBelow, (1 / (p : ℝ)) := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub1]
    change ((m + 1 : ℕ) : ℝ) / 2 ≤ ∑ p ∈ (stepK k).primesBelow, (1 / (p : ℝ))
    rw [hsplit, Nat.cast_add, Nat.cast_one]
    linarith

private lemma totient_prod_primes : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
    (∏ p ∈ S, p).totient = ∏ p ∈ S, (p - 1) := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | @insert p s hpns ih =>
    intro hps
    have hp : p.Prime := hps p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hps q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hs q hq)).mpr (fun hpeq => hpns (hpeq ▸ hq))
    rw [Finset.prod_insert hpns, Nat.totient_mul hcop, Nat.totient_prime hp, ih hs,
      Finset.prod_insert hpns]

private lemma prod_sub_one_le_exp (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ((∏ p ∈ S, (p - 1) : ℕ) : ℝ) ≤ ((∏ p ∈ S, p : ℕ) : ℝ) * Real.exp (- ∑ p ∈ S, (1 / (p : ℝ))) := by
  rw [Nat.cast_prod, Nat.cast_prod, ← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
  · exact Nat.cast_nonneg _
  · have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hS p hp).pos
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) * (1 - 1 / (p : ℝ)) := by
      rw [Nat.cast_sub (hS p hp).one_le, Nat.cast_one]
      field_simp
    rw [hcast]
    have hexp : 1 - 1 / (p : ℝ) ≤ Real.exp (-(1 / (p : ℝ))) := by
      linarith [Real.add_one_le_exp (-(1 / (p : ℝ)))]
    exact mul_le_mul_of_nonneg_left hexp hp_pos.le

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro A hA1
  let S := (iterK (4 * A)).primesBelow
  have hSprime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primesBelow hp
  let M := ∏ p ∈ S, p
  have hM_pos : 0 < M := Finset.prod_pos (fun p hp => (hSprime p hp).pos)
  have htot_eq : M.totient = ∏ p ∈ S, (p - 1) := totient_prod_primes S hSprime
  have htot_small : 2 * A * M.totient ≤ M := by
    have hsum : (2 * A : ℝ) ≤ ∑ p ∈ S, (1 / (p : ℝ)) := by
      have h := sum_recip_iterK (4 * A)
      push_cast at h
      linarith
    have hexp_le : Real.exp (- ∑ p ∈ S, (1 / (p : ℝ))) ≤ Real.exp (-(2 * A : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp_inv : Real.exp (-(2 * A : ℝ)) < 1 / (2 * A : ℝ) := by
      rw [Real.exp_neg, ← one_div]
      have h2A_pos : (0 : ℝ) < 2 * A := by positivity
      have h1 : (2 * A : ℝ) < Real.exp (2 * A : ℝ) := by
        linarith [Real.add_one_le_exp (2 * A : ℝ)]
      exact one_div_lt_one_div_of_lt h2A_pos h1
    have hprod_le := prod_sub_one_le_exp S hSprime
    rw [← htot_eq] at hprod_le
    have hM_real_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    have hlt_real : (2 * A : ℝ) * (M.totient : ℝ) < (M : ℝ) := by
      have h2A_pos : (0 : ℝ) < 2 * A := by positivity
      calc (2 * A : ℝ) * (M.totient : ℝ)
          ≤ (2 * A : ℝ) * ((M : ℝ) * Real.exp (- ∑ p ∈ S, (1 / (p : ℝ)))) :=
            mul_le_mul_of_nonneg_left hprod_le h2A_pos.le
        _ ≤ (2 * A : ℝ) * ((M : ℝ) * Real.exp (-(2 * A : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hM_real_pos.le) h2A_pos.le
        _ = (M : ℝ) * ((2 * A : ℝ) * Real.exp (-(2 * A : ℝ))) := by ring
        _ < (M : ℝ) * ((2 * A : ℝ) * (1 / (2 * A : ℝ))) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hexp_inv h2A_pos) hM_real_pos
        _ = (M : ℝ) := by field_simp
    have hlt_nat : 2 * A * M.totient < M := by exact_mod_cast hlt_real
    exact hlt_nat.le
  let X₀ := max (M + 1) (2 * A * (M + 1 + M.totient))
  refine ⟨X₀, fun X hX => ?_⟩
  have hXM : M + 1 ≤ X := (le_max_left _ _).trans hX
  have hX2 : 2 * A * (M + 1 + M.totient) ≤ X := (le_max_right _ _).trans hX
  have hpi_eq : ((Finset.range X).filter Nat.Prime).card = Nat.primeCounting' X := by
    rw [← Nat.primesBelow_eq_filter_range, Nat.primesBelow_card_eq_primeCounting']
  rw [hpi_eq]
  have hbound := Nat.primeCounting'_add_le hM_pos.ne' (Nat.lt_succ_self M) (X - (M + 1))
  rw [Nat.add_sub_of_le hXM] at hbound
  have hpi_M1 : Nat.primeCounting' (M + 1) ≤ M + 1 := by
    rw [← Nat.primesBelow_card_eq_primeCounting']
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  have hdiv_le : (X - (M + 1)) / M ≤ X / M := Nat.div_le_div_right (Nat.sub_le _ _)
  have hstep : Nat.primeCounting' X ≤ (M + 1 + M.totient) + M.totient * (X / M) := by
    calc Nat.primeCounting' X
        ≤ Nat.primeCounting' (M + 1) + M.totient * ((X - (M + 1)) / M + 1) := hbound
      _ ≤ (M + 1) + M.totient * (X / M + 1) :=
          Nat.add_le_add hpi_M1 (Nat.mul_le_mul_left _ (Nat.add_le_add_right hdiv_le 1))
      _ = (M + 1 + M.totient) + M.totient * (X / M) := by ring
  have h2AX : 2 * (A * Nat.primeCounting' X) ≤ 2 * X := by
    calc 2 * (A * Nat.primeCounting' X)
        = 2 * A * Nat.primeCounting' X := by ring
      _ ≤ 2 * A * ((M + 1 + M.totient) + M.totient * (X / M)) := Nat.mul_le_mul_left _ hstep
      _ = 2 * A * (M + 1 + M.totient) + (2 * A * M.totient) * (X / M) := by ring
      _ ≤ X + M * (X / M) := Nat.add_le_add hX2 (Nat.mul_le_mul_right _ htot_small)
      _ ≤ X + X := Nat.add_le_add_left (Nat.mul_div_le X M) X
      _ = 2 * X := by ring
  omega
