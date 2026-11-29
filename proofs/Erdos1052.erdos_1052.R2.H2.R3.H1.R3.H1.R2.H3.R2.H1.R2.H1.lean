import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R2_H1_R2

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R2.H3.R2.H1.R2.H1

Apply `primeFactorsList.countP` additivity twice to `A * ∏_{p ∈ P} (p + 1) = (2 ^ j * d) * ∏_{p ∈ P} p`:
1. With weight `w` (`w 2 = false`), we get `countP w A ≤ countP w d + ∑_{p ∈ P, w p} 1`.
2. With weight `v q := decide (q ∈ Q)` (`v 2 = false` since `∀ q ∈ Q, q ≠ 2`), every `p ∈ P` with
   `w p = true` has some `q ∈ Q` dividing `p + 1`, so `1 ≤ countP v (p + 1)`.
   Summing over `p ∈ P` gives `∑_{p ∈ P, w p} 1 ≤ ∑_{p ∈ P} countP v (p + 1) ≤ countP v d + Q.card`.
Combining (1) and (2) yields the desired inequality.
-/

namespace OMA.Proof_Erdos1052_Up101309_H1

open Finset

private lemma countP_primeFactorsList_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (f : ℕ → Bool) :
    (a * b).primeFactorsList.countP f =
      a.primeFactorsList.countP f + b.primeFactorsList.countP f := by
  rw [(Nat.perm_primeFactorsList_mul ha hb).countP_eq f, List.countP_append]

private lemma countP_primeFactorsList_pow {a k : ℕ} (ha : a ≠ 0) (f : ℕ → Bool) :
    (a ^ k).primeFactorsList.countP f = k * a.primeFactorsList.countP f := by
  induction k with
  | zero => simp [Nat.primeFactorsList_one]
  | succ k ih =>
    rw [pow_succ, countP_primeFactorsList_mul (pow_ne_zero k ha) ha, ih, Nat.succ_mul]

private lemma countP_primeFactorsList_prod {s : Finset ℕ} {g : ℕ → ℕ}
    (hg : ∀ x ∈ s, g x ≠ 0) (f : ℕ → Bool) :
    (∏ x ∈ s, g x).primeFactorsList.countP f = ∑ x ∈ s, (g x).primeFactorsList.countP f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.primeFactorsList_one]
  | @insert a u ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      countP_primeFactorsList_mul (hg a (mem_insert_self a u))
        (Finset.prod_ne_zero_iff.mpr fun x hx => hg x (mem_insert_of_mem hx)),
      ih fun x hx => hg x (mem_insert_of_mem hx)]

theorem solution_aux :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R2_H1_R2.H1 := by
  intro A j d P Q hA hd hP hQ w hw2 hhit hbal
  have hP_ne0 : ∀ p ∈ P, p ≠ 0 := fun p hp => (hP p hp).ne_zero
  have hP1_ne0 : ∀ p ∈ P, p + 1 ≠ 0 := fun p _ => Nat.succ_ne_zero p
  have hprodP_ne0 : (∏ p ∈ P, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr hP_ne0
  have hprodP1_ne0 : (∏ p ∈ P, (p + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hP1_ne0
  have h2j_ne0 : (2 ^ j : ℕ) ≠ 0 := pow_ne_zero j (by decide)
  have h2jd_ne0 : 2 ^ j * d ≠ 0 := mul_ne_zero h2j_ne0 hd.ne'
  have hbalance : ∀ f : ℕ → Bool, f 2 = false →
      A.primeFactorsList.countP f + ∑ p ∈ P, (p + 1).primeFactorsList.countP f =
        d.primeFactorsList.countP f + ∑ p ∈ P, if f p = true then 1 else 0 := by
    intro f hf2
    have heq := congrArg (fun n : ℕ => n.primeFactorsList.countP f) hbal
    rw [countP_primeFactorsList_mul hA.ne' hprodP1_ne0,
      countP_primeFactorsList_mul h2jd_ne0 hprodP_ne0,
      countP_primeFactorsList_mul h2j_ne0 hd.ne',
      countP_primeFactorsList_pow (by decide : (2 : ℕ) ≠ 0),
      Nat.primeFactorsList_prime Nat.prime_two,
      List.countP_singleton, hf2,
      countP_primeFactorsList_prod hP1_ne0,
      countP_primeFactorsList_prod hP_ne0] at heq
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add] at heq
    rw [heq]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Nat.primeFactorsList_prime (hP p hp), List.countP_singleton]
  have hw_eq := hbalance w hw2
  let v : ℕ → Bool := fun q => decide (q ∈ Q)
  have hv2 : v 2 = false := by
    dsimp only [v]
    rw [decide_eq_false_iff_not]
    intro h2Q
    exact (hQ 2 h2Q).2 rfl
  have hv_eq := hbalance v hv2
  have hlink : ∑ p ∈ P, (if w p = true then 1 else 0) ≤
      ∑ p ∈ P, (p + 1).primeFactorsList.countP v := by
    refine Finset.sum_le_sum fun p hp => ?_
    by_cases hwp : w p = true
    · rw [if_pos hwp]
      obtain ⟨q, hqQ, hqdvd⟩ := hhit p hp hwp
      have hqmem : q ∈ (p + 1).primeFactorsList :=
        (Nat.mem_primeFactorsList (Nat.succ_ne_zero p)).mpr ⟨(hQ q hqQ).1, hqdvd⟩
      have hvq : v q = true := decide_eq_true hqQ
      exact List.countP_pos_iff.mpr ⟨q, hqmem, hvq⟩
    · rw [if_neg hwp]; exact Nat.zero_le _
  have hQ_le : (∑ p ∈ P, if v p = true then 1 else 0) ≤ Q.card := by
    have hsub : P.filter (fun p => p ∈ Q) ⊆ Q := fun p hp => (mem_filter.mp hp).2
    have hsum_card : (∑ p ∈ P, if v p = true then 1 else 0) = (P.filter (fun p => p ∈ Q)).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [v]
      by_cases hpQ : p ∈ Q <;> simp [hpQ]
    rw [hsum_card]
    exact Finset.card_le_card hsub
  dsimp only [v] at hv_eq hlink hQ_le
  omega

end OMA.Proof_Erdos1052_Up101309_H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R2_H1_R2.H1 :=
  OMA.Proof_Erdos1052_Up101309_H1.solution_aux
