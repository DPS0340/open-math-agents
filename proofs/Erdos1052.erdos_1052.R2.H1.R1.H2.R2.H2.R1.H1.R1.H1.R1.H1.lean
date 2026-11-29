import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
Proof of `Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H2.R1.H1.R1.H1.R1.H1`:
If `n` is a unitary perfect number with at least four simple odd prime factors (`S.card ≥ 4`)
and at least one repeated odd prime factor `q ≥ 5` (`q ∈ R`), then `7 ≤ n.factorization 2`.

Proof:
From `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`, each odd prime `p ∈ S ∪ R`
contributes `v_2(1 + p ^ e_p) ≥ 1`, with `∑_{p ∈ S ∪ R} v_2(1 + p ^ e_p) ≤ a + 1` where
`a = n.factorization 2`. Since `|S| + |R| ≥ 5`, we have `4 ≤ a`. Assuming `a ≤ 6`, we bound
`∏_{p ∈ S} (1 + 1/p) * ∏_{q ∈ R} (1 + 1/q^{e_q}) = 2 * 2^a / (2^a + 1)` strictly below the
right-hand side in all three cases (`3 ∉ S ∪ R`, `3 ∈ R`, and `3 ∈ S`), using the `2`-adic
budget to limit primes `p ≡ 3 (mod 4)` in `S`.
-/

namespace ProofV2Ge7

open Finset

private lemma prod_one_add_inv_le_of_sorted {A : Finset ℕ} {B : List ℕ}
    (hB_pos : ∀ x ∈ B, 0 < x)
    (hcard : A.card ≤ B.length)
    (hA_pos : ∀ p ∈ A, 0 < p)
    (hmatch : ∀ i (hi : i < A.card),
      B[i]'(lt_of_lt_of_le hi hcard) ≤ (A.sort (· ≤ ·))[i]'(by simpa using hi)) :
    ∏ p ∈ A, ((1 : ℚ) + 1 / (p : ℚ)) ≤ (B.map fun x : ℕ => (1 : ℚ) + 1 / (x : ℚ)).prod := by
  have hlist_prod : ∀ (L : List ℕ), L.Nodup →
      ∏ p ∈ L.toFinset, ((1 : ℚ) + 1 / (p : ℚ)) =
        (L.map fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ)).prod := by
    intro L; induction L with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hnd
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
      rw [List.toFinset_cons, Finset.prod_insert (by simpa using hx),
        List.map_cons, List.prod_cons, ih hxs]
  have h1 : ∏ p ∈ A, ((1 : ℚ) + 1 / (p : ℚ)) =
      ((A.sort (· ≤ ·)).map fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ)).prod := by
    have hA_eq : A = (A.sort (· ≤ ·)).toFinset := by ext x; simp
    conv_lhs => rw [hA_eq]
    exact hlist_prod _ (A.sort_nodup (· ≤ ·))
  rw [h1]
  have hlen : (A.sort (· ≤ ·)).length = A.card := Finset.length_sort _
  have haux : ∀ (L1 L2 : List ℕ) (hL : L1.length ≤ L2.length),
      (∀ x ∈ L1, 0 < x) → (∀ x ∈ L2, 0 < x) →
      (∀ i (hi : i < L1.length), L2[i]'(lt_of_lt_of_le hi hL) ≤ L1[i]'hi) →
      (L1.map fun x : ℕ => (1 : ℚ) + 1 / (x : ℚ)).prod ≤
        (L2.map fun x : ℕ => (1 : ℚ) + 1 / (x : ℚ)).prod := by
    intro L1
    induction L1 with
    | nil =>
      intro L2 _ _ _ _
      simp only [List.map_nil, List.prod_nil]
      have hge1 : ∀ (M : List ℕ), (1 : ℚ) ≤ (M.map fun z : ℕ => (1 : ℚ) + 1 / (z : ℚ)).prod := by
        intro M; induction M with
        | nil => simp
        | cons y ys ih2 =>
          simp only [List.map_cons, List.prod_cons]
          have hy : (1 : ℚ) ≤ 1 + 1 / (y : ℚ) := by
            have : (0 : ℚ) ≤ 1 / (y : ℚ) := by positivity
            linarith
          nlinarith
      exact hge1 L2
    | cons x xs ih =>
      intro L2 hL h1 h2 hle
      cases L2 with
      | nil => exact absurd hL (by simp)
      | cons y ys =>
        simp only [List.map_cons, List.prod_cons]
        have hxy : y ≤ x := hle 0 (by simp)
        have hypos : (0 : ℚ) < y := by exact_mod_cast h2 y (by simp)
        have hterm : (1 : ℚ) + 1 / (x : ℚ) ≤ 1 + 1 / (y : ℚ) := by
          have hxyq : (y : ℚ) ≤ x := by exact_mod_cast hxy
          linarith [one_div_le_one_div_of_le hypos hxyq]
        have hxs : (xs.map fun z : ℕ => (1 : ℚ) + 1 / (z : ℚ)).prod ≤
            (ys.map fun z : ℕ => (1 : ℚ) + 1 / (z : ℚ)).prod :=
          ih ys (by simp at hL; omega) (fun z hz => h1 z (List.mem_cons_of_mem x hz))
            (fun z hz => h2 z (List.mem_cons_of_mem y hz))
            (fun i hi => by
              have hstep := hle (i + 1) (by simp; omega)
              simpa only [List.getElem_cons_succ] using hstep)
        have hnn : (0 : ℚ) ≤ (xs.map fun z : ℕ => (1 : ℚ) + 1 / (z : ℚ)).prod := by
          apply List.prod_nonneg
          intro r hr; obtain ⟨z, _, rfl⟩ := List.mem_map.mp hr; positivity
        exact mul_le_mul hterm hxs hnn (by positivity)
  exact haux (A.sort (· ≤ ·)) B (by omega)
    (fun x hx => hA_pos x ((Finset.mem_sort _).mp hx)) hB_pos
    (fun i hi => hmatch i (by omega))

private lemma prefix_le_sorted_of_filter {P : ℕ → Bool} {N : ℕ} {B L : List ℕ}
    (hfilter : (List.range N).filter P = B)
    (hL_inc : L.Pairwise (· < ·))
    (hL_ok : ∀ x ∈ L, P x = true)
    (hlen : L.length ≤ B.length) :
    ∀ i (hi : i < L.length), B[i]'(lt_of_lt_of_le hi hlen) ≤ L[i]'hi := by
  have hB_inc : B.Pairwise (· < ·) := by
    rw [← hfilter]
    exact List.Pairwise.filter _ List.pairwise_lt_range
  have hB_lt : ∀ b ∈ B, b < N := by
    intro b hb
    rw [← hfilter, List.mem_filter, List.mem_range] at hb
    exact hb.1
  intro i
  induction i with
  | zero =>
    intro hi
    by_cases hlt : L[0]'hi < N
    · have hmem : L[0]'hi ∈ B := by
        rw [← hfilter, List.mem_filter, List.mem_range]
        exact ⟨hlt, hL_ok _ (List.getElem_mem hi)⟩
      cases B with
      | nil =>
        simp only [List.length_nil] at hlen
        omega
      | cons b bs =>
        simp only [List.getElem_cons_zero]
        rcases List.mem_cons.mp hmem with hEq | htl
        · omega
        · have := (List.pairwise_cons.mp hB_inc).1 _ htl; omega
    · have := hB_lt _ (List.getElem_mem (lt_of_lt_of_le hi hlen)); omega
  | succ k ih =>
    intro hi
    have hprev : B[k]'(by omega) ≤ L[k]'(by omega) := ih (by omega)
    have hstep : L[k]'(by omega) < L[k + 1]'hi :=
      List.pairwise_iff_getElem.mp hL_inc k (k + 1) (by omega) hi (by omega)
    have hB_lt_next : B[k]'(by omega) < L[k + 1]'hi := lt_of_le_of_lt hprev hstep
    by_cases hlt : L[k + 1]'hi < N
    · have hmem : L[k + 1]'hi ∈ B := by
        rw [← hfilter, List.mem_filter, List.mem_range]
        exact ⟨hlt, hL_ok _ (List.getElem_mem hi)⟩
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
      have hjk : k < j := by
        by_contra hle
        have hle' : j ≤ k := by omega
        rcases eq_or_lt_of_le hle' with rfl | hlt'
        · omega
        · have := List.pairwise_iff_getElem.mp hB_inc j k hj (by omega) hlt'; omega
      have hge : k + 1 ≤ j := by omega
      rcases eq_or_lt_of_le hge with rfl | hlt'
      · omega
      · have := List.pairwise_iff_getElem.mp hB_inc (k + 1) j (lt_of_lt_of_le hi hlen) hj hlt'; omega
    · have := hB_lt _ (List.getElem_mem (lt_of_lt_of_le hi hlen)); omega

private lemma prod_le_take_of_filter {P : ℕ → Bool} {N k : ℕ} {B : List ℕ} {A : Finset ℕ}
    (hfilter : (List.range N).filter P = B)
    (hB_pos : ∀ x ∈ B, 0 < x)
    (hA_ok : ∀ p ∈ A, P p = true)
    (hA_pos : ∀ p ∈ A, 0 < p)
    (hcard : A.card ≤ k)
    (hk : k ≤ B.length) :
    ∏ p ∈ A, ((1 : ℚ) + 1 / (p : ℚ)) ≤
      ((B.take k).map fun x : ℕ => (1 : ℚ) + 1 / (x : ℚ)).prod := by
  have hL_inc : (A.sort (· ≤ ·)).Pairwise (· < ·) := by
    have h1 : (A.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort A (· ≤ ·)
    have hnd : (A.sort (· ≤ ·)).Nodup := A.sort_nodup (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      have hle := List.pairwise_iff_getElem.mp h1 i j hi hj hij
      have hne : (A.sort (· ≤ ·))[i]'hi ≠ (A.sort (· ≤ ·))[j]'hj := fun heq =>
        (Nat.ne_of_lt hij) ((List.Nodup.getElem_inj_iff hnd).mp heq)
      omega
  have hlen : (B.take k).length = k := List.length_take_of_le hk
  apply prod_one_add_inv_le_of_sorted (fun x hx => hB_pos x (List.mem_of_mem_take hx))
    (by omega) hA_pos
  intro i hi
  have hfull := prefix_le_sorted_of_filter hfilter hL_inc
    (fun x hx => hA_ok x ((Finset.mem_sort _).mp hx))
    (by rw [Finset.length_sort]; omega) i (by rw [Finset.length_sort]; exact hi)
  simpa using hfull

private def isPrimeGe5 (p : ℕ) : Bool :=
  decide (Nat.Prime p) && decide (5 ≤ p)

private def isPrime1Mod4 (p : ℕ) : Bool :=
  decide (Nat.Prime p) && (p % 4 == 1)

private lemma ok_primeGe5 :
    (List.range 20).filter isPrimeGe5 = [5, 7, 11, 13, 17, 19] := by decide

private lemma ok_prime1Mod4 :
    (List.range 40).filter isPrime1Mod4 = [5, 13, 17, 29, 37] := by decide

private lemma prod_R_le_pow {R : Finset ℕ} {e : ℕ → ℕ}
    (hR : ∀ q ∈ R, 5 ≤ q ∧ 2 ≤ e q) :
    ∏ q ∈ R, ((1 : ℚ) + 1 / ((q : ℚ) ^ e q)) ≤ (26 / 25 : ℚ) ^ R.card := by
  calc
    ∏ q ∈ R, ((1 : ℚ) + 1 / ((q : ℚ) ^ e q))
        ≤ ∏ _q ∈ R, (26 / 25 : ℚ) := by
          refine Finset.prod_le_prod (fun q _ => by positivity) fun q hq => ?_
          obtain ⟨hq5, hqe⟩ := hR q hq
          have h25 : (25 : ℚ) ≤ (q : ℚ) ^ e q := by
            have h1 : (25 : ℕ) ≤ q ^ 2 := by nlinarith
            have h2 : q ^ 2 ≤ q ^ e q := Nat.pow_le_pow_right (by omega) hqe
            exact_mod_cast le_trans h1 h2
          have hinv : (1 : ℚ) / ((q : ℚ) ^ e q) ≤ 1 / 25 :=
            one_div_le_one_div_of_le (by norm_num) h25
          linarith
    _ = (26 / 25 : ℚ) ^ R.card := by rw [Finset.prod_const]

private lemma prod_R_pair_le {R : Finset ℕ} {e : ℕ → ℕ}
    (hR : ∀ q ∈ R, q.Prime ∧ 5 ≤ q ∧ 2 ≤ e q) (hcard : R.card = 2) :
    ∏ q ∈ R, ((1 : ℚ) + 1 / ((q : ℚ) ^ e q)) ≤ (26 / 25 : ℚ) * (50 / 49 : ℚ) := by
  obtain ⟨q1, q2, hne, rfl⟩ := Finset.card_eq_two.mp hcard
  rw [Finset.prod_pair hne]
  have h1 := hR q1 (by simp)
  have h2 := hR q2 (by simp)
  have hle : ∀ q : ℕ, 5 ≤ q → 2 ≤ e q → (1 : ℚ) + 1 / ((q : ℚ) ^ e q) ≤ 26 / 25 := fun q hq5 hqe => by
    have h25 : (25 : ℚ) ≤ (q : ℚ) ^ e q := by
      exact_mod_cast le_trans (by nlinarith : 25 ≤ q ^ 2) (Nat.pow_le_pow_right (by omega) hqe)
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 25) h25]
  have hle7 : ∀ q : ℕ, 7 ≤ q → 2 ≤ e q → (1 : ℚ) + 1 / ((q : ℚ) ^ e q) ≤ 50 / 49 := fun q hq7 hqe => by
    have h49 : (49 : ℚ) ≤ (q : ℚ) ^ e q := by
      exact_mod_cast le_trans (by nlinarith : 49 ≤ q ^ 2) (Nat.pow_le_pow_right (by omega) hqe)
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 49) h49]
  have hq_ge7 : 7 ≤ q1 ∨ 7 ≤ q2 := by
    by_contra h
    push Not at h
    have h1ne6 : q1 ≠ 6 := fun h6 => absurd (h6 ▸ h1.1) (by decide)
    have h2ne6 : q2 ≠ 6 := fun h6 => absurd (h6 ▸ h2.1) (by decide)
    omega
  rcases hq_ge7 with h7 | h7
  · have ha := hle7 q1 h7 h1.2.2
    have hb := hle q2 h2.2.1 h2.2.2
    have hnn1 : (0 : ℚ) ≤ 1 + 1 / ((q1 : ℚ) ^ e q1) := by positivity
    have hnn2 : (0 : ℚ) ≤ 1 + 1 / ((q2 : ℚ) ^ e q2) := by positivity
    nlinarith
  · have ha := hle q1 h1.2.1 h1.2.2
    have hb := hle7 q2 h7 h2.2.2
    have hnn1 : (0 : ℚ) ≤ 1 + 1 / ((q1 : ℚ) ^ e q1) := by positivity
    have hnn2 : (0 : ℚ) ≤ 1 + 1 / ((q2 : ℚ) ^ e q2) := by positivity
    nlinarith

private lemma prod_T_at_most_one_3mod4 {T : Finset ℕ} {k : ℕ}
    (hT_pr : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 7)
    (hcard : T.card ≤ k) (hk1 : 1 ≤ k) (hk5 : k ≤ 5)
    (h3mod4 : (T.filter fun p => p % 4 = 3).card ≤ 1) :
    ∏ p ∈ T, ((1 : ℚ) + 1 / (p : ℚ)) ≤
      (12 / 11 : ℚ) * ((([5, 13, 17, 29, 37] : List ℕ).take (k - 1)).map
        fun x : ℕ => (1 : ℚ) + 1 / (x : ℚ)).prod ∨
      ∏ p ∈ T, ((1 : ℚ) + 1 / (p : ℚ)) ≤
      ((([5, 13, 17, 29, 37] : List ℕ).take k).map
        fun x : ℕ => (1 : ℚ) + 1 / (x : ℚ)).prod := by
  classical
  let T3 := T.filter fun p => p % 4 = 3
  let T1 := T.filter fun p => p % 4 ≠ 3
  have hT1_ok : ∀ p ∈ T1, isPrime1Mod4 p = true := fun p hp => by
    obtain ⟨hpT, hpne3⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpr, hp2, _, _⟩ := hT_pr p hpT
    have hodd := Nat.odd_iff.mp (hpr.odd_of_ne_two hp2)
    have hmod : p % 4 = 1 := by omega
    simp [isPrime1Mod4, hpr, hmod]
  by_cases hne : T3.Nonempty
  · left
    obtain ⟨p3, hp3⟩ := hne
    have hT3_eq : T3 = {p3} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hp3, fun x hx => Finset.card_le_one.mp h3mod4 x hx p3 hp3⟩
    have hp3_T : p3 ∈ T := (Finset.mem_filter.mp hp3).1
    have hp3_m : p3 % 4 = 3 := (Finset.mem_filter.mp hp3).2
    obtain ⟨hp3_pr, hp3_2, hp3_3, hp3_7⟩ := hT_pr p3 hp3_T
    have hp3_ge11 : 11 ≤ p3 := by
      have := hp3_pr.two_le; omega
    have hsplit : T = insert p3 T1 := by
      ext x; simp only [Finset.mem_insert, T1, Finset.mem_filter]
      constructor
      · intro hx
        by_cases hm : x % 4 = 3
        · left
          have : x ∈ T3 := Finset.mem_filter.mpr ⟨hx, hm⟩
          rw [hT3_eq, Finset.mem_singleton] at this; exact this
        · right; exact ⟨hx, hm⟩
      · rintro (rfl | ⟨hx, _⟩)
        · exact hp3_T
        · exact hx
    have hp3_not : p3 ∉ T1 := fun h => (Finset.mem_filter.mp h).2 hp3_m
    have hT1_card : T1.card ≤ k - 1 := by
      have := congrArg Finset.card hsplit
      rw [Finset.card_insert_of_notMem hp3_not] at this; omega
    rw [hsplit, Finset.prod_insert hp3_not]
    have hp3_le : (1 : ℚ) + 1 / (p3 : ℚ) ≤ 12 / 11 := by
      have h11 : (11 : ℚ) ≤ p3 := by exact_mod_cast hp3_ge11
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 11) h11]
    have hT1_le := prod_le_take_of_filter ok_prime1Mod4 (by decide) hT1_ok
      (fun p hp => (hT_pr p (Finset.mem_filter.mp hp).1).1.pos) hT1_card (by simp; omega)
    exact mul_le_mul hp3_le hT1_le (Finset.prod_nonneg fun _ _ => by positivity) (by norm_num)
  · right
    have hT_eq : T = T1 := by
      ext x; simp only [T1, Finset.mem_filter, iff_self_and]
      intro hx hm
      exact hne ⟨x, Finset.mem_filter.mpr ⟨hx, hm⟩⟩
    rw [hT_eq]
    exact prod_le_take_of_filter ok_prime1Mod4 (by decide) hT1_ok
      (fun p hp => (hT_pr p (Finset.mem_filter.mp hp).1).1.pos)
      (by rw [← hT_eq]; exact hcard) (by simp; omega)

theorem main_proof :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.H1 := by
  classical
  intro n hn
  dsimp only
  intro hS4 hR5
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  set a := n.factorization 2
  by_contra ha_lt
  have ha_le6 : a ≤ 6 := by omega
  obtain ⟨hn_pos, hsum_udiv⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  have hprod : ∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x) = 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn_pos.ne']
    exact hsum_udiv
  have hdisj : Disjoint S R := by
    rw [Finset.disjoint_left]
    intro x hxS hxR
    exact (Finset.mem_filter.mp hxR).2.2 (Finset.mem_filter.mp hxS).2.2
  have hSR_eq : n.primeFactors.erase 2 = S ∪ R := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_union, S, R, Finset.mem_filter]
    tauto
  have hR_ge1 : 1 ≤ R.card := by
    obtain ⟨q, hqR, _⟩ := hR5
    exact Finset.one_le_card.mpr ⟨q, hqR⟩
  have hbud := OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.two_adic_budget hn
  change S.card + R.card ≤ a + 1 at hbud
  have ha_ge4 : 4 ≤ a := by omega
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn_pos.ne'⟩
  -- 2-adic valuation sum bound on S ∪ R!
  have hv2_ge1 : ∀ x ∈ S ∪ R, 1 ≤ (1 + x ^ n.factorization x).factorization 2 := by
    intro x hx
    have hx_er : x ∈ n.primeFactors.erase 2 := hSR_eq ▸ hx
    have hxp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hx_er).2
    have hx2 := (Finset.mem_erase.mp hx_er).1
    have hodd : Odd (x ^ n.factorization x) := (hxp.odd_of_ne_two hx2).pow
    obtain ⟨k, hk⟩ := hodd
    exact Nat.prime_two.factorization_pos_of_dvd (by positivity) ⟨k + 1, by omega⟩
  have hv2_sum_le : ∑ x ∈ S ∪ R, (1 + x ^ n.factorization x).factorization 2 ≤ a + 1 := by
    have hfac_2n : (2 * n).factorization 2 = a + 1 := by
      rw [Nat.factorization_mul (by decide) hn_pos.ne', Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two, add_comm]
    have hfac_prod : (∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x)).factorization 2 =
        ∑ x ∈ n.primeFactors, (1 + x ^ n.factorization x).factorization 2 := by
      rw [Nat.factorization_prod (fun x _ => by positivity), Finsupp.finsetSum_apply]
    have hsub : S ∪ R ⊆ n.primeFactors := by
      rw [← hSR_eq]; exact Finset.erase_subset 2 n.primeFactors
    calc ∑ x ∈ S ∪ R, (1 + x ^ n.factorization x).factorization 2
        ≤ ∑ x ∈ n.primeFactors, (1 + x ^ n.factorization x).factorization 2 :=
          Finset.sum_le_sum_of_subset hsub
      _ = a + 1 := by rw [← hfac_prod, hprod, hfac_2n]
  -- Rational product identity:
  -- (∏ p ∈ S, (1 + 1/p)) * (∏ q ∈ R, (1 + 1/q^(e q))) = 2 * 2^a / (2^a + 1)!
  have hS_prop : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ n.factorization p = 1 := fun p hp => by
    obtain ⟨hpf, hp2, hpe⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hpf, hp2, hpe⟩
  have hR_prop : ∀ q ∈ R, q.Prime ∧ q ≠ 2 ∧ 2 ≤ n.factorization q := fun q hq => by
    obtain ⟨hpf, hq2, hqe⟩ := Finset.mem_filter.mp hq
    have hqp := Nat.prime_of_mem_primeFactors hpf
    have hpos := hqp.factorization_pos_of_dvd hn_pos.ne' (Nat.dvd_of_mem_primeFactors hpf)
    exact ⟨hqp, hq2, by omega⟩
  have hrat : (∏ p ∈ S, ((1 : ℚ) + 1 / (p : ℚ))) *
      (∏ q ∈ R, ((1 : ℚ) + 1 / ((q : ℚ) ^ n.factorization q))) =
      2 * (2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1) := by
    have hpf_eq : n.primeFactors = insert 2 (S ∪ R) := by
      rw [← hSR_eq, Finset.insert_erase h2mem]
    have h2not : 2 ∉ S ∪ R := by rw [← hSR_eq]; exact Finset.notMem_erase 2 n.primeFactors
    have hn_fac : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Nat.prod_primeFactors_pow_factorization hn_pos.ne'
    have hq_eq : (∏ p ∈ n.primeFactors, ((1 : ℚ) + (p : ℚ) ^ n.factorization p)) =
        2 * ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by
      have hnat : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
          2 * ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
        calc ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := hprod
          _ = 2 * ∏ p ∈ n.primeFactors, p ^ n.factorization p := by rw [← hn_fac]
      have h1 : ((∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) : ℕ) : ℚ) =
          ((2 * ∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℚ) := congrArg Nat.cast hnat
      push_cast at h1; exact h1
    have hdiv_prod : ∏ p ∈ n.primeFactors, ((1 : ℚ) + 1 / ((p : ℚ) ^ n.factorization p)) = 2 := by
      have hden_pos : (0 : ℚ) < ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p :=
        Finset.prod_pos fun p hp => pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos) _
      rw [← mul_left_inj' hden_pos.ne', ← Finset.prod_mul_distrib]
      have hcongr : ∏ p ∈ n.primeFactors, (((1 : ℚ) + 1 / ((p : ℚ) ^ n.factorization p)) *
          (p : ℚ) ^ n.factorization p) =
          ∏ p ∈ n.primeFactors, ((1 : ℚ) + (p : ℚ) ^ n.factorization p) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hne : ((p : ℚ) ^ n.factorization p) ≠ 0 :=
          pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
        field_simp [hne]; ring
      rw [hcongr, hq_eq]
    rw [hpf_eq, Finset.prod_insert h2not, Finset.prod_union hdisj] at hdiv_prod
    have hS_congr : ∏ p ∈ S, ((1 : ℚ) + 1 / ((p : ℚ) ^ n.factorization p)) =
        ∏ p ∈ S, ((1 : ℚ) + 1 / (p : ℚ)) :=
      Finset.prod_congr rfl fun p hp => by rw [(hS_prop p hp).2.2, pow_one]
    rw [hS_congr] at hdiv_prod
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
    have hden2 : ((1 : ℚ) + 1 / (2 : ℚ) ^ a) = ((2 : ℚ) ^ a + 1) / (2 : ℚ) ^ a := by
      field_simp [h2pos.ne']
    have hdiv_prod' : ((1 : ℚ) + 1 / (2 : ℚ) ^ a) *
        ((∏ p ∈ S, ((1 : ℚ) + 1 / (p : ℚ))) *
          ∏ q ∈ R, ((1 : ℚ) + 1 / ((q : ℚ) ^ n.factorization q))) = 2 := by
      simpa [a] using hdiv_prod
    rw [hden2] at hdiv_prod'
    have hden_ne : ((2 : ℚ) ^ a + 1) / (2 : ℚ) ^ a ≠ 0 := by positivity
    rw [← mul_right_inj' hden_ne]
    calc (((2 : ℚ) ^ a + 1) / (2 : ℚ) ^ a) *
          ((∏ p ∈ S, ((1 : ℚ) + 1 / (p : ℚ))) *
            ∏ q ∈ R, ((1 : ℚ) + 1 / ((q : ℚ) ^ n.factorization q)))
        = 2 := hdiv_prod'
      _ = (((2 : ℚ) ^ a + 1) / (2 : ℚ) ^ a) * (2 * (2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1)) := by
          field_simp [h2pos.ne', (show (2 : ℚ) ^ a + 1 ≠ 0 by positivity)]
  -- Helper: monotonicity of 2 * 2^a / (2^a + 1)
  have htarget_ge : ∀ a0 : ℕ, a0 ≤ a →
      2 * (2 : ℚ) ^ a0 / ((2 : ℚ) ^ a0 + 1) ≤
        (∏ p ∈ S, ((1 : ℚ) + 1 / (p : ℚ))) *
          (∏ q ∈ R, ((1 : ℚ) + 1 / ((q : ℚ) ^ n.factorization q))) := by
    intro a0 ha0
    rw [hrat]
    have hpow : (2 : ℚ) ^ a0 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha0
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  -- Helper: v2 lower bounds on S
  have hv2_S_3mod4 : ∀ p ∈ S, p % 4 = 3 → 2 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp hm
    rw [(hS_prop p hp).2.2, pow_one]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp (by omega : 2 ^ 2 ∣ 1 + p)
  have hv2_S_7 : 7 ∈ S → 3 ≤ (1 + 7 ^ n.factorization 7).factorization 2 := fun h7 => by
    rw [(hS_prop 7 h7).2.2, pow_one]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by decide)).mp (by decide : 2 ^ 3 ∣ 1 + 7)
  -- Helper: excess 2-adic budget on a subset T ⊆ S given sum_{x ∈ T} v2(x) ≤ T.card + excess
  have hexcess_S : ∀ T : Finset ℕ, T ⊆ S →
      (∀ e : ℕ, ∑ x ∈ T, (1 + x ^ n.factorization x).factorization 2 ≤ T.card + e →
        (T.filter fun p => p % 4 = 3).card ≤ e ∧ (e ≤ 1 → 7 ∉ T)) := by
    intro T hTS e hsum
    let T3 := T.filter fun p => p % 4 = 3
    have hT3_le : T.card + T3.card ≤ ∑ x ∈ T, (1 + x ^ n.factorization x).factorization 2 := by
      have h1 : ∑ x ∈ T, (1 + if x % 4 = 3 then 1 else 0) ≤
          ∑ x ∈ T, (1 + x ^ n.factorization x).factorization 2 := by
        refine Finset.sum_le_sum fun x hx => ?_
        by_cases hm : x % 4 = 3
        · simp only [if_pos hm]; exact hv2_S_3mod4 x (hTS hx) hm
        · simp only [if_neg hm, add_zero]
          exact hv2_ge1 x (Finset.mem_union_left R (hTS hx))
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        ← Finset.card_filter] at h1
      exact h1
    refine ⟨by dsimp only [T3] at hT3_le; omega, fun he1 h7T => ?_⟩
    have h7_val : 3 ≤ (1 + 7 ^ n.factorization 7).factorization 2 := hv2_S_7 (hTS h7T)
    have hrest : (T.erase 7).card ≤ ∑ x ∈ T.erase 7, (1 + x ^ n.factorization x).factorization 2 := by
      calc (T.erase 7).card = ∑ _x ∈ T.erase 7, 1 := by simp
        _ ≤ ∑ x ∈ T.erase 7, (1 + x ^ n.factorization x).factorization 2 :=
            Finset.sum_le_sum fun x hx => hv2_ge1 x (Finset.mem_union_left R (hTS (Finset.mem_erase.mp hx).2))
    have hadd := Finset.add_sum_erase T (fun x => (1 + x ^ n.factorization x).factorization 2) h7T
    have hcard_er := Finset.card_erase_of_mem h7T
    omega
  -- Split into three cases: 3 ∈ S, 3 ∈ R, or 3 ∉ S ∪ R!
  by_cases h3S : 3 ∈ S
  · -- Case 1: 3 ∈ S (contributes v_2(4) = 2!)
    have h3_notR : 3 ∉ R := Finset.disjoint_left.mp hdisj h3S
    have hR_ge5 : ∀ q ∈ R, q.Prime ∧ 5 ≤ q ∧ 2 ≤ n.factorization q := fun q hq => by
      obtain ⟨hqp, hq2, hqe⟩ := hR_prop q hq
      have hq3 : q ≠ 3 := fun h => h3_notR (h ▸ hq)
      have hq4 : q ≠ 4 := fun h => absurd (h ▸ hqp) (by decide)
      have := hqp.two_le
      exact ⟨hqp, by omega, hqe⟩
    let S' := S.erase 3
    have hS'_card : 3 ≤ S'.card := by
      have hce : S'.card = S.card - 1 := Finset.card_erase_of_mem h3S
      omega
    have hS'_sub : S' ⊆ S := Finset.erase_subset 3 S
    have hv2_3 : 2 ≤ (1 + 3 ^ n.factorization 3).factorization 2 := hv2_S_3mod4 3 h3S (by decide)
    have h3_sum : 2 + (∑ x ∈ S', (1 + x ^ n.factorization x).factorization 2) + R.card ≤ a + 1 := by
      have hR_le : R.card ≤ ∑ x ∈ R, (1 + x ^ n.factorization x).factorization 2 := by
        calc R.card = ∑ _x ∈ R, 1 := by simp
          _ ≤ ∑ x ∈ R, (1 + x ^ n.factorization x).factorization 2 :=
              Finset.sum_le_sum fun x hx => hv2_ge1 x (Finset.mem_union_right S hx)
      rw [Finset.sum_union hdisj] at hv2_sum_le
      have h3er : (1 + 3 ^ n.factorization 3).factorization 2 +
          ∑ x ∈ S', (1 + x ^ n.factorization x).factorization 2 =
          ∑ x ∈ S, (1 + x ^ n.factorization x).factorization 2 :=
        Finset.add_sum_erase S (fun x => (1 + x ^ n.factorization x).factorization 2) h3S
      omega
    have hS'_le_sum : S'.card ≤ ∑ x ∈ S', (1 + x ^ n.factorization x).factorization 2 := by
      calc S'.card = ∑ _x ∈ S', 1 := by simp
        _ ≤ ∑ x ∈ S', (1 + x ^ n.factorization x).factorization 2 :=
            Finset.sum_le_sum fun x hx => hv2_ge1 x (Finset.mem_union_left R (hS'_sub hx))
    have ha_ge5 : 5 ≤ a := by omega
    have hS_prod : ∏ p ∈ S, ((1 : ℚ) + 1 / (p : ℚ)) =
        (4 / 3 : ℚ) * ∏ p ∈ S', ((1 : ℚ) + 1 / (p : ℚ)) := by
      have h := (Finset.mul_prod_erase S (fun p => (1 : ℚ) + 1 / (p : ℚ)) h3S).symm
      have h3q : (1 : ℚ) + 1 / ((3 : ℕ) : ℚ) = 4 / 3 := by norm_num
      rw [h3q] at h; exact h
    by_cases ha5 : a = 5
    · -- Subcase a = 5: S'.card = 3, R.card = 1, excess = 0 (all p ∈ S' are 1 mod 4)!
      have hS'3 : S'.card = 3 := by omega
      have hR1 : R.card = 1 := by omega
      have hex := hexcess_S S' hS'_sub 0 (by omega)
      have hS'_ok : ∀ p ∈ S', isPrime1Mod4 p = true := fun p hp => by
        obtain ⟨hpr, hp2, _⟩ := hS_prop p (hS'_sub hp)
        have hodd := Nat.odd_iff.mp (hpr.odd_of_ne_two hp2)
        have hne3 : p % 4 ≠ 3 := fun hm => by
          have : p ∈ S'.filter (fun x => x % 4 = 3) := Finset.mem_filter.mpr ⟨hp, hm⟩
          have hempty : S'.filter (fun x => x % 4 = 3) = ∅ := Finset.card_eq_zero.mp (by omega)
          rw [hempty] at this; exact Finset.notMem_empty p this
        simp [isPrime1Mod4, hpr, (by omega : p % 4 = 1)]
      have h1 := prod_le_take_of_filter ok_prime1Mod4 (by decide) hS'_ok
        (fun p hp => (hS_prop p (hS'_sub hp)).1.pos) (by omega : S'.card ≤ 3) (by decide)
      have h2 := prod_R_le_pow (e := n.factorization) (fun q hq => ⟨(hR_ge5 q hq).2.1, (hR_ge5 q hq).2.2⟩)
      rw [hR1, pow_one] at h2
      have hlo := htarget_ge 5 (by omega)
      rw [hS_prod, mul_assoc] at hlo
      have hnnR : (0 : ℚ) ≤ ∏ q ∈ R, ((1 : ℚ) + 1 / ((q : ℚ) ^ n.factorization q)) :=
        Finset.prod_nonneg fun _ _ => by positivity
      have hm := mul_le_mul h1 h2 hnnR (by norm_num)
      norm_num at hm hlo; linarith
    · -- Subcase a = 6: target = 128/65!
      have ha6 : a = 6 := by omega
      have hlo := htarget_ge 6 (by omega)
      rw [hS_prod, mul_assoc] at hlo
      have hnnR : (0 : ℚ) ≤ ∏ q ∈ R, ((1 : ℚ) + 1 / ((q : ℚ) ^ n.factorization q)) :=
        Finset.prod_nonneg fun _ _ => by positivity
      by_cases hsum5 : S'.card + R.card = 5
      · -- Excess 0: all p ∈ S' are 1 mod 4! Either (|S'|=4, |R|=1) or (|S'|=3, |R|=2)!
        have hex := hexcess_S S' hS'_sub 0 (by omega)
        have hS'_ok : ∀ p ∈ S', isPrime1Mod4 p = true := fun p hp => by
          obtain ⟨hpr, hp2, _⟩ := hS_prop p (hS'_sub hp)
          have hodd := Nat.odd_iff.mp (hpr.odd_of_ne_two hp2)
          have hne3 : p % 4 ≠ 3 := fun hm => by
            have : p ∈ S'.filter (fun x => x % 4 = 3) := Finset.mem_filter.mpr ⟨hp, hm⟩
            have hempty : S'.filter (fun x => x % 4 = 3) = ∅ := Finset.card_eq_zero.mp (by omega)
            rw [hempty] at this; exact Finset.notMem_empty p this
          simp [isPrime1Mod4, hpr, (by omega : p % 4 = 1)]
        by_cases hR1 : R.card = 1
        · have h1 := prod_le_take_of_filter ok_prime1Mod4 (by decide) hS'_ok
            (fun p hp => (hS_prop p (hS'_sub hp)).1.pos) (by omega : S'.card ≤ 4) (by decide)
          have h2 := prod_R_le_pow (e := n.factorization) (fun q hq => ⟨(hR_ge5 q hq).2.1, (hR_ge5 q hq).2.2⟩)
          rw [hR1, pow_one] at h2
          have hm := mul_le_mul h1 h2 hnnR (by norm_num)
          norm_num at hm hlo; linarith
        · have hR2 : R.card = 2 := by omega
          have h1 := prod_le_take_of_filter ok_prime1Mod4 (by decide) hS'_ok
            (fun p hp => (hS_prop p (hS'_sub hp)).1.pos) (by omega : S'.card ≤ 3) (by decide)
          have h2 := prod_R_pair_le (e := n.factorization) hR_ge5 hR2
          have hm := mul_le_mul h1 h2 hnnR (by norm_num)
          norm_num at hm hlo; linarith
      · -- S'.card = 3, R.card = 1, excess ≤ 1 (7 ∉ S', at most one 3 mod 4 in S')!
        have hS'3 : S'.card = 3 := by omega
        have hR1 : R.card = 1 := by omega
        have hex := hexcess_S S' hS'_sub 1 (by omega)
        have h7not : 7 ∉ S' := hex.2 (by omega)
        have hS'_pr : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 7 := fun p hp =>
          ⟨(hS_prop p (hS'_sub hp)).1, (hS_prop p (hS'_sub hp)).2.1,
            (Finset.mem_erase.mp hp).1, fun h => h7not (h ▸ hp)⟩
        have h1 := prod_T_at_most_one_3mod4 hS'_pr (by omega : S'.card ≤ 3) (by decide) (by decide) hex.1
        have h2 := prod_R_le_pow (e := n.factorization) (fun q hq => ⟨(hR_ge5 q hq).2.1, (hR_ge5 q hq).2.2⟩)
        rw [hR1, pow_one] at h2
        rcases h1 with h1a | h1b
        · have hm := mul_le_mul h1a h2 hnnR (by norm_num)
          norm_num at hm hlo; linarith
        · have hm := mul_le_mul h1b h2 hnnR (by norm_num)
          norm_num at hm hlo; linarith
  · -- Case 2 & 3: 3 ∉ S!
    have hlo := htarget_ge 4 ha_ge4
    have hnnS : (0 : ℚ) ≤ ∏ p ∈ S, ((1 : ℚ) + 1 / (p : ℚ)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hnnR : (0 : ℚ) ≤ ∏ q ∈ R, ((1 : ℚ) + 1 / ((q : ℚ) ^ n.factorization q)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    by_cases h3R : 3 ∈ R
    · -- Case 2: 3 ∈ R (so R has 3 and some q ≥ 5 => R.card ≥ 2, S.card ≥ 4, excess ≤ 1!)
      let R' := R.erase 3
      have hR'_ge1 : 1 ≤ R'.card := by
        obtain ⟨q, hqR, hq5⟩ := hR5
        exact Finset.one_le_card.mpr ⟨q, Finset.mem_erase.mpr ⟨by omega, hqR⟩⟩
      have hR_card_ge2 : 2 ≤ R.card := by
        have hce : R'.card = R.card - 1 := Finset.card_erase_of_mem h3R
        omega
      have hR'_ge5 : ∀ q ∈ R', 5 ≤ q ∧ 2 ≤ n.factorization q := fun q hq => by
        obtain ⟨hq3, hqR⟩ := Finset.mem_erase.mp hq
        obtain ⟨hqp, hq2, hqe⟩ := hR_prop q hqR
        have hq4 : q ≠ 4 := fun h => absurd (h ▸ hqp) (by decide)
        have := hqp.two_le
        exact ⟨by omega, hqe⟩
      have hR_prod_le : ∏ q ∈ R, ((1 : ℚ) + 1 / ((q : ℚ) ^ n.factorization q)) ≤
          (10 / 9 : ℚ) * (26 / 25 : ℚ) ^ R'.card := by
        rw [← Finset.mul_prod_erase R (fun q => (1 : ℚ) + 1 / ((q : ℚ) ^ n.factorization q)) h3R]
        have h3_le : (1 : ℚ) + 1 / ((3 : ℚ) ^ n.factorization 3) ≤ 10 / 9 := by
          have h9 : (9 : ℚ) ≤ (3 : ℚ) ^ n.factorization 3 := by
            exact_mod_cast le_trans (by decide : 9 ≤ 3 ^ 2)
              (Nat.pow_le_pow_right (by decide) (hR_prop 3 h3R).2.2)
          linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 9) h9]
        have hR'_le := prod_R_le_pow (e := n.factorization) hR'_ge5
        exact mul_le_mul h3_le hR'_le (Finset.prod_nonneg fun _ _ => by positivity) (by norm_num)
      have hS_sum : ∑ x ∈ S, (1 + x ^ n.factorization x).factorization 2 + R.card ≤ 7 := by
        have hR_le : R.card ≤ ∑ x ∈ R, (1 + x ^ n.factorization x).factorization 2 := by
          calc R.card = ∑ _x ∈ R, 1 := by simp
            _ ≤ ∑ x ∈ R, (1 + x ^ n.factorization x).factorization 2 :=
                Finset.sum_le_sum fun x hx => hv2_ge1 x (Finset.mem_union_right S hx)
        rw [Finset.sum_union hdisj] at hv2_sum_le
        omega
      have hR'_card_eq : R'.card = R.card - 1 := Finset.card_erase_of_mem h3R
      by_cases htot7 : S.card + R.card = 7
      · -- Excess 0: all p ∈ S are 1 mod 4! Either (|S|=5, |R'|=1) or (|S|=4, |R'|=2)!
        have hex := hexcess_S S (Finset.Subset.refl S) 0 (by omega)
        have hS_ok : ∀ p ∈ S, isPrime1Mod4 p = true := fun p hp => by
          obtain ⟨hpr, hp2, _⟩ := hS_prop p hp
          have hodd := Nat.odd_iff.mp (hpr.odd_of_ne_two hp2)
          have hne3 : p % 4 ≠ 3 := fun hm => by
            have : p ∈ S.filter (fun x => x % 4 = 3) := Finset.mem_filter.mpr ⟨hp, hm⟩
            have hempty : S.filter (fun x => x % 4 = 3) = ∅ := Finset.card_eq_zero.mp (by omega)
            rw [hempty] at this; exact Finset.notMem_empty p this
          simp [isPrime1Mod4, hpr, (by omega : p % 4 = 1)]
        by_cases hR2 : R.card = 2
        · have h1 := prod_le_take_of_filter ok_prime1Mod4 (by decide) hS_ok
            (fun p hp => (hS_prop p hp).1.pos) (by omega : S.card ≤ 5) (by decide)
          have hR'1 : R'.card = 1 := by omega
          rw [hR'1, pow_one] at hR_prod_le
          have hm := mul_le_mul h1 hR_prod_le hnnR (by norm_num)
          norm_num at hm hlo; linarith
        · have hR3 : R.card = 3 := by omega
          have h1 := prod_le_take_of_filter ok_prime1Mod4 (by decide) hS_ok
            (fun p hp => (hS_prop p hp).1.pos) (by omega : S.card ≤ 4) (by decide)
          have hR'2 : R'.card = 2 := by omega
          rw [hR'2] at hR_prod_le
          have hm := mul_le_mul h1 hR_prod_le hnnR (by norm_num)
          norm_num at hm hlo; linarith
      · -- S.card = 4, R.card = 2 (R'.card = 1), excess ≤ 1!
        have hS_eq4 : S.card = 4 := by omega
        have hR_eq2 : R.card = 2 := by omega
        have hex := hexcess_S S (Finset.Subset.refl S) 1 (by omega)
        have h7not : 7 ∉ S := hex.2 (by omega)
        have hS_pr : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 7 := fun p hp =>
          ⟨(hS_prop p hp).1, (hS_prop p hp).2.1, fun h => h3S (h ▸ hp), fun h => h7not (h ▸ hp)⟩
        have h1 := prod_T_at_most_one_3mod4 hS_pr (by omega : S.card ≤ 4) (by decide) (by decide) hex.1
        have hR'1 : R'.card = 1 := by omega
        rw [hR'1, pow_one] at hR_prod_le
        rcases h1 with h1a | h1b
        · have hm := mul_le_mul h1a hR_prod_le hnnR (by norm_num)
          norm_num at hm hlo; linarith
        · have hm := mul_le_mul h1b hR_prod_le hnnR (by norm_num)
          norm_num at hm hlo; linarith
    · -- Case 3: 3 ∉ S and 3 ∉ R! Every p ∈ S and every q ∈ R is ≥ 5!
      have hS_ok : ∀ p ∈ S, isPrimeGe5 p = true := fun p hp => by
        obtain ⟨hpr, hp2, _⟩ := hS_prop p hp
        have hp3 : p ≠ 3 := fun h => h3S (h ▸ hp)
        have hp4 : p ≠ 4 := fun h => absurd (h ▸ hpr) (by decide)
        have := hpr.two_le
        simp [isPrimeGe5, hpr, (by omega : 5 ≤ p)]
      have hR_ge5 : ∀ q ∈ R, 5 ≤ q ∧ 2 ≤ n.factorization q := fun q hq => by
        obtain ⟨hqp, hq2, hqe⟩ := hR_prop q hq
        have hq3 : q ≠ 3 := fun h => h3R (h ▸ hq)
        have hq4 : q ≠ 4 := fun h => absurd (h ▸ hqp) (by decide)
        have := hqp.two_le
        exact ⟨by omega, hqe⟩
      have hR_le := prod_R_le_pow (e := n.factorization) hR_ge5
      have hR_le3 : R.card ≤ 3 := by omega
      interval_cases hRc : R.card
      · have h1 := prod_le_take_of_filter ok_primeGe5 (by decide) hS_ok
          (fun p hp => (hS_prop p hp).1.pos) (by omega : S.card ≤ 6) (by decide)
        have hm := mul_le_mul h1 hR_le hnnR (by norm_num)
        norm_num at hm hlo; linarith
      · have h1 := prod_le_take_of_filter ok_primeGe5 (by decide) hS_ok
          (fun p hp => (hS_prop p hp).1.pos) (by omega : S.card ≤ 5) (by decide)
        have hm := mul_le_mul h1 hR_le hnnR (by norm_num)
        norm_num at hm hlo; linarith
      · have h1 := prod_le_take_of_filter ok_primeGe5 (by decide) hS_ok
          (fun p hp => (hS_prop p hp).1.pos) (by omega : S.card ≤ 4) (by decide)
        have hm := mul_le_mul h1 hR_le hnnR (by norm_num)
        norm_num at hm hlo; linarith

end ProofV2Ge7

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.H1 :=
  ProofV2Ge7.main_proof
