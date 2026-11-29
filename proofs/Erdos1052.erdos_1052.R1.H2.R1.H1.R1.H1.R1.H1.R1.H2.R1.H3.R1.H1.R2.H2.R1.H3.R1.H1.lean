import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1_H3_R1

/-!
# Finite 100000-cutoff support gap for v_3 <= 2

We prove that for any finite set W of primes r in (7, 100000] excluding 23, 137, 547
satisfying the unitary supply constraint (sum_(r in W) v_p(r+1) <= 1 if p in W else 0
for all primes p > 3) and sum_(r in W) v_3(r+1) <= 2, if prod_(r in W) (r+1)/r <= 1125001/1000000
then prod_(r in W) (r+1)/r <= 703/625.

First, strong induction on r proves W is contained in an explicit 170-prime closed set E,
using composite divisor witnesses and descending ancestor-closure contradictions for all
candidates 2^k * 3^e * M - 1 <= 100000 built from subset products M <= 50000 of E.
Second, 8 fixed-point Nat path-weight leaves (branching on 11, 43, 17, 31, 61, 127, 271)
bound prod_(r in W) (r+1)/r <= 703/625 in every case.
-/

namespace Gap100k

open Finset

private def SC : ℕ := 1000000000000

private theorem SC_pos : (0 : ℚ) < (SC : ℚ) := by unfold SC; norm_num

private def divUp (a b : ℕ) : ℕ := (a * SC + b - 1) / b
private def mulUp (x y : ℕ) : ℕ := (x * y + SC - 1) / SC

private theorem divUp_spec {a b : ℕ} (hb : 0 < b) :
    (a : ℚ) / (b : ℚ) ≤ (divUp a b : ℚ) / (SC : ℚ) := by
  have hbQ : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  rw [div_le_div_iff₀ hbQ SC_pos]
  have hnat : a * SC ≤ divUp a b * b := by
    unfold divUp
    have h := Nat.div_add_mod (a * SC + b - 1) b
    have hlt := Nat.mod_lt (a * SC + b - 1) hb
    rw [mul_comm] at h; omega
  exact_mod_cast hnat

private theorem mulUp_spec (x y : ℕ) :
    ((x : ℚ) / SC) * ((y : ℚ) / SC) ≤ (mulUp x y : ℚ) / SC := by
  have hSC : 0 < SC := by decide
  have hnat : x * y ≤ mulUp x y * SC := by
    unfold mulUp
    have h := Nat.div_add_mod (x * y + SC - 1) SC
    have hlt := Nat.mod_lt (x * y + SC - 1) hSC
    rw [mul_comm] at h; omega
  have hq : (x : ℚ) * (y : ℚ) ≤ (mulUp x y : ℚ) * (SC : ℚ) := by exact_mod_cast hnat
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos SC_pos SC_pos) SC_pos]
  nlinarith [SC_pos]

private def prodUp : List ℕ → ℕ
  | [] => SC
  | x :: xs => mulUp x (prodUp xs)

private theorem list_prod_le_prodUp {α : Type} {l : List α} {f : α → ℚ} {g : α → ℕ}
    (hf0 : ∀ x ∈ l, 0 ≤ f x) (hfg : ∀ x ∈ l, f x ≤ (g x : ℚ) / (SC : ℚ)) :
    (l.map f).prod ≤ (prodUp (l.map g) : ℚ) / (SC : ℚ) := by
  induction l with
  | nil => simp [prodUp, div_self SC_pos.ne']
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, prodUp]
    have hag := hfg a (List.mem_cons_self ..)
    have iht := ih (fun x hx => hf0 x (List.mem_cons_of_mem _ hx))
      (fun x hx => hfg x (List.mem_cons_of_mem _ hx))
    have hnn : 0 ≤ (t.map f).prod := List.prod_nonneg fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact hf0 x (List.mem_cons_of_mem _ hx)
    exact (mul_le_mul hag iht hnn (div_nonneg (Nat.cast_nonneg _) SC_pos.le)).trans
      (mulUp_spec (g a) (prodUp (t.map g)))

private theorem list_sum_eq_toFinset {l : List ℕ} {f : ℕ → ℕ} (hnd : l.Nodup) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    have ha' : a ∉ t.toFinset := by simpa using ha
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert ha', ih ht]

private theorem list_prod_eq_toFinset {l : List ℕ} {f : ℕ → ℚ} (hnd : l.Nodup) :
    (l.map f).prod = ∏ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    have ha' : a ∉ t.toFinset := by simpa using ha
    simp only [List.map_cons, List.prod_cons, List.toFinset_cons, Finset.prod_insert ha', ih ht]

private theorem list_prod_div_eq {l : List ℕ} (hnd : l.Nodup) :
    (∏ x ∈ l.toFinset, ((x : ℚ) + 1) / (x : ℚ)) = ((l.map (fun x : ℕ => x + 1)).prod : ℚ) / (l.prod : ℚ) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    have ha' : a ∉ t.toFinset := by simpa using ha
    simp only [List.toFinset_cons, Finset.prod_insert ha', ih ht, List.map_cons, List.prod_cons,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact div_mul_div_comm _ _ _ _

private inductive WTree where
  | e : WTree
  | l (k v : ℕ) : WTree
  | n (k v : ℕ) (L R : WTree) : WTree

private def WTree.find (x : ℕ) : WTree → ℕ
  | .e => 0
  | .l k v => if x == k then v else 0
  | .n k v L R => if x == k then v else if x < k then L.find x else R.find x

private inductive RTree where
  | e : RTree
  | l (k tag q : ℕ) (A : List ℕ) : RTree
  | n (k tag q : ℕ) (A : List ℕ) (L R : RTree) : RTree

private def RTree.findOpt (x : ℕ) : RTree → Option (ℕ × ℕ × List ℕ)
  | .e => none
  | .l k tag q A => if x == k then some (tag, q, A) else none
  | .n k tag q A L R =>
    if x == k then some (tag, q, A) else if x < k then L.findOpt x else R.findOpt x

private inductive WtTree where
  | e : WtTree
  | l (k w0 w1 w2 : ℕ) : WtTree
  | n (k w0 w1 w2 : ℕ) (L R : WtTree) : WtTree

private def WtTree.find (x : ℕ) : WtTree → ℕ × ℕ × ℕ
  | .e => (SC, SC, SC)
  | .l k w0 w1 w2 => if x == k then (w0, w1, w2) else (SC, SC, SC)
  | .n k w0 w1 w2 L R =>
    if x == k then (w0, w1, w2) else if x < k then L.find x else R.find x

private def WtTree.get (t : WtTree) (x e : ℕ) : ℕ :=
  let (w0, w1, w2) := t.find x
  if e = 0 then w0 else if e = 1 then w1 else w2

private def smallPrimes317 : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,
   101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,
   193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,
   293,307,311,313,317]

private def isPrime100k (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n ≤ 100000) && smallPrimes317.all (fun d => decide (n = d ∨ n % d ≠ 0))

private theorem mem_smallPrimes317 {p : ℕ} (hp : p.Prime) (hlt : p < 318) : p ∈ smallPrimes317 := by
  have hchk : ∀ i : Fin 318,
      (decide (i.val < 2) || smallPrimes317.contains i.val ||
        smallPrimes317.any (fun d => decide (1 < d ∧ d < i.val ∧ i.val % d = 0))) = true := by
    decide +kernel
  have h1 := hchk ⟨p, hlt⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem, List.any_eq_true] at h1
  rcases h1 with (hlo | hmem) | ⟨d, _, hd1, hdlt, hdmod⟩
  · have := hp.two_le; omega
  · exact hmem
  · rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdmod) with h1 | h2 <;> omega

private theorem prime_of_isPrime100k {n : ℕ} (h : isPrime100k n = true) : n.Prime := by
  simp only [isPrime100k, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨h2, hhi⟩, hall⟩ := h
  rw [Nat.prime_def_lt']
  refine ⟨h2, fun m hm hmlt hmdiv => ?_⟩
  have hmin := Nat.minFac_prime (by omega : m ≠ 1)
  have hmd : m.minFac ∣ n := (Nat.minFac_dvd m).trans hmdiv
  have hsq : m.minFac * m.minFac ≤ n := by
    have hle1 : m.minFac ≤ m := Nat.minFac_le (by omega)
    have hle2 : m * m ≤ n ∨ (n / m) * (n / m) ≤ n := by
      rcases le_total m (n / m) with h1 | h1
      · left; exact (Nat.mul_le_mul_left m h1).trans (Nat.mul_div_le n m)
      · right
        have hmul : (n / m) * m = n := Nat.div_mul_cancel hmdiv
        calc (n / m) * (n / m) ≤ (n / m) * m := Nat.mul_le_mul_left _ h1
          _ = n := hmul
    rcases hle2 with h1 | h1
    · exact (Nat.mul_le_mul hle1 hle1).trans h1
    · exfalso
      have hqm : 2 ≤ n / m := by
        have hmul : m * (n / m) = n := Nat.mul_div_cancel' hmdiv
        by_contra hge
        have hlt : n / m < 2 := Nat.lt_of_not_ge hge
        match hq : n / m with
        | 0 => rw [hq, mul_zero] at hmul; omega
        | 1 => rw [hq, mul_one] at hmul; omega
        | _ + 2 => rw [hq] at hlt; omega
      have hqmin := Nat.minFac_prime (by omega : n / m ≠ 1)
      have hqd : (n / m).minFac ∣ n := (Nat.minFac_dvd (n / m)).trans (Nat.div_dvd_of_dvd hmdiv)
      have hqle : (n / m).minFac ≤ n / m := Nat.minFac_le (by omega)
      have hqsq : (n / m).minFac * (n / m).minFac ≤ n := (Nat.mul_le_mul hqle hqle).trans h1
      have hqlt : (n / m).minFac ≤ 317 := by nlinarith
      have hqmem : (n / m).minFac ∈ smallPrimes317 := mem_smallPrimes317 hqmin (by omega)
      rcases hall _ hqmem with heq | hne
      · have : (n / m).minFac < n := by nlinarith [hqmin.two_le]
        omega
      · exact hne (Nat.mod_eq_zero_of_dvd hqd)
  have hlt318 : m.minFac < 318 := by nlinarith
  have hmem : m.minFac ∈ smallPrimes317 := mem_smallPrimes317 hmin hlt318
  rcases hall _ hmem with heq | hne
  · have : m.minFac < n := by nlinarith [hmin.two_le]
    omega
  · exact hne (Nat.mod_eq_zero_of_dvd hmd)

private def v3Nat (n : ℕ) : ℕ :=
  if n % 27 = 0 then 3 else if n % 9 = 0 then 2 else if n % 3 = 0 then 1 else 0

private theorem v3Nat_le_fact {n : ℕ} (hn : n ≠ 0) : v3Nat n ≤ n.factorization 3 := by
  unfold v3Nat
  split_ifs with h27 h9 h3
  · exact (Nat.prime_three.pow_dvd_iff_le_factorization hn).mp (Nat.dvd_of_mod_eq_zero h27)
  · exact (Nat.prime_three.pow_dvd_iff_le_factorization hn).mp (Nat.dvd_of_mod_eq_zero h9)
  · exact (Nat.prime_three.pow_dvd_iff_le_factorization hn).mp (Nat.dvd_of_mod_eq_zero h3)
  · exact Nat.zero_le _

private def isStrictDesc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (b < a) && isStrictDesc (b :: t)

private theorem pairwise_of_isStrictDesc : ∀ l : List ℕ, isStrictDesc l = true → l.Pairwise (· > ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, h => by
    simp only [isStrictDesc, Bool.and_eq_true, decide_eq_true_eq] at h
    have iht := pairwise_of_isStrictDesc (b :: t) h.2
    refine List.Pairwise.cons (fun x hx => ?_) iht
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact h.1
    · exact lt_trans (List.rel_of_pairwise_cons iht hxt) h.1

private theorem nodup_of_isStrictDesc_rev {l : List ℕ} (h : isStrictDesc l.reverse = true) : l.Nodup := by
  have h1 : l.reverse.Nodup := (pairwise_of_isStrictDesc l.reverse h).imp (fun hlt => ne_of_gt hlt)
  exact List.nodup_reverse.mp h1

private def checkClosedDesc (r : ℕ) (A : List ℕ) : Bool :=
  match A with
  | [] => false
  | h :: t =>
    decide (h = r) && isStrictDesc (h :: t) &&
    t.all (fun x => isPrime100k x && decide (3 < x) && A.any (fun y => decide (x < y ∧ (y + 1) % x = 0)))

private theorem closedDesc_sub_W {W : Finset ℕ}
    (hp : ∀ p : ℕ, p.Prime → 3 < p → (∑ r ∈ W, (r + 1).factorization p) ≤ if p ∈ W then 1 else 0)
    {r : ℕ} {A : List ℕ} (hr : r ∈ W) (hc : checkClosedDesc r A = true) :
    A.toFinset ⊆ W := by
  cases A with
  | nil => simp [checkClosedDesc] at hc
  | cons h t =>
    simp only [checkClosedDesc, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.any_eq_true] at hc
    obtain ⟨⟨hh, hdesc⟩, hall⟩ := hc
    subst h
    suffices ∀ x ∈ r :: t, x ∈ W by
      intro x hx; exact this x (List.mem_toFinset.mp hx)
    have hstrong : ∀ d : ℕ, ∀ x ∈ r :: t, r - x ≤ d → x ∈ W := by
      intro d
      induction d with
      | zero =>
        intro x hx hd
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact hr
        · have hlt := List.rel_of_pairwise_cons (pairwise_of_isStrictDesc (r :: t) hdesc) hxt
          omega
      | succ d ih =>
        intro x hx hd
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact hr
        · obtain ⟨⟨hxp, hx3⟩, y, hyA, hxy, hydvd⟩ := hall x hxt
          have hyle : y ≤ r := by
            rcases List.mem_cons.mp hyA with rfl | hyt
            · exact le_rfl
            · exact (List.rel_of_pairwise_cons (pairwise_of_isStrictDesc (r :: t) hdesc) hyt).le
          have hyW : y ∈ W := ih y hyA (by omega)
          have hpr : x.Prime := prime_of_isPrime100k hxp
          have h1 : 1 ≤ (y + 1).factorization x :=
            hpr.factorization_pos_of_dvd (Nat.succ_ne_zero y) (Nat.dvd_of_mod_eq_zero hydvd)
          have hle := hp x hpr hx3
          have hsum : (y + 1).factorization x ≤ ∑ z ∈ W, (z + 1).factorization x :=
            Finset.single_le_sum (f := fun z => (z + 1).factorization x) (fun _ _ => Nat.zero_le _) hyW
          by_contra hxW
          rw [if_neg hxW] at hle; omega
    intro x hx
    exact hstrong r x hx (Nat.sub_le r x)

private def checkRejEntry (r tag q : ℕ) (A : List ℕ) : Bool :=
  checkClosedDesc r A &&
  if tag == 0 then
    decide (3 ≤ (A.map (fun x => v3Nat (x + 1))).sum)
  else if tag == 1 then
    isPrime100k q && decide (3 < q ∧ 2 ≤ (A.filter (fun x => (x + 1) % q == 0)).length)
  else
    decide (1000000 * (A.map (fun x : ℕ => x + 1)).prod > 1125001 * A.prod)

private theorem rejEntry_not_mem_W {W : Finset ℕ}
    (hW : ∀ r ∈ W, r.Prime ∧ 7 < r ∧ r ≤ 100000 ∧ r ∉ ({547, 137, 23} : Finset ℕ))
    (hp : ∀ p : ℕ, p.Prime → 3 < p → (∑ r ∈ W, (r + 1).factorization p) ≤ if p ∈ W then 1 else 0)
    (h3 : (∑ r ∈ W, (r + 1).factorization 3) ≤ 2)
    (hhi : (∏ r ∈ W, ((r : ℚ) + 1) / (r : ℚ)) ≤ 1125001 / 1000000)
    {r tag q : ℕ} {A : List ℕ} (hc : checkRejEntry r tag q A = true) : r ∉ W := by
  intro hr
  simp only [checkRejEntry, Bool.and_eq_true] at hc
  obtain ⟨hcl, htag⟩ := hc
  have hsub : A.toFinset ⊆ W := closedDesc_sub_W hp hr hcl
  have hnd : A.Nodup := by
    cases A with
    | nil => simp [checkClosedDesc] at hcl
    | cons h t =>
      simp only [checkClosedDesc, Bool.and_eq_true] at hcl
      exact (pairwise_of_isStrictDesc _ hcl.1.2).imp (fun h => ne_of_gt h)
  split_ifs at htag with ht0 ht1
  · simp only [decide_eq_true_eq] at htag
    have hsum1 : (A.map (fun x => v3Nat (x + 1))).sum = ∑ x ∈ A.toFinset, v3Nat (x + 1) :=
      list_sum_eq_toFinset hnd
    have hsum2 : ∑ x ∈ A.toFinset, v3Nat (x + 1) ≤ ∑ x ∈ A.toFinset, (x + 1).factorization 3 :=
      Finset.sum_le_sum fun x _ => v3Nat_le_fact (Nat.succ_ne_zero x)
    have hsum3 : ∑ x ∈ A.toFinset, (x + 1).factorization 3 ≤ ∑ x ∈ W, (x + 1).factorization 3 :=
      Finset.sum_le_sum_of_subset hsub
    omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at htag
    obtain ⟨hqp, hq3, hlen⟩ := htag
    have hpr : q.Prime := prime_of_isPrime100k hqp
    let Af := A.filter (fun x => (x + 1) % q == 0)
    have hAf_nd : Af.Nodup := hnd.filter _
    have hAf_sub : Af.toFinset ⊆ W := fun x hx =>
      hsub (List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hx)).1)
    have hcard : 2 ≤ Af.toFinset.card := by rw [List.toFinset_card_of_nodup hAf_nd]; exact hlen
    have hge : Af.toFinset.card ≤ ∑ x ∈ Af.toFinset, (x + 1).factorization q := by
      calc Af.toFinset.card = ∑ _x ∈ Af.toFinset, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun x hx => by
          have hd := (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
          exact hpr.factorization_pos_of_dvd (Nat.succ_ne_zero x) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hd))
    have hsum : ∑ x ∈ Af.toFinset, (x + 1).factorization q ≤ ∑ x ∈ W, (x + 1).factorization q :=
      Finset.sum_le_sum_of_subset hAf_sub
    have hle := hp q hpr hq3
    split_ifs at hle <;> omega
  · simp only [decide_eq_true_eq] at htag
    have hprod_le : (∏ x ∈ A.toFinset, ((x : ℚ) + 1) / (x : ℚ)) ≤ ∏ x ∈ W, ((x : ℚ) + 1) / (x : ℚ) := by
      apply Finset.prod_le_prod_of_subset_of_one_le hsub
      · intro x _; positivity
      · intro x hx _
        have hpos : (0 : ℚ) < (x : ℚ) := Nat.cast_pos.mpr (by have := (hW x hx).2.1; omega)
        rw [one_le_div hpos]; linarith
    have hA_eq : (∏ x ∈ A.toFinset, ((x : ℚ) + 1) / (x : ℚ)) = ((A.map (fun x : ℕ => x + 1)).prod : ℚ) / (A.prod : ℚ) :=
      list_prod_div_eq hnd
    have hA_pos : (0 : ℚ) < (A.prod : ℚ) := by
      have : 0 < A.prod := List.prod_pos fun x hx => by
        have := (hW x (hsub (List.mem_toFinset.mpr hx))).2.1; omega
      exact_mod_cast this
    have hgt : (1125001 : ℚ) / 1000000 < ((A.map (fun x : ℕ => x + 1)).prod : ℚ) / (A.prod : ℚ) := by
      rw [div_lt_div_iff₀ (by norm_num) hA_pos]
      have hq : (1125001 : ℚ) * (A.prod : ℚ) < 1000000 * ((A.map (fun x : ℕ => x + 1)).prod : ℚ) := by
        exact_mod_cast htag
      linarith
    linarith

private def Einfo : List (ℕ × ℕ × ℕ × List ℕ) :=
  [(11,2,1,[]),(17,1,2,[]),(31,5,0,[]),(43,2,0,[11]),(47,4,1,[]),(61,1,0,[31]),(67,2,0,[17]),(71,3,2,[]),(127,7,0,[]),(131,2,1,[11]),(191,6,1,[]),(257,1,1,[43]),(263,3,1,[11]),(271,4,0,[17]),(281,1,1,[47]),(283,2,0,[71]),(383,7,1,[]),(487,3,0,[61]),(523,2,0,[131]),(541,1,0,[271]),(557,1,2,[31]),(563,2,1,[47]),(743,3,1,[31]),(751,4,0,[47]),(761,1,1,[127]),(991,5,0,[31]),(1031,3,1,[43]),(1033,1,0,[11,47]),(1051,2,0,[263]),(1087,6,0,[17]),(1097,1,2,[61]),(1123,2,0,[281]),(1151,7,2,[]),(1487,4,1,[31]),(1523,2,1,[127]),(1531,2,0,[383]),(1951,5,0,[61]),(2063,4,1,[43]),(2111,6,1,[11]),(2143,5,0,[67]),(2251,2,0,[563]),(2297,1,1,[383]),(2927,4,1,[61]),(2971,2,0,[743]),(3061,1,0,[1531]),(3967,7,0,[31]),(4111,4,0,[257]),(4127,5,1,[43]),(4153,1,0,[31,67]),(4201,1,0,[11,191]),(4327,3,0,[541]),(4391,3,2,[61]),(4457,1,1,[743]),(4463,4,2,[31]),(4583,3,1,[191]),(4603,2,0,[1151]),(5503,7,0,[43]),(5827,2,0,[31,47]),(5843,2,1,[487]),(6007,3,0,[751]),(6091,2,0,[1523]),(6121,1,0,[3061]),(6143,11,1,[]),(7873,1,0,[31,127]),(7927,3,0,[991]),(7933,1,0,[3967]),(8191,13,0,[]),(8221,1,0,[4111]),(8263,3,0,[1033]),(8431,4,0,[17,31]),(8443,2,0,[2111]),(8447,8,1,[11]),(8741,1,1,[31,47]),(8783,4,2,[61]),(8803,2,0,[31,71]),(9007,4,0,[563]),(9011,2,1,[751]),(9137,1,1,[1523]),(9187,2,0,[2297]),(11467,2,0,[47,61]),(11887,4,0,[743]),(11903,7,1,[31]),(12241,1,0,[6121]),(15493,1,0,[61,127]),(15583,5,0,[487]),(15607,3,0,[1951]),(16381,1,0,[8191]),(16447,6,0,[257]),(16741,1,0,[11,761]),(16763,2,1,[11,127]),(16831,6,0,[263]),(17483,2,1,[31,47]),(17551,4,0,[1097]),(17827,2,0,[4457]),(17837,1,2,[991]),(17851,2,0,[4463]),(18013,1,0,[9007]),(18047,7,1,[47]),(18287,4,2,[127]),(18371,2,1,[1531]),(23311,4,0,[31,47]),(23371,2,0,[5843]),(23767,3,0,[2971]),(23773,1,0,[11887]),(23801,1,1,[3967]),(24481,1,0,[12241]),(24571,2,0,[6143]),(31231,9,0,[61]),(32887,3,0,[4111]),(33023,8,1,[43]),(33223,3,0,[4153]),(33703,3,0,[11,383]),(33791,10,1,[11]),(34303,9,0,[67]),(34403,2,1,[47,61]),(34543,4,0,[17,127]),(34687,7,0,[271]),(34843,2,0,[31,281]),(34961,1,1,[5827]),(34963,2,0,[8741]),(35117,1,2,[1951]),(36067,2,0,[71,127]),(36527,4,1,[761]),(36551,3,1,[1523]),(36671,6,1,[191]),(36767,5,1,[383]),(36857,1,1,[6143]),(46751,5,1,[487]),(46831,4,0,[2927]),(47237,1,1,[7873]),(47491,2,0,[31,383]),(47533,1,0,[23767]),(48767,7,1,[127]),(48991,5,0,[1531]),(62983,3,0,[7873]),(63463,3,0,[7933]),(63487,11,0,[31]),(65983,6,0,[1031]),(66047,9,1,[43]),(66103,3,0,[8263]),(66463,5,0,[31,67]),(66943,7,0,[523]),(67231,5,0,[11,191]),(67447,3,0,[8431]),(68071,3,0,[67,127]),(69247,7,0,[541]),(69931,2,0,[17483]),(70183,3,0,[31,283]),(70207,6,0,[1097]),(70271,7,2,[61]),(70423,3,0,[8803]),(71237,1,1,[31,383]),(71327,5,1,[743]),(71347,2,0,[17837]),(71881,1,0,[127,283]),(72031,5,0,[2251]),(73091,2,1,[6091]),(73327,4,0,[4583]),(73483,2,0,[18371]),(73727,13,2,[]),(91621,1,0,[61,751]),(92957,1,1,[15493]),(93487,4,0,[5843]),(93497,1,1,[15583]),(93503,6,1,[487]),(95071,5,0,[2971]),(95203,2,0,[23801]),(95231,10,1,[31]),(97927,3,0,[12241]),(98047,8,0,[383])]

private def Elist : List ℕ := Einfo.map (·.1)
private def Esmall : List ℕ := Elist.filter (· ≤ 50000)

private def compTree : WTree :=
  .n 35091 3 (.n 12275 5 (.n 4347 3 (.n 1577 19 (.n 681 3 (.n 267 3 (.n 135 3 (.n 85 5 (.n 35 5 (.n 21 3 (.l 15 3) (.l 33 3)) (.n 65 5 (.l 63 3) .e)) (.n 121 11 (.n 93 3 (.l 87 3) (.l 95 5)) (.n 133 7 (.l 123 3) .e))) (.n 203 7 (.n 175 5 (.n 143 11 (.l 141 3) (.l 171 3)) (.n 187 11 (.l 185 5) .e)) (.n 253 11 (.n 247 13 (.l 243 3) .e) (.n 261 3 (.l 255 3) .e)))) (.n 507 3 (.n 375 3 (.n 351 3 (.n 305 5 (.l 287 7) (.l 343 7)) (.n 371 7 (.l 365 5) .e)) (.n 407 11 (.n 395 5 (.l 381 3) .e) (.n 495 3 (.l 425 5) .e))) (.n 543 3 (.n 525 3 (.n 513 3 (.l 511 7) (.l 515 5)) (.n 535 5 (.l 527 17) .e)) (.n 567 3 (.n 565 5 (.l 561 3) .e) (.n 611 13 (.l 575 5) .e))))) (.n 1113 3 (.n 945 3 (.n 767 13 (.n 747 3 (.n 703 19 (.l 687 3) (.l 731 17)) (.n 765 3 (.l 763 7) .e)) (.n 815 5 (.n 791 7 (.l 785 5) (.l 803 11)) (.n 851 23 (.l 845 5) .e))) (.n 1047 3 (.n 1023 3 (.n 975 3 (.l 973 7) (.l 1015 5)) (.n 1045 5 (.l 1027 13) .e)) (.n 1071 3 (.n 1055 5 (.l 1053 3) .e) (.n 1083 3 (.l 1081 23) .e)))) (.n 1461 3 (.n 1145 5 (.n 1127 7 (.n 1121 19 (.l 1115 5) (.l 1125 3)) (.n 1135 5 (.l 1131 3) .e)) (.n 1363 29 (.n 1341 3 (.l 1205 5) .e) (.n 1407 3 (.l 1375 5) .e))) (.n 1521 3 (.n 1495 5 (.n 1473 3 (.l 1463 7) (.l 1485 3)) (.n 1503 3 (.l 1501 19) .e)) (.n 1541 23 (.n 1535 5 (.l 1527 3) .e) (.n 1561 7 (.l 1547 7) .e)))))) (.n 2973 3 (.n 2193 3 (.n 2061 3 (.n 1947 3 (.n 1691 19 (.n 1631 7 (.l 1625 5) (.l 1685 5)) (.n 1891 31 (.l 1703 13) .e)) (.n 2045 5 (.n 1983 3 (.l 1981 7) (.l 2031 3)) (.n 2055 3 (.l 2047 23) .e))) (.n 2103 3 (.n 2091 3 (.n 2067 3 (.l 2065 5) (.l 2073 3)) (.n 2101 11 (.l 2095 5) .e)) (.n 2167 11 (.n 2163 3 (.l 2107 7) .e) (.n 2175 3 (.l 2173 41) .e)))) (.n 2303 7 (.n 2263 31 (.n 2245 5 (.n 2227 17 (.l 2195 5) (.l 2231 23)) (.n 2255 5 (.l 2247 3) .e)) (.n 2285 5 (.n 2277 3 (.l 2271 3) .e) (.n 2301 3 (.l 2291 29) .e))) (.n 2815 5 (.n 2727 3 (.n 2555 5 (.l 2413 19) (.l 2665 5)) (.n 2793 3 (.l 2751 3) .e)) (.n 2921 23 (.n 2913 3 (.l 2881 43) .e) (.n 2947 7 (.l 2923 37) .e))))) (.n 3781 19 (.n 3143 7 (.n 3047 11 (.n 3007 31 (.n 2991 3 (.l 2975 5) (.l 3003 3)) (.n 3045 3 (.l 3043 17) .e)) (.n 3095 5 (.n 3063 3 (.l 3055 5) (.l 3071 37)) (.n 3123 3 (.l 3101 7) .e))) (.n 3341 13 (.n 3215 5 (.n 3161 29 (.l 3155 5) (.l 3195 3)) (.n 3263 13 (.l 3245 5) .e)) (.n 3383 17 (.n 3377 11 (.l 3365 5) .e) (.n 3437 7 (.l 3395 5) .e)))) (.n 4135 5 (.n 4041 3 (.n 3903 3 (.n 3895 5 (.l 3783 3) (.l 3901 47)) (.n 4025 5 (.l 3963 3) .e)) (.n 4123 7 (.n 4095 3 (.l 4063 17) .e) (.n 4131 3 (.l 4125 3) .e))) (.n 4221 3 (.n 4203 3 (.n 4183 47 (.l 4147 11) (.l 4191 3)) (.n 4215 3 (.l 4207 7) .e)) (.n 4287 3 (.n 4285 5 (.l 4223 41) .e) (.n 4335 3 (.l 4317 3) .e))))))) (.n 8307 3 (.n 6015 3 (.n 4895 5 (.n 4527 3 (.n 4487 7 (.n 4401 3 (.n 4385 5 (.l 4351 19) (.l 4387 41)) (.n 4455 3 (.l 4453 61) .e)) (.n 4503 3 (.n 4495 5 (.l 4491 3) (.l 4501 7)) (.n 4511 13 (.l 4505 5) .e))) (.n 4607 17 (.n 4571 7 (.n 4555 5 (.l 4543 7) (.l 4565 5)) (.n 4595 5 (.l 4593 3) .e)) (.n 4715 5 (.n 4685 5 (.l 4625 5) .e) (.n 4827 3 (.l 4823 7) .e)))) (.n 5763 3 (.n 5455 5 (.n 5245 5 (.n 5093 11 (.l 5057 13) (.l 5111 19)) (.n 5367 3 (.l 5331 3) .e)) (.n 5675 5 (.n 5631 3 (.l 5587 37) .e) (.n 5761 7 (.l 5733 3) .e))) (.n 5943 3 (.n 5855 5 (.n 5847 3 (.l 5785 5) (.l 5853 3)) (.n 5941 13 (.l 5895 3) .e)) (.n 5951 11 (.n 5947 19 (.l 5945 5) .e) (.n 5983 31 (.l 5961 3) .e))))) (.n 6815 5 (.n 6297 3 (.n 6137 17 (.n 6111 3 (.n 6095 5 (.l 6087 3) (.l 6105 3)) (.n 6127 11 (.l 6123 3) .e)) (.n 6191 41 (.n 6181 7 (.l 6167 7) (.l 6185 5)) (.n 6275 5 (.l 6225 3) .e))) (.n 6527 61 (.n 6431 59 (.n 6335 5 (.l 6305 5) (.l 6391 7)) (.n 6503 7 (.l 6493 43) .e)) (.n 6743 11 (.n 6731 53 (.l 6683 41) .e) (.n 6767 67 (.l 6755 5) .e)))) (.n 8083 59 (.n 7791 3 (.n 7241 13 (.n 6893 61 (.l 6875 5) (.l 6905 5)) (.n 7567 7 (.l 7563 3) .e)) (.n 7935 3 (.n 7807 37 (.l 7803 3) .e) (.n 8051 83 (.l 7997 11) .e))) (.n 8251 37 (.n 8183 7 (.n 8127 3 (.l 8121 3) (.l 8173 11)) (.n 8247 3 (.l 8223 3) .e)) (.n 8271 3 (.n 8255 5 (.l 8253 3) .e) (.n 8305 5 (.l 8295 3) .e)))))) (.n 9553 41 (.n 8915 5 (.n 8655 3 (.n 8415 3 (.n 8401 31 (.n 8381 17 (.l 8367 3) (.l 8383 83)) (.n 8407 7 (.l 8403 3) .e)) (.n 8635 5 (.n 8571 3 (.l 8425 5) (.l 8575 5)) (.n 8653 17 (.l 8645 5) .e))) (.n 8775 3 (.n 8703 3 (.n 8671 13 (.l 8661 3) (.l 8695 5)) (.n 8771 7 (.l 8765 5) .e)) (.n 8907 3 (.n 8843 37 (.l 8781 3) .e) (.n 8913 3 (.l 8911 7) .e)))) (.n 9143 41 (.n 9003 3 (.n 8975 5 (.n 8925 3 (.l 8921 11) (.l 8927 79)) (.n 8991 3 (.l 8983 13) .e)) (.n 9087 3 (.n 9055 5 (.l 9023 7) .e) (.n 9131 23 (.l 9111 3) .e))) (.n 9213 3 (.n 9191 7 (.n 9167 89 (.l 9165 3) (.l 9185 5)) (.n 9207 3 (.l 9205 5) .e)) (.n 9305 5 (.n 9251 11 (.l 9215 5) .e) (.n 9513 3 (.l 9485 5) .e))))) (.n 11687 13 (.n 11005 5 (.n 10115 5 (.n 9737 7 (.n 9647 11 (.l 9621 3) (.l 9655 5)) (.n 10025 5 (.l 9755 5) .e)) (.n 10735 5 (.n 10491 3 (.l 10187 61) (.l 10713 3)) (.n 10921 67 (.l 10911 3) .e))) (.n 11505 3 (.n 11265 3 (.n 11175 3 (.l 11007 3) (.l 11263 7)) (.n 11345 5 (.l 11307 3) .e)) (.n 11653 43 (.n 11571 3 (.l 11523 3) .e) (.n 11685 3 (.l 11655 3) .e)))) (.n 12013 41 (.n 11883 3 (.n 11711 7 (.n 11705 5 (.l 11695 5) (.l 11707 23)) (.n 11841 3 (.l 11791 13) .e)) (.n 11901 3 (.n 11895 3 (.l 11891 11) .e) (.n 11967 3 (.l 11937 3) .e))) (.n 12183 3 (.n 12125 5 (.n 12031 53 (.l 12015 3) (.l 12077 13)) (.n 12181 13 (.l 12175 5) .e)) (.n 12243 3 (.n 12223 17 (.l 12191 73) .e) (.n 12255 3 (.l 12247 37) .e)))))))) (.n 23375 5 (.n 17391 3 (.n 15871 59 (.n 13205 5 (.n 12551 7 (.n 12383 7 (.n 12335 5 (.n 12287 11 (.l 12285 3) (.l 12313 7)) (.n 12371 89 (.l 12363 3) .e)) (.n 12443 23 (.n 12395 5 (.l 12385 5) (.l 12407 19)) (.n 12495 3 (.l 12461 17) .e))) (.n 12857 13 (.n 12623 13 (.n 12595 5 (.l 12575 5) (.l 12605 5)) (.n 12783 3 (.l 12665 5) .e)) (.n 13021 29 (.n 12987 3 (.l 12863 19) .e) (.n 13157 59 (.l 13055 5) .e)))) (.n 13787 17 (.n 13511 59 (.n 13373 43 (.n 13347 3 (.l 13265 5) (.l 13361 31)) (.n 13505 5 (.l 13475 5) .e)) (.n 13583 17 (.n 13535 5 (.l 13517 7) .e) (.n 13667 79 (.l 13631 43) .e))) (.n 15745 5 (.n 15127 7 (.n 14381 73 (.l 13811 7) (.l 14483 7)) (.n 15615 3 (.l 15135 3) .e)) (.n 15855 3 (.n 15853 83 (.l 15747 3) .e) (.n 15867 3 (.l 15865 5) .e))))) (.n 16615 5 (.n 16441 41 (.n 16255 5 (.n 16081 13 (.n 15981 3 (.l 15933 3) (.l 15995 5)) (.n 16243 37 (.l 16167 3) .e)) (.n 16367 13 (.n 16345 5 (.l 16305 3) (.l 16347 3)) (.n 16425 3 (.l 16383 3) .e))) (.n 16525 5 (.n 16507 17 (.n 16495 5 (.l 16443 3) (.l 16503 3)) (.n 16521 3 (.l 16511 11) .e)) (.n 16557 3 (.n 16543 71 (.l 16527 3) .e) (.n 16611 3 (.l 16591 47) .e)))) (.n 16895 5 (.n 16851 3 (.n 16803 3 (.n 16767 3 (.l 16735 5) (.l 16801 53)) (.n 16815 3 (.l 16807 7) .e)) (.n 16885 5 (.n 16863 3 (.l 16861 13) .e) (.n 16893 3 (.l 16887 3) .e))) (.n 17285 5 (.n 17151 3 (.n 17017 7 (.l 16961 7) (.l 17143 7)) (.n 17271 3 (.l 17201 103) .e)) (.n 17323 17 (.n 17311 7 (.l 17307 3) .e) (.n 17357 17 (.l 17343 3) .e)))))) (.n 18601 11 (.n 17953 13 (.n 17605 5 (.n 17545 5 (.n 17481 3 (.n 17421 3 (.l 17407 13) (.l 17475 3)) (.n 17543 53 (.l 17531 47) .e)) (.n 17565 3 (.n 17561 17 (.l 17553 3) (.l 17563 7)) (.n 17577 3 (.l 17567 11) .e))) (.n 17831 11 (.n 17815 5 (.n 17687 23 (.l 17607 3) (.l 17781 3)) (.n 17825 5 (.l 17823 3) .e)) (.n 17883 3 (.n 17855 5 (.l 17843 7) .e) (.n 17951 29 (.l 17885 5) .e)))) (.n 18317 13 (.n 18033 3 (.n 18015 3 (.n 17983 7 (.l 17967 3) (.l 18007 11)) (.n 18023 67 (.l 18021 3) .e)) (.n 18263 7 (.n 18175 5 (.l 18111 3) .e) (.n 18275 5 (.l 18273 3) .e))) (.n 18393 3 (.n 18373 19 (.n 18335 5 (.l 18331 23) (.l 18365 5)) (.n 18383 31 (.l 18375 3) .e)) (.n 18431 7 (.n 18415 5 (.l 18411 3) .e) (.n 18557 7 (.l 18545 5) .e))))) (.n 21427 7 (.n 19295 5 (.n 18935 5 (.n 18827 67 (.n 18665 5 (.l 18611 37) (.l 18677 19)) (.n 18893 7 (.l 18863 13) .e)) (.n 19107 3 (.n 18971 61 (.l 18937 29) (.l 19027 53)) (.n 19243 7 (.l 19175 5) .e))) (.n 20213 17 (.n 19511 109 (.n 19475 5 (.l 19311 3) (.l 19481 7)) (.n 19745 5 (.l 19565 5) .e)) (.n 20447 7 (.n 20375 5 (.l 20267 13) .e) (.n 21327 3 (.l 20501 13) .e)))) (.n 22681 37 (.n 22015 5 (.n 21823 139 (.n 21725 5 (.l 21471 3) (.l 21801 3)) (.n 22011 3 (.l 21843 3) .e)) (.n 22527 3 (.n 22351 7 (.l 22101 3) .e) (.n 22617 3 (.l 22615 5) .e))) (.n 23055 3 (.n 22933 17 (.n 22725 3 (.l 22703 73) (.l 22813 7)) (.n 23047 19 (.l 22935 3) .e)) (.n 23301 3 (.n 23187 3 (.l 23121 3) .e) (.n 23307 3 (.l 23305 5) .e))))))) (.n 27557 17 (.n 25103 13 (.n 24365 5 (.n 23807 7 (.n 23683 11 (.n 23423 59 (.n 23411 41 (.l 23391 3) (.l 23415 3)) (.n 23621 13 (.l 23583 3) .e)) (.n 23791 37 (.n 23775 3 (.l 23745 3) (.l 23783 17)) (.n 23805 3 (.l 23803 13) .e))) (.n 24063 3 (.n 23935 5 (.n 23875 5 (.l 23847 3) (.l 23913 3)) (.n 24031 7 (.l 24027 3) .e)) (.n 24165 3 (.n 24157 7 (.l 24155 5) .e) (.n 24363 3 (.l 24351 3) .e)))) (.n 24665 5 (.n 24495 3 (.n 24447 3 (.n 24383 37 (.l 24367 7) (.l 24423 3)) (.n 24487 47 (.l 24483 3) .e)) (.n 24521 7 (.n 24511 127 (.l 24507 3) .e) (.n 24627 3 (.l 24575 5) .e))) (.n 24771 3 (.n 24743 109 (.n 24721 59 (.l 24705 3) (.l 24727 79)) (.n 24761 11 (.l 24755 5) .e)) (.n 24887 41 (.n 24815 5 (.l 24791 13) .e) (.n 24991 67 (.l 24903 3) .e))))) (.n 26315 5 (.n 25715 5 (.n 25277 7 (.n 25205 5 (.n 25151 7 (.l 25145 5) (.l 25191 3)) (.n 25223 11 (.l 25211 17) .e)) (.n 25533 3 (.n 25331 73 (.l 25295 5) (.l 25473 3)) (.n 25593 3 (.l 25567 37) .e))) (.n 25985 5 (.n 25961 13 (.n 25907 7 (.l 25727 13) (.l 25937 37)) (.n 25975 5 (.l 25967 23) .e)) (.n 26087 19 (.n 26043 3 (.l 26015 5) .e) (.n 26225 5 (.l 26213 11) .e)))) (.n 26825 5 (.n 26601 3 (.n 26413 61 (.n 26345 5 (.l 26327 7) (.l 26411 7)) (.n 26553 3 (.l 26531 43) .e)) (.n 26741 11 (.n 26735 5 (.l 26695 5) .e) (.n 26765 5 (.l 26747 7) .e))) (.n 27263 137 (.n 27071 11 (.n 27023 61 (.l 26975 5) (.l 27035 5)) (.n 27167 7 (.l 27121 37) .e)) (.n 27413 79 (.n 27395 5 (.l 27335 5) .e) (.n 27503 7 (.l 27497 31) .e)))))) (.n 33051 3 (.n 31867 11 (.n 31165 5 (.n 28865 5 (.n 27641 131 (.n 27575 5 (.l 27563 43) (.l 27623 23)) (.n 28763 7 (.l 28115 5) .e)) (.n 30255 3 (.n 29325 3 (.l 28967 83) (.l 30193 109)) (.n 30987 3 (.l 30985 5) .e))) (.n 31495 5 (.n 31353 3 (.n 31213 7 (.l 31167 3) (.l 31215 3)) (.n 31491 3 (.l 31475 5) .e)) (.n 31731 3 (.n 31711 19 (.l 31707 3) .e) (.n 31743 3 (.l 31735 5) .e)))) (.n 32763 3 (.n 32487 3 (.n 32207 7 (.n 32085 3 (.l 32053 7) (.l 32163 3)) (.n 32425 5 (.l 32335 5) .e)) (.n 32695 5 (.n 32691 3 (.l 32511 3) .e) (.n 32761 181 (.l 32735 5) .e))) (.n 32937 3 (.n 32883 3 (.n 32767 7 (.l 32765 5) (.l 32851 7)) (.n 32895 3 (.l 32893 7) .e)) (.n 33015 3 (.n 33007 13 (.l 32991 3) .e) (.n 33043 173 (.l 33017 137) .e))))) (.n 33771 3 (.n 33527 13 (.n 33273 3 (.n 33115 5 (.n 33061 7 (.l 33055 5) (.l 33087 3)) (.n 33231 3 (.l 33183 3) .e)) (.n 33483 3 (.n 33481 7 (.l 33471 3) .e) (.n 33525 3 (.l 33505 5) .e))) (.n 33661 41 (.n 33607 7 (.n 33541 17 (.l 33535 5) (.l 33603 3)) (.n 33631 13 (.l 33615 3) .e)) (.n 33693 3 (.n 33681 3 (.l 33663 3) .e) (.n 33727 29 (.l 33723 3) .e)))) (.n 34615 5 (.n 34287 3 (.n 34037 101 (.n 33787 13 (.l 33775 5) (.l 34035 3)) (.n 34281 3 (.l 34055 5) .e)) (.n 34525 5 (.n 34517 7 (.l 34437 3) .e) (.n 34571 181 (.l 34533 3) .e))) (.n 34951 7 (.n 34783 7 (.n 34647 3 (.l 34623 3) (.l 34715 5)) (.n 34905 3 (.l 34815 3) .e)) (.n 35057 11 (.n 34967 73 (.l 34965 3) .e) (.n 35087 13 (.l 35063 7) .e))))))))) (.n 67083 3 (.n 48967 23 (.n 40085 5 (.n 36635 5 (.n 35711 13 (.n 35563 11 (.n 35135 5 (.n 35123 11 (.n 35103 3 (.l 35101 11) (.l 35121 3)) (.n 35131 19 (.l 35127 3) .e)) (.n 35241 3 (.n 35211 3 (.l 35155 5) (.l 35215 5)) (.n 35525 5 (.l 35375 5) .e))) (.n 35673 3 (.n 35653 101 (.n 35647 43 (.l 35631 3) (.l 35651 7)) (.n 35663 19 (.l 35655 3) .e)) (.n 35701 19 (.n 35687 127 (.l 35675 5) .e) (.n 35705 5 (.l 35703 3) .e)))) (.n 36041 23 (.n 35967 3 (.n 35903 7 (.n 35767 47 (.l 35733 3) (.l 35813 59)) (.n 35935 5 (.l 35907 3) .e)) (.n 36025 5 (.n 36015 3 (.l 36001 7) .e) (.n 36031 137 (.l 36027 3) .e))) (.n 36377 11 (.n 36095 5 (.n 36047 11 (.l 36043 7) (.l 36093 3)) (.n 36351 3 (.l 36223 11) .e)) (.n 36547 7 (.n 36545 5 (.l 36447 3) .e) (.n 36575 5 (.l 36573 3) .e))))) (.n 37653 3 (.n 37007 23 (.n 36751 11 (.n 36741 3 (.n 36725 5 (.l 36663 3) (.l 36731 23)) (.n 36747 3 (.l 36743 7) .e)) (.n 36863 191 (.n 36831 3 (.l 36823 23) (.l 36855 3)) (.n 36957 3 (.l 36941 17) .e))) (.n 37297 13 (.n 37157 73 (.n 37115 5 (.l 37091 29) (.l 37133 71)) (.n 37203 3 (.l 37187 41) .e)) (.n 37355 5 (.n 37345 5 (.l 37331 7) .e) (.n 37487 19 (.l 37385 5) .e)))) (.n 38481 3 (.n 37921 13 (.n 37817 13 (.n 37727 31 (.l 37655 5) (.l 37787 29)) (.n 37875 3 (.l 37835 5) .e)) (.n 38181 3 (.n 38055 3 (.l 37943 19) .e) (.n 38283 3 (.l 38215 5) .e))) (.n 39065 5 (.n 38623 13 (.n 38573 17 (.l 38487 3) (.l 38591 7)) (.n 38963 47 (.l 38951 11) .e)) (.n 39491 17 (.n 39167 53 (.l 39131 109) .e) (.n 40043 23 (.l 39617 173) .e)))))) (.n 46623 3 (.n 45235 5 (.n 42855 3 (.n 41003 131 (.n 40517 31 (.n 40185 3 (.l 40103 7) (.l 40463 43)) (.n 40895 5 (.l 40535 5) .e)) (.n 41881 7 (.n 41435 5 (.l 41345 5) (.l 41601 3)) (.n 42655 5 (.l 41967 3) .e))) (.n 44461 173 (.n 43687 7 (.n 43603 7 (.l 42921 3) (.l 43647 3)) (.n 44031 3 (.l 44023 7) .e)) (.n 45055 5 (.n 44977 41 (.l 44703 3) .e) (.n 45231 3 (.l 45063 3) .e)))) (.n 46065 3 (.n 45627 3 (.n 45385 5 (.n 45363 3 (.l 45321 3) (.l 45383 13)) (.n 45451 7 (.l 45407 17) .e)) (.n 45867 3 (.n 45777 3 (.l 45693 3) .e) (.n 46023 3 (.l 45871 7) .e))) (.n 46525 5 (.n 46287 3 (.n 46111 13 (.l 46095 3) (.l 46243 131)) (.n 46481 53 (.l 46375 5) .e)) (.n 46611 3 (.n 46603 29 (.l 46561 101) .e) (.n 46621 23 (.l 46615 5) .e))))) (.n 47751 3 (.n 47545 5 (.n 47145 3 (.n 46783 11 (.n 46741 43 (.l 46725 3) (.l 46743 3)) (.n 46847 79 (.l 46823 7) .e)) (.n 47243 7 (.n 47181 3 (.l 47167 101) (.l 47213 31)) (.n 47535 3 (.l 47367 3) .e))) (.n 47601 3 (.n 47567 13 (.n 47551 7 (.l 47547 3) (.l 47561 199)) (.n 47597 11 (.l 47583 3) .e)) (.n 47611 47 (.n 47607 3 (.l 47603 181) .e) (.n 47695 5 (.l 47615 5) .e)))) (.n 48331 17 (.n 48055 5 (.n 47901 3 (.n 47827 13 (.l 47801 13) (.l 47871 3)) (.n 47987 47 (.l 47945 5) .e)) (.n 48245 5 (.n 48127 17 (.l 48063 3) .e) (.n 48315 3 (.l 48267 3) .e))) (.n 48727 7 (.n 48513 3 (.n 48421 41 (.l 48417 3) (.l 48503 7)) (.n 48703 113 (.l 48675 3) .e)) (.n 48917 11 (.n 48895 5 (.l 48735 3) .e) (.n 48963 3 (.l 48961 11) .e))))))) (.n 54671 23 (.n 51321 3 (.n 49847 7 (.n 49455 3 (.n 49145 5 (.n 49023 3 (.n 48993 3 (.l 48975 3) (.l 49015 5)) (.n 49143 3 (.l 49141 157) .e)) (.n 49325 5 (.n 49161 3 (.l 49151 23) (.l 49255 5)) (.n 49443 3 (.l 49343 7) .e))) (.n 49577 11 (.n 49535 5 (.n 49511 7 (.l 49487 17) (.l 49521 3)) (.n 49565 5 (.l 49543 13) .e)) (.n 49673 13 (.n 49631 31 (.l 49583 179) .e) (.n 49835 5 (.l 49775 5) .e)))) (.n 50585 5 (.n 50447 61 (.n 50225 5 (.n 50041 163 (.l 49983 3) (.l 50115 3)) (.n 50405 5 (.l 50303 11) .e)) (.n 50533 7 (.n 50523 3 (.l 50495 5) .e) (.n 50557 13 (.l 50555 5) .e))) (.n 50885 5 (.n 50681 59 (.n 50657 179 (.l 50643 3) (.l 50663 29)) (.n 50853 3 (.l 50687 7) .e)) (.n 51067 223 (.n 51053 19 (.l 50947 13) .e) (.n 51187 17 (.l 51135 3) .e))))) (.n 52921 11 (.n 52087 7 (.n 51875 5 (.n 51781 53 (.n 51605 5 (.l 51455 5) (.l 51747 3)) (.n 51857 13 (.l 51815 5) .e)) (.n 52031 7 (.n 51935 5 (.l 51923 137) (.l 51951 3)) (.n 52073 7 (.l 52053 3) .e))) (.n 52637 13 (.n 52427 103 (.n 52265 5 (.l 52175 5) (.l 52357 41)) (.n 52451 7 (.l 52445 5) .e)) (.n 52685 5 (.n 52661 7 (.l 52655 5) .e) (.n 52827 3 (.l 52823 101) .e)))) (.n 53651 13 (.n 53471 11 (.n 53345 5 (.n 53107 23 (.l 53063 47) (.l 53203 83)) (.n 53447 19 (.l 53391 3) .e)) (.n 53495 5 (.n 53483 79 (.l 53477 53) .e) (.n 53555 5 (.l 53531 199) .e))) (.n 54071 139 (.n 54041 13 (.n 53903 19 (.l 53855 5) (.l 54023 89)) (.n 54065 5 (.l 54047 7) .e)) (.n 54335 5 (.n 54243 3 (.l 54143 29) .e) (.n 54527 11 (.l 54385 5) .e)))))) (.n 64107 3 (.n 60065 5 (.n 55283 59 (.n 55097 7 (.n 54953 179 (.n 54821 13 (.l 54791 11) (.l 54827 109)) (.n 55007 67 (.l 54995 5) .e)) (.n 55181 7 (.n 55121 11 (.l 55115 5) (.l 55151 131)) (.n 55247 101 (.l 55235 5) .e))) (.n 57425 5 (.n 56231 7 (.n 55805 5 (.l 55637 23) (.l 56033 137)) (.n 57323 7 (.l 57083 13) .e)) (.n 58445 5 (.n 57935 5 (.l 57705 3) .e) (.n 59413 19 (.l 58651 89) .e)))) (.n 62951 7 (.n 62335 5 (.n 61971 3 (.n 60511 11 (.l 60387 3) (.l 60543 3)) (.n 62331 3 (.l 61975 5) .e)) (.n 62461 7 (.n 62431 149 (.l 62427 3) .e) (.n 62707 73 (.l 62463 3) .e))) (.n 63805 5 (.n 63423 3 (.n 63381 3 (.l 62991 3) (.l 63415 5)) (.n 63735 3 (.l 63471 3) .e)) (.n 63927 3 (.n 63921 3 (.l 63897 3) .e) (.n 64045 5 (.l 63983 109) .e))))) (.n 65787 3 (.n 65391 3 (.n 64975 5 (.n 64585 5 (.n 64393 7 (.l 64293 3) (.l 64415 5)) (.n 64851 3 (.l 64671 3) .e)) (.n 65277 3 (.n 65161 17 (.l 65023 7) (.l 65223 3)) (.n 65383 151 (.l 65361 3) .e))) (.n 65531 19 (.n 65471 7 (.n 65427 3 (.l 65405 5) (.l 65445 3)) (.n 65527 7 (.l 65523 3) .e)) (.n 65767 13 (.n 65703 3 (.l 65535 3) .e) (.n 65775 3 (.l 65773 17) .e)))) (.n 66305 5 (.n 66045 3 (.n 66015 3 (.n 65875 5 (.l 65791 11) (.l 66001 13)) (.n 66035 5 (.l 66031 7) .e)) (.n 66123 3 (.n 66111 3 (.l 66087 3) .e) (.n 66231 3 (.l 66175 5) .e))) (.n 66963 3 (.n 66447 3 (.n 66367 7 (.l 66333 3) (.l 66445 5)) (.n 66801 3 (.l 66547 13) .e)) (.n 67051 19 (.n 67011 3 (.l 66967 167) .e) (.n 67071 3 (.l 67055 5) .e)))))))) (.n 77957 11 (.n 71533 7 (.n 69625 5 (.n 68441 89 (.n 67455 3 (.n 67333 7 (.n 67263 3 (.n 67207 7 (.l 67165 5) (.l 67215 3)) (.n 67327 13 (.l 67323 3) .e)) (.n 67393 19 (.n 67363 31 (.l 67341 3) (.l 67387 79)) (.n 67407 3 (.l 67405 5) .e))) (.n 67847 13 (.n 67581 3 (.n 67551 3 (.l 67543 7) (.l 67575 3)) (.n 67595 5 (.l 67583 19) .e)) (.n 68045 5 (.n 68013 3 (.l 67953 3) .e) (.n 68177 79 (.l 68075 5) .e)))) (.n 69051 3 (.n 68805 3 (.n 68607 3 (.n 68575 5 (.l 68563 11) (.l 68605 5)) (.n 68801 107 (.l 68685 3) .e)) (.n 68875 5 (.n 68833 17 (.l 68807 83) .e) (.n 69035 5 (.l 68905 5) .e))) (.n 69295 5 (.n 69167 7 (.n 69087 3 (.l 69085 5) (.l 69153 3)) (.n 69277 13 (.l 69231 3) .e)) (.n 69375 3 (.n 69373 173 (.l 69365 5) .e) (.n 69567 3 (.l 69563 13) .e))))) (.n 70311 3 (.n 70081 11 (.n 69905 5 (.n 69811 7 (.n 69685 5 (.l 69631 179) (.l 69687 3)) (.n 69903 3 (.l 69841 211) .e)) (.n 69925 5 (.n 69921 3 (.l 69917 139) (.l 69923 7)) (.n 69935 5 (.l 69927 3) .e))) (.n 70233 3 (.n 70175 5 (.n 70115 5 (.l 70107 3) (.l 70127 23)) (.n 70215 3 (.l 70203 3) .e)) (.n 70247 199 (.n 70243 19 (.l 70235 5) .e) (.n 70263 3 (.l 70255 5) .e)))) (.n 71311 29 (.n 71001 3 (.n 70617 3 (.n 70483 7 (.l 70431 3) (.l 70593 3)) (.n 70865 5 (.l 70751 139) .e)) (.n 71295 3 (.n 71127 3 (.l 71051 227) .e) (.n 71307 3 (.l 71303 113) .e))) (.n 71405 5 (.n 71373 3 (.n 71351 7 (.l 71321 73) (.l 71361 3)) (.n 71403 3 (.l 71375 5) .e)) (.n 71423 11 (.n 71417 17 (.l 71407 7) .e) (.n 71467 11 (.l 71433 3) .e)))))) (.n 73711 11 (.n 72987 3 (.n 72095 5 (.n 71935 5 (.n 71773 13 (.n 71543 29 (.l 71535 3) (.l 71627 41)) (.n 71871 3 (.l 71815 5) .e)) (.n 72063 3 (.n 72051 3 (.l 72003 3) (.l 72055 5)) (.n 72087 3 (.l 72083 11) .e))) (.n 72473 23 (.n 72191 7 (.n 72135 3 (.l 72133 53) (.l 72187 37)) (.n 72447 3 (.l 72401 7) .e)) (.n 72755 5 (.n 72703 23 (.l 72627 3) .e) (.n 72895 5 (.l 72861 3) .e)))) (.n 73445 5 (.n 73147 193 (.n 73097 67 (.n 73055 5 (.l 73053 3) (.l 73095 3)) (.n 73103 41 (.l 73101 3) .e)) (.n 73341 3 (.n 73271 11 (.l 73151 13) .e) (.n 73413 3 (.l 73343 71) .e))) (.n 73535 5 (.n 73495 5 (.n 73463 13 (.l 73451 7) (.l 73487 43)) (.n 73533 3 (.l 73503 3) .e)) (.n 73621 83 (.n 73575 3 (.l 73565 5) .e) (.n 73663 19 (.l 73647 3) .e))))) (.n 75441 3 (.n 74375 5 (.n 74145 3 (.n 73997 7 (.n 73715 5 (.l 73713 3) (.l 73915 5)) (.n 74117 137 (.l 74015 5) .e)) (.n 74267 23 (.n 74183 31 (.l 74165 5) (.l 74265 3)) (.n 74315 5 (.l 74285 5) .e))) (.n 74711 7 (.n 74637 3 (.n 74447 109 (.l 74407 37) (.l 74595 3)) (.n 74691 3 (.l 74663 197) .e)) (.n 74975 5 (.n 74833 11 (.l 74753 7) .e) (.n 75311 127 (.l 75173 7) .e)))) (.n 76431 3 (.n 75843 3 (.n 75671 31 (.n 75575 5 (.l 75455 5) (.l 75635 5)) (.n 75785 5 (.l 75751 13) .e)) (.n 75995 5 (.n 75965 5 (.l 75887 7) .e) (.n 76363 7 (.l 76111 7) .e))) (.n 77147 7 (.n 76703 11 (.n 76567 23 (.l 76533 3) (.l 76601 7)) (.n 76975 5 (.l 76821 3) .e)) (.n 77885 5 (.n 77247 3 (.l 77183 79) .e) (.n 77927 149 (.l 77903 7) .e))))))) (.n 94341 3 (.n 89341 7 (.n 81791 89 (.n 79805 5 (.n 78641 19 (.n 78263 61 (.n 78097 29 (.l 78047 17) (.l 78131 23)) (.n 78335 5 (.l 78267 3) .e)) (.n 79235 5 (.n 79037 7 (.l 78983 19) (.l 79093 7)) (.n 79803 3 (.l 79661 37) .e))) (.n 80477 23 (.n 80225 5 (.n 80087 7 (.l 79945 5) (.l 80171 7)) (.n 80371 179 (.l 80333 11) .e)) (.n 81035 5 (.n 80927 7 (.l 80855 5) .e) (.n 81503 149 (.l 81365 5) .e)))) (.n 86613 3 (.n 85225 5 (.n 82925 5 (.n 82853 29 (.l 82691 7) (.l 82871 79)) (.n 83935 5 (.l 83763 3) .e)) (.n 85887 3 (.n 85625 5 (.l 85311 3) .e) (.n 86597 7 (.l 85985 5) .e))) (.n 88063 83 (.n 87295 5 (.n 87207 3 (.l 86903 43) (.l 87273 3)) (.n 88047 3 (.l 87375 3) .e)) (.n 88837 7 (.n 88665 3 (.l 88407 3) .e) (.n 89181 3 (.l 88923 3) .e))))) (.n 92421 3 (.n 90771 3 (.n 90463 61 (.n 90111 3 (.n 89913 3 (.l 89407 29) (.l 89955 3)) (.n 90441 3 (.l 90385 5) .e)) (.n 90645 3 (.n 90581 239 (.l 90471 3) (.l 90643 7)) (.n 90767 139 (.l 90727 7) .e))) (.n 91743 3 (.n 91365 3 (.n 90903 3 (.l 90815 5) (.l 91255 5)) (.n 91735 5 (.l 91555 5) .e)) (.n 92191 11 (.n 92131 13 (.l 92047 83) .e) (.n 92223 3 (.l 92193 3) .e)))) (.n 93243 3 (.n 93051 3 (.n 92841 3 (.n 92575 5 (.l 92487 3) (.l 92751 3)) (.n 92963 13 (.l 92883 3) .e)) (.n 93207 3 (.n 93153 3 (.l 93123 3) .e) (.n 93231 3 (.l 93223 13) .e))) (.n 93647 37 (.n 93501 3 (.n 93451 113 (.l 93247 7) (.l 93483 3)) (.n 93641 29 (.l 93567 3) .e)) (.n 93695 5 (.n 93663 3 (.l 93661 229) .e) (.n 94335 3 (.l 94061 11) .e)))))) (.n 97471 11 (.n 95655 3 (.n 95095 5 (.n 94921 23 (.n 94475 5 (.n 94425 3 (.l 94363 197) (.l 94473 3)) (.n 94735 5 (.l 94487 19) .e)) (.n 95065 5 (.n 94983 3 (.l 94981 19) (.l 94995 3)) (.n 95091 3 (.l 95067 3) .e))) (.n 95207 7 (.n 95167 59 (.n 95123 7 (.l 95103 3) (.l 95135 5)) (.n 95195 5 (.l 95193 3) .e)) (.n 95281 151 (.n 95223 3 (.l 95215 5) .e) (.n 95503 43 (.l 95391 3) .e)))) (.n 96623 23 (.n 96255 3 (.n 96117 3 (.n 95975 5 (.l 95743 67) (.l 96111 3)) (.n 96161 13 (.l 96127 97) .e)) (.n 96491 47 (.n 96425 5 (.l 96257 7) .e) (.n 96577 13 (.l 96535 5) .e))) (.n 97101 3 (.n 96843 3 (.n 96663 3 (.l 96631 71) (.l 96835 5)) (.n 97027 7 (.l 96913 199) .e)) (.n 97351 67 (.n 97281 3 (.l 97277 89) .e) (.n 97455 3 (.l 97407 3) .e))))) (.n 98511 3 (.n 98031 3 (.n 97923 3 (.n 97695 3 (.n 97533 3 (.l 97477 107) (.l 97535 5)) (.n 97835 5 (.l 97791 3) .e)) (.n 97953 3 (.n 97951 7 (.l 97935 3) .e) (.n 97983 3 (.l 97981 13) .e))) (.n 98283 3 (.n 98141 17 (.n 98075 5 (.l 98053 31) (.l 98087 11)) (.n 98185 5 (.l 98173 19) .e)) (.n 98291 227 (.n 98287 7 (.l 98285 5) .e) (.n 98361 3 (.l 98303 197) .e)))) (.n 99075 3 (.n 98823 3 (.n 98687 29 (.n 98651 7 (.l 98555 5) (.l 98681 11)) (.n 98813 11 (.l 98793 3) .e)) (.n 99043 7 (.n 98985 3 (.l 98975 5) .e) (.n 99071 7 (.l 99047 13) .e))) (.n 99561 3 (.n 99185 5 (.n 99155 5 (.l 99087 3) (.l 99167 131)) (.n 99517 11 (.l 99263 17) .e)) (.n 99695 5 (.n 99671 11 (.l 99615 3) .e) (.n 99967 7 (.l 99821 173) .e)))))))))

private def rejTree : RTree :=
  .n 32611 2 0 [32611,263,31,11] (.n 12611 0 0 [12611,1051,263,11] (.n 6221 0 0 [6221,61,31,17] (.n 2683 2 0 [2683,61,31,11] (.n 1583 0 0 [1583,11] (.n 773 0 0 [773,43,11] (.n 373 0 0 [373,17,11] (.n 197 0 0 [197,11] (.l 101 0 0 [101,17]) .e) (.l 401 0 0 [401,67,17])) (.n 1277 0 0 [1277,71] (.l 1223 0 0 [1223,17]) (.l 1571 0 0 [1571,131,11]))) (.n 2243 0 0 [2243,17,11] (.n 1607 0 0 [1607,67,17] (.l 1597 0 0 [1597,47,17]) (.l 1697 0 0 [1697,283,71])) (.n 2411 0 0 [2411,67,17] (.l 2357 0 0 [2357,131,11]) (.l 2447 0 0 [2447,17])))) (.n 4091 2 0 [4091,31,11] (.n 3167 0 0 [3167,11] (.n 3083 0 0 [3083,257,43,11] (.l 2837 1 11 [2837,43,11]) (.l 3137 0 0 [3137,523,131,11])) (.n 3371 0 0 [3371,281,47] (.l 3251 0 0 [3251,271,17]) (.l 3407 0 0 [3407,71]))) (.n 4877 0 0 [4877,271,17] (.n 4733 0 0 [4733,263,11] (.l 4421 0 0 [4421,67,17,11]) (.l 4793 0 0 [4793,47,17])) (.n 6197 0 0 [6197,1033,47,11] (.l 5653 1 11 [5653,257,43,11]) (.l 6203 0 0 [6203,47,11]))))) (.n 9413 0 0 [9413,523,131,11] (.n 6673 0 0 [6673,71,47] (.n 6323 0 0 [6323,31,17] (.n 6287 0 0 [6287,131,11] (.l 6247 0 0 [6247,71,11]) (.l 6311 0 0 [6311,263,11])) (.n 6521 0 0 [6521,1087,17] (.l 6491 0 0 [6491,541,271,17]) (.l 6581 0 0 [6581,1097,61,31]))) (.n 8513 0 0 [8513,43,11] (.n 6791 0 0 [6791,283,71] (.l 6737 0 0 [6737,1123,281,47]) (.l 6833 0 0 [6833,67,17])) (.n 8941 0 0 [8941,263,17,11] (.l 8737 0 0 [8737,257,43,17,11]) (.l 9371 0 0 [9371,71,11])))) (.n 11351 1 11 [11351,43,11] (.n 9791 0 0 [9791,17] (.n 9467 0 0 [9467,263,11] (.l 9431 0 0 [9431,131,11]) (.l 9587 0 0 [9587,47,17])) (.n 10223 0 0 [10223,71] (.l 10133 0 0 [10133,563,47]) (.l 10663 2 0 [10663,43,31,11]))) (.n 12211 0 0 [12211,71,43,11] (.n 11593 0 0 [11593,31,17,11] (.l 11527 1 11 [11527,131,11]) (.l 11923 0 0 [11923,271,17,11])) (.n 12377 0 0 [12377,2063,43,11] (.l 12253 0 0 [12253,557,31,11]) (.l 12451 0 0 [12451,283,71,11])))))) (.n 22531 1 11 [22531,131,43,11] (.n 16103 2 0 [16103,61,31,11] (.n 13367 0 0 [13367,557,31] (.n 12983 0 0 [12983,541,271,17] (.n 12671 0 0 [12671,11] (.l 12647 0 0 [12647,31,17]) (.l 12953 0 0 [12953,127,17])) (.n 13043 0 0 [13043,1087,17] (.l 13007 0 0 [13007,271,17]) (.l 13163 0 0 [13163,1097,61,31]))) (.n 13751 0 0 [13751,191] (.n 13487 0 0 [13487,281,47] (.l 13463 0 0 [13463,17,11]) (.l 13697 0 0 [13697,761,127])) (.n 14057 0 0 [14057,71,11] (.l 13781 0 0 [13781,2297,383]) (.l 15737 2 0 [15737,61,43,31,11])))) (.n 18917 0 0 [18917,1051,263,11] (.n 18427 1 17 [18427,271,17] (.n 17291 0 0 [17291,131,11] (.l 17027 0 0 [17027,43,11]) (.l 18223 1 17 [18223,67,17])) (.n 18593 0 0 [18593,1033,47,11] (.l 18503 0 0 [18503,257,43,11]) (.l 18743 0 0 [18743,71,11]))) (.n 20051 0 0 [20051,557,31] (.n 19583 0 0 [19583,17] (.l 19141 0 0 [19141,563,47,17]) (.l 20021 0 0 [20021,71,47])) (.n 20717 0 0 [20717,1151] (.l 20231 0 0 [20231,281,47]) (.l 20983 2 0 [20983,61,43,31,11]))))) (.n 25321 0 0 [25321,1151,11] (.n 24551 0 0 [24551,31,11] (.n 23993 0 0 [23993,43,31,11] (.n 23011 1 11 [23011,523,131,11] (.l 22691 1 31 [22691,61,31]) (.l 23143 1 11 [23143,263,11])) (.n 24251 0 0 [24251,47,43,11] (.l 24133 0 0 [24133,1097,61,31,11]) (.l 24337 0 0 [24337,283,71,43,11]))) (.n 24923 0 0 [24923,67,31,17] (.n 24767 0 0 [24767,43,11] (.l 24671 0 0 [24671,257,43,11]) (.l 24917 0 0 [24917,4153,67,31,17])) (.n 25247 0 0 [25247,263,11] (.l 25057 0 0 [25057,67,17,11]) (.l 25261 0 0 [25261,743,31,17])))) (.n 27011 0 0 [27011,2251,563,47] (.n 26723 0 0 [26723,131,17,11] (.n 25873 0 0 [25873,761,127,17] (.l 25343 0 0 [25343,11]) (.l 26111 0 0 [26111,17])) (.n 26927 0 0 [26927,17,11] (.l 26777 0 0 [26777,4463,31]) (.l 26951 0 0 [26951,1123,281,47]))) (.n 30271 1 11 [30271,43,11] (.n 28541 0 0 [28541,71,67,17] (.l 27617 0 0 [27617,4603,1151]) (.l 28661 0 0 [28661,281,47,17])) (.n 31991 2 0 [31991,43,31,11] (.l 31963 2 0 [31963,131,61,31,11]) (.l 32141 2 0 [32141,487,61,31,11]))))))) (.n 64171 2 0 [64171,263,61,31,11] (.n 49103 0 0 [49103,31,11] (.n 38861 0 0 [38861,127,17] (.n 36313 1 17 [36313,271,67,17] (.n 34781 0 0 [34781,31,17,11] (.n 33923 0 0 [33923,257,43,11] (.n 33797 0 0 [33797,131,43,11] (.l 32713 2 0 [32713,1487,31,11]) .e) (.l 34583 0 0 [34583,131,11])) (.n 35107 0 0 [35107,131,67,17,11] (.l 35053 0 0 [35053,1031,43,17,11]) (.l 35771 0 0 [35771,271,17,11]))) (.n 37223 0 0 [37223,47,11] (.n 36761 0 0 [36761,557,31,11] (.l 36493 0 0 [36493,257,71,43,11]) (.l 36787 1 17 [36787,541,271,17])) (.n 37997 0 0 [37997,2111,11] (.l 37871 0 0 [37871,263,11]) (.l 38351 0 0 [38351,47,17])))) (.n 44203 1 43 [44203,257,43,11] (.n 40427 0 0 [40427,1123,281,47] (.n 39133 0 0 [39133,1151,17] (.l 39023 0 0 [39023,271,17]) (.l 39901 0 0 [39901,281,71,47])) (.n 42943 2 0 [42943,61,31,11] (.l 40751 0 0 [40751,283,71]) (.l 43451 0 0 [43451,71,17]))) (.n 48731 0 0 [48731,131,31,11] (.n 47497 0 0 [47497,127,17,11] (.l 46441 1 11 [46441,2111,11]) (.l 48311 0 0 [48311,61,31,11])) (.n 49037 0 0 [49037,743,31,11] (.l 48847 0 0 [48847,71,43,11]) (.l 49043 0 0 [49043,67,61,31,17]))))) (.n 52631 0 0 [52631,43,17,11] (.n 50291 0 0 [50291,127,11] (.n 49523 0 0 [49523,4127,43,11] (.n 49331 0 0 [49331,4111,257,43,11] (.l 49277 0 0 [49277,191,43,11]) (.l 49411 0 0 [49411,1123,281,47,11])) (.n 49807 0 0 [49807,283,71,11] (.l 49537 0 0 [49537,47,31,17]) (.l 50207 0 0 [50207,523,131,11]))) (.n 50591 0 0 [50591,31,17] (.n 50411 0 0 [50411,4201,191,11] (.l 50383 0 0 [50383,67,47,17]) (.l 50423 0 0 [50423,191,11])) (.n 51971 0 0 [51971,71,61,31] (.l 51431 0 0 [51431,2143,67,17]) (.l 52223 0 0 [52223,17])))) (.n 54101 0 0 [54101,127,71] (.n 52817 0 0 [52817,8803,71,31] (.n 52697 0 0 [52697,8783,61,31] (.l 52691 0 0 [52691,4391,61,31]) (.l 52733 0 0 [52733,47,17,11])) (.n 53861 0 0 [53861,191,47] (.l 53657 0 0 [53657,271,17,11]) (.l 53951 0 0 [53951,281,47]))) (.n 57527 0 0 [57527,47,17] (.n 56681 0 0 [56681,67,47,17] (.l 55127 0 0 [55127,2297,383]) (.l 56813 0 0 [56813,557,31,17])) (.n 61441 1 31 [61441,991,31] (.l 57731 0 0 [57731,283,71,17]) (.l 63073 2 0 [63073,61,47,31,11])))))) (.n 80207 0 0 [80207,557,31] (.n 72497 0 0 [72497,281,47,43,11] (.n 69143 0 0 [69143,67,43,17,11] (.n 67853 0 0 [67853,263,43,11] (.n 64327 0 0 [64327,43,17,11] (.l 64283 2 0 [64283,487,61,31,11]) (.l 65257 2 0 [65257,487,67,61,31,17])) (.n 68713 0 0 [68713,47,43,17,11] (.l 68111 0 0 [68111,43,11]) (.l 69067 1 31 [69067,557,31]))) (.n 71411 0 0 [71411,541,271,17,11] (.n 70141 0 0 [70141,2063,43,17,11] (.l 69431 0 0 [69431,263,11]) (.l 71263 0 0 [71263,131,17,11])) (.n 71807 0 0 [71807,17,11] (.l 71741 0 0 [71741,1087,17,11]) (.l 72493 1 17 [72493,541,271,67,17])))) (.n 75743 0 0 [75743,263,11] (.n 74231 0 0 [74231,1031,43,11] (.n 73523 0 0 [73523,557,31,11] (.l 73013 0 0 [73013,283,71,43,11]) (.l 73883 0 0 [73883,131,47,11])) (.n 75307 0 0 [75307,281,67,47,17] (.l 74771 0 0 [74771,67,31,17]) (.l 75617 0 0 [75617,4201,191,11]))) (.n 76963 0 0 [76963,271,71,17] (.n 76421 0 0 [76421,271,47,17] (.l 75833 0 0 [75833,383,11]) (.l 76781 0 0 [76781,191,67,17])) (.n 77723 0 0 [77723,127,17] (.l 77621 0 0 [77621,761,127,17]) (.l 79241 0 0 [79241,281,47]))))) (.n 95891 0 0 [95891,131,61,31,11] (.n 90127 1 11 [90127,131,43,11] (.n 83203 1 31 [83203,61,31,11] (.n 82007 0 0 [82007,67,17] (.l 81071 0 0 [81071,563,47]) (.l 82493 0 0 [82493,4583,191])) (.n 85843 2 0 [85843,1951,61,31,11] (.l 85711 2 0 [85711,487,61,31,11]) (.l 87977 1 11 [87977,43,31,11]))) (.n 94291 0 0 [94291,2143,67,17,11] (.n 91387 0 0 [91387,67,31,17,11] (.l 90793 1 11 [90793,4127,43,11]) (.l 93481 0 0 [93481,1087,43,17,11])) (.n 95603 0 0 [95603,257,43,31,11] (.l 94427 0 0 [94427,61,43,31,11]) (.l 95803 0 0 [95803,557,43,31,11])))) (.n 98663 0 0 [98663,4111,257,43,11] (.n 97987 0 0 [97987,131,17,11] (.n 97007 0 0 [97007,47,43,11] (.l 96601 0 0 [96601,4391,61,31,11]) (.l 97463 0 0 [97463,131,31,11])) (.n 98297 0 0 [98297,127,43,11] (.l 98207 0 0 [98207,31,11]) (.l 98323 0 0 [98323,523,131,47,11]))) (.n 99053 0 0 [99053,5503,43,11] (.n 98911 0 0 [98911,281,47,11] (.l 98887 0 0 [98887,263,47,11]) (.l 99023 0 0 [99023,2063,43,11])) (.n 99347 0 0 [99347,487,61,31,17] (.l 99131 0 0 [99131,751,47,11]) (.l 99551 0 0 [99551,61,31,17])))))))

private def subProds (cap : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | p :: ps =>
    let rest := subProds cap ps
    rest ++ (rest.filter (fun m => m * p ≤ cap)).map (· * p)

private theorem mem_subProds (cap : ℕ) : ∀ (L : List ℕ) (S : Finset ℕ),
    (∀ x ∈ L, 0 < x) → S ⊆ L.toFinset → (∏ p ∈ S, p) ≤ cap → (∏ p ∈ S, p) ∈ subProds cap L
  | [], S, _, hsub, _ => by
    have : S = ∅ := Finset.subset_empty.mp (by simpa using hsub)
    subst this; simp [subProds]
  | p :: ps, S, hpos, hsub, hle => by
    simp only [subProds, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
    have hpos_ps : ∀ x ∈ ps, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    by_cases hp : p ∈ S
    · right
      let S' := S.erase p
      have hS'sub : S' ⊆ ps.toFinset := by
        intro x hx
        have h1 := hsub (Finset.mem_of_mem_erase hx)
        simp only [List.toFinset_cons, Finset.mem_insert] at h1
        exact h1.resolve_left (Finset.ne_of_mem_erase hx)
      have hmul : (∏ x ∈ S', x) * p = ∏ x ∈ S, x := by
        rw [mul_comm]; exact Finset.mul_prod_erase S (fun x => x) hp
      have hS'le : (∏ x ∈ S', x) ≤ cap :=
        (Nat.le_mul_of_pos_right _ (hpos p (List.mem_cons_self ..))).trans (hmul ▸ hle)
      exact ⟨∏ x ∈ S', x, ⟨mem_subProds cap ps S' hpos_ps hS'sub hS'le, hmul ▸ hle⟩, hmul⟩
    · left
      have hsub' : S ⊆ ps.toFinset := by
        intro x hx
        have h1 := hsub hx
        simp only [List.toFinset_cons, Finset.mem_insert] at h1
        exact h1.resolve_left (fun heq => hp (heq ▸ hx))
      exact mem_subProds cap ps S hpos_ps hsub' hle

private def checkCand (r : ℕ) : Bool :=
  decide (r ≤ 7 ∨ r = 23 ∨ r = 137 ∨ r = 547 ∨ 100000 < r) ||
  Elist.contains r ||
  (let d := compTree.find r; decide (1 < d ∧ d < r ∧ r % d = 0)) ||
  (match rejTree.findOpt r with
   | some (tag, q, A) => checkRejEntry r tag q A
   | none => false)

private def checkAllCands : Bool :=
  (subProds 50000 Esmall).all fun M =>
    ([0, 1, 2] : List ℕ).all fun e =>
      (List.range 16).all fun j =>
        let v := 2 ^ (j + 1) * 3 ^ e * M
        if 100001 < v then true else checkCand (v - 1)

set_option maxHeartbeats 8000000 in
private theorem ok_allCands : checkAllCands = true := by
  decide +kernel

private def checkEinfo : Bool :=
  isStrictDesc Elist.reverse &&
  Einfo.all fun t =>
    let (r, k2, e3, pfs) := t
    isPrime100k r && decide (7 < r ∧ r ≤ 100000 ∧ 0 < k2 ∧ e3 ≤ 2 ∧ 2 ^ k2 * 3 ^ e3 * pfs.prod = r + 1) &&
    isStrictDesc pfs.reverse && pfs.all (fun p => isPrime100k p && decide (3 < p) && Elist.contains p)

set_option maxHeartbeats 4000000 in
private theorem ok_Einfo : checkEinfo = true := by
  decide +kernel

private def e3Of (r : ℕ) : ℕ :=
  match Einfo.find? (fun t => t.1 == r) with
  | some (_, _, e3, _) => e3
  | none => 0

private def pfsOf (r : ℕ) : List ℕ :=
  match Einfo.find? (fun t => t.1 == r) with
  | some (_, _, _, pfs) => pfs
  | none => []

private def maxPar (r : ℕ) : ℕ := (pfsOf r).getLastD 0

private theorem getLastD_mem_of_ne_zero : ∀ l : List ℕ, l.getLastD 0 ≠ 0 → l.getLastD 0 ∈ l
  | [], h => absurd rfl h
  | [_], _ => List.mem_cons_self ..
  | _ :: b :: t, h => List.mem_cons_of_mem _ (getLastD_mem_of_ne_zero (b :: t) h)

private theorem einfo_lookup {r : ℕ} (hr : r ∈ Elist) :
    ∃ k2 : ℕ, 0 < k2 ∧ r.Prime ∧ 7 < r ∧ r ≤ 100000 ∧ e3Of r ≤ 2 ∧
      2 ^ k2 * 3 ^ (e3Of r) * (pfsOf r).prod = r + 1 ∧
      ∀ p ∈ pfsOf r, p.Prime ∧ 3 < p ∧ p ∣ r + 1 ∧ p < r ∧ p ∈ Elist := by
  have hE := ok_Einfo
  simp only [checkEinfo, Bool.and_eq_true, List.all_eq_true] at hE
  obtain ⟨_, hall⟩ := hE
  have hmem : ∃ t ∈ Einfo, (t.1 == r) = true := by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact ⟨t, ht, beq_self_eq_true _⟩
  have hsome : (Einfo.find? (fun t => t.1 == r)).isSome = true := List.find?_isSome.mpr hmem
  rcases Option.isSome_iff_exists.mp hsome with ⟨t, ht⟩
  have ht_mem : t ∈ Einfo := List.mem_of_find?_eq_some ht
  have ht_pred : (t.1 == r) = true := List.find?_some (p := fun x : ℕ × ℕ × ℕ × List ℕ => x.1 == r) ht
  have ht_eq : t.1 = r := beq_iff_eq.mp ht_pred
  rcases t with ⟨r0, k2, e3, pfs⟩
  simp only at ht_eq; subst ht_eq
  have hspec := hall (r0, k2, e3, pfs) ht_mem
  simp only [decide_eq_true_eq, List.contains_eq_mem] at hspec
  obtain ⟨⟨⟨hrp, hr7, hr100, hk2, he3, hprod⟩, _⟩, hpfs⟩ := hspec
  have he3_eq : e3Of r0 = e3 := by unfold e3Of; rw [ht]
  have hpfs_eq : pfsOf r0 = pfs := by unfold pfsOf; rw [ht]
  rw [he3_eq, hpfs_eq]
  refine ⟨k2, hk2, prime_of_isPrime100k hrp, hr7, hr100, he3, hprod, fun p hp => ?_⟩
  obtain ⟨⟨hpp, hp3⟩, hpE⟩ := hpfs p hp
  have hdvd_prod : p ∣ pfs.prod := List.dvd_prod hp
  have h2_dvd : 2 ∣ 2 ^ k2 := dvd_pow_self 2 (by omega)
  have h2p_dvd : 2 * p ∣ r0 + 1 := by
    rw [← hprod]
    rcases h2_dvd with ⟨a, ha⟩
    rcases hdvd_prod with ⟨b, hb⟩
    refine ⟨a * 3 ^ e3 * b, ?_⟩
    rw [ha, hb]; ring
  have h2p_le : 2 * p ≤ r0 + 1 := Nat.le_of_dvd (Nat.succ_pos r0) h2p_dvd
  exact ⟨prime_of_isPrime100k hpp, hp3, dvd_trans (dvd_mul_left p 2) h2p_dvd, by omega, hpE⟩

private theorem pfsOf_spec {r : ℕ} (hr : r ∈ Elist) :
    ∀ p ∈ pfsOf r, p.Prime ∧ 3 < p ∧ p ∣ r + 1 ∧ p < r ∧ p ∈ Elist := by
  obtain ⟨_, _, _, _, _, _, _, h⟩ := einfo_lookup hr
  exact h

private theorem e3Of_le_fact {r : ℕ} (hr : r ∈ Elist) : e3Of r ≤ (r + 1).factorization 3 := by
  obtain ⟨k2, _, _, _, _, _, hprod, _⟩ := einfo_lookup hr
  have hd : 3 ^ (e3Of r) ∣ r + 1 := by
    rw [← hprod]
    exact ⟨2 ^ k2 * (pfsOf r).prod, by ring⟩
  exact (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mp hd

private theorem Esmall_pos : ∀ x ∈ Esmall, 0 < x := by
  intro x hx
  have hxE : x ∈ Elist := (List.mem_filter.mp hx).1
  obtain ⟨_, _, _, h7, _⟩ := einfo_lookup hxE
  omega

private theorem mem_Elist_of_mem_W {W : Finset ℕ}
    (hW : ∀ r ∈ W, r.Prime ∧ 7 < r ∧ r ≤ 100000 ∧ r ∉ ({547, 137, 23} : Finset ℕ))
    (hp : ∀ p : ℕ, p.Prime → 3 < p → (∑ r ∈ W, (r + 1).factorization p) ≤ if p ∈ W then 1 else 0)
    (h3 : (∑ r ∈ W, (r + 1).factorization 3) ≤ 2)
    (hhi : (∏ r ∈ W, ((r : ℚ) + 1) / (r : ℚ)) ≤ 1125001 / 1000000) :
    ∀ r ∈ W, r ∈ Elist := by
  have hstrong : ∀ n : ℕ, ∀ r ∈ W, r ≤ n → r ∈ Elist := by
    intro n
    induction n with
    | zero =>
      intro r hr hle
      have := (hW r hr).2.1; omega
    | succ n ih =>
      intro r hr hle
      obtain ⟨hrp, hr7, hr100, hr_excl⟩ := hW r hr
      let PF := (r + 1).primeFactors
      let S := PF.filter (fun p => 3 < p)
      have h2_dvd : 2 ∣ r + 1 := by
        rcases hrp.eq_two_or_odd with rfl | hodd
        · omega
        · exact ⟨(r + 1) / 2, by omega⟩
      have hS_spec : ∀ p ∈ S, p.Prime ∧ 3 < p ∧ p ∣ r + 1 ∧ p ∈ W ∧
          (r + 1).factorization p = 1 ∧ p ≤ 50000 ∧ p < r ∧ p ∈ Esmall := by
        intro p hpS
        have hpPF := (Finset.mem_filter.mp hpS).1
        have hp3 := (Finset.mem_filter.mp hpS).2
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpPF
        have hpd : p ∣ r + 1 := Nat.dvd_of_mem_primeFactors hpPF
        have hpos : 1 ≤ (r + 1).factorization p := hpp.factorization_pos_of_dvd (Nat.succ_ne_zero r) hpd
        have hsum : (r + 1).factorization p ≤ ∑ z ∈ W, (z + 1).factorization p :=
          Finset.single_le_sum (f := fun z => (z + 1).factorization p) (fun _ _ => Nat.zero_le _) hr
        have hcap := hp p hpp hp3
        have hpW : p ∈ W := by
          by_contra hnot; rw [if_neg hnot] at hcap; omega
        rw [if_pos hpW] at hcap
        have hfac1 : (r + 1).factorization p = 1 := by omega
        have hcop : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).mp hd; omega
        have h2p : 2 * p ≤ r + 1 := Nat.le_of_dvd (Nat.succ_pos r) (hcop.mul_dvd_of_dvd_of_dvd h2_dvd hpd)
        have hplt : p < r := by omega
        have hp50 : p ≤ 50000 := by omega
        have hpE : p ∈ Elist := ih p hpW (by omega)
        have hpEs : p ∈ Esmall := List.mem_filter.mpr ⟨hpE, decide_eq_true hp50⟩
        exact ⟨hpp, hp3, hpd, hpW, hfac1, hp50, hplt, hpEs⟩
      have hS_sub : S ⊆ Esmall.toFinset := fun p hpS => List.mem_toFinset.mpr (hS_spec p hpS).2.2.2.2.2.2.2
      let k2 := (r + 1).factorization 2
      let e3 := (r + 1).factorization 3
      let M := ∏ p ∈ S, p
      have hdecomp : 2 ^ k2 * 3 ^ e3 * M = r + 1 := by
        have hfull := Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero r)
        have hsplit := Finset.prod_filter_mul_prod_filter_not PF (fun p => p ≤ 3)
          (fun p => p ^ (r + 1).factorization p)
        have hlow : (∏ p ∈ PF.filter (fun p => p ≤ 3), p ^ (r + 1).factorization p) = 2 ^ k2 * 3 ^ e3 := by
          have hsub23 : PF.filter (fun p => p ≤ 3) ⊆ ({2, 3} : Finset ℕ) := by
            intro p hp1
            have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp1).1
            have hp3 := (Finset.mem_filter.mp hp1).2
            have h2le := hpp.two_le
            simp only [Finset.mem_insert, Finset.mem_singleton]; omega
          have h1 : (∏ p ∈ PF.filter (fun p => p ≤ 3), p ^ (r + 1).factorization p) =
              ∏ p ∈ ({2, 3} : Finset ℕ), p ^ (r + 1).factorization p := by
            apply Finset.prod_subset hsub23
            intro p _ hpnot
            have hnotPF : p ∉ PF := by
              intro hpPF
              have : p ≤ 3 := by simp only [Finset.mem_insert, Finset.mem_singleton] at *; omega
              exact hpnot (Finset.mem_filter.mpr ⟨hpPF, this⟩)
            have h0 : (r + 1).factorization p = 0 := by
              by_contra hne
              have : p ∈ (r + 1).factorization.support := Finsupp.mem_support_iff.mpr hne
              rw [Nat.support_factorization] at this
              exact hnotPF this
            simp [h0]
          rw [h1, Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)]
        have hhigh : (∏ p ∈ PF.filter (fun p => ¬ p ≤ 3), p ^ (r + 1).factorization p) = M := by
          have heqF : PF.filter (fun p => ¬ p ≤ 3) = S := by
            ext p; simp only [S, Finset.mem_filter, not_le]
          rw [heqF]
          apply Finset.prod_congr rfl
          intro p hpS
          rw [(hS_spec p hpS).2.2.2.2.1, pow_one]
        rw [hlow, hhigh] at hsplit
        exact hsplit.trans hfull.symm
      have hk2_pos : 1 ≤ k2 := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero r) h2_dvd
      have hM_pos : 0 < M := Finset.prod_pos fun p hpS => (hS_spec p hpS).1.pos
      have hk2_le : k2 - 1 < 16 := by
        have h2pow : 2 ^ k2 ≤ r + 1 := by
          have : 0 < 3 ^ e3 * M := by positivity
          calc 2 ^ k2 ≤ 2 ^ k2 * (3 ^ e3 * M) := Nat.le_mul_of_pos_right _ this
            _ = 2 ^ k2 * 3 ^ e3 * M := by ring
            _ = r + 1 := hdecomp
        by_contra hge
        have h17 : 17 ≤ k2 := by omega
        have hpow : 2 ^ 17 ≤ 2 ^ k2 := Nat.pow_le_pow_right (by decide) h17
        omega
      have he3_le : e3 ≤ 2 :=
        (Finset.single_le_sum (f := fun z => (z + 1).factorization 3) (fun _ _ => Nat.zero_le _) hr).trans h3
      have hM_le : M ≤ 50000 := by
        have h2le : 2 ≤ 2 ^ k2 := by
          calc 2 = 2 ^ 1 := by ring
            _ ≤ 2 ^ k2 := Nat.pow_le_pow_right (by decide) hk2_pos
        have h3pos : 1 ≤ 3 ^ e3 := Nat.one_le_pow _ _ (by decide)
        have h23 : 2 ≤ 2 ^ k2 * 3 ^ e3 := by nlinarith
        have : 2 * M ≤ 2 ^ k2 * 3 ^ e3 * M := Nat.mul_le_mul_right M h23
        omega
      have hM_mem : M ∈ subProds 50000 Esmall := mem_subProds 50000 Esmall S Esmall_pos hS_sub hM_le
      have hcand : checkCand r = true := by
        have hA := List.all_eq_true.mp ok_allCands M hM_mem
        have he_mem : e3 ∈ ([0, 1, 2] : List ℕ) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
        have hB := List.all_eq_true.mp hA e3 he_mem
        have hj_mem : k2 - 1 ∈ List.range 16 := List.mem_range.mpr hk2_le
        have hC := List.all_eq_true.mp hB (k2 - 1) hj_mem
        have hv : 2 ^ (k2 - 1 + 1) * 3 ^ e3 * M = r + 1 := by
          have : k2 - 1 + 1 = k2 := by omega
          rw [this, hdecomp]
        dsimp only at hC
        rw [hv] at hC
        have hnotgt : ¬ (100001 < r + 1) := by omega
        rw [if_neg hnotgt] at hC
        simpa using hC
      simp only [checkCand, Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hcand
      rcases hcand with ((hbad | hE) | hcomp) | hrej
      · exfalso
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr_excl
        omega
      · exact hE
      · exfalso
        obtain ⟨hd1, hdlt, hdmod⟩ := hcomp
        have hdvd := Nat.dvd_of_mod_eq_zero hdmod
        rcases hrp.eq_one_or_self_of_dvd _ hdvd with h1 | h2 <;> omega
      · exfalso
        cases hopt : rejTree.findOpt r with
        | none => rw [hopt] at hrej; exact Bool.false_ne_true hrej
        | some v =>
          rcases v with ⟨tag, q, A⟩
          rw [hopt] at hrej
          exact rejEntry_not_mem_W hW hp h3 hhi hrej hr
  intro r hr
  exact hstrong 100000 r hr (hW r hr).2.2.1

private def checkNotAdm (fin fout adm : List ℕ) (e_rem : ℕ) (r : ℕ) : Bool :=
  fout.contains r ||
  decide (e_rem < e3Of r) ||
  fin.any (fun f => (pfsOf r).any (fun p => (pfsOf f).contains p)) ||
  decide (1000000 * ((fin.map (fun x : ℕ => x + 1)).prod * (r + 1)) > 1125001 * (fin.prod * r)) ||
  (pfsOf r).any (fun p => !fin.contains p && !adm.contains p)

private def checkLeaf (fin fout heads adm adm_roots : List ℕ) (e_rem : ℕ) (wt : WtTree) : Bool :=
  isStrictDesc fin.reverse &&
  isStrictDesc heads.reverse &&
  isStrictDesc adm.reverse &&
  isStrictDesc adm_roots.reverse &&
  fin.all (fun x => Elist.contains x) &&
  heads.all (fun x => fin.contains x) &&
  adm.all (fun x => Elist.contains x && !fin.contains x && decide (e3Of x ≤ e_rem)) &&
  adm_roots.all (fun x => adm.contains x) &&
  decide (e_rem + (fin.map e3Of).sum = 2) &&
  Elist.all (fun r => fin.contains r || adm.contains r || checkNotAdm fin fout adm e_rem r) &&
  adm.all (fun r =>
    if maxPar r == 0 then adm_roots.contains r
    else !fin.contains (maxPar r) || heads.contains (maxPar r)) &&
  (heads ++ adm).all (fun c =>
    decide (SC ≤ wt.get c 0 ∧ SC ≤ wt.get c 1 ∧ SC ≤ wt.get c 2)) &&
  adm.all (fun r =>
    let p := maxPar r
    if p == 0 then true
    else if (heads ++ adm).contains p then
      ([0, 1, 2] : List ℕ).all (fun e =>
        if e3Of r ≤ e then decide (mulUp (divUp (r + 1) r) (wt.get r (e - e3Of r)) ≤ wt.get p e)
        else true)
    else true) &&
  (let base := fin.map (fun r => divUp (r + 1) r)
   if e_rem == 0 then
     adm_roots.all (fun a => e3Of a == 0) &&
     decide (625 * prodUp (base ++ heads.map (fun h => wt.get h 0) ++
       adm_roots.map (fun a => mulUp (divUp (a + 1) a) (wt.get a 0))) ≤ 703 * SC)
   else if e_rem == 2 then
     decide (625 * prodUp (base ++ heads.map (fun h => wt.get h 2) ++
       adm_roots.map (fun a => mulUp (divUp (a + 1) a) (wt.get a (2 - e3Of a)))) ≤ 703 * SC)
   else
     let r0 := adm_roots.filter (fun a => e3Of a == 0)
     let r1 := adm_roots.filter (fun a => e3Of a == 1)
     adm_roots.all (fun a => decide (e3Of a ≤ 1)) &&
     decide (625 * prodUp (base ++ heads.map (fun h => wt.get h 0) ++
       r0.map (fun a => mulUp (divUp (a + 1) a) (wt.get a 0))) ≤ 703 * SC) &&
     heads.all (fun hstar =>
       decide (625 * prodUp (base ++
         heads.map (fun h => wt.get h (if h == hstar then 1 else 0)) ++
         r0.map (fun a => mulUp (divUp (a + 1) a) (wt.get a 0))) ≤ 703 * SC)) &&
     r0.all (fun astar =>
       decide (625 * prodUp (base ++ heads.map (fun h => wt.get h 0) ++
         r0.map (fun a => mulUp (divUp (a + 1) a) (wt.get a (if a == astar then 1 else 0)))) ≤ 703 * SC)) &&
     r1.all (fun astar =>
       decide (625 * prodUp (base ++ heads.map (fun h => wt.get h 0) ++
         r0.map (fun a => mulUp (divUp (a + 1) a) (wt.get a 0)) ++
         [mulUp (divUp (astar + 1) astar) (wt.get astar 0)]) ≤ 703 * SC)))

private def rootOf (W' : Finset ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | n + 1, x =>
    let p := maxPar x
    if p ∈ W' then rootOf W' n p else if p = 0 then x else p

private theorem rootOf_succ (W' : Finset ℕ) (n x : ℕ) :
    rootOf W' (n + 1) x = if maxPar x ∈ W' then rootOf W' n (maxPar x) else if maxPar x = 0 then x else maxPar x :=
  rfl

private theorem rootOf_eq_of_ge {W' : Finset ℕ}
    (hlt : ∀ z ∈ W', maxPar z ≠ 0 → maxPar z < z)
    (h0 : 0 ∉ W') :
    ∀ n m x, x ∈ W' → x ≤ n → x ≤ m → rootOf W' n x = rootOf W' m x
  | 0, _, x, hx, hxn, _ => by
    have : x = 0 := by omega
    subst this; exact absurd hx h0
  | _, 0, x, hx, _, hxm => by
    have : x = 0 := by omega
    subst this; exact absurd hx h0
  | n + 1, m + 1, x, hx, hxn, hxm => by
    simp only [rootOf]
    split_ifs with hp
    · have hp0 : maxPar x ≠ 0 := fun h => h0 (h ▸ hp)
      have hpx : maxPar x < x := hlt x hx hp0
      exact rootOf_eq_of_ge hlt h0 n m (maxPar x) hp (by omega) (by omega)
    · rfl
    · rfl

private theorem chain_bound {heads adm : List ℕ} {wt : WtTree}
    (hwt_ge : ∀ c ∈ heads ++ adm, SC ≤ wt.get c 0 ∧ SC ≤ wt.get c 1 ∧ SC ≤ wt.get c 2)
    (hwt_step : ∀ r ∈ adm, maxPar r ≠ 0 → maxPar r ∈ heads ++ adm →
      ∀ e ≤ 2, e3Of r ≤ e → mulUp (divUp (r + 1) r) (wt.get r (e - e3Of r)) ≤ wt.get (maxPar r) e)
    (hE_adm : ∀ r ∈ adm, r ∈ Elist) :
    ∀ k : ℕ, ∀ (S : Finset ℕ) (c e : ℕ),
      S.card ≤ k →
      S ⊆ adm.toFinset →
      c ∈ heads ++ adm →
      0 < c →
      e ≤ 2 →
      (∑ x ∈ S, e3Of x) ≤ e →
      (∀ r₁ ∈ S, ∀ r₂ ∈ S, maxPar r₁ ≠ 0 → maxPar r₁ = maxPar r₂ → r₁ = r₂) →
      (∀ x ∈ S, maxPar x = c ∨ maxPar x ∈ S) →
      (∏ x ∈ S, ((x : ℚ) + 1) / (x : ℚ)) ≤ (wt.get c e : ℚ) / (SC : ℚ) := by
  intro k
  induction k with
  | zero =>
    intro S c e hk _ hc _ he _ _ _
    have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hS; simp only [Finset.prod_empty]
    have hge : SC ≤ wt.get c e := by
      have h := hwt_ge c hc
      have : e = 0 ∨ e = 1 ∨ e = 2 := by omega
      rcases this with rfl | rfl | rfl <;> [exact h.1; exact h.2.1; exact h.2.2]
    rw [le_div_iff₀ SC_pos, one_mul]; exact_mod_cast hge
  | succ k ih =>
    intro S c e hk hSsub hc hcpos he hsum hinj hclosed
    by_cases hne : S.Nonempty
    · let r := S.min' hne
      have hrS : r ∈ S := Finset.min'_mem S hne
      have hrAdm : r ∈ adm := List.mem_toFinset.mp (hSsub hrS)
      have hrE : r ∈ Elist := hE_adm r hrAdm
      have hrpos : 0 < r := by obtain ⟨_, _, _, h7, _⟩ := einfo_lookup hrE; omega
      have hmr_eq : maxPar r = c := by
        rcases hclosed r hrS with h1 | h2
        · exact h1
        · exfalso
          have hmr0 : maxPar r ≠ 0 := by
            intro hz
            have h0E := hE_adm 0 (List.mem_toFinset.mp (hSsub (hz ▸ h2)))
            obtain ⟨_, _, _, h7, _⟩ := einfo_lookup h0E; omega
          have hlt : maxPar r < r :=
            (pfsOf_spec hrE) (maxPar r) (getLastD_mem_of_ne_zero _ hmr0) |>.2.2.2.1
          have hle := Finset.min'_le S (maxPar r) h2
          omega
      let S' := S.erase r
      have hcard' : S'.card ≤ k := by
        have h1 : S'.card = S.card - 1 := Finset.card_erase_of_mem hrS
        omega
      have hS'sub : S' ⊆ adm.toFinset := (Finset.erase_subset r S).trans hSsub
      have hsum_split : e3Of r + ∑ x ∈ S', e3Of x = ∑ x ∈ S, e3Of x :=
        Finset.add_sum_erase S e3Of hrS
      have her_le : e3Of r ≤ e := by omega
      have hsum' : ∑ x ∈ S', e3Of x ≤ e - e3Of r := by omega
      have hclosed' : ∀ x ∈ S', maxPar x = r ∨ maxPar x ∈ S' := by
        intro x hx
        have hxS := Finset.mem_of_mem_erase hx
        have hxr := Finset.ne_of_mem_erase hx
        rcases hclosed x hxS with h1 | h2
        · exfalso
          have : x = r := hinj x hxS r hrS (by omega) (h1.trans hmr_eq.symm)
          exact hxr this
        · by_cases hmr : maxPar x = r
          · left; exact hmr
          · right; exact Finset.mem_erase.mpr ⟨hmr, h2⟩
      have hprod' : (∏ x ∈ S', ((x : ℚ) + 1) / (x : ℚ)) ≤ (wt.get r (e - e3Of r) : ℚ) / (SC : ℚ) :=
        ih S' r (e - e3Of r) hcard' hS'sub (List.mem_append_right _ hrAdm) hrpos (by omega) hsum'
          (fun a ha b hb => hinj a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
          hclosed'
      have hprod_split : (∏ x ∈ S, ((x : ℚ) + 1) / (x : ℚ)) =
          (((r : ℚ) + 1) / (r : ℚ)) * (∏ x ∈ S', ((x : ℚ) + 1) / (x : ℚ)) :=
        (Finset.mul_prod_erase S (fun x => ((x : ℚ) + 1) / (x : ℚ)) hrS).symm
      rw [hprod_split]
      have hr_le : (((r : ℚ) + 1) / (r : ℚ)) ≤ (divUp (r + 1) r : ℚ) / (SC : ℚ) := by
        have := divUp_spec (a := r + 1) hrpos
        simpa [Nat.cast_add, Nat.cast_one] using this
      have hnn' : 0 ≤ ∏ x ∈ S', ((x : ℚ) + 1) / (x : ℚ) := Finset.prod_nonneg fun x _ => by positivity
      have hmul1 : (((r : ℚ) + 1) / (r : ℚ)) * (∏ x ∈ S', ((x : ℚ) + 1) / (x : ℚ)) ≤
          ((divUp (r + 1) r : ℚ) / SC) * ((wt.get r (e - e3Of r) : ℚ) / SC) :=
        mul_le_mul hr_le hprod' hnn' (div_nonneg (Nat.cast_nonneg _) SC_pos.le)
      have hmul2 := mulUp_spec (divUp (r + 1) r) (wt.get r (e - e3Of r))
      have hstep : mulUp (divUp (r + 1) r) (wt.get r (e - e3Of r)) ≤ wt.get c e := by
        have hs := hwt_step r hrAdm (by omega) (hmr_eq.symm ▸ hc) e he her_le
        rwa [hmr_eq] at hs
      have hstepQ : (mulUp (divUp (r + 1) r) (wt.get r (e - e3Of r)) : ℚ) / SC ≤ (wt.get c e : ℚ) / SC :=
        div_le_div_of_nonneg_right (by exact_mod_cast hstep) SC_pos.le
      exact hmul1.trans (hmul2.trans hstepQ)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]
      have hge : SC ≤ wt.get c e := by
        have h := hwt_ge c hc
        have : e = 0 ∨ e = 1 ∨ e = 2 := by omega
        rcases this with rfl | rfl | rfl <;> [exact h.1; exact h.2.1; exact h.2.2]
      rw [le_div_iff₀ SC_pos, one_mul]; exact_mod_cast hge

set_option maxHeartbeats 1200000 in
private theorem leaf_bound {W : Finset ℕ}
    (hW : ∀ r ∈ W, r.Prime ∧ 7 < r ∧ r ≤ 100000 ∧ r ∉ ({547, 137, 23} : Finset ℕ))
    (hp : ∀ p : ℕ, p.Prime → 3 < p → (∑ r ∈ W, (r + 1).factorization p) ≤ if p ∈ W then 1 else 0)
    (h3 : (∑ r ∈ W, (r + 1).factorization 3) ≤ 2)
    (hhi : (∏ r ∈ W, ((r : ℚ) + 1) / (r : ℚ)) ≤ 1125001 / 1000000)
    (hWE : ∀ r ∈ W, r ∈ Elist)
    {fin fout heads adm adm_roots : List ℕ} {e_rem : ℕ} {wt : WtTree}
    (hfin : ∀ r ∈ fin, r ∈ W)
    (hfout : ∀ r ∈ fout, r ∉ W)
    (hchk : checkLeaf fin fout heads adm adm_roots e_rem wt = true) :
    (∏ r ∈ W, ((r : ℚ) + 1) / (r : ℚ)) ≤ 703 / 625 := by
  simp only [checkLeaf, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem,
    Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hfin_d, hheads_d⟩, hadm_d⟩, hroots_d⟩, hfinE⟩, hheads_sub⟩, hadm_spec⟩, hroots_sub⟩,
    he_rem_eq⟩, hnotAdm_all⟩, hadm_mp⟩, hwt_ge⟩, hwt_step_raw⟩, hbound⟩ := hchk
  have hfin_nd : fin.Nodup := nodup_of_isStrictDesc_rev hfin_d
  have hheads_nd : heads.Nodup := nodup_of_isStrictDesc_rev hheads_d
  have hadm_nd : adm.Nodup := nodup_of_isStrictDesc_rev hadm_d
  have hroots_nd : adm_roots.Nodup := nodup_of_isStrictDesc_rev hroots_d
  have hfin_subW : fin.toFinset ⊆ W := fun x hx => hfin x (List.mem_toFinset.mp hx)
  let W' := W \ fin.toFinset
  have hW'_sum3 : ∑ x ∈ W', e3Of x ≤ e_rem := by
    have hsplit := Finset.sum_sdiff hfin_subW (f := e3Of)
    have hfin_sum : ∑ x ∈ fin.toFinset, e3Of x = (fin.map e3Of).sum := (list_sum_eq_toFinset hfin_nd).symm
    have htot : ∑ x ∈ W, e3Of x ≤ 2 :=
      (Finset.sum_le_sum fun x hx => e3Of_le_fact (hWE x hx)).trans h3
    change ∑ x ∈ W', e3Of x + ∑ x ∈ fin.toFinset, e3Of x = ∑ x ∈ W, e3Of x at hsplit
    omega
  -- Unique parent property on W
  have hp_uniq : ∀ r₁ ∈ W, ∀ r₂ ∈ W, ∀ p ∈ pfsOf r₁, p ∈ pfsOf r₂ → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ p hp1 hp2
    by_contra hne
    have hs1 := (pfsOf_spec (hWE r₁ hr₁)) p hp1
    have hs2 := (pfsOf_spec (hWE r₂ hr₂)) p hp2
    have h1 : 1 ≤ (r₁ + 1).factorization p := hs1.1.factorization_pos_of_dvd (Nat.succ_ne_zero r₁) hs1.2.2.1
    have h2 : 1 ≤ (r₂ + 1).factorization p := hs2.1.factorization_pos_of_dvd (Nat.succ_ne_zero r₂) hs2.2.2.1
    have hpair : ({r₁, r₂} : Finset ℕ) ⊆ W := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum := Finset.sum_le_sum_of_subset (f := fun z => (z + 1).factorization p) hpair
    rw [Finset.sum_pair hne] at hsum
    have hcap := hp p hs1.1 hs1.2.1
    split_ifs at hcap <;> omega
  have hp_memW : ∀ r ∈ W, ∀ p ∈ pfsOf r, p ∈ W := by
    intro r hr p hpr
    have hs := (pfsOf_spec (hWE r hr)) p hpr
    have h1 : 1 ≤ (r + 1).factorization p := hs.1.factorization_pos_of_dvd (Nat.succ_ne_zero r) hs.2.2.1
    have hsum : (r + 1).factorization p ≤ ∑ z ∈ W, (z + 1).factorization p :=
      Finset.single_le_sum (f := fun z => (z + 1).factorization p) (fun _ _ => Nat.zero_le _) hr
    have hcap := hp p hs.1 hs.2.1
    by_contra hnot; rw [if_neg hnot] at hcap; omega
  -- Prove W' ⊆ adm.toFinset by strong induction on r
  have hW'_sub_adm : W' ⊆ adm.toFinset := by
    have hstrong : ∀ n : ℕ, ∀ r ∈ W', r ≤ n → r ∈ adm := by
      intro n
      induction n with
      | zero =>
        intro r hr hle
        have := (hW r (Finset.mem_sdiff.mp hr).1).2.1; omega
      | succ n ih =>
        intro r hr hle
        have hrW := (Finset.mem_sdiff.mp hr).1
        have hrnotF : r ∉ fin := by
          have := (Finset.mem_sdiff.mp hr).2; simpa using this
        have hchkR := hnotAdm_all r (hWE r hrW)
        simp only [Bool.or_eq_true, List.contains_eq_mem, checkNotAdm, decide_eq_true_eq,
          List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hchkR
        rcases hchkR with (h1 | h2) | hbad
        · exact absurd h1 hrnotF
        · exact h2
        · exfalso
          rcases hbad with (((hf | he3) | hdup) | hpr) | hanc
          · exact hfout r hf hrW
          · have : e3Of r ≤ ∑ x ∈ W', e3Of x := Finset.single_le_sum (f := e3Of) (fun _ _ => Nat.zero_le _) hr
            omega
          · obtain ⟨f, hf, p, hpr, hpf⟩ := hdup
            have hfW := hfin f hf
            have heq := hp_uniq r hrW f hfW p hpr hpf
            exact hrnotF (heq ▸ hf)
          · have hsubU : insert r fin.toFinset ⊆ W := Finset.insert_subset hrW hfin_subW
            have hle_W : (∏ x ∈ insert r fin.toFinset, ((x : ℚ) + 1) / (x : ℚ)) ≤
                ∏ x ∈ W, ((x : ℚ) + 1) / (x : ℚ) := by
              apply Finset.prod_le_prod_of_subset_of_one_le hsubU
              · intro x _; positivity
              · intro x hx _
                have hpos : (0 : ℚ) < (x : ℚ) := Nat.cast_pos.mpr (by have := (hW x hx).2.1; omega)
                rw [one_le_div hpos]; linarith
            have hr_not_fin : r ∉ fin.toFinset := by simpa using hrnotF
            rw [Finset.prod_insert hr_not_fin, list_prod_div_eq hfin_nd] at hle_W
            have hfin_pos : (0 : ℚ) < (fin.prod : ℚ) := by
              have : 0 < fin.prod := List.prod_pos fun x hx => by
                have := (hW x (hfin x hx)).2.1; omega
              exact_mod_cast this
            have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (by have := (hW r hrW).2.1; omega)
            have hgt : (1125001 : ℚ) / 1000000 <
                (((r : ℚ) + 1) / (r : ℚ)) * (((fin.map (fun x : ℕ => x + 1)).prod : ℚ) / (fin.prod : ℚ)) := by
              rw [div_mul_div_comm, div_lt_div_iff₀ (by norm_num) (mul_pos hr_pos hfin_pos)]
              have hq : (1125001 : ℚ) * ((fin.prod : ℚ) * (r : ℚ)) <
                  1000000 * (((fin.map (fun x : ℕ => x + 1)).prod : ℚ) * ((r : ℚ) + 1)) := by
                exact_mod_cast hpr
              linarith
            linarith
          · obtain ⟨p, hpr, hpnotF, hpnotA⟩ := hanc
            have hpW := hp_memW r hrW p hpr
            have hplt := ((pfsOf_spec (hWE r hrW)) p hpr).2.2.2.1
            have hpnotF' : p ∉ fin := decide_eq_false_iff_not.mp hpnotF
            have hpW' : p ∈ W' := Finset.mem_sdiff.mpr ⟨hpW, by simpa using hpnotF'⟩
            exact (decide_eq_false_iff_not.mp hpnotA) (ih p hpW' (by omega))
    intro r hr
    exact List.mem_toFinset.mpr (hstrong 100000 r hr (hW r (Finset.mem_sdiff.mp hr).1).2.2.1)
  -- Helper properties for W' and rootOf
  have hW'_hlt : ∀ z ∈ W', maxPar z ≠ 0 → maxPar z < z := by
    intro z hz hne
    exact ((pfsOf_spec (hWE z (Finset.mem_sdiff.mp hz).1)) _
      (getLastD_mem_of_ne_zero _ hne)).2.2.2.1
  have h0_not_W' : 0 ∉ W' := by
    intro h0; have := (hW 0 (Finset.mem_sdiff.mp h0).1).2.1; omega
  have hW'_hinj : ∀ r₁ ∈ W', ∀ r₂ ∈ W', maxPar r₁ ≠ 0 → maxPar r₁ = maxPar r₂ → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ hne heq
    have h1 : maxPar r₁ ∈ pfsOf r₁ := getLastD_mem_of_ne_zero _ hne
    have hne2 : maxPar r₂ ≠ 0 := heq ▸ hne
    have h2 : maxPar r₂ ∈ pfsOf r₂ := getLastD_mem_of_ne_zero (pfsOf r₂) hne2
    rw [← heq] at h2
    exact hp_uniq r₁ (Finset.mem_sdiff.mp hr₁).1 r₂ (Finset.mem_sdiff.mp hr₂).1 (maxPar r₁) h1 h2
  have hheads_disj_roots : ∀ x, x ∈ heads → x ∉ adm_roots := by
    intro x hxh hxr
    have hxf : x ∈ fin := hheads_sub x hxh
    have hxa : x ∈ adm := hroots_sub x hxr
    exact (decide_eq_false_iff_not.mp (hadm_spec x hxa).1.2) hxf
  -- Define rF := rootOf W' 100001
  let rF : ℕ → ℕ := rootOf W' 100001
  have hrF_step : ∀ x ∈ W', maxPar x ∈ W' → rF (maxPar x) = rF x := by
    intro x hx hmp
    have hxle : x ≤ 100000 := (hW x (Finset.mem_sdiff.mp hx).1).2.2.1
    have hmp0 : maxPar x ≠ 0 := fun h => h0_not_W' (h ▸ hmp)
    have hlt : maxPar x < x := hW'_hlt x hx hmp0
    change rootOf W' 100001 (maxPar x) = rootOf W' (100000 + 1) x
    rw [rootOf_succ W' 100000 x, if_pos hmp]
    exact rootOf_eq_of_ge hW'_hlt h0_not_W' 100001 100000 (maxPar x) hmp (by omega) (by omega)
  have hrF_mem : ∀ n x, x ∈ W' → x ≤ n → rootOf W' n x ∈ heads ++ adm_roots := by
    intro n
    induction n with
    | zero =>
      intro x hx hle; have := (hW x (Finset.mem_sdiff.mp hx).1).2.1; omega
    | succ n ih =>
      intro x hx hle
      rw [rootOf_succ]
      split_ifs with hmp h0
      · have hmp0 : maxPar x ≠ 0 := fun h => h0_not_W' (h ▸ hmp)
        exact ih (maxPar x) hmp (by have := hW'_hlt x hx hmp0; omega)
      · have hxAdm := List.mem_toFinset.mp (hW'_sub_adm hx)
        have hmpSpec := hadm_mp x hxAdm
        rw [if_pos h0, decide_eq_true_eq] at hmpSpec
        exact List.mem_append_right _ hmpSpec
      · have hxAdm := List.mem_toFinset.mp (hW'_sub_adm hx)
        have hmpSpec := hadm_mp x hxAdm
        rw [if_neg h0] at hmpSpec
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hmpSpec
        have hmpW : maxPar x ∈ W :=
          hp_memW x (Finset.mem_sdiff.mp hx).1 (maxPar x) (getLastD_mem_of_ne_zero _ h0)
        have hmpF : maxPar x ∈ fin := by
          have : maxPar x ∈ fin.toFinset := by
            by_contra hnot; exact hmp (Finset.mem_sdiff.mpr ⟨hmpW, hnot⟩)
          exact List.mem_toFinset.mp this
        exact List.mem_append_left _ (hmpSpec.resolve_left (fun hn => hn hmpF))
  -- Fiberwise bounds for each c in heads and adm_roots
  let F (c : ℕ) : Finset ℕ := W'.filter (fun x => rF x = c)
  have hwt_step : ∀ r ∈ adm, maxPar r ≠ 0 → maxPar r ∈ heads ++ adm →
      ∀ e ≤ 2, e3Of r ≤ e → mulUp (divUp (r + 1) r) (wt.get r (e - e3Of r)) ≤ wt.get (maxPar r) e := by
    intro r hr hmp0 hmpMem e he her
    have h1 := hwt_step_raw r hr
    rw [if_neg hmp0, if_pos hmpMem, List.all_eq_true] at h1
    have he_mem : e ∈ ([0, 1, 2] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    have h2 := h1 e he_mem
    simp only [if_pos her, decide_eq_true_eq] at h2
    exact h2
  have hE_adm : ∀ r ∈ adm, r ∈ Elist := fun r hr => (hadm_spec r hr).1.1
  have hF_head : ∀ c ∈ heads, ∀ e ≤ 2, (∑ x ∈ F c, e3Of x) ≤ e →
      (∏ x ∈ F c, ((x : ℚ) + 1) / (x : ℚ)) ≤ (wt.get c e : ℚ) / (SC : ℚ) := by
    intro c hc e he hsum
    have hcpos : 0 < c := by
      obtain ⟨_, _, _, h7, _⟩ := einfo_lookup (hfinE c (hheads_sub c hc)); omega
    refine chain_bound hwt_ge hwt_step hE_adm (F c).card (F c) c e le_rfl
      ((Finset.filter_subset _ W').trans hW'_sub_adm)
      (List.mem_append_left _ hc) hcpos he hsum
      (fun a ha b hb => hW'_hinj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1) ?_
    intro x hx
    have hxW' := (Finset.mem_filter.mp hx).1
    have hxrF := (Finset.mem_filter.mp hx).2
    by_cases hmp : maxPar x ∈ W'
    · right
      exact Finset.mem_filter.mpr ⟨hmp, (hrF_step x hxW' hmp).trans hxrF⟩
    · left
      have h1 : rF x = if maxPar x = 0 then x else maxPar x := by
        change rootOf W' (100000 + 1) x = _
        rw [rootOf_succ, if_neg hmp]
      rw [h1] at hxrF
      split_ifs at hxrF with h0
      · exfalso
        have hxAdm := List.mem_toFinset.mp (hW'_sub_adm hxW')
        have hmpSpec := hadm_mp x hxAdm
        rw [if_pos h0, decide_eq_true_eq] at hmpSpec
        exact hheads_disj_roots c hc (hxrF ▸ hmpSpec)
      · exact hxrF
  have hF_root_mem : ∀ c ∈ adm_roots, (F c).Nonempty → c ∈ F c := by
    intro c hc hne
    let m := (F c).min' hne
    have hmF : m ∈ F c := Finset.min'_mem _ hne
    have hmW' := (Finset.mem_filter.mp hmF).1
    have hmrF := (Finset.mem_filter.mp hmF).2
    have hmp_not : maxPar m ∉ W' := by
      intro hmp
      have hmem : maxPar m ∈ F c := Finset.mem_filter.mpr ⟨hmp, (hrF_step m hmW' hmp).trans hmrF⟩
      have hmp0 : maxPar m ≠ 0 := fun h => h0_not_W' (h ▸ hmp)
      have hlt := hW'_hlt m hmW' hmp0
      have hle := Finset.min'_le (F c) _ hmem
      omega
    have h1 : rF m = if maxPar m = 0 then m else maxPar m := by
      change rootOf W' (100000 + 1) m = _
      rw [rootOf_succ, if_neg hmp_not]
    rw [h1] at hmrF
    split_ifs at hmrF with h0
    · exact hmrF ▸ hmF
    · exfalso
      have hmAdm := List.mem_toFinset.mp (hW'_sub_adm hmW')
      have hmpSpec := hadm_mp m hmAdm
      rw [if_neg h0] at hmpSpec
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hmpSpec
      have hmpW : maxPar m ∈ W :=
        hp_memW m (Finset.mem_sdiff.mp hmW').1 (maxPar m) (getLastD_mem_of_ne_zero _ h0)
      have hmpF : maxPar m ∈ fin := by
        have : maxPar m ∈ fin.toFinset := by
          by_contra hnot; exact hmp_not (Finset.mem_sdiff.mpr ⟨hmpW, hnot⟩)
        exact List.mem_toFinset.mp this
      have hmh : maxPar m ∈ heads := hmpSpec.resolve_left (fun hn => hn hmpF)
      exact hheads_disj_roots c (hmrF ▸ hmh) hc
  have hF_root : ∀ c ∈ adm_roots, ∀ e ≤ 2, e3Of c ≤ e → (∑ x ∈ F c, e3Of x) ≤ e →
      (∏ x ∈ F c, ((x : ℚ) + 1) / (x : ℚ)) ≤
        (mulUp (divUp (c + 1) c) (wt.get c (e - e3Of c)) : ℚ) / (SC : ℚ) := by
    intro c hc e he hce hsum
    have hcAdm : c ∈ adm := hroots_sub c hc
    have hcpos : 0 < c := by obtain ⟨_, _, _, h7, _⟩ := einfo_lookup (hE_adm c hcAdm); omega
    by_cases hne : (F c).Nonempty
    · have hcF : c ∈ F c := hF_root_mem c hc hne
      let S' := (F c).erase c
      have hsum_split : e3Of c + ∑ x ∈ S', e3Of x = ∑ x ∈ F c, e3Of x :=
        Finset.add_sum_erase (F c) e3Of hcF
      have hprod_split : (∏ x ∈ F c, ((x : ℚ) + 1) / (x : ℚ)) =
          (((c : ℚ) + 1) / (c : ℚ)) * (∏ x ∈ S', ((x : ℚ) + 1) / (x : ℚ)) :=
        (Finset.mul_prod_erase (F c) (fun x => ((x : ℚ) + 1) / (x : ℚ)) hcF).symm
      have hS'_closed : ∀ x ∈ S', maxPar x = c ∨ maxPar x ∈ S' := by
        intro x hx
        have hxF := Finset.mem_of_mem_erase hx
        have hxc := Finset.ne_of_mem_erase hx
        have hxW' := (Finset.mem_filter.mp hxF).1
        have hxrF := (Finset.mem_filter.mp hxF).2
        have hmpW' : maxPar x ∈ W' := by
          by_contra hnot
          have h1 : rF x = if maxPar x = 0 then x else maxPar x := by
            change rootOf W' (100000 + 1) x = _
            rw [rootOf_succ, if_neg hnot]
          rw [h1] at hxrF
          split_ifs at hxrF with h0
          · exact hxc hxrF
          · have hxAdm := List.mem_toFinset.mp (hW'_sub_adm hxW')
            have hmpSpec := hadm_mp x hxAdm
            rw [if_neg h0] at hmpSpec
            simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hmpSpec
            have hmpW : maxPar x ∈ W :=
              hp_memW x (Finset.mem_sdiff.mp hxW').1 (maxPar x) (getLastD_mem_of_ne_zero _ h0)
            have hmpF : maxPar x ∈ fin := by
              have : maxPar x ∈ fin.toFinset := by
                by_contra hnf; exact hnot (Finset.mem_sdiff.mpr ⟨hmpW, hnf⟩)
              exact List.mem_toFinset.mp this
            exact hheads_disj_roots c (hxrF ▸ hmpSpec.resolve_left (fun hn => hn hmpF)) hc
        have hmemF : maxPar x ∈ F c := Finset.mem_filter.mpr ⟨hmpW', (hrF_step x hxW' hmpW').trans hxrF⟩
        by_cases hmc : maxPar x = c
        · left; exact hmc
        · right; exact Finset.mem_erase.mpr ⟨hmc, hmemF⟩
      have hprod' := chain_bound hwt_ge hwt_step hE_adm S'.card S' c (e - e3Of c) le_rfl
        ((Finset.erase_subset c (F c)).trans ((Finset.filter_subset _ W').trans hW'_sub_adm))
        (List.mem_append_right _ hcAdm) hcpos (by omega) (by omega)
        (fun a ha b hb => hW'_hinj a (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha)).1
          b (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).1)
        hS'_closed
      rw [hprod_split]
      have hc_le : (((c : ℚ) + 1) / (c : ℚ)) ≤ (divUp (c + 1) c : ℚ) / (SC : ℚ) := by
        simpa [Nat.cast_add, Nat.cast_one] using divUp_spec (a := c + 1) hcpos
      have hnn' : 0 ≤ ∏ x ∈ S', ((x : ℚ) + 1) / (x : ℚ) := Finset.prod_nonneg fun x _ => by positivity
      exact (mul_le_mul hc_le hprod' hnn' (div_nonneg (Nat.cast_nonneg _) SC_pos.le)).trans
        (mulUp_spec (divUp (c + 1) c) (wt.get c (e - e3Of c)))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]
      have hc_ge1 : (1 : ℚ) ≤ (divUp (c + 1) c : ℚ) / (SC : ℚ) := by
        have h1 : (1 : ℚ) ≤ ((c : ℚ) + 1) / (c : ℚ) := by
          rw [one_le_div (Nat.cast_pos.mpr hcpos)]; linarith
        exact h1.trans (by simpa [Nat.cast_add, Nat.cast_one] using divUp_spec (a := c + 1) hcpos)
      have hwt1 : (1 : ℚ) ≤ (wt.get c (e - e3Of c) : ℚ) / (SC : ℚ) := by
        have h := hwt_ge c (List.mem_append_right _ hcAdm)
        have hge : SC ≤ wt.get c (e - e3Of c) := by
          have : e - e3Of c = 0 ∨ e - e3Of c = 1 ∨ e - e3Of c = 2 := by omega
          rcases this with h0 | h1 | h2 <;> [rw [h0]; rw [h1]; rw [h2]] <;> [exact h.1; exact h.2.1; exact h.2.2]
        rw [le_div_iff₀ SC_pos, one_mul]; exact_mod_cast hge
      have h1 : (1 : ℚ) ≤ ((divUp (c + 1) c : ℚ) / SC) * ((wt.get c (e - e3Of c) : ℚ) / SC) := by
        nlinarith
      exact h1.trans (mulUp_spec (divUp (c + 1) c) (wt.get c (e - e3Of c)))
  -- Fiberwise partition of W' over (heads ++ adm_roots).toFinset
  have hmaps : ∀ x ∈ W', rF x ∈ (heads ++ adm_roots).toFinset := fun x hx =>
    List.mem_toFinset.mpr (hrF_mem 100001 x hx (by have := (hW x (Finset.mem_sdiff.mp hx).1).2.2.1; omega))
  have hW_prod_split : (∏ x ∈ W, ((x : ℚ) + 1) / (x : ℚ)) =
      (∏ x ∈ fin.toFinset, ((x : ℚ) + 1) / (x : ℚ)) *
      (∏ c ∈ heads.toFinset, ∏ x ∈ F c, ((x : ℚ) + 1) / (x : ℚ)) *
      (∏ c ∈ adm_roots.toFinset, ∏ x ∈ F c, ((x : ℚ) + 1) / (x : ℚ)) := by
    have hs1 := (Finset.prod_sdiff (f := fun x : ℕ => ((x : ℚ) + 1) / (x : ℚ)) hfin_subW).symm
    have hs2 := (Finset.prod_fiberwise_of_maps_to hmaps (fun x : ℕ => ((x : ℚ) + 1) / (x : ℚ))).symm
    have hdisj : Disjoint heads.toFinset adm_roots.toFinset := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hheads_disj_roots x (List.mem_toFinset.mp hx1) (List.mem_toFinset.mp hx2)
    have hunion : (heads ++ adm_roots).toFinset = heads.toFinset ∪ adm_roots.toFinset := by
      ext x; simp
    rw [hunion, Finset.prod_union hdisj] at hs2
    change (∏ x ∈ W, _) = (∏ x ∈ W', _) * (∏ x ∈ fin.toFinset, _) at hs1
    rw [hs1, hs2]; ring
  have hsum_part : (∑ c ∈ heads.toFinset, ∑ x ∈ F c, e3Of x) +
      (∑ c ∈ adm_roots.toFinset, ∑ x ∈ F c, e3Of x) = ∑ x ∈ W', e3Of x := by
    have hs := Finset.sum_fiberwise_of_maps_to hmaps e3Of
    have hdisj : Disjoint heads.toFinset adm_roots.toFinset := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hheads_disj_roots x (List.mem_toFinset.mp hx1) (List.mem_toFinset.mp hx2)
    have hunion : (heads ++ adm_roots).toFinset = heads.toFinset ∪ adm_roots.toFinset := by
      ext x; simp
    rw [hunion, Finset.sum_union hdisj] at hs
    exact hs
  have hfin_prod_eq : (∏ x ∈ fin.toFinset, ((x : ℚ) + 1) / (x : ℚ)) =
      (fin.map (fun x : ℕ => ((x : ℚ) + 1) / (x : ℚ))).prod := (list_prod_eq_toFinset hfin_nd).symm
  have hheads_prod_eq : (∏ c ∈ heads.toFinset, ∏ x ∈ F c, ((x : ℚ) + 1) / (x : ℚ)) =
      (heads.map (fun c => ∏ x ∈ F c, ((x : ℚ) + 1) / (x : ℚ))).prod := (list_prod_eq_toFinset hheads_nd).symm
  have hroots_prod_eq : (∏ c ∈ adm_roots.toFinset, ∏ x ∈ F c, ((x : ℚ) + 1) / (x : ℚ)) =
      (adm_roots.map (fun c => ∏ x ∈ F c, ((x : ℚ) + 1) / (x : ℚ))).prod := (list_prod_eq_toFinset hroots_nd).symm
  have hfin_fg : ∀ x ∈ fin, ((x : ℚ) + 1) / (x : ℚ) ≤ (divUp (x + 1) x : ℚ) / (SC : ℚ) := by
    intro x hx
    have hxpos : 0 < x := by obtain ⟨_, _, _, h7, _⟩ := einfo_lookup (hfinE x hx); omega
    simpa [Nat.cast_add, Nat.cast_one] using divUp_spec (a := x + 1) hxpos
  have hfin_nn : ∀ x ∈ fin, (0 : ℚ) ≤ ((x : ℚ) + 1) / (x : ℚ) := fun x _ => by positivity
  have hF_nn : ∀ c : ℕ, (0 : ℚ) ≤ ∏ x ∈ F c, ((x : ℚ) + 1) / (x : ℚ) :=
    fun c => Finset.prod_nonneg fun x _ => by positivity
  have hfinish : ∀ (fs : List ℕ), (∏ r ∈ W, ((r : ℚ) + 1) / (r : ℚ)) ≤ (prodUp fs : ℚ) / (SC : ℚ) →
      625 * prodUp fs ≤ 703 * SC → (∏ r ∈ W, ((r : ℚ) + 1) / (r : ℚ)) ≤ 703 / 625 := by
    intro fs hle hnat
    have hq : (prodUp fs : ℚ) / (SC : ℚ) ≤ 703 / 625 := by
      rw [div_le_div_iff₀ SC_pos (by norm_num)]
      have : (625 : ℚ) * (prodUp fs : ℚ) ≤ 703 * (SC : ℚ) := by exact_mod_cast hnat
      linarith
    exact hle.trans hq
  -- Now split on e_rem = 0, e_rem = 2, else (e_rem = 1)
  split_ifs at hbound with he0 he2
  · simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hbound
    obtain ⟨hr0, hnat⟩ := hbound
    have h0_head : ∀ c ∈ heads, ∑ x ∈ F c, e3Of x = 0 := by
      intro c hc
      have h1 : ∑ x ∈ F c, e3Of x ≤ ∑ c ∈ heads.toFinset, ∑ x ∈ F c, e3Of x :=
        Finset.single_le_sum (f := fun c => ∑ x ∈ F c, e3Of x) (fun _ _ => Nat.zero_le _) (List.mem_toFinset.mpr hc)
      omega
    have h0_root : ∀ c ∈ adm_roots, ∑ x ∈ F c, e3Of x = 0 := by
      intro c hc
      have h1 : ∑ x ∈ F c, e3Of x ≤ ∑ c ∈ adm_roots.toFinset, ∑ x ∈ F c, e3Of x :=
        Finset.single_le_sum (f := fun c => ∑ x ∈ F c, e3Of x) (fun _ _ => Nat.zero_le _) (List.mem_toFinset.mpr hc)
      omega
    let Lf := fin.map (fun x : ℕ => ((x : ℚ) + 1) / (x : ℚ)) ++
      heads.map (fun c => ∏ x ∈ F c, ((x : ℚ) + 1) / (x : ℚ)) ++
      adm_roots.map (fun c => ∏ x ∈ F c, ((x : ℚ) + 1) / (x : ℚ))
    let Lg := fin.map (fun r => divUp (r + 1) r) ++
      heads.map (fun h => wt.get h 0) ++
      adm_roots.map (fun a => mulUp (divUp (a + 1) a) (wt.get a 0))
    have hprod_eq : (∏ r ∈ W, ((r : ℚ) + 1) / (r : ℚ)) = Lf.prod := by
      rw [hW_prod_split, hfin_prod_eq, hheads_prod_eq, hroots_prod_eq]
      simp [Lf, List.prod_append, mul_assoc]
    have hle : Lf.prod ≤ (prodUp Lg : ℚ) / (SC : ℚ) := by
      have h1 := list_prod_le_prodUp (l := fin) hfin_nn hfin_fg
      have h2 := list_prod_le_prodUp (l := heads) (fun c _ => hF_nn c)
        (fun c hc => hF_head c hc 0 (by omega) (by rw [h0_head c hc]))
      have h3r := list_prod_le_prodUp (l := adm_roots) (fun c _ => hF_nn c)
        (fun c hc => by
          have := hF_root c hc 0 (by omega) (by rw [hr0 c hc]) (by rw [h0_root c hc])
          simpa [hr0 c hc] using this)
      -- Use a single list_prod_le_prodUp on tagged sum? Or simpler: prove prodUp_append!
      -- Wait: prodUp (l1 ++ l2) is NOT literally mulUp (prodUp l1) (prodUp l2), so use list_prod_le_prodUp on Sum!
      let Lall : List (Sum (Sum ℕ ℕ) ℕ) :=
        fin.map (fun x => Sum.inl (Sum.inl x)) ++
        heads.map (fun x => Sum.inl (Sum.inr x)) ++
        adm_roots.map (fun x => Sum.inr x)
      let fAll : Sum (Sum ℕ ℕ) ℕ → ℚ
        | Sum.inl (Sum.inl x) => ((x : ℚ) + 1) / (x : ℚ)
        | Sum.inl (Sum.inr c) => ∏ x ∈ F c, ((x : ℚ) + 1) / (x : ℚ)
        | Sum.inr c => ∏ x ∈ F c, ((x : ℚ) + 1) / (x : ℚ)
      let gAll : Sum (Sum ℕ ℕ) ℕ → ℕ
        | Sum.inl (Sum.inl x) => divUp (x + 1) x
        | Sum.inl (Sum.inr c) => wt.get c 0
        | Sum.inr c => mulUp (divUp (c + 1) c) (wt.get c 0)
      have hfMap : Lall.map fAll = Lf := by simp [Lall, Lf, fAll, List.map_append, List.map_map, Function.comp_def]
      have hgMap : Lall.map gAll = Lg := by simp [Lall, Lg, gAll, List.map_append, List.map_map, Function.comp_def]
      rw [← hfMap, ← hgMap]
      apply list_prod_le_prodUp
      · intro s hs
        simp only [Lall, List.mem_append, List.mem_map] at hs
        rcases hs with (⟨x, hx, rfl⟩ | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩
        · exact hfin_nn x hx
        · exact hF_nn c
        · exact hF_nn c
      · intro s hs
        simp only [Lall, List.mem_append, List.mem_map] at hs
        rcases hs with (⟨x, hx, rfl⟩ | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩
        · exact hfin_fg x hx
        · exact hF_head c hc 0 (by omega) (by rw [h0_head c hc])
        · have := hF_root c hc 0 (by omega) (by rw [hr0 c hc]) (by rw [h0_root c hc])
          dsimp only [fAll, gAll]; simpa [hr0 c hc] using this
    exact hfinish Lg (hprod_eq ▸ hle) hnat
  · simp only [decide_eq_true_eq] at hbound
    let Lall : List (Sum (Sum ℕ ℕ) ℕ) :=
      fin.map (fun x => Sum.inl (Sum.inl x)) ++
      heads.map (fun x => Sum.inl (Sum.inr x)) ++
      adm_roots.map (fun x => Sum.inr x)
    let fAll : Sum (Sum ℕ ℕ) ℕ → ℚ
      | Sum.inl (Sum.inl x) => ((x : ℚ) + 1) / (x : ℚ)
      | Sum.inl (Sum.inr c) => ∏ x ∈ F c, ((x : ℚ) + 1) / (x : ℚ)
      | Sum.inr c => ∏ x ∈ F c, ((x : ℚ) + 1) / (x : ℚ)
    let gAll : Sum (Sum ℕ ℕ) ℕ → ℕ
      | Sum.inl (Sum.inl x) => divUp (x + 1) x
      | Sum.inl (Sum.inr c) => wt.get c 2
      | Sum.inr c => mulUp (divUp (c + 1) c) (wt.get c (2 - e3Of c))
    have hprod_eq : (∏ r ∈ W, ((r : ℚ) + 1) / (r : ℚ)) = (Lall.map fAll).prod := by
      rw [hW_prod_split, hfin_prod_eq, hheads_prod_eq, hroots_prod_eq]
      simp [Lall, fAll, List.map_append, List.map_map, List.prod_append, Function.comp_def, mul_assoc]
    have hle : (Lall.map fAll).prod ≤ (prodUp (Lall.map gAll) : ℚ) / (SC : ℚ) := by
      apply list_prod_le_prodUp
      · intro s hs
        simp only [Lall, List.mem_append, List.mem_map] at hs
        rcases hs with (⟨x, hx, rfl⟩ | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩ <;> [exact hfin_nn x hx; exact hF_nn c; exact hF_nn c]
      · intro s hs
        simp only [Lall, List.mem_append, List.mem_map] at hs
        rcases hs with (⟨x, hx, rfl⟩ | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩
        · exact hfin_fg x hx
        · have hsumc : ∑ x ∈ F c, e3Of x ≤ 2 :=
            (Finset.sum_le_sum_of_subset (Finset.filter_subset _ W')).trans (by omega)
          exact hF_head c hc 2 le_rfl hsumc
        · have hce : e3Of c ≤ 2 := by have := (hadm_spec c (hroots_sub c hc)).2; omega
          have hsumc : ∑ x ∈ F c, e3Of x ≤ 2 :=
            (Finset.sum_le_sum_of_subset (Finset.filter_subset _ W')).trans (by omega)
          exact hF_root c hc 2 le_rfl hce hsumc
    have hgMap : Lall.map gAll = fin.map (fun r => divUp (r + 1) r) ++
        heads.map (fun h => wt.get h 2) ++
        adm_roots.map (fun a => mulUp (divUp (a + 1) a) (wt.get a (2 - e3Of a))) := by
      simp [Lall, gAll, List.map_append, List.map_map, Function.comp_def]
    rw [hgMap] at hle
    exact hfinish _ (hprod_eq ▸ hle) hbound
  · -- e_rem = 1
    have he1 : e_rem = 1 := by omega
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hbound
    obtain ⟨⟨⟨⟨hrle1, hnat0⟩, hnatH⟩, hnatR0⟩, hnatR1⟩ := hbound
    let r0 := adm_roots.filter (fun a => e3Of a == 0)
    let r1 := adm_roots.filter (fun a => e3Of a == 1)
    have hr0_nd : r0.Nodup := hroots_nd.filter _
    have hr1_nd : r1.Nodup := hroots_nd.filter _
    have hroots_split : adm_roots.toFinset = r0.toFinset ∪ r1.toFinset := by
      ext a; simp only [r0, r1, Finset.mem_union, List.mem_toFinset, List.mem_filter, beq_iff_eq]
      constructor
      · intro ha
        have hle := hrle1 a ha
        have h01 : e3Of a = 0 ∨ e3Of a = 1 := by omega
        rcases h01 with h0 | h1
        · exact Or.inl ⟨ha, h0⟩
        · exact Or.inr ⟨ha, h1⟩
      · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
    have hr01_disj : Disjoint r0.toFinset r1.toFinset := by
      rw [Finset.disjoint_left]
      intro a h1 h2
      have e0 := beq_iff_eq.mp (List.mem_filter.mp (List.mem_toFinset.mp h1)).2
      have e1 := beq_iff_eq.mp (List.mem_filter.mp (List.mem_toFinset.mp h2)).2
      omega
    have hW_prod_split' : (∏ x ∈ W, ((x : ℚ) + 1) / (x : ℚ)) =
        (fin.map (fun x : ℕ => ((x : ℚ) + 1) / (x : ℚ))).prod *
        (heads.map (fun c => ∏ x ∈ F c, ((x : ℚ) + 1) / (x : ℚ))).prod *
        (r0.map (fun c => ∏ x ∈ F c, ((x : ℚ) + 1) / (x : ℚ))).prod *
        (∏ c ∈ r1.toFinset, ∏ x ∈ F c, ((x : ℚ) + 1) / (x : ℚ)) := by
      rw [hW_prod_split, hfin_prod_eq, hheads_prod_eq, hroots_split, Finset.prod_union hr01_disj,
        ← list_prod_eq_toFinset hr0_nd]
      ring
    have hr1_empty_of_zero : ∀ c ∈ r1, ∑ x ∈ F c, e3Of x = 0 → F c = ∅ := by
      intro c hc hz
      by_contra hne
      have hne' : (F c).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      have hcF := hF_root_mem c (List.mem_filter.mp hc).1 hne'
      have hce : e3Of c = 1 := beq_iff_eq.mp (List.mem_filter.mp hc).2
      have hle := Finset.single_le_sum (f := e3Of) (fun _ _ => Nat.zero_le _) hcF
      omega
    -- Case split: is there some c ∈ heads ++ adm_roots with ∑ x ∈ F c, e3Of x ≥ 1?
    by_cases hex : ∃ c ∈ (heads ++ adm_roots).toFinset, 1 ≤ ∑ x ∈ F c, e3Of x
    · obtain ⟨cstar, hcstar_mem, hcstar_ge1⟩ := hex
      have hdisj_hr : Disjoint heads.toFinset adm_roots.toFinset := by
        rw [Finset.disjoint_left]
        intro x h1 h2; exact hheads_disj_roots x (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
      have hsum_all : ∑ c ∈ (heads ++ adm_roots).toFinset, ∑ x ∈ F c, e3Of x ≤ 1 := by
        have hunion : (heads ++ adm_roots).toFinset = heads.toFinset ∪ adm_roots.toFinset := by ext x; simp
        rw [hunion, Finset.sum_union hdisj_hr, hsum_part]; omega
      have hother_zero : ∀ c ∈ (heads ++ adm_roots).toFinset, c ≠ cstar → ∑ x ∈ F c, e3Of x = 0 := by
        intro c hc hne
        have hpair : ({c, cstar} : Finset ℕ) ⊆ (heads ++ adm_roots).toFinset := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hs := Finset.sum_le_sum_of_subset (f := fun z => ∑ x ∈ F z, e3Of x) hpair
        rw [Finset.sum_pair hne] at hs; omega
      have hcstar_eq1 : ∑ x ∈ F cstar, e3Of x = 1 := by
        have hle := Finset.single_le_sum (f := fun z => ∑ x ∈ F z, e3Of x) (fun _ _ => Nat.zero_le _) hcstar_mem
        omega
      have hcstar_cases : cstar ∈ heads ∨ cstar ∈ r0 ∨ cstar ∈ r1 := by
        rcases List.mem_append.mp (List.mem_toFinset.mp hcstar_mem) with hh | hr
        · exact Or.inl hh
        · have := hrle1 cstar hr
          have : e3Of cstar = 0 ∨ e3Of cstar = 1 := by omega
          rcases this with h0 | h1
          · exact Or.inr (Or.inl (List.mem_filter.mpr ⟨hr, beq_iff_eq.mpr h0⟩))
          · exact Or.inr (Or.inr (List.mem_filter.mpr ⟨hr, beq_iff_eq.mpr h1⟩))
      rcases hcstar_cases with hcH | hcR0 | hcR1
      · -- cstar ∈ heads
        have hr1_one : (∏ c ∈ r1.toFinset, ∏ x ∈ F c, ((x : ℚ) + 1) / (x : ℚ)) = 1 := by
          apply Finset.prod_eq_one; intro c hc
          have hcR : c ∈ r1 := List.mem_toFinset.mp hc
          have hne : c ≠ cstar := fun h => hheads_disj_roots cstar hcH (h ▸ (List.mem_filter.mp hcR).1)
          rw [hr1_empty_of_zero c hcR (hother_zero c (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_filter.mp hcR).1)) hne), Finset.prod_empty]
        let Lall : List (Sum (Sum ℕ ℕ) ℕ) :=
          fin.map (fun x => Sum.inl (Sum.inl x)) ++
          heads.map (fun x => Sum.inl (Sum.inr x)) ++
          r0.map (fun x => Sum.inr x)
        let fAll : Sum (Sum ℕ ℕ) ℕ → ℚ
          | Sum.inl (Sum.inl x) => ((x : ℚ) + 1) / (x : ℚ)
          | Sum.inl (Sum.inr c) => ∏ x ∈ F c, ((x : ℚ) + 1) / (x : ℚ)
          | Sum.inr c => ∏ x ∈ F c, ((x : ℚ) + 1) / (x : ℚ)
        let gAll : Sum (Sum ℕ ℕ) ℕ → ℕ
          | Sum.inl (Sum.inl x) => divUp (x + 1) x
          | Sum.inl (Sum.inr c) => wt.get c (if c = cstar then 1 else 0)
          | Sum.inr c => mulUp (divUp (c + 1) c) (wt.get c 0)
        have hprod_eq : (∏ r ∈ W, ((r : ℚ) + 1) / (r : ℚ)) = (Lall.map fAll).prod := by
          rw [hW_prod_split', hr1_one, mul_one]
          simp [Lall, fAll, List.map_append, List.map_map, List.prod_append, Function.comp_def, mul_assoc]
        have hle : (Lall.map fAll).prod ≤ (prodUp (Lall.map gAll) : ℚ) / (SC : ℚ) := by
          apply list_prod_le_prodUp
          · intro s hs
            simp only [Lall, List.mem_append, List.mem_map] at hs
            rcases hs with (⟨x, hx, rfl⟩ | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩ <;> [exact hfin_nn x hx; exact hF_nn c; exact hF_nn c]
          · intro s hs
            simp only [Lall, List.mem_append, List.mem_map] at hs
            rcases hs with (⟨x, hx, rfl⟩ | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩
            · exact hfin_fg x hx
            · dsimp only [fAll, gAll]
              by_cases hceq : c = cstar
              · subst hceq; rw [if_pos rfl]
                exact hF_head c hc 1 (by omega) (by omega)
              · rw [if_neg hceq]
                have hz := hother_zero c (List.mem_toFinset.mpr (List.mem_append_left _ hc)) hceq
                exact hF_head c hc 0 (by omega) (by omega)
            · dsimp only [fAll, gAll]
              have hcR := (List.mem_filter.mp hc).1
              have hce0 := beq_iff_eq.mp (List.mem_filter.mp hc).2
              have hne : c ≠ cstar := fun h => hheads_disj_roots cstar hcH (h ▸ hcR)
              have hz := hother_zero c (List.mem_toFinset.mpr (List.mem_append_right _ hcR)) hne
              simpa [hce0] using hF_root c hcR 0 (by omega) (by omega) (by omega)
        have hgMap : Lall.map gAll = fin.map (fun r => divUp (r + 1) r) ++
            heads.map (fun h => wt.get h (if h = cstar then 1 else 0)) ++
            r0.map (fun a => mulUp (divUp (a + 1) a) (wt.get a 0)) := by
          simp [Lall, gAll, List.map_append, List.map_map, Function.comp_def]
        rw [hgMap] at hle
        exact hfinish _ (hprod_eq ▸ hle) (hnatH cstar hcH)
      · -- cstar ∈ r0
        have hr1_one : (∏ c ∈ r1.toFinset, ∏ x ∈ F c, ((x : ℚ) + 1) / (x : ℚ)) = 1 := by
          apply Finset.prod_eq_one; intro c hc
          have hcR : c ∈ r1 := List.mem_toFinset.mp hc
          have hne : c ≠ cstar := by
            intro h; subst h
            have e0 := beq_iff_eq.mp (List.mem_filter.mp hcR0).2
            have e1 := beq_iff_eq.mp (List.mem_filter.mp hcR).2
            omega
          rw [hr1_empty_of_zero c hcR (hother_zero c (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_filter.mp hcR).1)) hne), Finset.prod_empty]
        let Lall : List (Sum (Sum ℕ ℕ) ℕ) :=
          fin.map (fun x => Sum.inl (Sum.inl x)) ++
          heads.map (fun x => Sum.inl (Sum.inr x)) ++
          r0.map (fun x => Sum.inr x)
        let fAll : Sum (Sum ℕ ℕ) ℕ → ℚ
          | Sum.inl (Sum.inl x) => ((x : ℚ) + 1) / (x : ℚ)
          | Sum.inl (Sum.inr c) => ∏ x ∈ F c, ((x : ℚ) + 1) / (x : ℚ)
          | Sum.inr c => ∏ x ∈ F c, ((x : ℚ) + 1) / (x : ℚ)
        let gAll : Sum (Sum ℕ ℕ) ℕ → ℕ
          | Sum.inl (Sum.inl x) => divUp (x + 1) x
          | Sum.inl (Sum.inr c) => wt.get c 0
          | Sum.inr c => mulUp (divUp (c + 1) c) (wt.get c (if c = cstar then 1 else 0))
        have hprod_eq : (∏ r ∈ W, ((r : ℚ) + 1) / (r : ℚ)) = (Lall.map fAll).prod := by
          rw [hW_prod_split', hr1_one, mul_one]
          simp [Lall, fAll, List.map_append, List.map_map, List.prod_append, Function.comp_def, mul_assoc]
        have hle : (Lall.map fAll).prod ≤ (prodUp (Lall.map gAll) : ℚ) / (SC : ℚ) := by
          apply list_prod_le_prodUp
          · intro s hs
            simp only [Lall, List.mem_append, List.mem_map] at hs
            rcases hs with (⟨x, hx, rfl⟩ | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩ <;> [exact hfin_nn x hx; exact hF_nn c; exact hF_nn c]
          · intro s hs
            simp only [Lall, List.mem_append, List.mem_map] at hs
            rcases hs with (⟨x, hx, rfl⟩ | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩
            · exact hfin_fg x hx
            · dsimp only [fAll, gAll]
              have hne : c ≠ cstar := fun h => hheads_disj_roots c hc (h ▸ (List.mem_filter.mp hcR0).1)
              have hz := hother_zero c (List.mem_toFinset.mpr (List.mem_append_left _ hc)) hne
              exact hF_head c hc 0 (by omega) (by omega)
            · dsimp only [fAll, gAll]
              have hcR := (List.mem_filter.mp hc).1
              have hce0 := beq_iff_eq.mp (List.mem_filter.mp hc).2
              by_cases hceq : c = cstar
              · subst hceq; rw [if_pos rfl]
                simpa [hce0] using hF_root c hcR 1 (by omega) (by omega) (by omega)
              · rw [if_neg hceq]
                have hz := hother_zero c (List.mem_toFinset.mpr (List.mem_append_right _ hcR)) hceq
                simpa [hce0] using hF_root c hcR 0 (by omega) (by omega) (by omega)
        have hgMap : Lall.map gAll = fin.map (fun r => divUp (r + 1) r) ++
            heads.map (fun h => wt.get h 0) ++
            r0.map (fun a => mulUp (divUp (a + 1) a) (wt.get a (if a = cstar then 1 else 0))) := by
          simp [Lall, gAll, List.map_append, List.map_map, Function.comp_def]
        rw [hgMap] at hle
        exact hfinish _ (hprod_eq ▸ hle) (hnatR0 cstar hcR0)
      · -- cstar ∈ r1
        have hr1_eq : (∏ c ∈ r1.toFinset, ∏ x ∈ F c, ((x : ℚ) + 1) / (x : ℚ)) =
            ∏ x ∈ F cstar, ((x : ℚ) + 1) / (x : ℚ) := by
          have hcMem : cstar ∈ r1.toFinset := List.mem_toFinset.mpr hcR1
          rw [← Finset.mul_prod_erase _ _ hcMem]
          have hrest : (∏ c ∈ r1.toFinset.erase cstar, ∏ x ∈ F c, ((x : ℚ) + 1) / (x : ℚ)) = 1 := by
            apply Finset.prod_eq_one; intro c hc
            have hcR : c ∈ r1 := List.mem_toFinset.mp (Finset.mem_of_mem_erase hc)
            have hne : c ≠ cstar := Finset.ne_of_mem_erase hc
            rw [hr1_empty_of_zero c hcR (hother_zero c (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_filter.mp hcR).1)) hne), Finset.prod_empty]
          rw [hrest, mul_one]
        let Lall : List (Sum (Sum ℕ ℕ) (Sum ℕ ℕ)) :=
          fin.map (fun x => Sum.inl (Sum.inl x)) ++
          heads.map (fun x => Sum.inl (Sum.inr x)) ++
          r0.map (fun x => Sum.inr (Sum.inl x)) ++
          [Sum.inr (Sum.inr cstar)]
        let fAll : Sum (Sum ℕ ℕ) (Sum ℕ ℕ) → ℚ
          | Sum.inl (Sum.inl x) => ((x : ℚ) + 1) / (x : ℚ)
          | Sum.inl (Sum.inr c) => ∏ x ∈ F c, ((x : ℚ) + 1) / (x : ℚ)
          | Sum.inr (Sum.inl c) => ∏ x ∈ F c, ((x : ℚ) + 1) / (x : ℚ)
          | Sum.inr (Sum.inr c) => ∏ x ∈ F c, ((x : ℚ) + 1) / (x : ℚ)
        let gAll : Sum (Sum ℕ ℕ) (Sum ℕ ℕ) → ℕ
          | Sum.inl (Sum.inl x) => divUp (x + 1) x
          | Sum.inl (Sum.inr c) => wt.get c 0
          | Sum.inr (Sum.inl c) => mulUp (divUp (c + 1) c) (wt.get c 0)
          | Sum.inr (Sum.inr c) => mulUp (divUp (c + 1) c) (wt.get c 0)
        have hprod_eq : (∏ r ∈ W, ((r : ℚ) + 1) / (r : ℚ)) = (Lall.map fAll).prod := by
          rw [hW_prod_split', hr1_eq]
          simp [Lall, fAll, List.map_append, List.map_map, List.prod_append, Function.comp_def, mul_assoc]
        have hle : (Lall.map fAll).prod ≤ (prodUp (Lall.map gAll) : ℚ) / (SC : ℚ) := by
          apply list_prod_le_prodUp
          · intro s hs
            simp only [Lall, List.mem_append, List.mem_map, List.mem_singleton] at hs
            rcases hs with ((⟨x, hx, rfl⟩ | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩) | rfl <;> [exact hfin_nn x hx; exact hF_nn c; exact hF_nn c; exact hF_nn cstar]
          · intro s hs
            simp only [Lall, List.mem_append, List.mem_map, List.mem_singleton] at hs
            rcases hs with ((⟨x, hx, rfl⟩ | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩) | rfl
            · exact hfin_fg x hx
            · dsimp only [fAll, gAll]
              have hne : c ≠ cstar := fun h => hheads_disj_roots c hc (h ▸ (List.mem_filter.mp hcR1).1)
              have hz := hother_zero c (List.mem_toFinset.mpr (List.mem_append_left _ hc)) hne
              exact hF_head c hc 0 (by omega) (by omega)
            · dsimp only [fAll, gAll]
              have hcR := (List.mem_filter.mp hc).1
              have hce0 := beq_iff_eq.mp (List.mem_filter.mp hc).2
              have hne : c ≠ cstar := by
                intro h; subst h
                have e1 := beq_iff_eq.mp (List.mem_filter.mp hcR1).2; omega
              have hz := hother_zero c (List.mem_toFinset.mpr (List.mem_append_right _ hcR)) hne
              simpa [hce0] using hF_root c hcR 0 (by omega) (by omega) (by omega)
            · dsimp only [fAll, gAll]
              have hcR := (List.mem_filter.mp hcR1).1
              have hce1 := beq_iff_eq.mp (List.mem_filter.mp hcR1).2
              simpa [hce1] using hF_root cstar hcR 1 (by omega) (by omega) (by omega)
        have hgMap : Lall.map gAll = fin.map (fun r => divUp (r + 1) r) ++
            heads.map (fun h => wt.get h 0) ++
            r0.map (fun a => mulUp (divUp (a + 1) a) (wt.get a 0)) ++
            [mulUp (divUp (cstar + 1) cstar) (wt.get cstar 0)] := by
          simp [Lall, gAll, List.map_append, List.map_map, Function.comp_def]
        rw [hgMap] at hle
        exact hfinish _ (hprod_eq ▸ hle) (hnatR1 cstar hcR1)
    · -- No c has sum >= 1, so ALL c have sum = 0!
      have hall0 : ∀ c ∈ (heads ++ adm_roots).toFinset, ∑ x ∈ F c, e3Of x = 0 := by
        intro c hc; by_contra hne; exact hex ⟨c, hc, by omega⟩
      have hr1_one : (∏ c ∈ r1.toFinset, ∏ x ∈ F c, ((x : ℚ) + 1) / (x : ℚ)) = 1 := by
        apply Finset.prod_eq_one; intro c hc
        have hcR : c ∈ r1 := List.mem_toFinset.mp hc
        rw [hr1_empty_of_zero c hcR (hall0 c (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_filter.mp hcR).1))), Finset.prod_empty]
      let Lall : List (Sum (Sum ℕ ℕ) ℕ) :=
        fin.map (fun x => Sum.inl (Sum.inl x)) ++
        heads.map (fun x => Sum.inl (Sum.inr x)) ++
        r0.map (fun x => Sum.inr x)
      let fAll : Sum (Sum ℕ ℕ) ℕ → ℚ
        | Sum.inl (Sum.inl x) => ((x : ℚ) + 1) / (x : ℚ)
        | Sum.inl (Sum.inr c) => ∏ x ∈ F c, ((x : ℚ) + 1) / (x : ℚ)
        | Sum.inr c => ∏ x ∈ F c, ((x : ℚ) + 1) / (x : ℚ)
      let gAll : Sum (Sum ℕ ℕ) ℕ → ℕ
        | Sum.inl (Sum.inl x) => divUp (x + 1) x
        | Sum.inl (Sum.inr c) => wt.get c 0
        | Sum.inr c => mulUp (divUp (c + 1) c) (wt.get c 0)
      have hprod_eq : (∏ r ∈ W, ((r : ℚ) + 1) / (r : ℚ)) = (Lall.map fAll).prod := by
        rw [hW_prod_split', hr1_one, mul_one]
        simp [Lall, fAll, List.map_append, List.map_map, List.prod_append, Function.comp_def, mul_assoc]
      have hle : (Lall.map fAll).prod ≤ (prodUp (Lall.map gAll) : ℚ) / (SC : ℚ) := by
        apply list_prod_le_prodUp
        · intro s hs
          simp only [Lall, List.mem_append, List.mem_map] at hs
          rcases hs with (⟨x, hx, rfl⟩ | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩ <;> [exact hfin_nn x hx; exact hF_nn c; exact hF_nn c]
        · intro s hs
          simp only [Lall, List.mem_append, List.mem_map] at hs
          rcases hs with (⟨x, hx, rfl⟩ | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩
          · exact hfin_fg x hx
          · exact hF_head c hc 0 (by omega) (by rw [hall0 c (List.mem_toFinset.mpr (List.mem_append_left _ hc))])
          · have hcR := (List.mem_filter.mp hc).1
            have hce0 := beq_iff_eq.mp (List.mem_filter.mp hc).2
            dsimp only [fAll, gAll]; simpa [hce0] using hF_root c hcR 0 (by omega) (by omega)
              (by rw [hall0 c (List.mem_toFinset.mpr (List.mem_append_right _ hcR))])
      have hgMap : Lall.map gAll = fin.map (fun r => divUp (r + 1) r) ++
          heads.map (fun h => wt.get h 0) ++
          r0.map (fun a => mulUp (divUp (a + 1) a) (wt.get a 0)) := by
        simp [Lall, gAll, List.map_append, List.map_map, Function.comp_def]
      rw [hgMap] at hle
      exact hfinish _ (hprod_eq ▸ hle) hnat0

private def wt_L1 : WtTree :=
  .n 12241 1000040848005 1000040848005 1000040848005 (.n 4111 1000121639704 1000121639704 1000121639704 (.n 1031 1000015155419 1000015155419 1000015155419 (.n 257 1000364919111 1000364919111 1000364919111 (.n 191 1000000000000 1000231838206 1000231838206 (.l 43 1000181719063 1004257389614 1004257389614) .e) (.l 383 1001266288147 1001266288147 1001266288147)) (.n 2297 1000108849462 1000108849462 1000108849462 (.n 2063 1000000000000 1000000000000 1000000000000 (.l 1531 1000612720072 1000612720072 1000612720072) .e) (.l 3061 1000285936035 1000285936035 1000285936035))) (.n 6143 1000040698385 1000040698385 1000040698385 (.n 5503 1000000000000 1000000000000 1000000000000 (.n 4583 1000013637542 1000013637542 1000013637542 (.l 4127 1000000000000 1000000000000 1000000000000) .e) (.l 6121 1000122544015 1000122544015 1000122544015)) (.n 8221 1000000000000 1000000000000 1000000000000 (.l 8191 1000061046335 1000061046335 1000061046335) (.l 9187 1000000000000 1000000000000 1000000000000)))) (.n 36767 1000000000000 1000000000000 1000000000000 (.n 24571 1000000000000 1000000000000 1000000000000 (.n 18371 1000013608590 1000013608590 1000013608590 (.n 16447 1000000000000 1000000000000 1000000000000 (.l 16381 1000000000000 1000000000000 1000000000000) .e) (.l 24481 1000000000000 1000000000000 1000000000000)) (.n 33023 1000000000000 1000000000000 1000000000000 (.l 32887 1000000000000 1000000000000 1000000000000) (.l 36671 1000000000000 1000000000000 1000000000000))) (.n 73327 1000000000000 1000000000000 1000000000000 (.n 65983 1000000000000 1000000000000 1000000000000 (.n 48991 1000000000000 1000000000000 1000000000000 (.l 36857 1000000000000 1000000000000 1000000000000) .e) (.l 66047 1000000000000 1000000000000 1000000000000)) (.n 97927 1000000000000 1000000000000 1000000000000 (.l 73483 1000000000000 1000000000000 1000000000000) (.l 98047 1000000000000 1000000000000 1000000000000))))

private def fin_L1 : List ℕ := [11,43]
private def fout_L1 : List ℕ := []
private def heads_L1 : List ℕ := [43]
private def adm_L1 : List ℕ := [191,257,383,1031,1531,2063,2297,3061,4111,4127,4583,5503,6121,6143,8191,8221,9187,12241,16381,16447,18371,24481,24571,32887,33023,36671,36767,36857,48991,65983,66047,73327,73483,97927,98047]
private def roots_L1 : List ℕ := [191,383,6143,8191]

set_option maxHeartbeats 2000000 in
private theorem ok_L1 :
    checkLeaf fin_L1 fout_L1 heads_L1 adm_L1 roots_L1 1 wt_L1 = true := by
  decide +kernel

private def wt_L2 : WtTree :=
  .n 9007 1000055515462 1000055515462 1000055515462 (.n 1523 1000164176655 1000177860478 1000177860478 (.n 383 1001266288147 1001266288147 1001266288147 (.n 131 1001927012535 1001927012535 1001927012535 (.n 47 1001498252040 1004452359753 1004452359753 (.l 11 1000000000000 1009575310342 1009575310342) (.l 127 1000000000000 1001373872530 1001373872530)) (.n 263 1000951474786 1000951474786 1000951474786 (.l 191 1000238038563 1000238038563 1000238038563) (.l 281 1000890471951 1000890471951 1000890471951))) (.n 761 1000059733589 1000059733589 1000059733589 (.n 563 1000458136082 1000458136082 1000458136082 (.l 523 1000014938082 1000014938082 1000014938082) (.l 751 1000166472449 1000166472449 1000166472449)) (.n 1051 1000000000000 1000000000000 1000000000000 (.l 1033 1000136151159 1000136151159 1000136151159) (.l 1123 1000000000000 1000000000000 1000000000000)))) (.n 6007 1000000000000 1000000000000 1000000000000 (.n 2297 1000108849462 1000108849462 1000108849462 (.n 2111 1000118441313 1000118441313 1000118441313 (.l 1531 1000612720072 1000612720072 1000612720072) (.l 2251 1000013882912 1000013882912 1000013882912)) (.n 4201 1000000000000 1000000000000 1000000000000 (.l 3061 1000285936035 1000285936035 1000285936035) (.l 4583 1000013637542 1000013637542 1000013637542))) (.n 8191 1000061046335 1000061046335 1000061046335 (.n 6121 1000122544015 1000122544015 1000122544015 (.l 6091 1000000000000 1000013681576 1000013681576) (.l 6143 1000040698385 1000040698385 1000040698385)) (.n 8443 1000000000000 1000000000000 1000000000000 (.l 8263 1000015127907 1000015127907 1000015127907) (.l 8447 1000000000000 1000000000000 1000000000000))))) (.n 36527 1000000000000 1000000000000 1000000000000 (.n 16831 1000000000000 1000000000000 1000000000000 (.n 12241 1000040848005 1000040848005 1000040848005 (.n 9137 1000000000000 1000000000000 1000000000000 (.l 9011 1000000000000 1000000000000 1000000000000) (.l 9187 1000000000000 1000000000000 1000000000000)) (.n 16741 1000000000000 1000000000000 1000000000000 (.l 16381 1000000000000 1000000000000 1000000000000) (.l 16763 1000000000000 1000000000000 1000000000000))) (.n 24481 1000000000000 1000000000000 1000000000000 (.n 18047 1000000000000 1000000000000 1000000000000 (.l 18013 1000000000000 1000000000000 1000000000000) (.l 18371 1000013608590 1000013608590 1000013608590)) (.n 33703 1000000000000 1000000000000 1000000000000 (.l 24571 1000000000000 1000000000000 1000000000000) (.l 33791 1000000000000 1000000000000 1000000000000)))) (.n 66943 1000000000000 1000000000000 1000000000000 (.n 36857 1000000000000 1000000000000 1000000000000 (.n 36671 1000000000000 1000000000000 1000000000000 (.l 36551 1000000000000 1000000000000 1000000000000) (.l 36767 1000000000000 1000000000000 1000000000000)) (.n 48991 1000000000000 1000000000000 1000000000000 (.l 48767 1000000000000 1000000000000 1000000000000) (.l 66103 1000000000000 1000000000000 1000000000000))) (.n 73327 1000000000000 1000000000000 1000000000000 (.n 72031 1000000000000 1000000000000 1000000000000 (.l 67231 1000000000000 1000000000000 1000000000000) (.l 73091 1000000000000 1000000000000 1000000000000)) (.n 97927 1000000000000 1000000000000 1000000000000 (.l 73483 1000000000000 1000000000000 1000000000000) (.l 98047 1000000000000 1000000000000 1000000000000)))))

private def fin_L2 : List ℕ := [11]
private def fout_L2 : List ℕ := [43]
private def heads_L2 : List ℕ := [11]
private def adm_L2 : List ℕ := [47,127,131,191,263,281,383,523,563,751,761,1033,1051,1123,1523,1531,2111,2251,2297,3061,4201,4583,6007,6091,6121,6143,8191,8263,8443,8447,9007,9011,9137,9187,12241,16381,16741,16763,16831,18013,18047,18371,24481,24571,33703,33791,36527,36551,36671,36767,36857,48767,48991,66103,66943,67231,72031,73091,73327,73483,97927,98047]
private def roots_L2 : List ℕ := [47,127,191,383,6143,8191]

set_option maxHeartbeats 2000000 in
private theorem ok_L2 :
    checkLeaf fin_L2 fout_L2 heads_L2 adm_L2 roots_L2 1 wt_L2 = true := by
  decide +kernel

private def wt_L3 : WtTree :=
  .n 17551 1000000000000 1000000000000 1000000000000 (.n 4457 1000056094688 1000056094688 1000056094688 (.n 991 1000126151130 1000126151130 1000126151130 (.n 283 1000014248465 1000014248465 1000014248465 (.n 71 1003547867718 1003547867718 1003547867718 (.n 47 1001498252040 1004452359753 1004452359753 (.l 31 1018545851251 1018698386892 1018698386892) (.l 61 1002117692359 1002267767748 1002267767748)) (.n 191 1000000000000 1000231838206 1000231838206 (.l 127 1000142895704 1001314060447 1001341473432) (.l 281 1000890471951 1000890471951 1000890471951))) (.n 563 1000458136082 1000458136082 1000458136082 (.n 487 1000064172496 1000213940354 1000213940354 (.l 383 1001266288147 1001266288147 1001266288147) (.l 557 1000000000000 1000000000000 1000000000000)) (.n 751 1000166472449 1000166472449 1000166472449 (.l 743 1000399722301 1000399722301 1000399722301) (.l 761 1000000000000 1000027377009 1000027377009)))) (.n 2251 1000013882912 1000013882912 1000013882912 (.n 1487 1000000000000 1000000000000 1000000000000 (.n 1123 1000000000000 1000000000000 1000000000000 (.l 1097 1000056976811 1000056976811 1000056976811) (.l 1151 1000217249620 1000217249620 1000217249620)) (.n 1531 1000612720072 1000612720072 1000612720072 (.l 1523 1000164176655 1000177860478 1000177860478) (.l 1951 1000064073814 1000064073814 1000064073814))) (.n 3061 1000285936035 1000285936035 1000285936035 (.n 2927 1000021353378 1000021353378 1000021353378 (.l 2297 1000108849462 1000108849462 1000108849462) (.l 2971 1000063114049 1000063114049 1000063114049)) (.n 4391 1000000000000 1000000000000 1000000000000 (.l 3967 1000141814917 1000141814917 1000141814917) .e)))) (.n 8783 1000000000000 1000000000000 1000000000000 (.n 6121 1000122544015 1000122544015 1000122544015 (.n 5827 1000000000000 1000028603301 1000028603301 (.n 4583 1000013637542 1000013637542 1000013637542 (.l 4463 1000056019271 1000056019271 1000056019271) (.l 4603 1000000000000 1000000000000 1000000000000)) (.n 6007 1000000000000 1000000000000 1000000000000 (.l 5843 1000042788071 1000042788071 1000042788071) (.l 6091 1000000000000 1000013681576 1000013681576))) (.n 7933 1000015757213 1000015757213 1000015757213 (.n 7873 1000015877301 1000021169846 1000021169846 (.l 6143 1000040698385 1000040698385 1000040698385) (.l 7927 1000000000000 1000000000000 1000000000000)) (.n 8741 1000028601665 1000028601665 1000028601665 (.l 8191 1000061046335 1000061046335 1000061046335) .e))) (.n 11903 1000000000000 1000000000000 1000000000000 (.n 9137 1000000000000 1000000000000 1000000000000 (.n 9007 1000055515462 1000055515462 1000055515462 (.l 8803 1000014199907 1000014199907 1000014199907) (.l 9011 1000000000000 1000000000000 1000000000000)) (.n 11467 1000000000000 1000000000000 1000000000000 (.l 9187 1000000000000 1000000000000 1000000000000) (.l 11887 1000042064527 1000042064527 1000042064527))) (.n 15607 1000000000000 1000000000000 1000000000000 (.n 15493 1000000000000 1000010757663 1000010757663 (.l 12241 1000040848005 1000040848005 1000040848005) (.l 15583 1000000000000 1000010695531 1000010695531)) (.n 17483 1000014299810 1000014299810 1000014299810 (.l 16381 1000000000000 1000000000000 1000000000000) .e))))) (.n 47533 1000000000000 1000000000000 1000000000000 (.n 34403 1000000000000 1000000000000 1000000000000 (.n 23311 1000000000000 1000000000000 1000000000000 (.n 18013 1000000000000 1000000000000 1000000000000 (.n 17837 1000014016007 1000014016007 1000014016007 (.l 17827 1000000000000 1000000000000 1000000000000) (.l 17851 1000000000000 1000000000000 1000000000000)) (.n 18287 1000000000000 1000000000000 1000000000000 (.l 18047 1000000000000 1000000000000 1000000000000) (.l 18371 1000013608590 1000013608590 1000013608590))) (.n 23801 1000010503871 1000010503871 1000010503871 (.n 23767 1000021038016 1000021038016 1000021038016 (.l 23371 1000000000000 1000000000000 1000000000000) (.l 23773 1000000000000 1000000000000 1000000000000)) (.n 24571 1000000000000 1000000000000 1000000000000 (.l 24481 1000000000000 1000000000000 1000000000000) (.l 31231 1000000000000 1000000000000 1000000000000)))) (.n 36671 1000000000000 1000000000000 1000000000000 (.n 35117 1000000000000 1000000000000 1000000000000 (.n 34961 1000000000000 1000000000000 1000000000000 (.l 34843 1000000000000 1000000000000 1000000000000) (.l 34963 1000000000000 1000000000000 1000000000000)) (.n 36527 1000000000000 1000000000000 1000000000000 (.l 36067 1000000000000 1000000000000 1000000000000) (.l 36551 1000000000000 1000000000000 1000000000000))) (.n 46831 1000000000000 1000000000000 1000000000000 (.n 36857 1000000000000 1000000000000 1000000000000 (.l 36767 1000000000000 1000000000000 1000000000000) (.l 46751 1000000000000 1000000000000 1000000000000)) (.n 47491 1000000000000 1000000000000 1000000000000 (.l 47237 1000000000000 1000000000000 1000000000000) .e)))) (.n 72031 1000000000000 1000000000000 1000000000000 (.n 70207 1000000000000 1000000000000 1000000000000 (.n 63463 1000000000000 1000000000000 1000000000000 (.n 48991 1000000000000 1000000000000 1000000000000 (.l 48767 1000000000000 1000000000000 1000000000000) (.l 62983 1000000000000 1000000000000 1000000000000)) (.n 69931 1000000000000 1000000000000 1000000000000 (.l 63487 1000000000000 1000000000000 1000000000000) (.l 70183 1000000000000 1000000000000 1000000000000))) (.n 71327 1000000000000 1000000000000 1000000000000 (.n 70423 1000000000000 1000000000000 1000000000000 (.l 70271 1000000000000 1000000000000 1000000000000) (.l 71237 1000000000000 1000000000000 1000000000000)) (.n 71881 1000000000000 1000000000000 1000000000000 (.l 71347 1000000000000 1000000000000 1000000000000) .e))) (.n 93497 1000000000000 1000000000000 1000000000000 (.n 73727 1000000000000 1000000000000 1000000000000 (.n 73327 1000000000000 1000000000000 1000000000000 (.l 73091 1000000000000 1000000000000 1000000000000) (.l 73483 1000000000000 1000000000000 1000000000000)) (.n 92957 1000000000000 1000000000000 1000000000000 (.l 91621 1000000000000 1000000000000 1000000000000) (.l 93487 1000000000000 1000000000000 1000000000000))) (.n 95231 1000000000000 1000000000000 1000000000000 (.n 95071 1000000000000 1000000000000 1000000000000 (.l 93503 1000000000000 1000000000000 1000000000000) (.l 95203 1000000000000 1000000000000 1000000000000)) (.n 98047 1000000000000 1000000000000 1000000000000 (.l 97927 1000000000000 1000000000000 1000000000000) .e)))))

private def fin_L3 : List ℕ := []
private def fout_L3 : List ℕ := [11,17]
private def heads_L3 : List ℕ := []
private def adm_L3 : List ℕ := [31,47,61,71,127,191,281,283,383,487,557,563,743,751,761,991,1097,1123,1151,1487,1523,1531,1951,2251,2297,2927,2971,3061,3967,4391,4457,4463,4583,4603,5827,5843,6007,6091,6121,6143,7873,7927,7933,8191,8741,8783,8803,9007,9011,9137,9187,11467,11887,11903,12241,15493,15583,15607,16381,17483,17551,17827,17837,17851,18013,18047,18287,18371,23311,23371,23767,23773,23801,24481,24571,31231,34403,34843,34961,34963,35117,36067,36527,36551,36671,36767,36857,46751,46831,47237,47491,47533,48767,48991,62983,63463,63487,69931,70183,70207,70271,70423,71237,71327,71347,71881,72031,73091,73327,73483,73727,91621,92957,93487,93497,93503,95071,95203,95231,97927,98047]
private def roots_L3 : List ℕ := [31,47,71,127,191,383,1151,6143,8191,73727]

set_option maxHeartbeats 2000000 in
private theorem ok_L3 :
    checkLeaf fin_L3 fout_L3 heads_L3 adm_L3 roots_L3 2 wt_L3 = true := by
  decide +kernel

private def wt_L4 : WtTree :=
  .n 4327 1000000000000 1000000000000 1000000000000 (.n 271 1002079963024 1002079963024 1002079963024 (.n 67 1000466635558 1000466635558 1000466635558 (.l 17 1015398973403 1015398973403 1015398973403) (.l 127 1000028949426 1000028949426 1000028949426)) (.n 1087 1000000000000 1000000000000 1000000000000 (.l 541 1000231107003 1000231107003 1000231107003) (.l 2143 1000000000000 1000000000000 1000000000000))) (.n 34543 1000000000000 1000000000000 1000000000000 (.n 16381 1000000000000 1000000000000 1000000000000 (.l 8191 1000061046335 1000061046335 1000061046335) (.l 34303 1000000000000 1000000000000 1000000000000)) (.n 68071 1000000000000 1000000000000 1000000000000 (.l 34687 1000000000000 1000000000000 1000000000000) (.l 69247 1000000000000 1000000000000 1000000000000)))

private def fin_L4 : List ℕ := [17]
private def fout_L4 : List ℕ := [11,31]
private def heads_L4 : List ℕ := [17]
private def adm_L4 : List ℕ := [67,127,271,541,1087,2143,4327,8191,16381,34303,34543,34687,68071,69247]
private def roots_L4 : List ℕ := [127,8191]

set_option maxHeartbeats 2000000 in
private theorem ok_L4 :
    checkLeaf fin_L4 fout_L4 heads_L4 adm_L4 roots_L4 0 wt_L4 = true := by
  decide +kernel

private def wt_L5 : WtTree :=
  .n 7933 1000015757213 1000015757213 1000015757213 (.n 1087 1000000000000 1000000000000 1000000000000 (.n 127 1000142895704 1000142895704 1000142895704 (.n 31 1001135360163 1001135360163 1001135360163 (.l 17 1015398973403 1015398973403 1015398973403) (.l 67 1000466635558 1000466635558 1000466635558)) (.n 541 1000231107003 1000231107003 1000231107003 (.l 271 1002079963024 1002079963024 1002079963024) (.l 991 1000126151130 1000126151130 1000126151130))) (.n 4327 1000000000000 1000000000000 1000000000000 (.n 3967 1000141814917 1000141814917 1000141814917 (.l 2143 1000000000000 1000000000000 1000000000000) (.l 4153 1000030099630 1000030099630 1000030099630)) (.n 7927 1000000000000 1000000000000 1000000000000 (.l 7873 1000015877301 1000015877301 1000015877301) .e))) (.n 62983 1000000000000 1000000000000 1000000000000 (.n 33223 1000000000000 1000000000000 1000000000000 (.n 8431 1000014826457 1000014826457 1000014826457 (.l 8191 1000061046335 1000061046335 1000061046335) (.l 16381 1000000000000 1000000000000 1000000000000)) (.n 34543 1000000000000 1000000000000 1000000000000 (.l 34303 1000000000000 1000000000000 1000000000000) (.l 34687 1000000000000 1000000000000 1000000000000))) (.n 67447 1000000000000 1000000000000 1000000000000 (.n 63487 1000000000000 1000000000000 1000000000000 (.l 63463 1000000000000 1000000000000 1000000000000) (.l 66463 1000000000000 1000000000000 1000000000000)) (.n 69247 1000000000000 1000000000000 1000000000000 (.l 68071 1000000000000 1000000000000 1000000000000) .e)))

private def fin_L5 : List ℕ := [17,31]
private def fout_L5 : List ℕ := [11,61]
private def heads_L5 : List ℕ := [17,31]
private def adm_L5 : List ℕ := [67,127,271,541,991,1087,2143,3967,4153,4327,7873,7927,7933,8191,8431,16381,33223,34303,34543,34687,62983,63463,63487,66463,67447,68071,69247]
private def roots_L5 : List ℕ := [127,8191]

set_option maxHeartbeats 2000000 in
private theorem ok_L5 :
    checkLeaf fin_L5 fout_L5 heads_L5 adm_L5 roots_L5 0 wt_L5 = true := by
  decide +kernel

private def wt_L6 : WtTree :=
  .n 4327 1000000000000 1000000000000 1000000000000 (.n 487 1000064172496 1000064172496 1000064172496 (.n 61 1002117692359 1002117692359 1002117692359 (.l 17 1005777675066 1005777675066 1005777675066) (.l 271 1002079963024 1002079963024 1002079963024)) (.n 1087 1000000000000 1000000000000 1000000000000 (.l 541 1000231107003 1000231107003 1000231107003) (.l 1951 1000064073814 1000064073814 1000064073814))) (.n 16381 1000000000000 1000000000000 1000000000000 (.n 15583 1000000000000 1000000000000 1000000000000 (.l 8191 1000061046335 1000061046335 1000061046335) (.l 15607 1000000000000 1000000000000 1000000000000)) (.n 34687 1000000000000 1000000000000 1000000000000 (.l 31231 1000000000000 1000000000000 1000000000000) (.l 69247 1000000000000 1000000000000 1000000000000)))

private def fin_L6 : List ℕ := [17,31,61]
private def fout_L6 : List ℕ := [11,127]
private def heads_L6 : List ℕ := [17,61]
private def adm_L6 : List ℕ := [271,487,541,1087,1951,4327,8191,15583,15607,16381,31231,34687,69247]
private def roots_L6 : List ℕ := [8191]

set_option maxHeartbeats 2000000 in
private theorem ok_L6 :
    checkLeaf fin_L6 fout_L6 heads_L6 adm_L6 roots_L6 0 wt_L6 = true := by
  decide +kernel

private def wt_L7 : WtTree :=
  .n 8191 1000061046335 1000061046335 1000061046335 (.n 487 1000064172496 1000064172496 1000064172496 (.n 61 1002117692359 1002117692359 1002117692359 (.l 17 1000919963202 1000919963202 1000919963202) (.l 127 1000064545279 1000064545279 1000064545279)) (.n 1951 1000064073814 1000064073814 1000064073814 (.l 1087 1000000000000 1000000000000 1000000000000) .e)) (.n 16381 1000000000000 1000000000000 1000000000000 (.n 15583 1000000000000 1000000000000 1000000000000 (.l 15493 1000000000000 1000000000000 1000000000000) (.l 15607 1000000000000 1000000000000 1000000000000)) (.n 34543 1000000000000 1000000000000 1000000000000 (.l 31231 1000000000000 1000000000000 1000000000000) .e))

private def fin_L7 : List ℕ := [17,31,61,127]
private def fout_L7 : List ℕ := [11,271]
private def heads_L7 : List ℕ := [17,61,127]
private def adm_L7 : List ℕ := [487,1087,1951,8191,15493,15583,15607,16381,31231,34543]
private def roots_L7 : List ℕ := [8191]

set_option maxHeartbeats 2000000 in
private theorem ok_L7 :
    checkLeaf fin_L7 fout_L7 heads_L7 adm_L7 roots_L7 0 wt_L7 = true := by
  decide +kernel

private def wt_L8 : WtTree :=
  .n 15493 1000000000000 1000000000000 1000000000000 (.n 271 1000028829245 1000028829245 1000028829245 (.n 127 1000064545279 1000064545279 1000064545279 (.l 61 1000576664319 1000576664319 1000576664319) .e) (.n 8191 1000061046335 1000061046335 1000061046335 (.l 1951 1000064073814 1000064073814 1000064073814) .e)) (.n 31231 1000000000000 1000000000000 1000000000000 (.n 16381 1000000000000 1000000000000 1000000000000 (.l 15607 1000000000000 1000000000000 1000000000000) .e) (.l 34687 1000000000000 1000000000000 1000000000000))

private def fin_L8 : List ℕ := [17,31,61,127,271]
private def fout_L8 : List ℕ := [11]
private def heads_L8 : List ℕ := [61,127,271]
private def adm_L8 : List ℕ := [1951,8191,15493,15607,16381,31231,34687]
private def roots_L8 : List ℕ := [8191]

set_option maxHeartbeats 2000000 in
private theorem ok_L8 :
    checkLeaf fin_L8 fout_L8 heads_L8 adm_L8 roots_L8 0 wt_L8 = true := by
  decide +kernel


private theorem inv_ratio_iff {W : Finset ℕ}
    (hpos : ∀ r ∈ W, 0 < r) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ((a : ℚ) / (b : ℚ) ≤ ∏ r ∈ W, (r : ℚ) / ((r : ℚ) + 1)) ↔
    ((∏ r ∈ W, ((r : ℚ) + 1) / (r : ℚ)) ≤ (b : ℚ) / (a : ℚ)) := by
  have hp1 : (0 : ℚ) < ∏ r ∈ W, (r : ℚ) / ((r : ℚ) + 1) :=
    Finset.prod_pos fun r hr => div_pos (Nat.cast_pos.mpr (hpos r hr)) (by positivity)
  have hinv : (∏ r ∈ W, ((r : ℚ) + 1) / (r : ℚ)) = (∏ r ∈ W, (r : ℚ) / ((r : ℚ) + 1))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl; intro r _; rw [inv_div]
  rw [hinv]
  have haQ : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr ha
  have hbQ : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  have hab : (0 : ℚ) < (a : ℚ) / (b : ℚ) := div_pos haQ hbQ
  constructor
  · intro h
    calc (∏ r ∈ W, (r : ℚ) / ((r : ℚ) + 1))⁻¹ ≤ ((a : ℚ) / (b : ℚ))⁻¹ :=
          inv_anti₀ hab h
      _ = (b : ℚ) / (a : ℚ) := inv_div _ _
  · intro h
    have h1 := inv_anti₀ (inv_pos.mpr hp1) h
    rw [inv_inv, inv_div] at h1
    exact h1

theorem main_le2 :
    ∀ W : Finset ℕ,
      (∀ r ∈ W, r.Prime ∧ 7 < r ∧ r ≤ 100000 ∧ r ∉ ({547, 137, 23} : Finset ℕ)) →
      (∀ p : ℕ, p.Prime → 3 < p → (∑ r ∈ W, (r + 1).factorization p) ≤ if p ∈ W then 1 else 0) →
      (∑ r ∈ W, (r + 1).factorization 3) ≤ 2 →
      (1000000 : ℚ) / 1125001 ≤ (∏ r ∈ W, (r : ℚ) / ((r : ℚ) + 1)) →
      (625 : ℚ) / 703 ≤ ∏ r ∈ W, (r : ℚ) / ((r : ℚ) + 1) := by
  intro W hW hp h3 hlo
  have hpos : ∀ r ∈ W, 0 < r := fun r hr => by have := (hW r hr).2.1; omega
  have hhi : (∏ r ∈ W, ((r : ℚ) + 1) / (r : ℚ)) ≤ 1125001 / 1000000 :=
    (inv_ratio_iff hpos 1000000 1125001 (by decide) (by decide)).mp hlo
  have hWE : ∀ r ∈ W, r ∈ Elist := mem_Elist_of_mem_W hW hp h3 hhi
  suffices hgoal : (∏ r ∈ W, ((r : ℚ) + 1) / (r : ℚ)) ≤ 703 / 625 by
    exact (inv_ratio_iff hpos 625 703 (by decide) (by decide)).mpr hgoal
  by_cases h11 : 11 ∈ W
  · by_cases h43 : 43 ∈ W
    · exact leaf_bound hW hp h3 hhi hWE (by simp [fin_L1, h11, h43]) (by simp [fout_L1]) ok_L1
    · exact leaf_bound hW hp h3 hhi hWE (by simp [fin_L2, h11]) (by simp [fout_L2, h43]) ok_L2
  · by_cases h17 : 17 ∈ W
    · by_cases h31 : 31 ∈ W
      · by_cases h61 : 61 ∈ W
        · by_cases h127 : 127 ∈ W
          · by_cases h271 : 271 ∈ W
            · exact leaf_bound hW hp h3 hhi hWE
                (by simp [fin_L8, h17, h31, h61, h127, h271]) (by simp [fout_L8, h11]) ok_L8
            · exact leaf_bound hW hp h3 hhi hWE
                (by simp [fin_L7, h17, h31, h61, h127]) (by simp [fout_L7, h11, h271]) ok_L7
          · exact leaf_bound hW hp h3 hhi hWE
              (by simp [fin_L6, h17, h31, h61]) (by simp [fout_L6, h11, h127]) ok_L6
        · exact leaf_bound hW hp h3 hhi hWE
            (by simp [fin_L5, h17, h31]) (by simp [fout_L5, h11, h61]) ok_L5
      · exact leaf_bound hW hp h3 hhi hWE
          (by simp [fin_L4, h17]) (by simp [fout_L4, h11, h31]) ok_L4
    · exact leaf_bound hW hp h3 hhi hWE
        (by simp [fin_L3]) (by simp [fout_L3, h11, h17]) ok_L3

end Gap100k

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1_H3_R1.H1 := by
  intro W hW hp h3 hlo
  exact Gap100k.main_le2 W hW hp (h3.trans (by decide)) hlo
