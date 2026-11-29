import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R2
import Mathlib

namespace OMA.Batch27_PMinusOne

open Finset

private lemma carry_eq_one {p n j : ℕ} (hp : 0 < p) (h : p ^ j ≤ 2 * (n % p ^ j)) :
    (2 * n) / p ^ j - 2 * (n / p ^ j) = 1 := by
  set m := p ^ j
  have hm : 0 < m := pow_pos hp j
  have hdm : m * (n / m) + n % m = n := Nat.div_add_mod n m
  have hmod : n % m < m := Nat.mod_lt n hm
  have h2n : 2 * n = m * (2 * (n / m) + 1) + (2 * (n % m) - m) := by
    have hm1 : m * (2 * (n / m) + 1) = 2 * (m * (n / m)) + m := by ring
    omega
  have hlt : 2 * (n % m) - m < m := by omega
  have hdiv : (2 * n) / m = 2 * (n / m) + 1 := by
    rw [h2n, Nat.mul_add_div hm, Nat.div_eq_of_lt hlt, add_zero]
  omega

private lemma mod_pow_succ_ge (n p i : ℕ) (hp : 0 < p) :
    p ^ i * ((n / p ^ i) % p) ≤ n % p ^ (i + 1) := by
  have hpi : 0 < p ^ i := pow_pos hp i
  have h1 : n = p ^ i * (n / p ^ i) + n % p ^ i := (Nat.div_add_mod n (p ^ i)).symm
  have h2 : n / p ^ i = p * ((n / p ^ i) / p) + (n / p ^ i) % p := (Nat.div_add_mod (n / p ^ i) p).symm
  have h3 : n = p ^ (i + 1) * ((n / p ^ i) / p) + (p ^ i * ((n / p ^ i) % p) + n % p ^ i) := by
    calc n = p ^ i * (p * ((n / p ^ i) / p) + (n / p ^ i) % p) + n % p ^ i := by rw [← h2, ← h1]
      _ = p ^ (i + 1) * ((n / p ^ i) / p) + (p ^ i * ((n / p ^ i) % p) + n % p ^ i) := by rw [pow_succ]; ring
  have hlt : p ^ i * ((n / p ^ i) % p) + n % p ^ i < p ^ (i + 1) := by
    have hm1 : n % p ^ i < p ^ i := Nat.mod_lt n hpi
    have hm2 : (n / p ^ i) % p + 1 ≤ p := Nat.mod_lt _ hp
    have : p ^ i * ((n / p ^ i) % p) + p ^ i ≤ p ^ i * p := by
      calc p ^ i * ((n / p ^ i) % p) + p ^ i = p ^ i * ((n / p ^ i) % p + 1) := by ring
        _ ≤ p ^ i * p := Nat.mul_le_mul_left _ hm2
    rw [pow_succ]; omega
  conv_rhs => rw [h3, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  exact Nat.le_add_right _ _

private lemma big_digits_le_cb_fac {p n d : ℕ} (hp : p.Prime) (hn : 0 < n) (hd : n < p ^ d) :
    ((range d).filter fun i => p ≤ 2 * ((n / p ^ i) % p)).card ≤ n.centralBinom.factorization p := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hcb_eq : n.centralBinom * (n.factorial * n.factorial) = (2 * n).factorial := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at h1
    change n.centralBinom * n.factorial * n.factorial = (2 * n).factorial at h1
    linarith
  have hcb0 : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  have hnf0 : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hfac_eq : n.centralBinom.factorization p + 2 * n.factorial.factorization p =
      (2 * n).factorial.factorization p := by
    have h := congrArg (fun m => m.factorization p) hcb_eq
    simp only [Nat.factorization_mul hcb0 (mul_ne_zero hnf0 hnf0),
      Nat.factorization_mul hnf0 hnf0, Finsupp.coe_add, Pi.add_apply] at h
    omega
  set b := max (d + 2) (Nat.log p (2 * n) + 2)
  have hlog2 : Nat.log p (2 * n) < b := by omega
  have hlog1 : Nat.log p n < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hlog2
  have hleg1 : n.factorial.factorization p = ∑ j ∈ Ico 1 b, n / p ^ j := by
    rw [Nat.factorization_def _ hp, padicValNat_factorial hlog1]
  have hleg2 : (2 * n).factorial.factorization p = ∑ j ∈ Ico 1 b, (2 * n) / p ^ j := by
    rw [Nat.factorization_def _ hp, padicValNat_factorial hlog2]
  have hterm_le : ∀ j ∈ Ico 1 b, 2 * (n / p ^ j) ≤ (2 * n) / p ^ j := fun j _ => by
    have hpos : 0 < p ^ j := pow_pos hp.pos j
    have h1 : p ^ j * (2 * (n / p ^ j)) ≤ 2 * n := by
      have := Nat.mul_div_le n (p ^ j); linarith
    exact (Nat.le_div_iff_mul_le hpos).mpr (by linarith)
  have hsum_eq : n.centralBinom.factorization p =
      ∑ j ∈ Ico 1 b, ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
    have hadd : ∑ j ∈ Ico 1 b, ((2 * n) / p ^ j - 2 * (n / p ^ j)) +
        2 * ∑ j ∈ Ico 1 b, n / p ^ j = ∑ j ∈ Ico 1 b, (2 * n) / p ^ j := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => Nat.sub_add_cancel (hterm_le j hj)
    omega
  rw [hsum_eq]
  set S := (range d).filter fun i => p ≤ 2 * ((n / p ^ i) % p)
  have himg_sub : S.image (· + 1) ⊆ Ico 1 b := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    have hid : i < d := (mem_filter.mp hi).1 |> mem_range.mp
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  have hcard : S.card = (S.image (· + 1)).card :=
    (card_image_of_injective S Nat.succ_injective).symm
  have hones : (S.image (· + 1)).card = ∑ _j ∈ S.image (· + 1), 1 := by simp
  rw [hcard, hones]
  calc ∑ j ∈ S.image (· + 1), 1
      ≤ ∑ j ∈ S.image (· + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
        apply sum_le_sum
        intro j hj
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
        have hdig : p ≤ 2 * ((n / p ^ i) % p) := (mem_filter.mp hi).2
        have hmod : p ^ (i + 1) ≤ 2 * (n % p ^ (i + 1)) := by
          have h1 := mod_pow_succ_ge n p i hp.pos
          have h2 : p ^ (i + 1) = p ^ i * p := pow_succ p i
          have h3 : p ^ i * p ≤ p ^ i * (2 * ((n / p ^ i) % p)) := Nat.mul_le_mul_left _ hdig
          linarith
        rw [carry_eq_one hp.pos hmod]
    _ ≤ ∑ j ∈ Ico 1 b, ((2 * n) / p ^ j - 2 * (n / p ^ j)) :=
        sum_le_sum_of_subset himg_sub

private def bigCnt (p d m : ℕ) : ℕ :=
  ((range d).filter fun i => p ≤ 2 * ((m / p ^ i) % p)).card

private def goodSet (p d r : ℕ) : Finset ℕ :=
  (range (p ^ d)).filter fun m => bigCnt p d m < r

private lemma bigCnt_succ (p d m : ℕ) (hp : 0 < p) :
    bigCnt p (d + 1) m = bigCnt p d (m / p) + (if p ≤ 2 * (m % p) then 1 else 0) := by
  unfold bigCnt
  rw [range_eq_Ico]
  have hsplit : (Ico 0 (d + 1)).filter (fun i => p ≤ 2 * ((m / p ^ i) % p)) =
      ((Ico 0 1).filter (fun i => p ≤ 2 * ((m / p ^ i) % p))) ∪
      ((Ico 1 (d + 1)).filter (fun i => p ≤ 2 * ((m / p ^ i) % p))) := by
    rw [← filter_union, Ico_union_Ico_eq_Ico (Nat.zero_le 1) (Nat.succ_le_succ (Nat.zero_le d))]
  rw [hsplit, card_union_of_disjoint]
  · have h0 : ((Ico 0 1).filter fun i => p ≤ 2 * ((m / p ^ i) % p)).card =
        if p ≤ 2 * (m % p) then 1 else 0 := by
      have : Ico 0 1 = {0} := by decide
      rw [this]
      split_ifs with h <;> simp [Finset.filter_singleton, h]
    have h1 : ((Ico 1 (d + 1)).filter fun i => p ≤ 2 * ((m / p ^ i) % p)).card =
        ((range d).filter fun j => p ≤ 2 * (((m / p) / p ^ j) % p)).card := by
      refine card_bij (fun i _ => i - 1) ?_ ?_ ?_
      · intro i hi
        simp only [mem_filter, mem_Ico, mem_range] at hi ⊢
        refine ⟨by omega, ?_⟩
        have hi1 : i = (i - 1) + 1 := by omega
        have hdiv : m / p ^ i = (m / p) / p ^ (i - 1) := by
          conv_lhs => rw [hi1, pow_succ', ← Nat.div_div_eq_div_mul]
        rw [← hdiv]; exact hi.2
      · intro i1 hi1 i2 hi2 h
        have h1' := (mem_Ico.mp (mem_filter.mp hi1).1).1
        have h2' := (mem_Ico.mp (mem_filter.mp hi2).1).1
        omega
      · intro j hj
        simp only [mem_filter, mem_range] at hj
        refine ⟨j + 1, ?_, by omega⟩
        simp only [mem_filter, mem_Ico]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hdiv : m / p ^ (j + 1) = (m / p) / p ^ j := by
          rw [pow_succ', ← Nat.div_div_eq_div_mul]
        rw [hdiv]; exact hj.2
    rw [h0, h1, add_comm]
  · rw [disjoint_left]
    intro x hx1 hx2
    have h1 := (mem_Ico.mp (mem_filter.mp hx1).1).2
    have h2 := (mem_Ico.mp (mem_filter.mp hx2).1).1
    omega

private lemma goodSet_rec (p d r : ℕ) (hp : 2 ≤ p) :
    (goodSet p (d + 1) (r + 1)).card ≤
      ((p + 1) / 2) * (goodSet p d (r + 1)).card +
      (p - (p + 1) / 2) * (goodSet p d r).card := by
  have hp0 : 0 < p := by omega
  set S_lo := (range p).filter fun c => ¬ (p ≤ 2 * c)
  set S_hi := (range p).filter fun c => p ≤ 2 * c
  have hlo_card : S_lo.card = (p + 1) / 2 := by
    have heq : S_lo = range ((p + 1) / 2) := by
      ext c; simp only [S_lo, mem_filter, mem_range]; omega
    rw [heq, card_range]
  have hhi_card : S_hi.card = p - (p + 1) / 2 := by
    have htot := card_filter_add_card_filter_not (s := range p) (p := fun c => p ≤ 2 * c)
    rw [card_range] at htot
    change S_hi.card + S_lo.card = p at htot
    omega
  have hsub : goodSet p (d + 1) (r + 1) ⊆
      (goodSet p d (r + 1) ×ˢ S_lo).image (fun qc => qc.1 * p + qc.2) ∪
      (goodSet p d r ×ˢ S_hi).image (fun qc => qc.1 * p + qc.2) := by
    intro m hm
    simp only [goodSet, mem_filter, mem_range] at hm
    have hq_lt : m / p < p ^ d := by
      rw [Nat.div_lt_iff_lt_mul hp0, ← pow_succ]; exact hm.1
    have hc_lt : m % p < p := Nat.mod_lt m hp0
    have hdecomp : (m / p) * p + m % p = m := by
      have := Nat.div_add_mod m p; linarith
    have hbc := bigCnt_succ p d m hp0
    rw [hbc] at hm
    by_cases hbig : p ≤ 2 * (m % p)
    · rw [if_pos hbig] at hm
      apply mem_union_right
      exact mem_image.mpr ⟨(m / p, m % p), mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_range.mpr hq_lt, by dsimp only; omega⟩,
         mem_filter.mpr ⟨mem_range.mpr hc_lt, hbig⟩⟩, hdecomp⟩
    · rw [if_neg hbig] at hm
      apply mem_union_left
      exact mem_image.mpr ⟨(m / p, m % p), mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_range.mpr hq_lt, by dsimp only; omega⟩,
         mem_filter.mpr ⟨mem_range.mpr hc_lt, hbig⟩⟩, hdecomp⟩
  calc (goodSet p (d + 1) (r + 1)).card
      ≤ ((goodSet p d (r + 1) ×ˢ S_lo).image (fun qc => qc.1 * p + qc.2)).card +
        ((goodSet p d r ×ˢ S_hi).image (fun qc => qc.1 * p + qc.2)).card :=
        (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ (goodSet p d (r + 1) ×ˢ S_lo).card + (goodSet p d r ×ˢ S_hi).card :=
        Nat.add_le_add card_image_le card_image_le
    _ = (goodSet p d (r + 1)).card * S_lo.card + (goodSet p d r).card * S_hi.card := by
        rw [card_product, card_product]
    _ = ((p + 1) / 2) * (goodSet p d (r + 1)).card +
        (p - (p + 1) / 2) * (goodSet p d r).card := by
        rw [hlo_card, hhi_card]; ring


private lemma bigCnt_mul_pow_ge {p r v m : ℕ} (hp : 0 < p) (hv : v ≤ r) :
    bigCnt p (r - v) m ≤ bigCnt p r (p ^ v * m) := by
  unfold bigCnt
  refine card_le_card_of_injOn (fun j => j + v) ?_ (fun _ _ _ _ h => by dsimp only at h; omega)
  intro j hj
  simp only [Finset.mem_coe, mem_filter, mem_range] at hj ⊢
  refine ⟨by omega, ?_⟩
  have hdiv : (p ^ v * m) / p ^ (j + v) = m / p ^ j := by
    rw [pow_add, mul_comm (p ^ j) (p ^ v), Nat.mul_div_mul_left _ _ (pow_pos hp v)]
  rw [hdiv]
  exact hj.2

private lemma goodSet_chernoff (p : ℕ) (hp : 2 ≤ p) :
    ∀ d v : ℕ, 2 ^ d * (goodSet p d v).card ≤ (p + (p + 1) / 2) ^ d * 2 ^ v := by
  intro d
  induction d with
  | zero =>
    intro v
    have hcard : (goodSet p 0 v).card ≤ 1 := by
      have : (goodSet p 0 v).card ≤ (range (p ^ 0)).card := card_filter_le _ _
      simpa using this
    have h2v : 1 ≤ 2 ^ v := Nat.one_le_pow v 2 (by decide)
    simpa using hcard.trans h2v
  | succ d ih =>
    intro v
    cases v with
    | zero =>
      have : goodSet p (d + 1) 0 = ∅ := by ext m; simp [goodSet]
      rw [this, card_empty, mul_zero]; exact Nat.zero_le _
    | succ v =>
      set a := (p + 1) / 2
      set b := p - a
      set A := p + a
      have hA : 2 * a + b = A := by omega
      have hrec := goodSet_rec p d v hp
      have h1 := ih (v + 1)
      have h2 := ih v
      calc 2 ^ (d + 1) * (goodSet p (d + 1) (v + 1)).card
          = 2 * (2 ^ d * (goodSet p (d + 1) (v + 1)).card) := by rw [pow_succ']; ring
        _ ≤ 2 * (2 ^ d * (a * (goodSet p d (v + 1)).card + b * (goodSet p d v).card)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hrec)
        _ = (2 * a) * (2 ^ d * (goodSet p d (v + 1)).card) +
            (2 * b) * (2 ^ d * (goodSet p d v).card) := by ring
        _ ≤ (2 * a) * (A ^ d * 2 ^ (v + 1)) + (2 * b) * (A ^ d * 2 ^ v) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
        _ = (2 * a + b) * A ^ d * 2 ^ (v + 1) := by rw [pow_succ 2 v]; ring
        _ = A ^ (d + 1) * 2 ^ (v + 1) := by rw [hA, pow_succ' A d]

private lemma sum_geom_bound (α : ℚ) (hα : 4 ≤ α) :
    ∀ n : ℕ, 1 ≤ n → ∑ v ∈ Icc 1 n, α ^ (n - v) * (2 : ℚ) ^ v ≤ 4 * α ^ (n - 1) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have hsplit : Icc 1 (n + 1) = insert 1 (Icc 2 (n + 1)) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hsplit, sum_insert (by simp)]
      have hshift : ∑ v ∈ Icc 2 (n + 1), α ^ (n + 1 - v) * (2 : ℚ) ^ v =
          2 * ∑ u ∈ Icc 1 n, α ^ (n - u) * (2 : ℚ) ^ u := by
        rw [mul_sum]
        refine sum_bij (fun v _ => v - 1) ?_ ?_ ?_ ?_
        · intro v hv; simp only [mem_Icc] at hv ⊢; omega
        · intro v1 hv1 v2 hv2 h; simp only [mem_Icc] at hv1 hv2; omega
        · intro u hu; simp only [mem_Icc] at hu; exact ⟨u + 1, by simp [mem_Icc]; omega, by omega⟩
        · intro v hv
          have hv2 : 2 ≤ v := (mem_Icc.mp hv).1
          have hv_eq : v = (v - 1) + 1 := by omega
          have hsub : n + 1 - v = n - (v - 1) := by omega
          have hv_pow : (2 : ℚ) ^ v = (2 : ℚ) ^ (v - 1) * 2 := by
            conv_lhs => rw [hv_eq, pow_succ]
          rw [hsub, hv_pow]
          ring
      rw [hshift, show n + 1 - 1 = n by omega]
      have ihn := ih hn
      have hαn : α ^ n = α ^ (n - 1) * α := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      have hnonneg : 0 ≤ α ^ (n - 1) := by positivity
      calc α ^ n * 2 ^ 1 + 2 * ∑ u ∈ Icc 1 n, α ^ (n - u) * (2 : ℚ) ^ u
          ≤ 2 * α ^ n + 2 * (4 * α ^ (n - 1)) := by linarith
        _ = α ^ (n - 1) * (2 * α + 8) := by rw [hαn]; ring
        _ ≤ α ^ (n - 1) * (4 * α) := by nlinarith
        _ = 4 * α ^ n := by rw [hαn]; ring

end OMA.Batch27_PMinusOne

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R2.H1 := by
  classical
  intro p hp hp19 r
  set S := (Finset.range (p ^ r)).filter (fun q : ℕ => q.centralBinom.factorization p < q.factorization p)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hS0 : S = ∅ := by
      ext q; simp only [S, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      rintro ⟨hq, hlt⟩
      have hq0 : q = 0 := by simpa using hq
      subst hq0; simp at hlt
    rw [hS0, Finset.card_empty]; exact Nat.zero_le _
  have hsub : S ⊆ (Finset.Ico 1 r).biUnion (fun v =>
      (OMA.Batch27_PMinusOne.goodSet p (r - v) v).image (fun m => p ^ v * m)) := by
    intro q hq
    simp only [S, Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨hq_lt, hfac_lt⟩ := hq
    have hq0 : q ≠ 0 := by rintro rfl; simp at hfac_lt
    set v := q.factorization p
    have hv1 : 1 ≤ v := by omega
    have hdv : p ^ v ∣ q := Nat.ordProj_dvd q p
    have hvr : v < r := by
      have hpow_lt : p ^ v < p ^ r := lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hdv) hq_lt
      exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp hpow_lt
    obtain ⟨m, hm⟩ := hdv
    have hm_lt : m < p ^ (r - v) := by
      have : p ^ v * m < p ^ v * p ^ (r - v) := by
        rw [← pow_add, show v + (r - v) = r by omega, ← hm]; exact hq_lt
      exact Nat.lt_of_mul_lt_mul_left this
    have hbig1 := OMA.Batch27_PMinusOne.bigCnt_mul_pow_ge (p := p) (r := r) (v := v) (m := m) hp.pos (by omega)
    have hbig2 := OMA.Batch27_PMinusOne.big_digits_le_cb_fac hp (Nat.pos_of_ne_zero hq0) hq_lt
    rw [← hm] at hbig1
    change OMA.Batch27_PMinusOne.bigCnt p r q ≤ q.centralBinom.factorization p at hbig2
    refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_Ico.mpr ⟨hv1, hvr⟩, Finset.mem_image.mpr ⟨m, ?_, hm.symm⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt, by omega⟩
  have hcard : S.card ≤ ∑ v ∈ Finset.Ico 1 r, (OMA.Batch27_PMinusOne.goodSet p (r - v) v).card := by
    calc S.card
        ≤ ∑ v ∈ Finset.Ico 1 r, ((OMA.Batch27_PMinusOne.goodSet p (r - v) v).image (fun m => p ^ v * m)).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ v ∈ Finset.Ico 1 r, (OMA.Batch27_PMinusOne.goodSet p (r - v) v).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
  set A : ℕ := p + (p + 1) / 2
  set α : ℚ := (A : ℚ) / 2
  have hA_lo : 29 ≤ A := by omega
  have hA_hi : A ≤ 2 * (p - 1) := by omega
  have hα_lo : (4 : ℚ) ≤ α := by
    have : (29 : ℚ) ≤ (A : ℚ) := by exact_mod_cast hA_lo
    dsimp only [α]; linarith
  have hα_hi : α ≤ ((p - 1 : ℕ) : ℚ) := by
    have : (A : ℚ) ≤ 2 * ((p - 1 : ℕ) : ℚ) := by exact_mod_cast hA_hi
    dsimp only [α]; linarith
  have hQ : (S.card : ℚ) ≤ (2 * (p - 1) ^ r : ℕ) := by
    calc (S.card : ℚ)
        ≤ ∑ v ∈ Finset.Ico 1 r, ((OMA.Batch27_PMinusOne.goodSet p (r - v) v).card : ℚ) := by
          exact_mod_cast hcard
      _ ≤ ∑ v ∈ Finset.Ico 1 r, α ^ (r - v) * (2 : ℚ) ^ v := by
          apply Finset.sum_le_sum
          intro v _
          have hch := OMA.Batch27_PMinusOne.goodSet_chernoff p hp.two_le (r - v) v
          have hchQ : ((2 : ℚ) ^ (r - v)) * ((OMA.Batch27_PMinusOne.goodSet p (r - v) v).card : ℚ) ≤
              ((A : ℚ) ^ (r - v)) * (2 : ℚ) ^ v := by exact_mod_cast hch
          have h2pos : (0 : ℚ) < (2 : ℚ) ^ (r - v) := by positivity
          dsimp only [α]
          rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ h2pos]
          linarith
      _ ≤ ∑ v ∈ Finset.Icc 1 r, α ^ (r - v) * (2 : ℚ) ^ v := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro v hv; simp only [Finset.mem_Ico, Finset.mem_Icc] at hv ⊢; omega
          · intro _ _ _; positivity
      _ ≤ 4 * α ^ (r - 1) := OMA.Batch27_PMinusOne.sum_geom_bound α hα_lo r hr
      _ ≤ 4 * ((p - 1 : ℕ) : ℚ) ^ (r - 1) := by
          have : α ^ (r - 1) ≤ ((p - 1 : ℕ) : ℚ) ^ (r - 1) :=
            pow_le_pow_left₀ (by linarith) hα_hi (r - 1)
          linarith
      _ ≤ 2 * ((p - 1 : ℕ) : ℚ) ^ r := by
          have hr1 : ((p - 1 : ℕ) : ℚ) ^ r = ((p - 1 : ℕ) : ℚ) ^ (r - 1) * ((p - 1 : ℕ) : ℚ) := by
            conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
          have hp1 : (18 : ℚ) ≤ ((p - 1 : ℕ) : ℚ) := by
            have : 18 ≤ p - 1 := by omega
            exact_mod_cast this
          have hnn : (0 : ℚ) ≤ ((p - 1 : ℕ) : ℚ) ^ (r - 1) := by positivity
          rw [hr1]; nlinarith
      _ = ((2 * (p - 1) ^ r : ℕ) : ℚ) := by push_cast; ring
  exact_mod_cast hQ
