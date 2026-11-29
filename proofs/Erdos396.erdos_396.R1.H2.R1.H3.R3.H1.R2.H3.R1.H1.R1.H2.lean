import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2_H3_R1_H1_R1
import Mathlib

namespace OMA.Batch27_PowerDensity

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


private lemma goodSet_bound (p : ℕ) (hp : 2 ≤ p) :
    ∀ d r : ℕ, 3 ^ d * (goodSet p d r).card ≤ (2 * d + 1) ^ r * (2 * p) ^ d := by
  intro d
  induction d with
  | zero =>
    intro r
    have hcard : (goodSet p 0 r).card ≤ 1 := by
      have : (goodSet p 0 r).card ≤ (range (p ^ 0)).card := card_filter_le _ _
      simpa using this
    simpa using hcard
  | succ d ih =>
    intro r
    cases r with
    | zero =>
      have : goodSet p (d + 1) 0 = ∅ := by
        ext m; simp [goodSet]
      rw [this, card_empty, mul_zero]; exact Nat.zero_le _
    | succ r =>
      have ha : 3 * ((p + 1) / 2) ≤ 2 * p := by omega
      have hb : 3 * (p - (p + 1) / 2) ≤ 2 * (2 * p) := by omega
      have hrec := goodSet_rec p d r hp
      have h1 := ih (r + 1)
      have h2 := ih r
      calc 3 ^ (d + 1) * (goodSet p (d + 1) (r + 1)).card
          = 3 * (3 ^ d * (goodSet p (d + 1) (r + 1)).card) := by rw [pow_succ']; ring
        _ ≤ 3 * (3 ^ d * (((p + 1) / 2) * (goodSet p d (r + 1)).card +
            (p - (p + 1) / 2) * (goodSet p d r).card)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hrec)
        _ = (3 * ((p + 1) / 2)) * (3 ^ d * (goodSet p d (r + 1)).card) +
            (3 * (p - (p + 1) / 2)) * (3 ^ d * (goodSet p d r).card) := by ring
        _ ≤ (2 * p) * ((2 * d + 1) ^ (r + 1) * (2 * p) ^ d) +
            (2 * (2 * p)) * ((2 * d + 1) ^ r * (2 * p) ^ d) :=
            Nat.add_le_add (Nat.mul_le_mul ha h1) (Nat.mul_le_mul hb h2)
        _ = ((2 * d + 1) ^ r * (2 * d + 3)) * (2 * p) ^ (d + 1) := by
            rw [pow_succ, pow_succ]; ring
        _ ≤ ((2 * (d + 1) + 1) ^ r * (2 * (d + 1) + 1)) * (2 * p) ^ (d + 1) := by
            apply Nat.mul_le_mul_right
            have hle : 2 * d + 1 ≤ 2 * (d + 1) + 1 := by omega
            have hle2 : 2 * d + 3 = 2 * (d + 1) + 1 := by omega
            rw [hle2]
            exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle r)
        _ = (2 * (d + 1) + 1) ^ (r + 1) * (2 * p) ^ (d + 1) := by rw [pow_succ (2 * (d + 1) + 1) r]

private lemma exp_beats_poly (K L : ℕ) :
    ∃ D0 : ℕ, ∀ d : ℕ, D0 ≤ d → K * (2 * d + 1) ^ L * 2 ^ d ≤ 3 ^ d := by
  set S := 10 * (L + 1)
  have hstep : ∀ d : ℕ, S ≤ d → (2 * (d + 1) + 1) ^ L * 5 ≤ 6 * (2 * d + 1) ^ L := by
    intro d hd
    have hQ : ((((2 * (d + 1) + 1 : ℕ) : ℚ) / ((2 * d + 1 : ℕ) : ℚ)) ^ L) ≤ (6 / 5 : ℚ) := by
      have hpos : (0 : ℚ) < ((2 * d + 1 : ℕ) : ℚ) := by positivity
      have hbase : ((2 * (d + 1) + 1 : ℕ) : ℚ) / ((2 * d + 1 : ℕ) : ℚ) ≤
          1 + 1 / (10 * ((L : ℚ) + 1)) := by
        have hdQ : (10 : ℚ) * ((L : ℚ) + 1) ≤ (d : ℚ) := by exact_mod_cast hd
        have hden2 : (0 : ℚ) < 10 * ((L : ℚ) + 1) := by positivity
        rw [div_le_iff₀ hpos]
        have hpush1 : ((2 * (d + 1) + 1 : ℕ) : ℚ) = 2 * (d : ℚ) + 3 := by push_cast; ring
        have hpush2 : ((2 * d + 1 : ℕ) : ℚ) = 2 * (d : ℚ) + 1 := by push_cast; ring
        rw [hpush1, hpush2]
        have hmul : (2 : ℚ) ≤ (1 / (10 * ((L : ℚ) + 1))) * (2 * (d : ℚ) + 1) := by
          rw [one_div_mul_eq_div, le_div_iff₀ hden2]; linarith
        linarith
      have hpow : (((2 * (d + 1) + 1 : ℕ) : ℚ) / ((2 * d + 1 : ℕ) : ℚ)) ^ L ≤
          (1 + 1 / (10 * ((L : ℚ) + 1))) ^ L :=
        pow_le_pow_left₀ (by positivity) hbase L
      have hbern : ∀ m : ℕ, m ≤ L →
          (1 + 1 / (10 * ((L : ℚ) + 1))) ^ m ≤ 1 + 2 * (m : ℚ) * (1 / (10 * ((L : ℚ) + 1))) := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          have ihm := ih (Nat.le_of_succ_le hm)
          set x : ℚ := 1 / (10 * ((L : ℚ) + 1))
          have hx0 : 0 ≤ x := by positivity
          have hmL : (m : ℚ) ≤ (L : ℚ) := by exact_mod_cast (Nat.le_of_succ_le hm)
          have hden2 : (0 : ℚ) < 10 * ((L : ℚ) + 1) := by positivity
          have hmx : 2 * (m : ℚ) * x ≤ 1 := by
            dsimp only [x]; rw [mul_one_div, div_le_one hden2]; linarith
          have hsq : 2 * (m : ℚ) * x * x ≤ x := by nlinarith
          have hstep' : (1 + x) ^ (m + 1) ≤ (1 + 2 * (m : ℚ) * x) * (1 + x) := by
            rw [pow_succ]; exact mul_le_mul_of_nonneg_right ihm (by linarith)
          have hp : ((m + 1 : ℕ) : ℚ) = (m : ℚ) + 1 := by push_cast; ring
          rw [hp]; nlinarith
      have hbL := hbern L le_rfl
      have hfin : 1 + 2 * (L : ℚ) * (1 / (10 * ((L : ℚ) + 1))) ≤ 6 / 5 := by
        have hden2 : (0 : ℚ) < 10 * ((L : ℚ) + 1) := by positivity
        have : 2 * (L : ℚ) * (1 / (10 * ((L : ℚ) + 1))) ≤ 1 / 5 := by
          rw [mul_one_div, div_le_div_iff₀ hden2 (by norm_num : (0 : ℚ) < 5)]; linarith
        linarith
      linarith
    have hpos : (0 : ℚ) < ((2 * d + 1 : ℕ) : ℚ) ^ L := by positivity
    rw [div_pow, div_le_iff₀ hpos] at hQ
    have hQ2 : (((2 * (d + 1) + 1) ^ L * 5 : ℕ) : ℚ) ≤ ((6 * (2 * d + 1) ^ L : ℕ) : ℚ) := by
      push_cast at hQ ⊢; linarith
    exact_mod_cast hQ2
  have hdecay : ∀ t : ℕ, 5 ^ t * ((2 * (S + t) + 1) ^ L * 2 ^ (S + t)) * 3 ^ S ≤
      4 ^ t * ((2 * S + 1) ^ L * 2 ^ S) * 3 ^ (S + t) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hs := hstep (S + t) (by omega)
      calc 5 ^ (t + 1) * ((2 * (S + (t + 1)) + 1) ^ L * 2 ^ (S + (t + 1))) * 3 ^ S
          = 2 * (5 ^ t * ((2 * ((S + t) + 1) + 1) ^ L * 5) * 2 ^ (S + t) * 3 ^ S) := by
            rw [pow_succ, show S + (t + 1) = (S + t) + 1 by omega, pow_succ]; ring
        _ ≤ 2 * (5 ^ t * (6 * (2 * (S + t) + 1) ^ L) * 2 ^ (S + t) * 3 ^ S) := by
            apply Nat.mul_le_mul_left
            apply Nat.mul_le_mul_right
            apply Nat.mul_le_mul_right
            exact Nat.mul_le_mul_left _ hs
        _ = 12 * (5 ^ t * ((2 * (S + t) + 1) ^ L * 2 ^ (S + t)) * 3 ^ S) := by ring
        _ ≤ 12 * (4 ^ t * ((2 * S + 1) ^ L * 2 ^ S) * 3 ^ (S + t)) :=
            Nat.mul_le_mul_left _ ih
        _ = 4 ^ (t + 1) * ((2 * S + 1) ^ L * 2 ^ S) * 3 ^ (S + (t + 1)) := by
            rw [pow_succ, show S + (t + 1) = (S + t) + 1 by omega, pow_succ]; ring
  have hbern54 : ∀ t : ℕ, (4 + t) * 4 ^ t ≤ 4 * 5 ^ t := by
    intro t
    induction t with
    | zero => norm_num
    | succ t ih =>
      calc (4 + (t + 1)) * 4 ^ (t + 1)
          = 4 * ((4 + t) * 4 ^ t) + 4 * 4 ^ t := by rw [pow_succ]; ring
        _ ≤ 4 * (4 * 5 ^ t) + 4 * 5 ^ t :=
            Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) t))
        _ = 4 * 5 ^ (t + 1) := by rw [pow_succ]; ring
  set T0 := 4 * (K * (2 * S + 1) ^ L * 2 ^ S)
  refine ⟨S + T0, fun d hd => ?_⟩
  set t := d - S
  have hdt : d = S + t := by omega
  have ht : T0 ≤ t := by omega
  rw [hdt]
  have h1 := hdecay t
  have h2 := hbern54 t
  have hK4 : 4 * (K * ((2 * S + 1) ^ L * 2 ^ S)) * 4 ^ t ≤ 4 * 5 ^ t := by
    calc 4 * (K * ((2 * S + 1) ^ L * 2 ^ S)) * 4 ^ t
        = T0 * 4 ^ t := by dsimp only [T0]; ring
      _ ≤ (4 + t) * 4 ^ t := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 4 * 5 ^ t := h2
  have hK : K * ((2 * S + 1) ^ L * 2 ^ S) * 4 ^ t ≤ 5 ^ t :=
    Nat.le_of_mul_le_mul_left (by rw [← mul_assoc]; exact hK4) (by decide)
  have hpos : 0 < 5 ^ t * 3 ^ S := by positivity
  have hmul : (5 ^ t * 3 ^ S) * (K * (2 * (S + t) + 1) ^ L * 2 ^ (S + t)) ≤
      (5 ^ t * 3 ^ S) * 3 ^ (S + t) := by
    calc (5 ^ t * 3 ^ S) * (K * (2 * (S + t) + 1) ^ L * 2 ^ (S + t))
        = K * (5 ^ t * ((2 * (S + t) + 1) ^ L * 2 ^ (S + t)) * 3 ^ S) := by ring
      _ ≤ K * (4 ^ t * ((2 * S + 1) ^ L * 2 ^ S) * 3 ^ (S + t)) :=
          Nat.mul_le_mul_left _ h1
      _ = (K * ((2 * S + 1) ^ L * 2 ^ S) * 4 ^ t) * 3 ^ (S + t) := by ring
      _ ≤ 5 ^ t * 3 ^ (S + t) := Nat.mul_le_mul_right _ hK
      _ = (5 ^ t * 1) * 3 ^ (S + t) := by ring
      _ ≤ (5 ^ t * 3 ^ S) * 3 ^ (S + t) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.one_le_pow S 3 (by decide)))
  exact Nat.le_of_mul_le_mul_left hmul hpos

private lemma single_prime_bound (p C : ℕ) (hp : p.Prime) (hC : 0 < C) :
    ∃ M : ℕ, ∀ X ≥ M,
      C * ((range X).filter fun a =>
        2 ≤ (a + 1).factorization p ∧ (a + 1).centralBinom.factorization p < (a + 1).factorization p).card ≤ X := by
  set L := 2 * C
  obtain ⟨D0, hD0⟩ := exp_beats_poly (2 * C * p) L
  refine ⟨max 1 (p ^ D0), fun X hX => ?_⟩
  have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hX
  have hXD : p ^ D0 ≤ X := le_trans (le_max_right _ _) hX
  set S := (range X).filter fun a =>
    2 ≤ (a + 1).factorization p ∧ (a + 1).centralBinom.factorization p < (a + 1).factorization p
  set T1 := (range X).filter fun a => p ^ L ∣ a + 1
  set T2 := (range X).filter fun a => (a + 1).centralBinom.factorization p < L
  have hsub : S ⊆ T1 ∪ T2 := by
    intro a ha
    simp only [S, T1, T2, mem_union, mem_filter, mem_range] at ha ⊢
    by_cases hL : L ≤ (a + 1).factorization p
    · left
      exact ⟨ha.1, (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero a)).mpr hL⟩
    · right
      exact ⟨ha.1, by omega⟩
  have hT1 : 2 * C * T1.card ≤ X := by
    have hcard : T1.card ≤ X / p ^ L := by
      have hpL : 0 < p ^ L := pow_pos hp.pos L
      have hinj : T1.card ≤ (range (X / p ^ L)).card := by
        refine card_le_card_of_injOn (fun a => (a + 1) / p ^ L - 1) ?_ ?_
        · intro a ha
          simp only [T1, Finset.mem_coe, mem_filter, mem_range] at ha ⊢
          obtain ⟨k, hk⟩ := ha.2
          have hkpos : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
          have hkle : k ≤ X / p ^ L := (Nat.le_div_iff_mul_le hpL).mpr (by rw [mul_comm, ← hk]; omega)
          have hdiv : (a + 1) / p ^ L = k := by rw [hk, Nat.mul_div_cancel_left k hpL]
          rw [hdiv]; omega
        · intro a1 ha1 a2 ha2 heq
          dsimp only at heq
          simp only [T1, Finset.mem_coe, mem_filter, mem_range] at ha1 ha2
          obtain ⟨k1, hk1⟩ := ha1.2
          obtain ⟨k2, hk2⟩ := ha2.2
          have hk1p : 0 < k1 := Nat.pos_of_ne_zero (by rintro rfl; simp at hk1)
          have hk2p : 0 < k2 := Nat.pos_of_ne_zero (by rintro rfl; simp at hk2)
          have hd1 : (a1 + 1) / p ^ L = k1 := by rw [hk1, Nat.mul_div_cancel_left k1 hpL]
          have hd2 : (a2 + 1) / p ^ L = k2 := by rw [hk2, Nat.mul_div_cancel_left k2 hpL]
          rw [hd1, hd2] at heq
          have hk12 : k1 = k2 := by omega
          rw [hk12] at hk1; omega
      simpa using hinj
    have h2CL : 2 * C ≤ p ^ L := by
      have h1 : L < 2 ^ L := Nat.lt_two_pow_self
      have h2 : 2 ^ L ≤ p ^ L := Nat.pow_le_pow_left hp.two_le L
      omega
    calc 2 * C * T1.card ≤ p ^ L * (X / p ^ L) := Nat.mul_le_mul h2CL hcard
      _ ≤ X := Nat.mul_div_le X (p ^ L)
  have hT2 : 2 * C * T2.card ≤ X := by
    set d := Nat.log p X + 1
    have hX_lt : X < p ^ d := Nat.lt_pow_succ_log_self hp.one_lt X
    have hpd_le : p ^ d ≤ p * X := by
      have h1 : p ^ Nat.log p X ≤ X := Nat.pow_log_le_self p (by omega)
      calc p ^ d = p ^ Nat.log p X * p := pow_succ p (Nat.log p X)
        _ ≤ X * p := Nat.mul_le_mul_right p h1
        _ = p * X := mul_comm X p
    have hd_ge : D0 ≤ d := by
      have : D0 ≤ Nat.log p X := Nat.le_log_of_pow_le hp.one_lt hXD
      omega
    have hT2_card : T2.card ≤ (goodSet p d L).card := by
      refine card_le_card_of_injOn (fun a => a + 1) ?_ (fun _ _ _ _ h => by dsimp only at h; omega)
      intro a ha
      simp only [T2, goodSet, Finset.mem_coe, mem_filter, mem_range] at ha ⊢
      refine ⟨by omega, ?_⟩
      have hbig := big_digits_le_cb_fac hp (Nat.succ_pos a) (show a + 1 < p ^ d by omega)
      change bigCnt p d (a + 1) ≤ (a + 1).centralBinom.factorization p at hbig
      omega
    have hgb := goodSet_bound p hp.two_le d L
    have hexp := hD0 d hd_ge
    have h3pos : 0 < 3 ^ d := by positivity
    have hmul : 3 ^ d * (2 * C * T2.card) ≤ 3 ^ d * X := by
      calc 3 ^ d * (2 * C * T2.card)
          = 2 * C * (3 ^ d * T2.card) := by ring
        _ ≤ 2 * C * (3 ^ d * (goodSet p d L).card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hT2_card)
        _ ≤ 2 * C * ((2 * d + 1) ^ L * (2 * p) ^ d) := Nat.mul_le_mul_left _ hgb
        _ = (2 * C * (2 * d + 1) ^ L * 2 ^ d) * p ^ d := by rw [mul_pow]; ring
        _ ≤ (2 * C * (2 * d + 1) ^ L * 2 ^ d) * (p * X) := Nat.mul_le_mul_left _ hpd_le
        _ = ((2 * C * p) * (2 * d + 1) ^ L * 2 ^ d) * X := by ring
        _ ≤ 3 ^ d * X := Nat.mul_le_mul_right X hexp
    exact Nat.le_of_mul_le_mul_left hmul h3pos
  have hScard : S.card ≤ T1.card + T2.card := (card_le_card hsub).trans (card_union_le _ _)
  nlinarith [hT1, hT2, hScard]

end OMA.Batch27_PowerDensity

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2_H3_R1_H1_R1.H2 := by
  classical
  intro B D
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · exact ⟨0, fun X _ => by simp⟩
  set P := (Finset.Icc 2 B).filter Nat.Prime
  set C := D * (B + 1)
  have hC : 0 < C := by positivity
  let Mf : ℕ → ℕ := fun p =>
    if hp : p.Prime then Classical.choose (OMA.Batch27_PowerDensity.single_prime_bound p C hp hC) else 0
  have hMf : ∀ p : ℕ, (hp : p.Prime) → ∀ X ≥ Mf p,
      C * ((Finset.range X).filter fun a =>
        2 ≤ (a + 1).factorization p ∧ (a + 1).centralBinom.factorization p < (a + 1).factorization p).card ≤ X := by
    intro p hp X hX
    have hspec := Classical.choose_spec (OMA.Batch27_PowerDensity.single_prime_bound p C hp hC)
    dsimp only [Mf] at hX
    rw [dif_pos hp] at hX
    exact hspec X hX
  refine ⟨P.sup Mf, fun X hX => ?_⟩
  set S := (Finset.range X).filter fun a =>
    ∃ p ≤ B, 2 ≤ (a + 1).factorization p ∧ (a + 1).centralBinom.factorization p < (a + 1).factorization p
  have hsub : S ⊆ P.biUnion fun p => (Finset.range X).filter fun a =>
      2 ≤ (a + 1).factorization p ∧ (a + 1).centralBinom.factorization p < (a + 1).factorization p := by
    intro a ha
    simp only [S, Finset.mem_filter, Finset.mem_range] at ha
    obtain ⟨haX, p, hpB, h2, hlt⟩ := ha
    have hp : p.Prime := by
      by_contra hnp
      have := Nat.factorization_eq_zero_of_not_prime (a + 1) hnp
      omega
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hpB⟩, hp⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr haX, h2, hlt⟩⟩
  have hScard : S.card ≤ ∑ p ∈ P, ((Finset.range X).filter fun a =>
      2 ≤ (a + 1).factorization p ∧ (a + 1).centralBinom.factorization p < (a + 1).factorization p).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hPcard : P.card ≤ B + 1 := by
    calc P.card ≤ (Finset.Icc 2 B).card := Finset.card_filter_le _ _
      _ ≤ B + 1 := by rw [Nat.card_Icc]; omega
  have hmul : (B + 1) * (D * S.card) ≤ (B + 1) * X := by
    calc (B + 1) * (D * S.card)
        = C * S.card := by dsimp only [C]; ring
      _ ≤ C * ∑ p ∈ P, ((Finset.range X).filter fun a =>
            2 ≤ (a + 1).factorization p ∧ (a + 1).centralBinom.factorization p < (a + 1).factorization p).card :=
          Nat.mul_le_mul_left C hScard
      _ = ∑ p ∈ P, C * ((Finset.range X).filter fun a =>
            2 ≤ (a + 1).factorization p ∧ (a + 1).centralBinom.factorization p < (a + 1).factorization p).card :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ _p ∈ P, X := by
          apply Finset.sum_le_sum
          intro p hpP
          have hp : p.Prime := (Finset.mem_filter.mp hpP).2
          exact hMf p hp X (le_trans (Finset.le_sup (f := Mf) hpP) hX)
      _ = P.card * X := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (B + 1) * X := Nat.mul_le_mul_right X hPcard
  exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos B)
