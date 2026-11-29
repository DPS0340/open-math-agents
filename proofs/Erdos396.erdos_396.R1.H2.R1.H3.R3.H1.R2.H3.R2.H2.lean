import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2_H3_R2

/-!
Proof of `Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R2.H3.R2.H2` (single-index small-prime
carry failure estimate, `ℓ = 1` case of Ford–Konyagin Proposition 1):
1. Large prime powers `p ^ s ∣ t` (`2 ^ s ≥ 16 * D`): bounded via telescoping
   `∑_{n ≥ 2} 1 / n ^ s ≤ 4 / 2 ^ s`.
2. Small prime powers `1 ≤ e < s` with `Nat.log p (2 * X) = k ≥ r + 1`:
   - Exponential moment `∑_{x < p^m} (1/4)^(BigDigits(x)) = (q_p + (1/4) * b_p)^m ≤ ((3/4)*p)^m`
     gives `N_p(m, s-1) ≤ 4^s * (3/4)^m * p^m` via Markov's inequality.
   - Dyadic Chebyshev bound `∏_{2^j < p ≤ 2^(j+1)} p ∣ (2^j).centralBinom ≤ 2^(2*2^j)` gives
     `∑_{Nat.log 2 p = j} 1 / p ≤ 2 / j`, hence `∑_{Nat.log p (2*X) = k} 1 / p ≤ 12 * k`.
   - Summing `k * (3/4)^(k-s)` over `k ≥ r + 1` via Bernoulli `k ≤ 6 * (7/6)^k` and
     geometric series `∑ (7/8)^i ≤ 8` makes the density `≤ 1 / (4 * D)`.
-/

namespace OMA.Proof_Erdos396_Up79734_H2

open Finset
open scoped Classical

private lemma card_filter_dvd_le (X d : ℕ) (hd : 0 < d) :
    ((range X).filter (fun b => d ∣ b + 1)).card ≤ X / d := by
  have hinj : Set.InjOn (fun b => (b + 1) / d - 1)
      (((range X).filter (fun b => d ∣ b + 1) : Finset ℕ) : Set ℕ) := by
    intro b₁ hb₁ b₂ hb₂ heq
    dsimp only at heq
    have h1 := mem_filter.mp hb₁
    have h2 := mem_filter.mp hb₂
    have hq1 : 1 ≤ (b₁ + 1) / d := Nat.div_pos (Nat.le_of_dvd (by omega) h1.2) hd
    have hq2 : 1 ≤ (b₂ + 1) / d := Nat.div_pos (Nat.le_of_dvd (by omega) h2.2) hd
    have hdiv : (b₁ + 1) / d = (b₂ + 1) / d := by omega
    have hm1 := Nat.mul_div_cancel' h1.2
    have hm2 := Nat.mul_div_cancel' h2.2
    rw [hdiv] at hm1
    omega
  have hmaps : Set.MapsTo (fun b => (b + 1) / d - 1)
      (((range X).filter (fun b => d ∣ b + 1) : Finset ℕ) : Set ℕ)
      ((range (X / d) : Finset ℕ) : Set ℕ) := by
    intro b hb
    dsimp only
    have h := mem_filter.mp hb
    have hbX : b + 1 ≤ X := Nat.succ_le_of_lt (mem_range.mp h.1)
    have hq1 : 1 ≤ (b + 1) / d := Nat.div_pos (Nat.le_of_dvd (by omega) h.2) hd
    have hqX : (b + 1) / d ≤ X / d := Nat.div_le_div_right hbX
    exact mem_range.mpr (by omega)
  simpa using card_le_card_of_injOn (fun b => (b + 1) / d - 1) hmaps hinj

private lemma sum_inv_pow_le (X s : ℕ) (hs : 2 ≤ s) :
    ∑ n ∈ Ico 2 (X + 1), (1 : ℚ) / (n : ℚ) ^ s ≤ 4 / (2 : ℚ) ^ s := by
  have hterm : ∀ n ∈ Ico 2 (X + 1),
      (1 : ℚ) / (n : ℚ) ^ s ≤ (4 / (2 : ℚ) ^ s) * (1 / ((n : ℚ) - 1) - 1 / (n : ℚ)) := by
    intro n hn
    have hn2 : 2 ≤ n := (mem_Ico.mp hn).1
    have hnQ : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn2
    have hsub : 1 / ((n : ℚ) - 1) - 1 / (n : ℚ) = 1 / ((n : ℚ) * ((n : ℚ) - 1)) := by
      field_simp [show (n : ℚ) - 1 ≠ 0 by linarith, show (n : ℚ) ≠ 0 by linarith]
      ring
    rw [hsub]
    have hpow_ge : (2 : ℚ) ^ (s - 2) * ((n : ℚ) * ((n : ℚ) - 1)) ≤ (n : ℚ) ^ s := by
      have hsplit : (n : ℚ) ^ s = (n : ℚ) ^ (s - 2) * (n : ℚ) ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel hs]
      rw [hsplit]
      have h1 : (2 : ℚ) ^ (s - 2) ≤ (n : ℚ) ^ (s - 2) :=
        pow_le_pow_left₀ (by norm_num) hnQ (s - 2)
      have h2 : (n : ℚ) * ((n : ℚ) - 1) ≤ (n : ℚ) ^ 2 := by nlinarith
      exact mul_le_mul h1 h2 (by nlinarith) (by positivity)
    have hpow2 : (2 : ℚ) ^ s = 4 * (2 : ℚ) ^ (s - 2) := by
      have : s = (s - 2) + 2 := (Nat.sub_add_cancel hs).symm
      conv_lhs => rw [this, pow_add]
      norm_num; ring
    rw [hpow2]
    have h4 : (4 : ℚ) / (4 * (2 : ℚ) ^ (s - 2)) * (1 / ((n : ℚ) * ((n : ℚ) - 1))) =
        1 / ((2 : ℚ) ^ (s - 2) * ((n : ℚ) * ((n : ℚ) - 1))) := by
      field_simp [show (2 : ℚ) ^ (s - 2) ≠ 0 by positivity,
        show (n : ℚ) ≠ 0 by linarith, show (n : ℚ) - 1 ≠ 0 by linarith]
    rw [h4]
    have hden_pos : (0 : ℚ) < (2 : ℚ) ^ (s - 2) * ((n : ℚ) * ((n : ℚ) - 1)) := by
      have h1 : (0 : ℚ) < (2 : ℚ) ^ (s - 2) := by positivity
      have h2 : (0 : ℚ) < (n : ℚ) * ((n : ℚ) - 1) := by nlinarith
      exact mul_pos h1 h2
    exact one_div_le_one_div_of_le hden_pos hpow_ge
  have hsum1 : ∑ n ∈ Ico 2 (X + 1), (1 : ℚ) / (n : ℚ) ^ s ≤
      (4 / (2 : ℚ) ^ s) * ∑ n ∈ Ico 2 (X + 1), (1 / ((n : ℚ) - 1) - 1 / (n : ℚ)) := by
    rw [mul_sum]
    exact sum_le_sum hterm
  have htele : ∑ n ∈ Ico 2 (X + 1), (1 / ((n : ℚ) - 1) - 1 / (n : ℚ)) ≤ 1 := by
    have haux : ∀ m : ℕ, ∑ n ∈ Ico 2 (m + 2), (1 / ((n : ℚ) - 1) - 1 / (n : ℚ)) = 1 - 1 / ((m : ℚ) + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show m + 1 + 2 = (m + 2) + 1 by omega, sum_Ico_succ_top (by omega), ih]
        push_cast
        ring
    cases X with
    | zero => simp
    | succ X' =>
      rw [haux X']
      have : (0 : ℚ) ≤ 1 / ((X' : ℚ) + 1) := by positivity
      linarith
  calc ∑ n ∈ Ico 2 (X + 1), (1 : ℚ) / (n : ℚ) ^ s
      ≤ (4 / (2 : ℚ) ^ s) * ∑ n ∈ Ico 2 (X + 1), (1 / ((n : ℚ) - 1) - 1 / (n : ℚ)) := hsum1
    _ ≤ (4 / (2 : ℚ) ^ s) * 1 := mul_le_mul_of_nonneg_left htele (by positivity)
    _ = 4 / (2 : ℚ) ^ s := mul_one _

private def bigDigits (p m x : ℕ) : ℕ :=
  ((range m).filter (fun j => (p + 1) / 2 ≤ (x / p ^ j) % p)).card

private lemma bigDigits_mod (p m u : ℕ) (_hp : 2 ≤ p) :
    bigDigits p m (u % p ^ m) = bigDigits p m u := by
  dsimp only [bigDigits]
  congr 1
  apply filter_congr
  intro j hj
  have hjm : j < m := mem_range.mp hj
  have hpow : p ^ m = p ^ (j + 1) * p ^ (m - (j + 1)) := by
    rw [← pow_add, Nat.add_sub_cancel' hjm]
  have hdvd : p ^ (j + 1) ∣ p ^ m := ⟨p ^ (m - (j + 1)), hpow⟩
  have hmod1 : (u % p ^ m) % p ^ (j + 1) = u % p ^ (j + 1) := Nat.mod_mod_of_dvd u hdvd
  have hdig : ∀ x : ℕ, (x / p ^ j) % p = (x % p ^ (j + 1)) / p ^ j := by
    intro x
    rw [pow_succ, Nat.mod_mul_right_div_self]
  rw [hdig (u % p ^ m), hdig u, hmod1]

private lemma sum_quarter_pow_bigDigits (p m : ℕ) (hp : 2 ≤ p) :
    ∑ x ∈ range (p ^ m), ((1 : ℚ) / 4) ^ bigDigits p m x =
      ((((p + 1) / 2 : ℕ) : ℚ) + (1 / 4 : ℚ) * ((p - (p + 1) / 2 : ℕ) : ℚ)) ^ m := by
  induction m with
  | zero => simp [bigDigits]
  | succ m ih =>
    have hsplit : ∑ x ∈ range (p ^ (m + 1)), ((1 : ℚ) / 4) ^ bigDigits p (m + 1) x =
        ∑ d ∈ range p, ∑ y ∈ range (p ^ m), ((1 : ℚ) / 4) ^ bigDigits p (m + 1) (d + p * y) := by
      rw [← sum_product']
      symm
      refine sum_bij (fun (dy : ℕ × ℕ) _ => dy.1 + p * dy.2) ?_ ?_ ?_ ?_
      · intro ⟨d, y⟩ hdy
        dsimp only
        rcases mem_product.mp hdy with ⟨hd, hy⟩
        rw [mem_range] at hd hy ⊢
        rw [pow_succ']
        have : p * y + p ≤ p * p ^ m := by
          have : y + 1 ≤ p ^ m := hy
          nlinarith
        omega
      · intro ⟨d₁, y₁⟩ h1 ⟨d₂, y₂⟩ h2 heq
        dsimp only at heq
        rcases mem_product.mp h1 with ⟨hd1, _⟩
        rcases mem_product.mp h2 with ⟨hd2, _⟩
        rw [mem_range] at hd1 hd2
        have hd : d₁ = d₂ := by
          have h1' : (d₁ + p * y₁) % p = d₁ := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd1]
          have h2' : (d₂ + p * y₂) % p = d₂ := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd2]
          rw [heq] at h1'; omega
        have hy : y₁ = y₂ := by
          have hp0 : 0 < p := by omega
          nlinarith
        exact Prod.ext hd hy
      · intro x hx
        rw [mem_range] at hx
        refine ⟨(x % p, x / p), mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt x (by omega)),
          mem_range.mpr ?_⟩, ?_⟩
        · rw [Nat.div_lt_iff_lt_mul (by omega)]
          rw [pow_succ'] at hx
          linarith
        · exact Nat.mod_add_div x p
      · intro ⟨d, y⟩ _
        rfl
    have hbd_step : ∀ d < p, ∀ y,
        bigDigits p (m + 1) (d + p * y) =
          (if (p + 1) / 2 ≤ d then 1 else 0) + bigDigits p m y := by
      intro d hd y
      dsimp only [bigDigits]
      have h0 : ((d + p * y) / p ^ 0) % p = d := by
        simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
      have hsucc : ∀ j : ℕ, ((d + p * y) / p ^ (j + 1)) % p = (y / p ^ j) % p := by
        intro j
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        have hdiv : (d + p * y) / p = y := by
          rw [Nat.add_mul_div_left _ _ (by omega : 0 < p), Nat.div_eq_of_lt hd, zero_add]
        rw [hdiv]
      have hset : (range (m + 1)).filter (fun j => (p + 1) / 2 ≤ ((d + p * y) / p ^ j) % p) =
          (if (p + 1) / 2 ≤ d then {0} else ∅) ∪
            ((range m).filter (fun j => (p + 1) / 2 ≤ (y / p ^ j) % p)).image (· + 1) := by
        ext j
        cases j with
        | zero =>
          simp only [mem_filter, mem_range, mem_union, mem_image, Nat.zero_lt_succ, true_and,
            h0, Nat.succ_ne_zero, and_false, exists_false, or_false]
          split_ifs with h <;> simp [h]
        | succ j =>
          simp only [mem_filter, mem_range, mem_union, mem_image, Nat.succ_lt_succ_iff,
            hsucc j, Nat.succ.injEq, exists_eq_right]
          split_ifs <;> simp
      rw [hset]
      have hdisj : Disjoint (if (p + 1) / 2 ≤ d then ({0} : Finset ℕ) else ∅)
          (((range m).filter (fun j => (p + 1) / 2 ≤ (y / p ^ j) % p)).image (· + 1)) := by
        rw [disjoint_left]
        intro a ha hb
        obtain ⟨b, _, rfl⟩ := mem_image.mp hb
        split_ifs at ha <;> simp at ha
      rw [card_union_of_disjoint hdisj,
        card_image_of_injective _ (fun _ _ h => Nat.succ.inj h)]
      split_ifs <;> simp
    rw [hsplit]
    have hinner : ∀ d ∈ range p,
        ∑ y ∈ range (p ^ m), ((1 : ℚ) / 4) ^ bigDigits p (m + 1) (d + p * y) =
          ((1 : ℚ) / 4) ^ (if (p + 1) / 2 ≤ d then 1 else 0) *
            ∑ y ∈ range (p ^ m), ((1 : ℚ) / 4) ^ bigDigits p m y := by
      intro d hd
      rw [mul_sum]
      apply sum_congr rfl; intro y _
      rw [hbd_step d (mem_range.mp hd) y, pow_add]
    rw [sum_congr rfl hinner, ← sum_mul, ih, pow_succ']
    congr 1
    have hq_le : (p + 1) / 2 ≤ p := by omega
    have hpart : range p = range ((p + 1) / 2) ∪ Ico ((p + 1) / 2) p := by
      ext d; simp only [mem_range, mem_union, mem_Ico]; omega
    have hdisj : Disjoint (range ((p + 1) / 2)) (Ico ((p + 1) / 2) p) := by
      rw [disjoint_left]; intro d h1 h2
      rw [mem_range] at h1; rw [mem_Ico] at h2; omega
    rw [hpart, sum_union hdisj]
    have hs1 : ∑ d ∈ range ((p + 1) / 2), ((1 : ℚ) / 4) ^ (if (p + 1) / 2 ≤ d then 1 else 0) =
        (((p + 1) / 2 : ℕ) : ℚ) := by
      have : ∀ d ∈ range ((p + 1) / 2), ((1 : ℚ) / 4) ^ (if (p + 1) / 2 ≤ d then 1 else 0) = 1 := by
        intro d hd; rw [if_neg (by have := mem_range.mp hd; omega)]; simp
      rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul, mul_one]
    have hs2 : ∑ d ∈ Ico ((p + 1) / 2) p, ((1 : ℚ) / 4) ^ (if (p + 1) / 2 ≤ d then 1 else 0) =
        (1 / 4 : ℚ) * ((p - (p + 1) / 2 : ℕ) : ℚ) := by
      have : ∀ d ∈ Ico ((p + 1) / 2) p, ((1 : ℚ) / 4) ^ (if (p + 1) / 2 ≤ d then 1 else 0) = 1 / 4 := by
        intro d hd; rw [if_pos (mem_Ico.mp hd).1]; simp
      rw [sum_congr rfl this, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm]
    rw [hs1, hs2]

private lemma card_bigDigits_lt_le (p m s : ℕ) (hp : 2 ≤ p) :
    (((range (p ^ m)).filter (fun x => bigDigits p m x < s)).card : ℚ) ≤
      (4 : ℚ) ^ s * ((3 : ℚ) / 4) ^ m * (p : ℚ) ^ m := by
  let S := (range (p ^ m)).filter (fun x => bigDigits p m x < s)
  have hmarkov : ((1 : ℚ) / 4) ^ s * (S.card : ℚ) ≤
      ∑ x ∈ range (p ^ m), ((1 : ℚ) / 4) ^ bigDigits p m x := by
    calc ((1 : ℚ) / 4) ^ s * (S.card : ℚ)
        = ∑ _x ∈ S, ((1 : ℚ) / 4) ^ s := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ S, ((1 : ℚ) / 4) ^ bigDigits p m x := by
          apply sum_le_sum; intro x hx
          have hlt : bigDigits p m x ≤ s := le_of_lt (mem_filter.mp hx).2
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
      _ ≤ ∑ x ∈ range (p ^ m), ((1 : ℚ) / 4) ^ bigDigits p m x :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  rw [sum_quarter_pow_bigDigits p m hp] at hmarkov
  have hbase : ((((p + 1) / 2 : ℕ) : ℚ) + (1 / 4 : ℚ) * ((p - (p + 1) / 2 : ℕ) : ℚ)) ≤
      (3 / 4 : ℚ) * (p : ℚ) := by
    have hnat : 3 * ((p + 1) / 2) + p ≤ 3 * p := by omega
    have hq_le : (p + 1) / 2 ≤ p := by omega
    have hqQ : (3 : ℚ) * (((p + 1) / 2 : ℕ) : ℚ) + (p : ℚ) ≤ 3 * (p : ℚ) := by exact_mod_cast hnat
    rw [Nat.cast_sub hq_le]
    linarith
  have hpow : ((((p + 1) / 2 : ℕ) : ℚ) + (1 / 4 : ℚ) * ((p - (p + 1) / 2 : ℕ) : ℚ)) ^ m ≤
      ((3 / 4 : ℚ) * (p : ℚ)) ^ m :=
    pow_le_pow_left₀ (by positivity) hbase m
  have hcomb : ((1 : ℚ) / 4) ^ s * (S.card : ℚ) ≤ ((3 : ℚ) / 4) ^ m * (p : ℚ) ^ m := by
    rw [← mul_pow]; exact hmarkov.trans hpow
  have hmul : (4 : ℚ) ^ s * (((1 : ℚ) / 4) ^ s * (S.card : ℚ)) ≤
      (4 : ℚ) ^ s * (((3 : ℚ) / 4) ^ m * (p : ℚ) ^ m) :=
    mul_le_mul_of_nonneg_left hcomb (by positivity)
  have hcancel : (4 : ℚ) ^ s * ((1 : ℚ) / 4) ^ s = 1 := by
    rw [← mul_pow]; norm_num
  have h1 : (S.card : ℚ) = (4 : ℚ) ^ s * (((1 : ℚ) / 4) ^ s * (S.card : ℚ)) := by
    rw [← mul_assoc, hcancel, one_mul]
  linarith

private lemma bigDigits_le_factorization_centralBinom (p t e m k : ℕ) (hp : p.Prime)
    (he : t.factorization p = e) (ht_pos : 0 < t)
    (hlog_bound : 2 * t < p ^ (k + 1)) (hem : e + m ≤ k) :
    bigDigits p m (t / p ^ e) ≤ t.centralBinom.factorization p := by
  have hdvd : p ^ e ∣ t := he ▸ (hp.pow_dvd_iff_le_factorization ht_pos.ne').mpr le_rfl
  let u := t / p ^ e
  have htu : p ^ e * u = t := Nat.mul_div_cancel' hdvd
  have hlog : Nat.log p (t + t) < k + 1 :=
    Nat.log_lt_of_lt_pow' (by omega) (by omega)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog]
  dsimp only [bigDigits]
  refine card_le_card_of_injOn (fun j => e + j + 1) ?_ (fun _ _ _ _ h => by dsimp only at h; omega)
  intro j hj
  dsimp only
  rcases mem_filter.mp hj with ⟨hjm, hdig⟩
  rw [mem_range] at hjm
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
  have hshift : p ^ (e + (j + 1)) ≤ t % p ^ (e + (j + 1)) + t % p ^ (e + (j + 1)) ↔
      p ^ (j + 1) ≤ 2 * (u % p ^ (j + 1)) := by
    rw [pow_add, ← htu, Nat.mul_mod_mul_left, ← Nat.mul_add,
      Nat.mul_le_mul_left_iff (Nat.pow_pos hp.pos), two_mul]
  rw [show e + j + 1 = e + (j + 1) by omega, hshift]
  have hdecomp : u % p ^ (j + 1) = u % p ^ j + p ^ j * ((u / p ^ j) % p) := by
    have h1 := Nat.mod_add_div (u % p ^ (j + 1)) (p ^ j)
    rw [pow_succ, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ← pow_succ] at h1
    exact h1.symm
  have hge : p ^ j * ((p + 1) / 2) ≤ u % p ^ (j + 1) := by
    rw [hdecomp]
    have h1 : p ^ j * ((p + 1) / 2) ≤ p ^ j * ((u / p ^ j) % p) := Nat.mul_le_mul_left _ hdig
    exact le_trans h1 (Nat.le_add_left _ _)
  have h2p : p ≤ 2 * ((p + 1) / 2) := by omega
  calc p ^ (j + 1) = p ^ j * p := by rw [pow_succ]
    _ ≤ p ^ j * (2 * ((p + 1) / 2)) := Nat.mul_le_mul_left _ h2p
    _ = 2 * (p ^ j * ((p + 1) / 2)) := by ring
    _ ≤ 2 * (u % p ^ (j + 1)) := Nat.mul_le_mul_left 2 hge

private lemma card_fixed_p_e_le (X p e k s : ℕ) (hp : p.Prime)
    (he1 : 1 ≤ e) (hes : e < s) (hk : s + 1 ≤ k) (hpk : p ^ k ≤ 2 * X) (hpk_lt : 2 * X < p ^ (k + 1)) :
    (((range X).filter (fun b =>
      (b + 1).factorization p = e ∧ (b + 1).centralBinom.factorization p < e)).card : ℚ) ≤
      2 * ((X : ℚ) / (p : ℚ) ^ e) * (4 : ℚ) ^ s * ((3 : ℚ) / 4) ^ (k - s) := by
  let m := k - 1 - e
  have hm_ge : k - s ≤ m := by dsimp only [m]; omega
  have hem_eq : e + m = k - 1 := by dsimp only [m]; omega
  have hp2 : 2 ≤ p := hp.two_le
  have hpk1_le : p ^ (k - 1) ≤ X := by
    have h1 : p * p ^ (k - 1) = p ^ k := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
    have h2 : 2 * p ^ (k - 1) ≤ p * p ^ (k - 1) := Nat.mul_le_mul_right _ hp2
    omega
  have hpm_pos : 0 < p ^ m := Nat.pow_pos hp.pos
  have hpe_pos : 0 < p ^ e := Nat.pow_pos hp.pos
  have hpem_eq : p ^ e * p ^ m = p ^ (k - 1) := by rw [← pow_add, hem_eq]
  have hX_ge : p ^ (e + m) ≤ X := by rwa [hem_eq]
  let Q := X / p ^ (e + m) + 1
  let R := (range (p ^ m)).filter (fun x => bigDigits p m x < s)
  let S := (range X).filter (fun b =>
    (b + 1).factorization p = e ∧ (b + 1).centralBinom.factorization p < e)
  have hcard_le : S.card ≤ Q * R.card := by
    have h1 : S.card ≤ ((range Q) ×ˢ R).card := by
      refine card_le_card_of_injOn (fun b => (((b + 1) / p ^ e) / p ^ m, ((b + 1) / p ^ e) % p ^ m)) ?_ ?_
      · intro b hb
        rcases mem_filter.mp hb with ⟨hbX, hfac, hcb⟩
        have hb_lt : b < X := mem_range.mp hbX
        have ht_pos : 0 < b + 1 := by omega
        have h2t_lt : 2 * (b + 1) < p ^ (k + 1) := by omega
        have hbd := bigDigits_le_factorization_centralBinom p (b + 1) e m k hp hfac ht_pos h2t_lt (by omega)
        have hq_lt : ((b + 1) / p ^ e) / p ^ m < Q := by
          rw [Nat.div_div_eq_div_mul, ← pow_add]
          have hle : (b + 1) / p ^ (e + m) ≤ X / p ^ (e + m) := Nat.div_le_div_right (by omega)
          dsimp only [Q]; omega
        have hrem_mem : ((b + 1) / p ^ e) % p ^ m ∈ R := by
          refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hpm_pos), ?_⟩
          rw [bigDigits_mod p m ((b + 1) / p ^ e) hp2]
          omega
        exact mem_product.mpr ⟨mem_range.mpr hq_lt, hrem_mem⟩
      · intro b₁ hb₁ b₂ hb₂ heq
        dsimp only at heq
        have hq : ((b₁ + 1) / p ^ e) / p ^ m = ((b₂ + 1) / p ^ e) / p ^ m := (Prod.mk.inj heq).1
        have hr : ((b₁ + 1) / p ^ e) % p ^ m = ((b₂ + 1) / p ^ e) % p ^ m := (Prod.mk.inj heq).2
        have hu : (b₁ + 1) / p ^ e = (b₂ + 1) / p ^ e := by
          have h1 := Nat.div_add_mod ((b₁ + 1) / p ^ e) (p ^ m)
          have h2 := Nat.div_add_mod ((b₂ + 1) / p ^ e) (p ^ m)
          rw [hq, hr] at h1; omega
        have hd1 : p ^ e ∣ b₁ + 1 := (mem_filter.mp hb₁).2.1 ▸
          (hp.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
        have hd2 : p ^ e ∣ b₂ + 1 := (mem_filter.mp hb₂).2.1 ▸
          (hp.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
        have hm1 := Nat.mul_div_cancel' hd1
        have hm2 := Nat.mul_div_cancel' hd2
        rw [hu] at hm1; omega
    simpa [card_product, card_range] using h1
  have hQ_le : (Q : ℚ) ≤ 2 * (X : ℚ) / ((p : ℚ) ^ e * (p : ℚ) ^ m) := by
    have hdiv_pos : 1 ≤ X / p ^ (e + m) := Nat.div_pos hX_ge (Nat.pow_pos hp.pos)
    have hQnat : Q ≤ 2 * (X / p ^ (e + m)) := by dsimp only [Q]; omega
    have hmul_le : (X / p ^ (e + m)) * p ^ (e + m) ≤ X := Nat.div_mul_le_self X _
    have hQmul : (Q : ℚ) * ((p : ℚ) ^ e * (p : ℚ) ^ m) ≤ 2 * (X : ℚ) := by
      have h1 : Q * p ^ (e + m) ≤ 2 * X := by
        calc Q * p ^ (e + m) ≤ (2 * (X / p ^ (e + m))) * p ^ (e + m) := Nat.mul_le_mul_right _ hQnat
          _ = 2 * ((X / p ^ (e + m)) * p ^ (e + m)) := by ring
          _ ≤ 2 * X := Nat.mul_le_mul_left 2 hmul_le
      have h1Q : ((Q * p ^ (e + m) : ℕ) : ℚ) ≤ ((2 * X : ℕ) : ℚ) := by exact_mod_cast h1
      push_cast at h1Q
      rwa [pow_add] at h1Q
    rw [le_div_iff₀ (by positivity)]
    exact hQmul
  have hR_le : (R.card : ℚ) ≤ (4 : ℚ) ^ s * ((3 : ℚ) / 4) ^ m * (p : ℚ) ^ m :=
    card_bigDigits_lt_le p m s hp2
  have hS_Q : (S.card : ℚ) ≤ (Q : ℚ) * (R.card : ℚ) := by exact_mod_cast hcard_le
  have hpow_mono : ((3 : ℚ) / 4) ^ m ≤ ((3 : ℚ) / 4) ^ (k - s) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_ge
  have hcancel : (2 * (X : ℚ) / ((p : ℚ) ^ e * (p : ℚ) ^ m)) *
      ((4 : ℚ) ^ s * ((3 : ℚ) / 4) ^ m * (p : ℚ) ^ m) =
      2 * ((X : ℚ) / (p : ℚ) ^ e) * (4 : ℚ) ^ s * ((3 : ℚ) / 4) ^ m := by
    have hpe0 : (p : ℚ) ^ e ≠ 0 := by positivity
    have hpm0 : (p : ℚ) ^ m ≠ 0 := by positivity
    field_simp [hpe0, hpm0]
  calc (S.card : ℚ) ≤ (Q : ℚ) * (R.card : ℚ) := hS_Q
    _ ≤ (2 * (X : ℚ) / ((p : ℚ) ^ e * (p : ℚ) ^ m)) *
          ((4 : ℚ) ^ s * ((3 : ℚ) / 4) ^ m * (p : ℚ) ^ m) :=
        mul_le_mul hQ_le hR_le (by positivity) (by positivity)
    _ = 2 * ((X : ℚ) / (p : ℚ) ^ e) * (4 : ℚ) ^ s * ((3 : ℚ) / 4) ^ m := hcancel
    _ ≤ 2 * ((X : ℚ) / (p : ℚ) ^ e) * (4 : ℚ) ^ s * ((3 : ℚ) / 4) ^ (k - s) :=
        mul_le_mul_of_nonneg_left hpow_mono (by positivity)

private lemma prod_distinct_primes_dvd {P : Finset ℕ} {M : ℕ}
    (hpr : ∀ p ∈ P, p.Prime) (hdvd : ∀ p ∈ P, p ∣ M) : (∏ p ∈ P, p) ∣ M := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    rw [prod_insert hps]
    have hp_pr : p.Prime := hpr p (mem_insert_self p s)
    have hs_dvd : (∏ q ∈ s, q) ∣ M :=
      ih (fun q hq => hpr q (mem_insert_of_mem hq)) (fun q hq => hdvd q (mem_insert_of_mem hq))
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_pr : q.Prime := hpr q (mem_insert_of_mem hq)
      have hne : p ≠ q := fun h => hps (h ▸ hq)
      exact (Nat.coprime_primes hp_pr hq_pr).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (mem_insert_self p s)) hs_dvd

private lemma sum_inv_primes_dyadic (j : ℕ) (hj : 1 ≤ j) :
    ∑ p ∈ (Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℚ) / (p : ℚ) ≤ 2 / (j : ℚ) := by
  by_cases hj1 : j = 1
  · subst hj1
    have hset : (Ico (2 ^ 1) (2 ^ (1 + 1))).filter Nat.Prime = {2, 3} := by decide
    rw [hset]; norm_num
  · have hj2 : 2 ≤ j := by omega
    let m := 2 ^ j
    let P := (Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime
    have h2m : 2 ^ (j + 1) = 2 * m := by dsimp only [m]; rw [pow_succ']
    have hm_not_prime : ¬ m.Prime := by
      intro hmp
      have h2dvd : 2 ∣ m := dvd_pow_self 2 (by omega)
      have h2eq : 2 = m := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hmp).mp h2dvd
      have h4le : 4 ≤ m := by
        dsimp only [m]
        have : 2 ^ 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj2
        omega
      omega
    have hdvd_cb : ∀ p ∈ P, p ∣ (2 * m).choose m := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hpI, hp_pr⟩
      rcases mem_Ico.mp hpI with ⟨hlo, hhi⟩
      have hgt : m < p := lt_of_le_of_ne hlo (fun h => hm_not_prime (h ▸ hp_pr))
      have hle2m : p ≤ 2 * m := by omega
      have hfac := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
      rw [show 2 * m - m = m by omega] at hfac
      have hp_2m : p ∣ (2 * m).factorial := hp_pr.dvd_factorial.mpr hle2m
      rw [← hfac] at hp_2m
      have hp_not_m : ¬ p ∣ m.factorial := by rw [hp_pr.dvd_factorial]; omega
      rcases hp_pr.dvd_mul.mp hp_2m with h1 | h2
      · rcases hp_pr.dvd_mul.mp h1 with hcb | hm'
        · exact hcb
        · exact absurd hm' hp_not_m
      · exact absurd h2 hp_not_m
    have hprod_dvd : (∏ p ∈ P, p) ∣ (2 * m).choose m :=
      prod_distinct_primes_dvd (fun p hp => (mem_filter.mp hp).2) hdvd_cb
    have hcb_pos : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
    have hcb_le : (2 * m).choose m ≤ 2 ^ (2 * m) := by
      have hsum := Nat.sum_range_choose (2 * m)
      have hmem : m ∈ range (2 * m + 1) := mem_range.mpr (by omega)
      calc (2 * m).choose m ≤ ∑ k ∈ range (2 * m + 1), (2 * m).choose k :=
            single_le_sum (fun _ _ => Nat.zero_le _) hmem
        _ = 2 ^ (2 * m) := hsum
    have hprod_le : ∏ p ∈ P, p ≤ 2 ^ (2 * m) :=
      le_trans (Nat.le_of_dvd hcb_pos hprod_dvd) hcb_le
    have hprod_ge : 2 ^ (j * P.card) ≤ ∏ p ∈ P, p := by
      calc 2 ^ (j * P.card) = (2 ^ j) ^ P.card := by rw [pow_mul]
        _ = ∏ _p ∈ P, 2 ^ j := by rw [prod_const]
        _ ≤ ∏ p ∈ P, p := prod_le_prod' fun p hp => (mem_Ico.mp (mem_filter.mp hp).1).1
    have hcard_nat : j * P.card ≤ 2 * m :=
      (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (le_trans hprod_ge hprod_le)
    have hsum_le : ∑ p ∈ P, (1 : ℚ) / (p : ℚ) ≤ (P.card : ℚ) / (m : ℚ) := by
      calc ∑ p ∈ P, (1 : ℚ) / (p : ℚ)
          ≤ ∑ _p ∈ P, (1 : ℚ) / (m : ℚ) := by
            apply sum_le_sum; intro p hp
            have hlo : m ≤ p := (mem_Ico.mp (mem_filter.mp hp).1).1
            exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hlo)
        _ = (P.card : ℚ) / (m : ℚ) := by rw [sum_const, nsmul_eq_mul, mul_one_div]
    have hcardQ : (P.card : ℚ) / (m : ℚ) ≤ 2 / (j : ℚ) := by
      have hm_pos : (0 : ℚ) < (m : ℚ) := by dsimp only [m]; positivity
      have hj_pos : (0 : ℚ) < (j : ℚ) := by exact_mod_cast (show 0 < j by omega)
      rw [div_le_div_iff₀ hm_pos hj_pos]
      have hQ : ((j * P.card : ℕ) : ℚ) ≤ ((2 * m : ℕ) : ℚ) := by exact_mod_cast hcard_nat
      push_cast at hQ; linarith
    exact hsum_le.trans hcardQ

private lemma sum_inv_primes_log_eq (X k : ℕ) (hX : 1 ≤ X) (hk : 2 ≤ k) :
    ∑ p ∈ (range (2 * X + 1)).filter (fun p => p.Prime ∧ Nat.log p (2 * X) = k),
      (1 : ℚ) / (p : ℚ) ≤ 12 * (k : ℚ) := by
  let L := Nat.log 2 (2 * X)
  have h2L_le : 2 ^ L ≤ 2 * X := Nat.pow_log_le_self 2 (by omega)
  have h2L_gt : 2 * X < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) (2 * X)
  let J := (Icc (L / (k + 1)) (L / k)).filter (fun j => 1 ≤ j ∧ L < (j + 1) * (k + 1))
  let Pset := (range (2 * X + 1)).filter (fun p => p.Prime ∧ Nat.log p (2 * X) = k)
  have hsub : Pset ⊆ J.biUnion (fun j => (Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
    intro p hp
    rcases mem_filter.mp hp with ⟨_, hp_pr, hlog⟩
    have hp2 : 2 ≤ p := hp_pr.two_le
    have hpk_le : p ^ k ≤ 2 * X := hlog ▸ Nat.pow_log_le_self p (by omega)
    have hpk_gt : 2 * X < p ^ (k + 1) := hlog ▸ Nat.lt_pow_succ_log_self hp_pr.one_lt (2 * X)
    let j := Nat.log 2 p
    have hj_pos : 1 ≤ j := Nat.le_log_of_pow_le (by norm_num) (by simpa using hp2)
    have h2j_le : 2 ^ j ≤ p := Nat.pow_log_le_self 2 hp_pr.ne_zero
    have h2j_gt : p < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
    have hjk_le : j * k ≤ L := by
      have h1 : 2 ^ (j * k) < 2 ^ (L + 1) := by
        calc 2 ^ (j * k) = (2 ^ j) ^ k := by rw [pow_mul]
          _ ≤ p ^ k := Nat.pow_le_pow_left h2j_le k
          _ ≤ 2 * X := hpk_le
          _ < 2 ^ (L + 1) := h2L_gt
      have h2 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h1
      omega
    have hL_lt : L < (j + 1) * (k + 1) := by
      have h1 : 2 ^ L < 2 ^ ((j + 1) * (k + 1)) := by
        calc 2 ^ L ≤ 2 * X := h2L_le
          _ < p ^ (k + 1) := hpk_gt
          _ ≤ (2 ^ (j + 1)) ^ (k + 1) := Nat.pow_le_pow_left (le_of_lt h2j_gt) (k + 1)
          _ = 2 ^ ((j + 1) * (k + 1)) := by rw [← pow_mul]
      exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h1
    have hj_upper : j ≤ L / k := (Nat.le_div_iff_mul_le (by omega)).mpr hjk_le
    have hj_lower : L / (k + 1) ≤ j := by
      have h1 : L / (k + 1) < j + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hL_lt
      omega
    refine mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_Icc.mpr ⟨hj_lower, hj_upper⟩, hj_pos, hL_lt⟩,
      mem_filter.mpr ⟨mem_Ico.mpr ⟨h2j_le, h2j_gt⟩, hp_pr⟩⟩
  have hbi_le : ∀ (S : Finset ℕ) (g : ℕ → Finset ℕ),
      ∑ p ∈ S.biUnion g, (1 : ℚ) / (p : ℚ) ≤ ∑ j ∈ S, ∑ p ∈ g j, (1 : ℚ) / (p : ℚ) := by
    classical
    intro S g
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [biUnion_insert, sum_insert has]
      have hunion : ∑ p ∈ g a ∪ s.biUnion g, (1 : ℚ) / (p : ℚ) ≤
          ∑ p ∈ g a, (1 : ℚ) / (p : ℚ) + ∑ p ∈ s.biUnion g, (1 : ℚ) / (p : ℚ) := by
        have h := sum_union_inter (s₁ := g a) (s₂ := s.biUnion g) (f := fun p : ℕ => (1 : ℚ) / (p : ℚ))
        have hnn : (0 : ℚ) ≤ ∑ p ∈ g a ∩ s.biUnion g, (1 : ℚ) / (p : ℚ) :=
          sum_nonneg fun _ _ => by positivity
        linarith
      linarith
  have hsum_bi : ∑ p ∈ Pset, (1 : ℚ) / (p : ℚ) ≤ ∑ j ∈ J, (2 : ℚ) / (j : ℚ) := by
    calc ∑ p ∈ Pset, (1 : ℚ) / (p : ℚ)
        ≤ ∑ p ∈ J.biUnion (fun j => (Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime), (1 : ℚ) / (p : ℚ) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ j ∈ J, ∑ p ∈ (Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℚ) / (p : ℚ) :=
          hbi_le J _
      _ ≤ ∑ j ∈ J, (2 : ℚ) / (j : ℚ) := by
          apply sum_le_sum; intro j hj
          exact sum_inv_primes_dyadic j (mem_filter.mp hj).2.1
  apply hsum_bi.trans
  by_cases hLsmall : L ≤ k * (k + 1)
  · have hJsub : J ⊆ Icc 1 (k + 1) := by
      intro j hj
      have h1 := mem_filter.mp hj
      have hle : j ≤ L / k := (mem_Icc.mp h1.1).2
      have hLk : L / k ≤ k + 1 := Nat.div_le_of_le_mul (by nlinarith)
      exact mem_Icc.mpr ⟨h1.2.1, le_trans hle hLk⟩
    have hcardJ : J.card ≤ k + 1 := by
      have h1 := card_le_card hJsub
      simpa using h1
    calc ∑ j ∈ J, (2 : ℚ) / (j : ℚ)
        ≤ ∑ _j ∈ J, (2 : ℚ) := by
          apply sum_le_sum; intro j hj
          have hj1 : (1 : ℚ) ≤ (j : ℚ) := by exact_mod_cast (mem_filter.mp hj).2.1
          exact div_le_self (by norm_num) hj1
      _ = (J.card : ℚ) * 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((k + 1 : ℕ) : ℚ) * 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcardJ) (by norm_num)
      _ ≤ 12 * (k : ℚ) := by
          have hkQ : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
          push_cast; linarith
  · have hLbig : k * (k + 1) < L := by omega
    have hL_pos : (0 : ℚ) < (L : ℚ) := by exact_mod_cast (show 0 < L by nlinarith)
    have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
    have hk1_pos : (0 : ℚ) < (k : ℚ) + 1 := by linarith
    have hterm_le : ∀ j ∈ J, (2 : ℚ) / (j : ℚ) ≤ 4 * ((k : ℚ) + 1) / (L : ℚ) := by
      intro j hj
      rcases mem_filter.mp hj with ⟨_, hj1, hLlt⟩
      have h2j : L < 2 * j * (k + 1) := by nlinarith
      have h2jQ : (L : ℚ) < 2 * (j : ℚ) * ((k : ℚ) + 1) := by exact_mod_cast h2j
      have hj_pos : (0 : ℚ) < (j : ℚ) := by exact_mod_cast (show 0 < j by omega)
      rw [div_le_div_iff₀ hj_pos hL_pos]
      linarith
    have hcardJ_le : (J.card : ℚ) ≤ (L : ℚ) / ((k : ℚ) * ((k : ℚ) + 1)) + 2 := by
      have hsub1 : J ⊆ Icc (L / (k + 1)) (L / k) := filter_subset _ _
      have hcard_nat : J.card ≤ L / k + 1 - L / (k + 1) := by
        have h1 := card_le_card hsub1
        simpa [Nat.card_Icc] using h1
      have hdiv_le : L / (k + 1) ≤ L / k := Nat.div_le_div_left (by omega) (by omega)
      have hnat_add : J.card + L / (k + 1) ≤ L / k + 1 := by omega
      have hQ_add : (J.card : ℚ) + ((L / (k + 1) : ℕ) : ℚ) ≤ ((L / k : ℕ) : ℚ) + 1 := by
        exact_mod_cast hnat_add
      have hupper : ((L / k : ℕ) : ℚ) ≤ (L : ℚ) / (k : ℚ) := by
        rw [le_div_iff₀ hk_pos]
        exact_mod_cast Nat.div_mul_le_self L k
      have hlower : (L : ℚ) / ((k : ℚ) + 1) - 1 ≤ ((L / (k + 1) : ℕ) : ℚ) := by
        have h1 : L < (L / (k + 1) + 1) * (k + 1) := by
          have := Nat.div_add_mod L (k + 1)
          have hmod := Nat.mod_lt L (show 0 < k + 1 by omega)
          nlinarith
        have h1Q : (L : ℚ) < (((L / (k + 1) : ℕ) : ℚ) + 1) * ((k : ℚ) + 1) := by exact_mod_cast h1
        have h2 : (L : ℚ) / ((k : ℚ) + 1) ≤ ((L / (k + 1) : ℕ) : ℚ) + 1 :=
          (div_le_iff₀ hk1_pos).mpr (le_of_lt h1Q)
        linarith
      have hdiff : (L : ℚ) / (k : ℚ) - (L : ℚ) / ((k : ℚ) + 1) =
          (L : ℚ) / ((k : ℚ) * ((k : ℚ) + 1)) := by
        field_simp [hk_pos.ne', hk1_pos.ne']
        ring
      linarith
    have hLbigQ : (k : ℚ) * ((k : ℚ) + 1) ≤ (L : ℚ) := by exact_mod_cast (le_of_lt hLbig)
    have h8 : 8 * ((k : ℚ) + 1) / (L : ℚ) ≤ 8 / (k : ℚ) := by
      rw [div_le_div_iff₀ hL_pos hk_pos]
      linarith
    have hprod_eq : ((L : ℚ) / ((k : ℚ) * ((k : ℚ) + 1)) + 2) * (4 * ((k : ℚ) + 1) / (L : ℚ)) =
        4 / (k : ℚ) + 8 * ((k : ℚ) + 1) / (L : ℚ) := by
      field_simp [hL_pos.ne', hk_pos.ne', hk1_pos.ne']
      ring
    have hkQ : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    have h12k : 12 / (k : ℚ) ≤ 12 * (k : ℚ) := by
      rw [div_le_iff₀ hk_pos]; nlinarith
    calc ∑ j ∈ J, (2 : ℚ) / (j : ℚ)
        ≤ ∑ _j ∈ J, (4 * ((k : ℚ) + 1) / (L : ℚ)) := sum_le_sum hterm_le
      _ = (J.card : ℚ) * (4 * ((k : ℚ) + 1) / (L : ℚ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((L : ℚ) / ((k : ℚ) * ((k : ℚ) + 1)) + 2) * (4 * ((k : ℚ) + 1) / (L : ℚ)) :=
          mul_le_mul_of_nonneg_right hcardJ_le (by positivity)
      _ = 4 / (k : ℚ) + 8 * ((k : ℚ) + 1) / (L : ℚ) := hprod_eq
      _ ≤ 4 / (k : ℚ) + 8 / (k : ℚ) := by linarith
      _ = 12 / (k : ℚ) := by ring
      _ ≤ 12 * (k : ℚ) := h12k

private lemma sum_geom_7_8_le (d : ℕ) : ∑ i ∈ range d, ((7 : ℚ) / 8) ^ i ≤ 8 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ']
    have h1 : ∑ i ∈ range d, ((7 : ℚ) / 8) ^ (i + 1) = (7 / 8 : ℚ) * ∑ i ∈ range d, ((7 : ℚ) / 8) ^ i := by
      rw [mul_sum]
      apply sum_congr rfl; intro i _; rw [pow_succ']
    rw [h1, pow_zero]
    linarith

private lemma sum_k_mul_3_4_tail (r s N : ℕ) (hsr : s ≤ r + 1) :
    ∑ k ∈ Icc (r + 1) N, (k : ℚ) * ((3 : ℚ) / 4) ^ (k - s) ≤
      48 * ((4 : ℚ) / 3) ^ s * ((7 : ℚ) / 8) ^ (r + 1) := by
  have hterm : ∀ k ∈ Icc (r + 1) N,
      (k : ℚ) * ((3 : ℚ) / 4) ^ (k - s) ≤ 6 * ((4 : ℚ) / 3) ^ s * ((7 : ℚ) / 8) ^ k := by
    intro k hk
    have hks : s ≤ k := le_trans hsr (mem_Icc.mp hk).1
    have hpow : ((3 : ℚ) / 4) ^ (k - s) = ((4 : ℚ) / 3) ^ s * ((3 : ℚ) / 4) ^ k := by
      have h1 : ((3 : ℚ) / 4) ^ k = ((3 : ℚ) / 4) ^ s * ((3 : ℚ) / 4) ^ (k - s) := by
        rw [← pow_add, Nat.add_sub_cancel' hks]
      rw [h1, ← mul_assoc, ← mul_pow]; norm_num
    have hbern : (k : ℚ) ≤ 6 * ((7 : ℚ) / 6) ^ k := by
      have h1 : (1 : ℚ) + (k : ℚ) * (1 / 6 : ℚ) ≤ (1 + (1 / 6 : ℚ)) ^ k :=
        one_add_mul_le_pow (by norm_num : (-2 : ℚ) ≤ 1 / 6) k
      have h76 : (1 : ℚ) + (1 / 6 : ℚ) = 7 / 6 := by norm_num
      rw [h76] at h1
      linarith
    rw [hpow]
    calc (k : ℚ) * (((4 : ℚ) / 3) ^ s * ((3 : ℚ) / 4) ^ k)
        = ((4 : ℚ) / 3) ^ s * ((k : ℚ) * ((3 : ℚ) / 4) ^ k) := by ring
      _ ≤ ((4 : ℚ) / 3) ^ s * ((6 * ((7 : ℚ) / 6) ^ k) * ((3 : ℚ) / 4) ^ k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbern (by positivity)) (by positivity)
      _ = 6 * ((4 : ℚ) / 3) ^ s * (((7 : ℚ) / 6) * ((3 : ℚ) / 4)) ^ k := by rw [mul_pow]; ring
      _ = 6 * ((4 : ℚ) / 3) ^ s * ((7 : ℚ) / 8) ^ k := by norm_num
  have hsum1 : ∑ k ∈ Icc (r + 1) N, (k : ℚ) * ((3 : ℚ) / 4) ^ (k - s) ≤
      6 * ((4 : ℚ) / 3) ^ s * ∑ k ∈ Icc (r + 1) N, ((7 : ℚ) / 8) ^ k := by
    rw [mul_sum]
    exact sum_le_sum hterm
  have htail : ∑ k ∈ Icc (r + 1) N, ((7 : ℚ) / 8) ^ k ≤ 8 * ((7 : ℚ) / 8) ^ (r + 1) := by
    by_cases hle : r + 1 ≤ N
    · have hbij : ∑ k ∈ Icc (r + 1) N, ((7 : ℚ) / 8) ^ k =
          ((7 : ℚ) / 8) ^ (r + 1) * ∑ i ∈ range (N + 1 - (r + 1)), ((7 : ℚ) / 8) ^ i := by
        rw [mul_sum]
        refine sum_bij (fun k _ => k - (r + 1)) ?_ ?_ ?_ ?_
        · intro k hk; rcases mem_Icc.mp hk with ⟨h1, h2⟩; exact mem_range.mpr (by omega)
        · intro k₁ hk₁ k₂ hk₂ heq
          have h1 := (mem_Icc.mp hk₁).1; have h2 := (mem_Icc.mp hk₂).1; omega
        · intro i hi
          have hi' := mem_range.mp hi
          refine ⟨r + 1 + i, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          have h1 := (mem_Icc.mp hk).1
          rw [← pow_add, Nat.add_sub_cancel' h1]
      rw [hbij]
      calc ((7 : ℚ) / 8) ^ (r + 1) * ∑ i ∈ range (N + 1 - (r + 1)), ((7 : ℚ) / 8) ^ i
          ≤ ((7 : ℚ) / 8) ^ (r + 1) * 8 :=
            mul_le_mul_of_nonneg_left (sum_geom_7_8_le _) (by positivity)
        _ = 8 * ((7 : ℚ) / 8) ^ (r + 1) := mul_comm _ _
    · have hempty : Icc (r + 1) N = ∅ := Icc_eq_empty (by omega)
      rw [hempty, sum_empty]; positivity
  calc ∑ k ∈ Icc (r + 1) N, (k : ℚ) * ((3 : ℚ) / 4) ^ (k - s)
      ≤ 6 * ((4 : ℚ) / 3) ^ s * ∑ k ∈ Icc (r + 1) N, ((7 : ℚ) / 8) ^ k := hsum1
    _ ≤ 6 * ((4 : ℚ) / 3) ^ s * (8 * ((7 : ℚ) / 8) ^ (r + 1)) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
    _ = 48 * ((4 : ℚ) / 3) ^ s * ((7 : ℚ) / 8) ^ (r + 1) := by ring

theorem solution_aux :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2_H3_R2.H2 := by
  intro D
  by_cases hD0 : D = 0
  · subst hD0
    exact ⟨2, 0, le_rfl, fun X _ => by simp⟩
  have hD_pos : 1 ≤ D := by omega
  let s : ℕ := 4 + D
  have hs2 : 2 ≤ s := by dsimp only [s]; omega
  have h2s_ge : 16 * D ≤ 2 ^ s := by
    have h1 : D < 2 ^ D := Nat.lt_two_pow_self
    dsimp only [s]
    rw [pow_add]
    norm_num; omega
  let C : ℕ := 1152 * s * 6 ^ s
  let r : ℕ := max (s + 2) (28 * D * C)
  have hr2 : 2 ≤ r := le_trans (by omega) (le_max_left _ _)
  have hrs : s + 2 ≤ r := le_max_left _ _
  have hrC : 28 * D * C ≤ r := le_max_right _ _
  refine ⟨r, 1, hr2, fun X hX => ?_⟩
  let Bad := (range X).filter fun b => ∃ p : ℕ, p.Prime ∧ p ^ (r + 1) ≤ 2 * X ∧
    (b + 1).centralBinom.factorization p < (b + 1).factorization p
  let BadLarge := (range X).filter fun b => ∃ p : ℕ, p.Prime ∧ p ^ s ∣ b + 1
  let BadSmall := (range X).filter fun b => ∃ p : ℕ, p.Prime ∧ p ^ (r + 1) ≤ 2 * X ∧
    1 ≤ (b + 1).factorization p ∧ (b + 1).factorization p < s ∧
    (b + 1).centralBinom.factorization p < (b + 1).factorization p
  have hBad_sub : Bad ⊆ BadLarge ∪ BadSmall := by
    intro b hb
    rcases mem_filter.mp hb with ⟨hbX, p, hp, hpr, hlt⟩
    have he_pos : 1 ≤ (b + 1).factorization p := by omega
    by_cases hes : s ≤ (b + 1).factorization p
    · apply mem_union_left
      refine mem_filter.mpr ⟨hbX, p, hp, ?_⟩
      exact (hp.pow_dvd_iff_le_factorization (by omega)).mpr hes
    · apply mem_union_right
      exact mem_filter.mpr ⟨hbX, p, hp, hpr, he_pos, by omega, hlt⟩
  -- Bound BadLarge
  have hLarge_le : (BadLarge.card : ℚ) ≤ (X : ℚ) / (4 * (D : ℚ)) := by
    have hsubL : BadLarge ⊆ (Ico 2 (X + 1)).biUnion (fun n => (range X).filter (fun b => n ^ s ∣ b + 1)) := by
      intro b hb
      rcases mem_filter.mp hb with ⟨hbX, p, hp, hdvd⟩
      have hb_lt : b < X := mem_range.mp hbX
      have hp_le : p ≤ X := by
        have h1 : p ^ s ≤ b + 1 := Nat.le_of_dvd (by omega) hdvd
        have h2 : p ≤ p ^ s := Nat.le_self_pow (by omega) p
        omega
      exact mem_biUnion.mpr ⟨p, mem_Ico.mpr ⟨hp.two_le, by omega⟩, mem_filter.mpr ⟨hbX, hdvd⟩⟩
    have hcardL : BadLarge.card ≤ ∑ n ∈ Ico 2 (X + 1), X / n ^ s := by
      calc BadLarge.card
          ≤ ((Ico 2 (X + 1)).biUnion (fun n => (range X).filter (fun b => n ^ s ∣ b + 1))).card :=
            card_le_card hsubL
        _ ≤ ∑ n ∈ Ico 2 (X + 1), ((range X).filter (fun b => n ^ s ∣ b + 1)).card := card_biUnion_le
        _ ≤ ∑ n ∈ Ico 2 (X + 1), X / n ^ s := by
            apply sum_le_sum; intro n hn
            exact card_filter_dvd_le X (n ^ s) (Nat.pow_pos (by have := (mem_Ico.mp hn).1; omega))
    have hcardL_Q : (BadLarge.card : ℚ) ≤ (X : ℚ) * ∑ n ∈ Ico 2 (X + 1), (1 : ℚ) / (n : ℚ) ^ s := by
      have h1 : (BadLarge.card : ℚ) ≤ ∑ n ∈ Ico 2 (X + 1), ((X / n ^ s : ℕ) : ℚ) := by
        exact_mod_cast hcardL
      rw [mul_sum]
      refine h1.trans (sum_le_sum fun n hn => ?_)
      have hn_pos : (0 : ℚ) < (n : ℚ) ^ s := by
        have : 2 ≤ n := (mem_Ico.mp hn).1; positivity
      rw [mul_one_div, le_div_iff₀ hn_pos]
      exact_mod_cast Nat.div_mul_le_self X (n ^ s)
    have htailL := sum_inv_pow_le X s hs2
    have h4_le : 4 / (2 : ℚ) ^ s ≤ 1 / (4 * (D : ℚ)) := by
      have h2sQ : 16 * (D : ℚ) ≤ (2 : ℚ) ^ s := by exact_mod_cast h2s_ge
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc (BadLarge.card : ℚ)
        ≤ (X : ℚ) * ∑ n ∈ Ico 2 (X + 1), (1 : ℚ) / (n : ℚ) ^ s := hcardL_Q
      _ ≤ (X : ℚ) * (4 / (2 : ℚ) ^ s) := mul_le_mul_of_nonneg_left htailL (by positivity)
      _ ≤ (X : ℚ) * (1 / (4 * (D : ℚ))) := mul_le_mul_of_nonneg_left h4_le (by positivity)
      _ = (X : ℚ) / (4 * (D : ℚ)) := by ring
  -- Bound BadSmall
  have hSmall_le : (BadSmall.card : ℚ) ≤ (X : ℚ) / (4 * (D : ℚ)) := by
    let Plog := fun k => (range (2 * X + 1)).filter (fun p => p.Prime ∧ Nat.log p (2 * X) = k)
    let Bpe := fun (p e : ℕ) => (range X).filter (fun b =>
      (b + 1).factorization p = e ∧ (b + 1).centralBinom.factorization p < e)
    have hsubS : BadSmall ⊆ (Icc (r + 1) (2 * X)).biUnion (fun k =>
        (Plog k).biUnion (fun p => (Ico 1 s).biUnion (fun e => Bpe p e))) := by
      intro b hb
      rcases mem_filter.mp hb with ⟨hbX, p, hp, hpr, he1, hes, hcb⟩
      let k := Nat.log p (2 * X)
      have hk_ge : r + 1 ≤ k := Nat.le_log_of_pow_le hp.one_lt hpr
      have hk_le : k ≤ 2 * X := by
        have h1 : k < 2 ^ k := Nat.lt_two_pow_self
        have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        have h3 : p ^ k ≤ 2 * X := Nat.pow_log_le_self p (by omega)
        omega
      have hp_le : p ≤ 2 * X := by
        have h1 : p ≤ p ^ (r + 1) := Nat.le_self_pow (by omega) p
        omega
      refine mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨hk_ge, hk_le⟩,
        mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega), hp, rfl⟩,
          mem_biUnion.mpr ⟨(b + 1).factorization p, mem_Ico.mpr ⟨he1, hes⟩,
            mem_filter.mpr ⟨hbX, rfl, hcb⟩⟩⟩⟩
    have hcardS : (BadSmall.card : ℚ) ≤ ∑ k ∈ Icc (r + 1) (2 * X),
        ∑ p ∈ Plog k, ∑ e ∈ Ico 1 s, ((Bpe p e).card : ℚ) := by
      have hnat : BadSmall.card ≤ ∑ k ∈ Icc (r + 1) (2 * X),
          ∑ p ∈ Plog k, ∑ e ∈ Ico 1 s, (Bpe p e).card := by
        calc BadSmall.card
            ≤ ((Icc (r + 1) (2 * X)).biUnion (fun k =>
                (Plog k).biUnion (fun p => (Ico 1 s).biUnion (fun e => Bpe p e)))).card :=
              card_le_card hsubS
          _ ≤ ∑ k ∈ Icc (r + 1) (2 * X),
                ((Plog k).biUnion (fun p => (Ico 1 s).biUnion (fun e => Bpe p e))).card :=
              card_biUnion_le
          _ ≤ ∑ k ∈ Icc (r + 1) (2 * X), ∑ p ∈ Plog k,
                ((Ico 1 s).biUnion (fun e => Bpe p e)).card :=
              sum_le_sum fun _ _ => card_biUnion_le
          _ ≤ ∑ k ∈ Icc (r + 1) (2 * X), ∑ p ∈ Plog k, ∑ e ∈ Ico 1 s, (Bpe p e).card :=
              sum_le_sum fun _ _ => sum_le_sum fun _ _ => card_biUnion_le
      exact_mod_cast hnat
    have hinner_p : ∀ k ∈ Icc (r + 1) (2 * X), ∀ p ∈ Plog k,
        ∑ e ∈ Ico 1 s, ((Bpe p e).card : ℚ) ≤
          2 * (s : ℚ) * (4 : ℚ) ^ s * ((3 : ℚ) / 4) ^ (k - s) * (X : ℚ) * ((1 : ℚ) / (p : ℚ)) := by
      intro k hk p hp
      have hk_ge : s + 1 ≤ k := by have := (mem_Icc.mp hk).1; omega
      rcases mem_filter.mp hp with ⟨_, hp_pr, hlog⟩
      have hpk : p ^ k ≤ 2 * X := hlog ▸ Nat.pow_log_le_self p (by omega)
      have hpk_lt : 2 * X < p ^ (k + 1) := hlog ▸ Nat.lt_pow_succ_log_self hp_pr.one_lt (2 * X)
      have hterm : ∀ e ∈ Ico 1 s,
          ((Bpe p e).card : ℚ) ≤
            2 * ((X : ℚ) / (p : ℚ)) * (4 : ℚ) ^ s * ((3 : ℚ) / 4) ^ (k - s) := by
        intro e he
        rcases mem_Ico.mp he with ⟨he1, hes⟩
        have h1 := card_fixed_p_e_le X p e k s hp_pr he1 hes hk_ge hpk hpk_lt
        have hp_le_pe : (p : ℚ) ≤ (p : ℚ) ^ e := by
          exact_mod_cast Nat.le_self_pow (by omega : e ≠ 0) p
        have hdiv : (X : ℚ) / (p : ℚ) ^ e ≤ (X : ℚ) / (p : ℚ) :=
          div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hp_pr.pos) hp_le_pe
        calc ((Bpe p e).card : ℚ)
            ≤ 2 * ((X : ℚ) / (p : ℚ) ^ e) * (4 : ℚ) ^ s * ((3 : ℚ) / 4) ^ (k - s) := h1
          _ ≤ 2 * ((X : ℚ) / (p : ℚ)) * (4 : ℚ) ^ s * ((3 : ℚ) / 4) ^ (k - s) := by
              gcongr
      calc ∑ e ∈ Ico 1 s, ((Bpe p e).card : ℚ)
          ≤ ∑ _e ∈ Ico 1 s, (2 * ((X : ℚ) / (p : ℚ)) * (4 : ℚ) ^ s * ((3 : ℚ) / 4) ^ (k - s)) :=
            sum_le_sum hterm
        _ = ((s - 1 : ℕ) : ℚ) * (2 * ((X : ℚ) / (p : ℚ)) * (4 : ℚ) ^ s * ((3 : ℚ) / 4) ^ (k - s)) := by
            rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ (s : ℚ) * (2 * ((X : ℚ) / (p : ℚ)) * (4 : ℚ) ^ s * ((3 : ℚ) / 4) ^ (k - s)) := by
            apply mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le s 1) (by positivity)
        _ = 2 * (s : ℚ) * (4 : ℚ) ^ s * ((3 : ℚ) / 4) ^ (k - s) * (X : ℚ) * ((1 : ℚ) / (p : ℚ)) := by
            ring
    have hinner_k : ∀ k ∈ Icc (r + 1) (2 * X),
        ∑ p ∈ Plog k, ∑ e ∈ Ico 1 s, ((Bpe p e).card : ℚ) ≤
          (24 * (s : ℚ) * (4 : ℚ) ^ s * (X : ℚ)) * ((k : ℚ) * ((3 : ℚ) / 4) ^ (k - s)) := by
      intro k hk
      have hk2 : 2 ≤ k := by have := (mem_Icc.mp hk).1; omega
      calc ∑ p ∈ Plog k, ∑ e ∈ Ico 1 s, ((Bpe p e).card : ℚ)
          ≤ ∑ p ∈ Plog k, (2 * (s : ℚ) * (4 : ℚ) ^ s * ((3 : ℚ) / 4) ^ (k - s) * (X : ℚ) * ((1 : ℚ) / (p : ℚ))) :=
            sum_le_sum fun p hp => hinner_p k hk p hp
        _ = (2 * (s : ℚ) * (4 : ℚ) ^ s * ((3 : ℚ) / 4) ^ (k - s) * (X : ℚ)) * ∑ p ∈ Plog k, (1 : ℚ) / (p : ℚ) := by
            rw [← mul_sum]
        _ ≤ (2 * (s : ℚ) * (4 : ℚ) ^ s * ((3 : ℚ) / 4) ^ (k - s) * (X : ℚ)) * (12 * (k : ℚ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_primes_log_eq X k hX hk2) (by positivity)
        _ = (24 * (s : ℚ) * (4 : ℚ) ^ s * (X : ℚ)) * ((k : ℚ) * ((3 : ℚ) / 4) ^ (k - s)) := by ring
    have hsumS : (BadSmall.card : ℚ) ≤
        (X : ℚ) * ((C : ℚ) * ((7 : ℚ) / 8) ^ (r + 1)) := by
      have h1 : (BadSmall.card : ℚ) ≤
          (24 * (s : ℚ) * (4 : ℚ) ^ s * (X : ℚ)) *
            ∑ k ∈ Icc (r + 1) (2 * X), (k : ℚ) * ((3 : ℚ) / 4) ^ (k - s) := by
        rw [mul_sum]
        exact hcardS.trans (sum_le_sum hinner_k)
      have htail := sum_k_mul_3_4_tail r s (2 * X) (by omega)
      have hpow6 : (4 : ℚ) ^ s * ((4 : ℚ) / 3) ^ s ≤ (6 : ℚ) ^ s := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by norm_num) s
      have hCeq : (C : ℚ) = 1152 * (s : ℚ) * (6 : ℚ) ^ s := by dsimp only [C]; push_cast; ring
      calc (BadSmall.card : ℚ)
          ≤ (24 * (s : ℚ) * (4 : ℚ) ^ s * (X : ℚ)) *
              (48 * ((4 : ℚ) / 3) ^ s * ((7 : ℚ) / 8) ^ (r + 1)) :=
            h1.trans (mul_le_mul_of_nonneg_left htail (by positivity))
        _ = (X : ℚ) * (1152 * (s : ℚ) * ((4 : ℚ) ^ s * ((4 : ℚ) / 3) ^ s) * ((7 : ℚ) / 8) ^ (r + 1)) := by ring
        _ ≤ (X : ℚ) * (1152 * (s : ℚ) * (6 : ℚ) ^ s * ((7 : ℚ) / 8) ^ (r + 1)) := by gcongr
        _ = (X : ℚ) * ((C : ℚ) * ((7 : ℚ) / 8) ^ (r + 1)) := by rw [hCeq]
    have hbern_r : (4 : ℚ) * (D : ℚ) * (C : ℚ) ≤ ((8 : ℚ) / 7) ^ (r + 1) := by
      have h1 : (1 : ℚ) + ((r + 1 : ℕ) : ℚ) * (1 / 7 : ℚ) ≤ (1 + (1 / 7 : ℚ)) ^ (r + 1) :=
        one_add_mul_le_pow (by norm_num : (-2 : ℚ) ≤ 1 / 7) (r + 1)
      have h87 : (1 : ℚ) + (1 / 7 : ℚ) = 8 / 7 := by norm_num
      rw [h87] at h1
      have hrQ : (28 : ℚ) * (D : ℚ) * (C : ℚ) ≤ (r : ℚ) := by exact_mod_cast hrC
      push_cast at h1
      linarith
    have hC_78 : (C : ℚ) * ((7 : ℚ) / 8) ^ (r + 1) ≤ 1 / (4 * (D : ℚ)) := by
      have hprod1 : ((8 : ℚ) / 7) ^ (r + 1) * ((7 : ℚ) / 8) ^ (r + 1) = 1 := by
        rw [← mul_pow]; norm_num
      have hmul : (4 * (D : ℚ) * (C : ℚ)) * ((7 : ℚ) / 8) ^ (r + 1) ≤ 1 := by
        calc (4 * (D : ℚ) * (C : ℚ)) * ((7 : ℚ) / 8) ^ (r + 1)
            ≤ ((8 : ℚ) / 7) ^ (r + 1) * ((7 : ℚ) / 8) ^ (r + 1) :=
              mul_le_mul_of_nonneg_right hbern_r (by positivity)
          _ = 1 := hprod1
      rw [le_div_iff₀ (by positivity)]
      linarith
    calc (BadSmall.card : ℚ)
        ≤ (X : ℚ) * ((C : ℚ) * ((7 : ℚ) / 8) ^ (r + 1)) := hsumS
      _ ≤ (X : ℚ) * (1 / (4 * (D : ℚ))) := mul_le_mul_of_nonneg_left hC_78 (by positivity)
      _ = (X : ℚ) / (4 * (D : ℚ)) := by ring
  -- Combine BadLarge + BadSmall
  have hBad_card : Bad.card ≤ BadLarge.card + BadSmall.card :=
    (card_le_card hBad_sub).trans (card_union_le _ _)
  have hBad_Q : (Bad.card : ℚ) ≤ (X : ℚ) / (D : ℚ) := by
    have h1 : (Bad.card : ℚ) ≤ (BadLarge.card : ℚ) + (BadSmall.card : ℚ) := by exact_mod_cast hBad_card
    have h2 : (X : ℚ) / (4 * (D : ℚ)) + (X : ℚ) / (4 * (D : ℚ)) ≤ (X : ℚ) / (D : ℚ) := by
      have hD_Q : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD_pos
      have : (X : ℚ) / (4 * (D : ℚ)) + (X : ℚ) / (4 * (D : ℚ)) = (1 / 2 : ℚ) * ((X : ℚ) / (D : ℚ)) := by
        field_simp [hD_Q.ne']; ring
      rw [this]
      have : (0 : ℚ) ≤ (X : ℚ) / (D : ℚ) := by positivity
      linarith
    linarith
  have hD_Q : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD_pos
  have hmul_Q : (D : ℚ) * (Bad.card : ℚ) ≤ (X : ℚ) := by
    have := (le_div_iff₀ hD_Q).mp hBad_Q
    linarith
  exact_mod_cast hmul_Q

end OMA.Proof_Erdos396_Up79734_H2

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2_H3_R2.H2 :=
  OMA.Proof_Erdos396_Up79734_H2.solution_aux
