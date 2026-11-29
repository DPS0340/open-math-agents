import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R3_H3_R2

/-!
# Proof of Erdos396.erdos_396.R3.H2.R2.H2.R2.H3.R3.H3.R2.H2

For a prime `p`, block length `L > 0`, and denominator `c > 0`:
1. Pick `m = 2 * c * L + L + 1` so `L ≤ p ^ m` and `2 * c * L ≤ p ^ m`.
   Then at most `p ^ (h - m) * L ≤ p ^ h / (2 * c)` residues `r < p ^ h` have `r % p ^ m < L`.
2. For `r % p ^ m ≥ L`, each factor `r - i = p ^ m * (r / p ^ m) + (r % p ^ m - i)` has
   `0 < r % p ^ m - i < p ^ m`, so its `p`-adic valuation is strictly less than `m`, giving
   `(r.descFactorial L).factorization p ≤ L * m =: B`.
3. By Kummer's theorem (`Nat.factorization_choose'`), `r.centralBinom.factorization p` is at least
   the count of base-`p` digits `d < h` of `r` with `p ≤ 2 * ((r / p ^ d) % p)`.
4. Taking `h = (B + 1) * t` with `t = 2 * (2 * c * (B + 1) + m)`, any `r < p ^ h` with fewer than
   `B + 1` high digits must have at least one of the `B + 1` disjoint `t`-digit blocks entirely low
   (`2 * digit < p`), which has cardinality at most `((p + 1) / 2) ^ t * p ^ (B * t)` per block.
   Since `3 * ((p + 1) / 2) ≤ 2 * p` and `K * 2 ^ (2 * K) ≤ 3 ^ (2 * K)`, the union bound gives
   `2 * c * bad2.card ≤ p ^ h`, so `c * bad.card ≤ p ^ h`.
-/

namespace OMA.Proof_Erdos396_Up99246_H2

open Finset
open scoped Classical

private lemma digit_mod_pow (p d r u : ℕ) (hp : 0 < p) (hr : r < d) :
    ((u % p ^ d) / p ^ r) % p = (u / p ^ r) % p := by
  have hpr_pos : 0 < p ^ r := pow_pos hp r
  have hpr_dvd : p ^ (r + 1) ∣ p ^ d := Nat.pow_dvd_pow p (by omega)
  have h1 : (u % p ^ d) % p ^ (r + 1) = u % p ^ (r + 1) := Nat.mod_mod_of_dvd u hpr_dvd
  have h2 : ∀ a : ℕ, (a % p ^ (r + 1)) / p ^ r = (a / p ^ r) % p := by
    intro a
    have hdiv := Nat.div_add_mod a (p ^ (r + 1))
    have hmod_lt := Nat.mod_lt a (pow_pos hp (r + 1))
    have ha_div : a / p ^ r = (a % p ^ (r + 1)) / p ^ r + p * (a / p ^ (r + 1)) := by
      have hmul : p ^ (r + 1) * (a / p ^ (r + 1)) = p ^ r * (p * (a / p ^ (r + 1))) := by
        rw [pow_succ]; ring
      conv_lhs => rw [← hdiv, add_comm, hmul]
      exact Nat.add_mul_div_left _ _ hpr_pos
    rw [ha_div, Nat.add_mul_mod_self_left]
    have hlt_p : (a % p ^ (r + 1)) / p ^ r < p := by
      rw [Nat.div_lt_iff_lt_mul hpr_pos, ← pow_succ']; exact hmod_lt
    exact (Nat.mod_eq_of_lt hlt_p).symm
  rw [← h2 (u % p ^ d), h1, h2 u]

private lemma low_digits_card (p d : ℕ) (hp : 2 ≤ p) :
    ((range (p ^ d)).filter fun c => ∀ r ∈ range d, 2 * ((c / p ^ r) % p) < p).card ≤
      ((p + 1) / 2) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    let P1 (c : ℕ) : Prop := ∀ r ∈ range (d + 1), 2 * ((c / p ^ r) % p) < p
    let P0 (c : ℕ) : Prop := ∀ r ∈ range d, 2 * ((c / p ^ r) % p) < p
    let S1 := @Finset.filter ℕ P1 (fun _ => Classical.propDecidable _) (range (p ^ (d + 1)))
    let S0 := @Finset.filter ℕ P0 (fun _ => Classical.propDecidable _) (range (p ^ d))
    have hmem1 : ∀ c, c ∈ S1 ↔ c < p ^ (d + 1) ∧ P1 c := by
      intro c; dsimp only [S1]
      rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _), Finset.mem_range]
    have hmem0 : ∀ c, c ∈ S0 ↔ c < p ^ d ∧ P0 c := by
      intro c; dsimp only [S0]
      rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _), Finset.mem_range]
    have hpd_pos : 0 < p ^ d := pow_pos (by omega) d
    have hinj : Set.InjOn (fun c => (c / p ^ d, c % p ^ d)) (S1 : Set ℕ) := by
      intro c₁ _ c₂ _ heq
      have h1 : c₁ / p ^ d = c₂ / p ^ d := (Prod.mk.inj heq).1
      have h2 : c₁ % p ^ d = c₂ % p ^ d := (Prod.mk.inj heq).2
      have hd1 := Nat.div_add_mod c₁ (p ^ d)
      have hd2 := Nat.div_add_mod c₂ (p ^ d)
      rw [h1, h2] at hd1
      exact hd1.symm.trans hd2
    have himg : S1.image (fun c => (c / p ^ d, c % p ^ d)) ⊆ range ((p + 1) / 2) ×ˢ S0 := by
      intro x hx
      rcases mem_image.mp hx with ⟨c, hcS1, rfl⟩
      rcases (hmem1 c).mp hcS1 with ⟨hc_lt', hc_dig⟩
      have hq_lt : c / p ^ d < p := by
        rw [pow_succ] at hc_lt'
        exact (Nat.div_lt_iff_lt_mul hpd_pos).mpr (by simpa [mul_comm] using hc_lt')
      have htop : 2 * (c / p ^ d) < p := by
        have h := hc_dig d (mem_range.mpr (Nat.lt_succ_self d))
        rwa [Nat.mod_eq_of_lt hq_lt] at h
      refine mem_product.mpr ⟨mem_range.mpr (by omega),
        (hmem0 (c % p ^ d)).mpr ⟨Nat.mod_lt c hpd_pos, ?_⟩⟩
      intro r hr
      have hrd : r < d := mem_range.mp hr
      rw [digit_mod_pow p d r c (by omega) hrd]
      exact hc_dig r (mem_range.mpr (by omega))
    have hS0_le : S0.card ≤ ((p + 1) / 2) ^ d := by
      convert ih using 2
      ext c; simp only [hmem0, P0, Finset.mem_filter, Finset.mem_range]
    have hS1 : S1.card ≤ ((p + 1) / 2) ^ (d + 1) :=
      calc S1.card = (S1.image (fun c => (c / p ^ d, c % p ^ d))).card :=
            (card_image_of_injOn hinj).symm
        _ ≤ (range ((p + 1) / 2) ×ˢ S0).card := card_le_card himg
        _ = ((p + 1) / 2) * S0.card := by rw [card_product, card_range]
        _ ≤ ((p + 1) / 2) * ((p + 1) / 2) ^ d := Nat.mul_le_mul_left _ hS0_le
        _ = ((p + 1) / 2) ^ (d + 1) := (pow_succ' _ _).symm
    convert hS1 using 2
    ext c; simp only [hmem1, P1, Finset.mem_filter, Finset.mem_range]

private lemma digit_mul_pow_le_mod (p d r : ℕ) (hp : 0 < p) :
    p ^ d * ((r / p ^ d) % p) ≤ r % p ^ (d + 1) := by
  have hpr_pos : 0 < p ^ d := pow_pos hp d
  have hdiv := Nat.div_add_mod r (p ^ (d + 1))
  have hmod_lt := Nat.mod_lt r (pow_pos hp (d + 1))
  have ha_div : r / p ^ d = (r % p ^ (d + 1)) / p ^ d + p * (r / p ^ (d + 1)) := by
    have hmul : p ^ (d + 1) * (r / p ^ (d + 1)) = p ^ d * (p * (r / p ^ (d + 1))) := by
      rw [pow_succ]; ring
    conv_lhs => rw [← hdiv, add_comm, hmul]
    exact Nat.add_mul_div_left _ _ hpr_pos
  have heq : (r / p ^ d) % p = (r % p ^ (d + 1)) / p ^ d := by
    rw [ha_div, Nat.add_mul_mod_self_left]
    have hlt_p : (r % p ^ (d + 1)) / p ^ d < p := by
      rw [Nat.div_lt_iff_lt_mul hpr_pos, ← pow_succ']; exact hmod_lt
    exact Nat.mod_eq_of_lt hlt_p
  rw [heq]
  exact Nat.mul_div_le (r % p ^ (d + 1)) (p ^ d)

private lemma high_digits_le_centralBinom {p : ℕ} (hp : p.Prime) (h r : ℕ) :
    ((range h).filter fun d => p ≤ 2 * ((r / p ^ d) % p)).card ≤
      r.centralBinom.factorization p := by
  have hcb : r.centralBinom.factorization p =
      ((Ico 1 (Nat.log p (r + r) + 1)).filter fun j => p ^ j ≤ r % p ^ j + r % p ^ j).card := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    exact Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (r + r)))
  rw [hcb]
  refine card_le_card_of_injOn (fun d => d + 1) ?_ (fun _ _ _ _ h => Nat.succ.inj h)
  intro d hd
  rcases mem_filter.mp hd with ⟨_, hdig⟩
  have hle_mod := digit_mul_pow_le_mod p d r hp.pos
  have hpow_le_mod : p ^ (d + 1) ≤ r % p ^ (d + 1) + r % p ^ (d + 1) := by
    calc p ^ (d + 1) = p ^ d * p := by rw [pow_succ]
      _ ≤ p ^ d * (2 * ((r / p ^ d) % p)) := Nat.mul_le_mul_left _ hdig
      _ = 2 * (p ^ d * ((r / p ^ d) % p)) := by ring
      _ ≤ 2 * (r % p ^ (d + 1)) := Nat.mul_le_mul_left 2 hle_mod
      _ = r % p ^ (d + 1) + r % p ^ (d + 1) := by ring
  have hpow_le_2r : p ^ (d + 1) ≤ r + r :=
    hpow_le_mod.trans (Nat.add_le_add (Nat.mod_le r _) (Nat.mod_le r _))
  have hlog : d + 1 ≤ Nat.log p (r + r) := Nat.le_log_of_pow_le hp.one_lt hpow_le_2r
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.succ_pos d, Nat.lt_succ_of_le hlog⟩, hpow_le_mod⟩

private lemma descFactorial_fac_sum {p n : ℕ} (hp : p.Prime) :
    ∀ L : ℕ, L ≤ n → (n.descFactorial L).factorization p = ∑ i ∈ range L, (n - i).factorization p := by
  intro L
  induction L with
  | zero => intro _; simp
  | succ L ih =>
    intro hLn
    rw [Nat.descFactorial_succ,
      Nat.factorization_mul (by omega) (Nat.descFactorial_pos.mpr (by omega)).ne',
      Finsupp.add_apply, ih (by omega), sum_range_succ, add_comm]

private lemma fac_add_mul_pow_lt {p m u x : ℕ} (hp : p.Prime) (hx_pos : 0 < x) (hx_lt : x < p ^ m) :
    (p ^ m * u + x).factorization p < m := by
  by_contra hge
  have hm_le : m ≤ (p ^ m * u + x).factorization p := by omega
  have hdvd_sum : p ^ m ∣ p ^ m * u + x :=
    (Nat.pow_dvd_pow p hm_le).trans (Nat.ordProj_dvd (p ^ m * u + x) p)
  have hdvd_x : p ^ m ∣ x := (Nat.dvd_add_right (dvd_mul_right (p ^ m) u)).mp hdvd_sum
  have hle : p ^ m ≤ x := Nat.le_of_dvd hx_pos hdvd_x
  omega

private lemma mul_two_pow_two_mul_le_three_pow (K : ℕ) :
    K * 2 ^ (2 * K) ≤ 3 ^ (2 * K) := by
  have hK : K ≤ 2 ^ K := Nat.lt_two_pow_self.le
  calc K * 2 ^ (2 * K) = K * 4 ^ K := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ K * 4 ^ K := Nat.mul_le_mul_right _ hK
    _ = 8 ^ K := by rw [← mul_pow]; norm_num
    _ ≤ 9 ^ K := Nat.pow_le_pow_left (by decide) K
    _ = 3 ^ (2 * K) := by rw [pow_mul]; norm_num

theorem solution_aux :
    OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R3_H3_R2.H2 := by
  intro p hp L c hL hc
  have hp2 : 2 ≤ p := hp.two_le
  let m : ℕ := 2 * c * L + L + 1
  have hm_lt_pow : m < p ^ m :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp2 m)
  have hL_pm : L ≤ p ^ m := by omega
  have h2cL_pm : 2 * c * L ≤ p ^ m := by omega
  let B : ℕ := L * m
  let K : ℕ := 2 * c * (B + 1) + m
  let t : ℕ := 2 * K
  let h : ℕ := (B + 1) * t
  have hm_le_h : m ≤ h := by
    have h1 : t ≤ (B + 1) * t := Nat.le_mul_of_pos_left t (Nat.succ_pos B)
    dsimp only [K, t, h] at h1 ⊢
    omega
  have hL_ph : L ≤ p ^ h := hL_pm.trans (Nat.pow_le_pow_right hp.pos hm_le_h)
  refine ⟨h, hL_ph, ?_⟩
  let Bad := (range (p ^ h)).filter fun r =>
    r < L ∨ r.centralBinom.factorization p < (r.descFactorial L).factorization p
  let Bad1 := (range (p ^ h)).filter fun r => r % p ^ m < L
  let Bad2 := (range (p ^ h)).filter fun r =>
    ((range h).filter fun d => p ≤ 2 * ((r / p ^ d) % p)).card < B + 1
  -- Step 1: Bad ⊆ Bad1 ∪ Bad2
  have hBad_sub : Bad ⊆ Bad1 ∪ Bad2 := by
    intro r hr
    rcases mem_filter.mp hr with ⟨hr_lt, hr_cond⟩
    by_cases hmod : r % p ^ m < L
    · exact mem_union_left _ (mem_filter.mpr ⟨hr_lt, hmod⟩)
    · refine mem_union_right _ (mem_filter.mpr ⟨hr_lt, ?_⟩)
      have hgeL : L ≤ r % p ^ m := Nat.le_of_not_lt hmod
      have hr_not_lt : ¬ r < L := by
        intro hlt
        have heq : r % p ^ m = r := Nat.mod_eq_of_lt (hlt.trans_le hL_pm)
        omega
      have hcb_lt : r.centralBinom.factorization p < (r.descFactorial L).factorization p :=
        hr_cond.resolve_left hr_not_lt
      have hdesc_le : (r.descFactorial L).factorization p ≤ B := by
        rw [descFactorial_fac_sum hp L (by omega)]
        calc ∑ i ∈ range L, (r - i).factorization p
            ≤ ∑ _i ∈ range L, m := by
              refine sum_le_sum fun i hi => ?_
              have hiL : i < L := mem_range.mp hi
              have hdecomp : r - i = p ^ m * (r / p ^ m) + (r % p ^ m - i) := by
                have hd := Nat.div_add_mod r (p ^ m)
                omega
              rw [hdecomp]
              have hx_pos : 0 < r % p ^ m - i := by omega
              have hx_lt : r % p ^ m - i < p ^ m := by
                have := Nat.mod_lt r (pow_pos hp.pos m)
                omega
              exact (fac_add_mul_pow_lt hp hx_pos hx_lt).le
          _ = B := by rw [sum_const, card_range, smul_eq_mul]
      have hdig_le := high_digits_le_centralBinom hp h r
      omega
  -- Step 2: 2 * c * Bad1.card ≤ p ^ h
  have hBad1 : 2 * c * Bad1.card ≤ p ^ h := by
    have hpow_split : p ^ m * p ^ (h - m) = p ^ h := by
      rw [← pow_add, Nat.add_sub_of_le hm_le_h]
    have hcard1 : Bad1.card ≤ p ^ (h - m) * L := by
      rw [← card_range (p ^ (h - m)), ← card_range L, ← card_product]
      refine card_le_card_of_injOn (fun r => (r / p ^ m, r % p ^ m)) ?_ ?_
      · intro r hr
        rcases mem_filter.mp hr with ⟨hr_lt, hrmod⟩
        have hq : r / p ^ m < p ^ (h - m) := by
          rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos m), mul_comm, hpow_split]
          exact mem_range.mp hr_lt
        exact mem_product.mpr ⟨mem_range.mpr hq, mem_range.mpr hrmod⟩
      · intro r₁ _ r₂ _ heq
        have h1 : r₁ / p ^ m = r₂ / p ^ m := (Prod.mk.inj heq).1
        have h2 : r₁ % p ^ m = r₂ % p ^ m := (Prod.mk.inj heq).2
        have hd1 := Nat.div_add_mod r₁ (p ^ m)
        have hd2 := Nat.div_add_mod r₂ (p ^ m)
        rw [h1, h2] at hd1
        exact hd1.symm.trans hd2
    calc 2 * c * Bad1.card ≤ 2 * c * (p ^ (h - m) * L) := Nat.mul_le_mul_left _ hcard1
      _ = (2 * c * L) * p ^ (h - m) := by ring
      _ ≤ p ^ m * p ^ (h - m) := Nat.mul_le_mul_right _ h2cL_pm
      _ = p ^ h := hpow_split
  -- Step 3: 2 * c * Bad2.card ≤ p ^ h
  let Block : ℕ → Finset ℕ := fun b =>
    (range (p ^ h)).filter fun r => ∀ s ∈ range t, 2 * ((r / p ^ (b * t + s)) % p) < p
  have hBad2_sub : Bad2 ⊆ (range (B + 1)).biUnion Block := by
    intro r hr
    rcases mem_filter.mp hr with ⟨hr_lt, hcnt_lt⟩
    by_contra hnot
    have hhas : ∀ b ∈ range (B + 1), ∃ s ∈ range t, p ≤ 2 * ((r / p ^ (b * t + s)) % p) := by
      intro b hb
      by_contra hall
      push Not at hall
      exact hnot (mem_biUnion.mpr ⟨b, hb, mem_filter.mpr ⟨hr_lt, hall⟩⟩)
    let f : ℕ → ℕ := fun b => if hb : b ∈ range (B + 1) then b * t + (hhas b hb).choose else 0
    have hcard_ge : (range (B + 1)).card ≤ ((range h).filter fun d => p ≤ 2 * ((r / p ^ d) % p)).card := by
      refine card_le_card_of_injOn f ?_ ?_
      · intro b hb
        have hb' : b ∈ range (B + 1) := hb
        have hspec := (hhas b hb').choose_spec
        have hs_lt : (hhas b hb').choose < t := mem_range.mp hspec.1
        have hb_lt : b < B + 1 := mem_range.mp hb'
        have hf_eq : f b = b * t + (hhas b hb').choose := dif_pos hb'
        rw [hf_eq]
        have hbt_lt : b * t + (hhas b hb').choose < h := by
          have h1 : (b + 1) * t ≤ (B + 1) * t := Nat.mul_le_mul_right t (by omega)
          have h2 : b * t + t = (b + 1) * t := by ring
          dsimp only [h]; omega
        exact mem_filter.mpr ⟨mem_range.mpr hbt_lt, hspec.2⟩
      · intro b₁ hb₁ b₂ hb₂ heq
        have hb₁' : b₁ ∈ range (B + 1) := hb₁
        have hb₂' : b₂ ∈ range (B + 1) := hb₂
        have hs1 : (hhas b₁ hb₁').choose < t := mem_range.mp (hhas b₁ hb₁').choose_spec.1
        have hs2 : (hhas b₂ hb₂').choose < t := mem_range.mp (hhas b₂ hb₂').choose_spec.1
        have heq' : b₁ * t + (hhas b₁ hb₁').choose = b₂ * t + (hhas b₂ hb₂').choose := by
          simpa only [f, dif_pos hb₁', dif_pos hb₂'] using heq
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have : (b₁ + 1) * t ≤ b₂ * t := Nat.mul_le_mul_right t hlt
          have : b₁ * t + t = (b₁ + 1) * t := by ring
          omega
        · have : (b₂ + 1) * t ≤ b₁ * t := Nat.mul_le_mul_right t hgt
          have : b₂ * t + t = (b₂ + 1) * t := by ring
          omega
    rw [card_range] at hcard_ge
    omega
  have hBlock_card : ∀ b ∈ range (B + 1), (Block b).card ≤ ((p + 1) / 2) ^ t * p ^ (B * t) := by
    intro b hb
    have hb_le : b ≤ B := Nat.lt_succ_iff.mp (mem_range.mp hb)
    let Low := (range (p ^ t)).filter fun u => ∀ s ∈ range t, 2 * ((u / p ^ s) % p) < p
    have hpow_hi : p ^ ((b + 1) * t) * p ^ ((B - b) * t) = p ^ h := by
      rw [← pow_add]
      congr 1
      have : (b + 1) * t + (B - b) * t = (b + 1 + (B - b)) * t := by ring
      rw [this, show b + 1 + (B - b) = B + 1 by omega]
    have hpow_mid : p ^ (b * t) * p ^ ((B - b) * t) = p ^ (B * t) := by
      rw [← pow_add]
      congr 1
      have : b * t + (B - b) * t = (b + (B - b)) * t := by ring
      rw [this, Nat.add_sub_of_le hb_le]
    have hpow_step : p ^ (b * t) * p ^ t = p ^ ((b + 1) * t) := by
      rw [← pow_add]; congr 1; ring
    have hcard_le : (Block b).card ≤ (p ^ (b * t) * Low.card) * p ^ ((B - b) * t) := by
      rw [← card_range (p ^ (b * t)), ← card_product, ← card_range (p ^ ((B - b) * t)), ← card_product]
      refine card_le_card_of_injOn
        (fun r => ((r % p ^ (b * t), (r / p ^ (b * t)) % p ^ t), r / p ^ ((b + 1) * t))) ?_ ?_
      · intro r hr
        rcases mem_filter.mp hr with ⟨hr_lt, hlow_r⟩
        have hlow_u : (r / p ^ (b * t)) % p ^ t ∈ Low := by
          refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos t)), ?_⟩
          intro s hs
          have hst : s < t := mem_range.mp hs
          rw [digit_mod_pow p t s (r / p ^ (b * t)) hp.pos hst, Nat.div_div_eq_div_mul, ← pow_add]
          exact hlow_r s hs
        have hhi_lt : r / p ^ ((b + 1) * t) < p ^ ((B - b) * t) := by
          rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _), mul_comm, hpow_hi]
          exact mem_range.mp hr_lt
        exact mem_product.mpr ⟨mem_product.mpr
          ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos _)), hlow_u⟩, mem_range.mpr hhi_lt⟩
      · intro r₁ _ r₂ _ heq
        have h1 : r₁ % p ^ (b * t) = r₂ % p ^ (b * t) := (Prod.mk.inj (Prod.mk.inj heq).1).1
        have h2 : (r₁ / p ^ (b * t)) % p ^ t = (r₂ / p ^ (b * t)) % p ^ t :=
          (Prod.mk.inj (Prod.mk.inj heq).1).2
        have h3 : r₁ / p ^ ((b + 1) * t) = r₂ / p ^ ((b + 1) * t) := (Prod.mk.inj heq).2
        have hq_eq : r₁ / p ^ (b * t) = r₂ / p ^ (b * t) := by
          have hd1 := Nat.div_add_mod (r₁ / p ^ (b * t)) (p ^ t)
          have hd2 := Nat.div_add_mod (r₂ / p ^ (b * t)) (p ^ t)
          rw [Nat.div_div_eq_div_mul, hpow_step] at hd1 hd2
          rw [h3, h2] at hd1
          exact hd1.symm.trans hd2
        have hd1 := Nat.div_add_mod r₁ (p ^ (b * t))
        have hd2 := Nat.div_add_mod r₂ (p ^ (b * t))
        rw [hq_eq, h1] at hd1
        exact hd1.symm.trans hd2
    calc (Block b).card ≤ (p ^ (b * t) * Low.card) * p ^ ((B - b) * t) := hcard_le
      _ = Low.card * (p ^ (b * t) * p ^ ((B - b) * t)) := by ring
      _ = Low.card * p ^ (B * t) := by rw [hpow_mid]
      _ ≤ ((p + 1) / 2) ^ t * p ^ (B * t) := Nat.mul_le_mul_right _ (low_digits_card p t hp2)
  have hBad2_card : Bad2.card ≤ (B + 1) * (((p + 1) / 2) ^ t * p ^ (B * t)) := by
    calc Bad2.card ≤ ((range (B + 1)).biUnion Block).card := card_le_card hBad2_sub
      _ ≤ ∑ b ∈ range (B + 1), (Block b).card := card_biUnion_le
      _ ≤ ∑ _b ∈ range (B + 1), (((p + 1) / 2) ^ t * p ^ (B * t)) := sum_le_sum hBlock_card
      _ = (B + 1) * (((p + 1) / 2) ^ t * p ^ (B * t)) := by rw [sum_const, card_range, smul_eq_mul]
  have hBad2 : 2 * c * Bad2.card ≤ p ^ h := by
    have h32 : 3 * ((p + 1) / 2) ≤ 2 * p := by omega
    have h2cB : 2 * c * (B + 1) ≤ K := by dsimp only [K]; omega
    have hKpow : K * 2 ^ t ≤ 3 ^ t := mul_two_pow_two_mul_le_three_pow K
    have hph_eq : p ^ t * p ^ (B * t) = p ^ h := by
      rw [← pow_add]; congr 1; dsimp only [h]; ring
    have hmul : 3 ^ t * (2 * c * Bad2.card) ≤ 3 ^ t * p ^ h := by
      calc 3 ^ t * (2 * c * Bad2.card)
          ≤ 3 ^ t * (2 * c * ((B + 1) * (((p + 1) / 2) ^ t * p ^ (B * t)))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hBad2_card)
        _ = (2 * c * (B + 1)) * ((3 * ((p + 1) / 2)) ^ t * p ^ (B * t)) := by
            rw [mul_pow]; ring
        _ ≤ K * ((2 * p) ^ t * p ^ (B * t)) :=
            Nat.mul_le_mul h2cB (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h32 t))
        _ = (K * 2 ^ t) * (p ^ t * p ^ (B * t)) := by rw [mul_pow]; ring
        _ ≤ 3 ^ t * p ^ h := by rw [hph_eq]; exact Nat.mul_le_mul_right _ hKpow
    exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by decide) t)
  -- Step 4: Combine Bad1 and Bad2
  have hBad_card : Bad.card ≤ Bad1.card + Bad2.card :=
    (card_le_card hBad_sub).trans (card_union_le Bad1 Bad2)
  have h2c : 2 * c * Bad.card ≤ 2 * p ^ h := by
    calc 2 * c * Bad.card ≤ 2 * c * (Bad1.card + Bad2.card) := Nat.mul_le_mul_left _ hBad_card
      _ = 2 * c * Bad1.card + 2 * c * Bad2.card := by ring
      _ ≤ p ^ h + p ^ h := Nat.add_le_add hBad1 hBad2
      _ = 2 * p ^ h := by ring
  have hfinal : c * Bad.card ≤ p ^ h := by
    have : 2 * (c * Bad.card) ≤ 2 * p ^ h := by simpa [mul_assoc] using h2c
    omega
  exact hfinal

end OMA.Proof_Erdos396_Up99246_H2

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R3_H3_R2.H2 :=
  OMA.Proof_Erdos396_Up99246_H2.solution_aux
