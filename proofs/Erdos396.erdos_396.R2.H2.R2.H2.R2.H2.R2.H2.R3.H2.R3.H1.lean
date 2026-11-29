import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R3_H2_R3

/-!
# Proof of Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R3.H2.R3.H1

For any prime `p < (log₂(T+2))^a` and `i ≤ k`:
1. Any `t < T` with `(M * (t + 1) - 1) % p = i` and no carry for `q = (M * (t + 1) - 1 - i) / p`
   has `2 * ((q / p ^ r) % p) < p` for all `r`, and `q < M * T < p ^ d` where `d = log_p(M * T) + 1`.
2. Since `t ↦ q` is injective (`p * q + i + 1 = M * (t + 1)`), the count of failing `t < T` for
   fixed `(p, i)` is at most `((p + 1) / 2) ^ d ≤ (2 / 3) ^ d * p ^ d ≤ (2 / 3) ^ d_min * P0 * M * T`,
   where `d_min = (log₂ T) / (log₂ P0 + 1) ≤ d`.
3. Summing over `p < P0` and `i ≤ k` gives `U.card ≤ (k + 1) * M * P0 ^ 2 * (2 / 3) ^ d_min * T`,
   which is `≤ T / D` for all `T ≥ 2 ^ (2 ^ M0)`.
-/

namespace OMA.Proof_Erdos396_Up100429_H1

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

private lemma digit_mul_pow_le_mod (p r q : ℕ) (hp : 0 < p) :
    p ^ r * ((q / p ^ r) % p) ≤ q % p ^ (r + 1) := by
  have hpr_pos : 0 < p ^ r := pow_pos hp r
  have hdiv := Nat.div_add_mod q (p ^ (r + 1))
  have hmod_lt := Nat.mod_lt q (pow_pos hp (r + 1))
  have ha_div : q / p ^ r = (q % p ^ (r + 1)) / p ^ r + p * (q / p ^ (r + 1)) := by
    have hmul : p ^ (r + 1) * (q / p ^ (r + 1)) = p ^ r * (p * (q / p ^ (r + 1))) := by
      rw [pow_succ]; ring
    conv_lhs => rw [← hdiv, add_comm, hmul]
    exact Nat.add_mul_div_left _ _ hpr_pos
  have heq : (q / p ^ r) % p = (q % p ^ (r + 1)) / p ^ r := by
    rw [ha_div, Nat.add_mul_mod_self_left]
    have hlt_p : (q % p ^ (r + 1)) / p ^ r < p := by
      rw [Nat.div_lt_iff_lt_mul hpr_pos, ← pow_succ']; exact hmod_lt
    exact Nat.mod_eq_of_lt hlt_p
  rw [heq]
  exact Nat.mul_div_le (q % p ^ (r + 1)) (p ^ r)

private lemma succ_cube_le_two_pow : ∀ m : ℕ, 12 ≤ m → (m + 1) ^ 3 ≤ 2 ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h12 : m < 12
    · have : m = 11 := by omega
      subst this; decide
    · have ihm := ih (by omega)
      have hm12 : 12 ≤ m := by omega
      have hcube : 12 * m ^ 2 ≤ m ^ 3 := by
        calc 12 * m ^ 2 ≤ m * m ^ 2 := Nat.mul_le_mul_right _ hm12
          _ = m ^ 3 := by ring
      have hsq : 12 * m ≤ m ^ 2 := by
        calc 12 * m ≤ m * m := Nat.mul_le_mul_right _ hm12
          _ = m ^ 2 := (sq m).symm
      have hstep : (m + 1 + 1) ^ 3 ≤ 2 * (m + 1) ^ 3 := by
        have e1 : (m + 1 + 1) ^ 3 = m ^ 3 + 6 * m ^ 2 + 12 * m + 8 := by ring
        have e2 : 2 * (m + 1) ^ 3 = 2 * m ^ 3 + 6 * m ^ 2 + 6 * m + 2 := by ring
        omega
      rw [pow_succ' 2 m]
      exact hstep.trans (Nat.mul_le_mul_left 2 ihm)

private lemma pow_two_three_mono {d1 d2 : ℕ} (h : d1 ≤ d2) :
    3 ^ d1 * 2 ^ d2 ≤ 2 ^ d1 * 3 ^ d2 := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, pow_add]
  have h23 : 2 ^ e ≤ 3 ^ e := Nat.pow_le_pow_left (by decide) e
  calc 3 ^ d1 * (2 ^ d1 * 2 ^ e) = (3 ^ d1 * 2 ^ d1) * 2 ^ e := by ring
    _ ≤ (3 ^ d1 * 2 ^ d1) * 3 ^ e := Nat.mul_le_mul_left _ h23
    _ = 2 ^ d1 * (3 ^ d1 * 3 ^ e) := by ring

private lemma pow2_mul_le_pow3 (x y : ℕ) :
    2 ^ x * 2 ^ (2 * x + y) ≤ 3 ^ (2 * x + y) := by
  have h4 : (2 : ℕ) ^ (2 * x) = 4 ^ x := by rw [pow_mul]; norm_num
  have h8 : (2 : ℕ) ^ x * 4 ^ x = 8 ^ x := by rw [← mul_pow]; norm_num
  have h9 : (9 : ℕ) ^ x = 3 ^ (2 * x) := by rw [pow_mul]; norm_num
  calc 2 ^ x * 2 ^ (2 * x + y)
      = 2 ^ x * (2 ^ (2 * x) * 2 ^ y) := by rw [pow_add]
    _ = (2 ^ x * 4 ^ x) * 2 ^ y := by rw [h4, ← mul_assoc]
    _ = 8 ^ x * 2 ^ y := by rw [h8]
    _ ≤ 9 ^ x * 3 ^ y :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) x) (Nat.pow_le_pow_left (by decide) y)
    _ = 3 ^ (2 * x) * 3 ^ y := by rw [h9]
    _ = 3 ^ (2 * x + y) := (pow_add 3 (2 * x) y).symm

set_option maxHeartbeats 600000 in
theorem solution_aux :
    OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R3_H2_R3.H1 := by
  intro k M D a hM hD
  by_cases ha0 : a = 0
  · refine ⟨0, fun T _ => ⟨∅, by simp, fun t _ _ p hp hp_lt => ?_⟩⟩
    rw [ha0, pow_zero] at hp_lt
    have := hp.two_le
    omega
  have ha1 : 1 ≤ a := by omega
  let C : ℕ := D * (k + 1) * M + 1
  let A0 : ℕ := 2 * (C + 2 * a) * (a + 1) + 2
  let M0 : ℕ := A0 + 12
  refine ⟨2 ^ (2 ^ M0), fun T hT => ?_⟩
  have hM0_ge12 : 12 ≤ M0 := by dsimp only [M0]; omega
  have hT_pos : 0 < T := lt_of_lt_of_le (pow_pos (by decide) _) hT
  have hMT_pos : 0 < M * T := Nat.mul_pos (by omega) hT_pos
  let L : ℕ := Nat.log 2 (T + 2)
  have hL_ge : 2 ^ M0 ≤ L := Nat.le_log_of_pow_le (by decide) (by omega)
  let m : ℕ := Nat.log 2 L
  have hm_ge : M0 ≤ m := Nat.le_log_of_pow_le (by decide) hL_ge
  have hm_ge12 : 12 ≤ m := hM0_ge12.trans hm_ge
  have hm_pos : 0 < m := by omega
  have h2m_le_L : 2 ^ m ≤ L := Nat.pow_log_le_self 2 (by
    have : 0 < 2 ^ M0 := pow_pos (by decide) _
    omega)
  have hL_lt_2m1 : L < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) L
  have hL_ge_2 : 2 ≤ L := (show 2 ≤ 2 ^ M0 from
    (show 2 ^ 1 ≤ 2 ^ M0 from Nat.pow_le_pow_right (by decide) (by omega))).trans hL_ge
  have hlogT_ge : L - 1 ≤ Nat.log 2 T := by
    have h2L : 2 ^ L ≤ T + 2 := Nat.pow_log_le_self 2 (by omega)
    have h2Lm1 : 2 ^ (L - 1) + 2 ^ (L - 1) = 2 ^ L := by
      have : L - 1 + 1 = L := by omega
      conv_rhs => rw [← this, pow_succ, mul_two]
    have hge2 : 2 ≤ 2 ^ (L - 1) :=
      show 2 ^ 1 ≤ 2 ^ (L - 1) from Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.le_log_of_pow_le (by decide) (by omega)
  let P0 : ℕ := L ^ a
  have hP0_pos : 0 < P0 := pow_pos (by omega) a
  have hP0_le : P0 ≤ 2 ^ (a * (m + 1)) := by
    calc P0 = L ^ a := rfl
      _ ≤ (2 ^ (m + 1)) ^ a := Nat.pow_le_pow_left hL_lt_2m1.le a
      _ = 2 ^ (a * (m + 1)) := by rw [← pow_mul, mul_comm]
  let b : ℕ := Nat.log 2 P0 + 1
  have hb_pos : 0 < b := Nat.succ_pos _
  have hP0_lt_2b : P0 < 2 ^ b := Nat.lt_pow_succ_log_self (by decide) P0
  have hb_le : b ≤ a * (m + 1) + 1 := by
    have hlogP : Nat.log 2 P0 ≤ a * (m + 1) := by
      have hlt : P0 < 2 ^ (a * (m + 1) + 1) :=
        hP0_le.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
      exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hP0_pos.ne' hlt)
    dsimp only [b]; omega
  let d_min : ℕ := (Nat.log 2 T) / b
  let Bad : ℕ → ℕ → Finset ℕ := fun p i =>
    (range T).filter fun t =>
      p.Prime ∧ (M * (t + 1) - 1) % p = i ∧
        ∀ j : ℕ, 1 ≤ j → 2 * (((M * (t + 1) - 1 - i) / p) % p ^ j) < p ^ j
  let U : Finset ℕ := (range P0).biUnion fun p => (range (k + 1)).biUnion fun i => Bad p i
  -- Step 1: Bound each (Bad p i).card for p < P0, i ≤ k
  have hBad_bound : ∀ p ∈ range P0, ∀ i ∈ range (k + 1),
      3 ^ d_min * (Bad p i).card ≤ 2 ^ d_min * (P0 * M * T) := by
    intro p hpP0 i hik
    have hp_lt : p < P0 := mem_range.mp hpP0
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hik)
    by_cases hp : p.Prime
    · let d : ℕ := Nat.log p (M * T) + 1
      have hd_min_le_d : d_min ≤ d := by
        have hbd : b * d_min ≤ Nat.log 2 T := Nat.mul_div_le (Nat.log 2 T) b
        have hp_le_2b : p ≤ 2 ^ b := (hp_lt.trans hP0_lt_2b).le
        have hpd_le_MT : p ^ d_min ≤ M * T := by
          calc p ^ d_min ≤ (2 ^ b) ^ d_min := Nat.pow_le_pow_left hp_le_2b d_min
            _ = 2 ^ (b * d_min) := (pow_mul 2 b d_min).symm
            _ ≤ 2 ^ (Nat.log 2 T) := Nat.pow_le_pow_right (by decide) hbd
            _ ≤ T := Nat.pow_log_le_self 2 hT_pos.ne'
            _ ≤ M * T := Nat.le_mul_of_pos_left T (by omega)
        have hle_log : d_min ≤ Nat.log p (M * T) := Nat.le_log_of_pow_le hp.one_lt hpd_le_MT
        dsimp only [d]; omega
      let Low := (range (p ^ d)).filter fun c => ∀ r ∈ range d, 2 * ((c / p ^ r) % p) < p
      have hcard_low : (Bad p i).card ≤ Low.card := by
        refine card_le_card_of_injOn (fun t => (M * (t + 1) - 1 - i) / p) ?_ ?_
        · intro t ht
          rcases mem_filter.mp ht with ⟨htT, _, hmod, hnoc⟩
          have ht_lt : t < T := mem_range.mp htT
          let q := (M * (t + 1) - 1 - i) / p
          have hq_lt_MT : q < M * T := by
            have h1 : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
            have h2 : M * (t + 1) - 1 - i < M * T := by omega
            exact (Nat.div_le_self _ p).trans_lt h2
          have hq_lt_pd : q < p ^ d :=
            hq_lt_MT.trans (Nat.lt_pow_succ_log_self hp.one_lt (M * T))
          refine mem_filter.mpr ⟨mem_range.mpr hq_lt_pd, fun r _ => ?_⟩
          have h1 := digit_mul_pow_le_mod p r q hp.pos
          have h2 := hnoc (r + 1) (Nat.succ_pos r)
          have hmul : p ^ r * (2 * ((q / p ^ r) % p)) < p ^ r * p := by
            calc p ^ r * (2 * ((q / p ^ r) % p))
                = 2 * (p ^ r * ((q / p ^ r) % p)) := by ring
              _ ≤ 2 * (q % p ^ (r + 1)) := Nat.mul_le_mul_left 2 h1
              _ < p ^ (r + 1) := h2
              _ = p ^ r * p := pow_succ p r
          exact Nat.lt_of_mul_lt_mul_left hmul
        · intro t₁ ht₁ t₂ ht₂ heq
          rcases mem_filter.mp ht₁ with ⟨_, _, hmod1, _⟩
          rcases mem_filter.mp ht₂ with ⟨_, _, hmod2, _⟩
          have hrec : ∀ t : ℕ, (M * (t + 1) - 1) % p = i →
              p * ((M * (t + 1) - 1 - i) / p) + i + 1 = M * (t + 1) := by
            intro t hmt
            have hMt_ge : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
            let n := M * (t + 1) - 1
            have hdiv := Nat.mod_add_div n p
            rw [hmt] at hdiv
            have hni : n - i = p * (n / p) := by omega
            have hmul_div : p * ((n - i) / p) = n - i := by
              rw [hni, Nat.mul_div_cancel_left _ hp.pos]
            dsimp only [n] at hmul_div ⊢
            omega
          have e1 := hrec t₁ hmod1
          have e2 := hrec t₂ hmod2
          dsimp only at heq
          have hM_eq : M * (t₁ + 1) = M * (t₂ + 1) := by
            rw [← e1, ← e2, heq]
          have ht_eq := Nat.eq_of_mul_eq_mul_left (show 0 < M by omega) hM_eq
          omega
      have hcard_le : (Bad p i).card ≤ ((p + 1) / 2) ^ d :=
        hcard_low.trans (low_digits_card p d hp.two_le)
      have hpd_le : p ^ d ≤ P0 * M * T := by
        have h1 : p ^ (Nat.log p (M * T)) ≤ M * T := Nat.pow_log_le_self p hMT_pos.ne'
        calc p ^ d = p * p ^ (Nat.log p (M * T)) := pow_succ' p _
          _ ≤ P0 * (M * T) := Nat.mul_le_mul hp_lt.le h1
          _ = P0 * M * T := by ring
      have h32 : 3 * ((p + 1) / 2) ≤ 2 * p := by have := hp.two_le; omega
      have h3d : 3 ^ d * (Bad p i).card ≤ 2 ^ d * (P0 * M * T) := by
        calc 3 ^ d * (Bad p i).card ≤ 3 ^ d * ((p + 1) / 2) ^ d := Nat.mul_le_mul_left _ hcard_le
          _ = (3 * ((p + 1) / 2)) ^ d := (mul_pow _ _ _).symm
          _ ≤ (2 * p) ^ d := Nat.pow_le_pow_left h32 d
          _ = 2 ^ d * p ^ d := mul_pow 2 p d
          _ ≤ 2 ^ d * (P0 * M * T) := Nat.mul_le_mul_left _ hpd_le
      have hmul : 3 ^ d * (3 ^ d_min * (Bad p i).card) ≤ 3 ^ d * (2 ^ d_min * (P0 * M * T)) := by
        calc 3 ^ d * (3 ^ d_min * (Bad p i).card)
            = 3 ^ d_min * (3 ^ d * (Bad p i).card) := by ring
          _ ≤ 3 ^ d_min * (2 ^ d * (P0 * M * T)) := Nat.mul_le_mul_left _ h3d
          _ = (3 ^ d_min * 2 ^ d) * (P0 * M * T) := by ring
          _ ≤ (2 ^ d_min * 3 ^ d) * (P0 * M * T) :=
              Nat.mul_le_mul_right _ (pow_two_three_mono hd_min_le_d)
          _ = 3 ^ d * (2 ^ d_min * (P0 * M * T)) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by decide) d)
    · have hempty : Bad p i = ∅ :=
        filter_eq_empty_iff.mpr fun _ _ h => hp h.1
      rw [hempty, card_empty, mul_zero]
      exact Nat.zero_le _
  -- Step 2: Sum over p < P0 and i ≤ k
  have hU_bound : 3 ^ d_min * U.card ≤ (k + 1) * M * P0 ^ 2 * 2 ^ d_min * T := by
    have hU_le : U.card ≤ ∑ p ∈ range P0, ∑ i ∈ range (k + 1), (Bad p i).card :=
      card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le)
    calc 3 ^ d_min * U.card
        ≤ 3 ^ d_min * ∑ p ∈ range P0, ∑ i ∈ range (k + 1), (Bad p i).card :=
          Nat.mul_le_mul_left _ hU_le
      _ = ∑ p ∈ range P0, ∑ i ∈ range (k + 1), (3 ^ d_min * (Bad p i).card) := by
          simp_rw [mul_sum]
      _ ≤ ∑ _p ∈ range P0, ∑ _i ∈ range (k + 1), (2 ^ d_min * (P0 * M * T)) :=
          sum_le_sum fun p hp => sum_le_sum fun i hi => hBad_bound p hp i hi
      _ = P0 * ((k + 1) * (2 ^ d_min * (P0 * M * T))) := by
          simp [sum_const, smul_eq_mul]
      _ = (k + 1) * M * P0 ^ 2 * 2 ^ d_min * T := by ring
  -- Step 3: Show D * (k + 1) * M * P0 ^ 2 * 2 ^ d_min ≤ 3 ^ d_min
  let u : ℕ := C + 2 * a * (m + 1)
  have h2u_le_dmin : 2 * u ≤ d_min := by
    have h1 : 2 * u * b + 1 ≤ 2 ^ m := by
      have hu_le : u ≤ (C + 2 * a) * (m + 1) := by
        have hC : C ≤ C * (m + 1) := Nat.le_mul_of_pos_right C (Nat.succ_pos m)
        dsimp only [u]; nlinarith
      have hb_le' : b ≤ (a + 1) * (m + 1) := by
        have : 1 ≤ m + 1 := Nat.succ_pos m
        nlinarith
      have hprod : 2 * u * b ≤ 2 * (C + 2 * a) * (a + 1) * (m + 1) ^ 2 := by
        have hmul := Nat.mul_le_mul hu_le hb_le'
        nlinarith
      have h1_le : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos m)
      have hA0 : A0 ≤ m + 1 := by dsimp only [M0] at hm_ge; omega
      calc 2 * u * b + 1 ≤ 2 * (C + 2 * a) * (a + 1) * (m + 1) ^ 2 + 1 := by omega
        _ ≤ A0 * (m + 1) ^ 2 := by dsimp only [A0]; nlinarith
        _ ≤ (m + 1) * (m + 1) ^ 2 := Nat.mul_le_mul_right _ hA0
        _ = (m + 1) ^ 3 := by ring
        _ ≤ 2 ^ m := succ_cube_le_two_pow m hm_ge12
    have h2ub_le : 2 * u * b ≤ Nat.log 2 T := by omega
    exact (Nat.le_div_iff_mul_le hb_pos).mpr h2ub_le
  have hcoeff : D * ((k + 1) * M) * P0 ^ 2 * 2 ^ d_min ≤ 3 ^ d_min := by
    have hDM : D * ((k + 1) * M) ≤ 2 ^ C := by
      have hlt : D * (k + 1) * M ≤ C := by dsimp only [C]; omega
      calc D * ((k + 1) * M) = D * (k + 1) * M := by ring
        _ ≤ C := hlt
        _ ≤ 2 ^ C := Nat.lt_two_pow_self.le
    have hP0sq : P0 ^ 2 ≤ 2 ^ (2 * a * (m + 1)) := by
      have hexp : a * (m + 1) * 2 = 2 * a * (m + 1) := by ring
      calc P0 ^ 2 ≤ (2 ^ (a * (m + 1))) ^ 2 := Nat.pow_le_pow_left hP0_le 2
        _ = 2 ^ (a * (m + 1) * 2) := (pow_mul 2 (a * (m + 1)) 2).symm
        _ = 2 ^ (2 * a * (m + 1)) := by rw [hexp]
    have h2u_pow : D * ((k + 1) * M) * P0 ^ 2 ≤ 2 ^ u := by
      have hu_eq : C + 2 * a * (m + 1) = u := rfl
      calc D * ((k + 1) * M) * P0 ^ 2 ≤ 2 ^ C * 2 ^ (2 * a * (m + 1)) :=
            Nat.mul_le_mul hDM hP0sq
        _ = 2 ^ (C + 2 * a * (m + 1)) := (pow_add 2 C (2 * a * (m + 1))).symm
        _ = 2 ^ u := by rw [hu_eq]
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h2u_le_dmin
    calc D * ((k + 1) * M) * P0 ^ 2 * 2 ^ d_min
        ≤ 2 ^ u * 2 ^ d_min := Nat.mul_le_mul_right _ h2u_pow
      _ = 2 ^ u * 2 ^ (2 * u + r) := by rw [hr]
      _ ≤ 3 ^ (2 * u + r) := pow2_mul_le_pow3 u r
      _ = 3 ^ d_min := by rw [hr]
  have hDU : U.card * D ≤ T := by
    have hmul : 3 ^ d_min * (U.card * D) ≤ 3 ^ d_min * T := by
      calc 3 ^ d_min * (U.card * D) = D * (3 ^ d_min * U.card) := by ring
        _ ≤ D * ((k + 1) * M * P0 ^ 2 * 2 ^ d_min * T) := Nat.mul_le_mul_left D hU_bound
        _ = (D * ((k + 1) * M) * P0 ^ 2 * 2 ^ d_min) * T := by ring
        _ ≤ 3 ^ d_min * T := Nat.mul_le_mul_right T hcoeff
    exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by decide) d_min)
  refine ⟨U, (Nat.le_div_iff_mul_le hD).mpr hDU, ?_⟩
  intro t ht htU p hp hp_lt i hi hmod
  by_contra hno
  push Not at hno
  exact htU (mem_biUnion.mpr ⟨p, mem_range.mpr hp_lt,
    mem_biUnion.mpr ⟨i, mem_range.mpr (by omega),
      mem_filter.mpr ⟨mem_range.mpr ht, hp, hmod, hno⟩⟩⟩)

end OMA.Proof_Erdos396_Up100429_H1

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R3_H2_R3.H1 :=
  OMA.Proof_Erdos396_Up100429_H1.solution_aux
