import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R2

/-!
# Proof of Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R1.H2.R2.H2.R2.H1

Every `t < T = 2^(d * L)` passing above `2^L` but failing above `B` fails at some prime
`p ∈ (B, 2^L)` and residue `i ≤ k`. Partition primes `p ∈ (B, 2^L)` into dyadic shells
`Q_m = {p prime : 2^m ≤ p < 2^(m + 1)}` (`1 ≤ m < L`), which satisfy `m * Q_m.card ≤ 2 * 2^m`
by the central binomial bound (`∏_{p ∈ Q_m} p ∣ (2^(m+1)).choose (2^m) ≤ 4^(2^m)`).
For `p ∈ Q_m`, setting `s = d * L / (m + 1)` gives `p ^ s ≤ T`, `Coprime M (p ^ s)`,
and at most `((p + 1) / 2) ^ (s - 1)` carry-free residues mod `p ^ s` with `u % p = i`,
so at most `(2 * T / p) * (2 / 3) ^ (s - 1)` bad `t < T`. Grouping shells `m` by
`r = Nat.log 2 (L / (m + 1))` gives `∑_{m in block r} 1 / m ≤ 2` and `s ≥ d * 2^r ≥ d * (r + 1)`,
so the total bad count is at most `16 * (k + 1) * T * (2 / 3) ^ (d - 1) ≤ T / 2 ^ h`.
-/

namespace OMA.Proof_Erdos396_Up90000_H1

open Finset
open scoped Classical

private noncomputable def lowSet (p i s : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun u => u % p = i ∧ ∀ r ∈ Ico 1 s, 2 * ((u / p ^ r) % p) < p)
    (fun _ => Classical.propDecidable _) (range (p ^ s))

private lemma mem_lowSet {p i s u : ℕ} :
    u ∈ lowSet p i s ↔ u < p ^ s ∧ u % p = i ∧ ∀ r ∈ Ico 1 s, 2 * ((u / p ^ r) % p) < p := by
  unfold lowSet
  rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _), Finset.mem_range]

private lemma dyadic_prime_card {Q : Finset ℕ} {m : ℕ} (hm : 1 ≤ m)
    (hQ : ∀ p ∈ Q, p.Prime ∧ 2 ^ m ≤ p ∧ p < 2 ^ (m + 1)) :
    m * Q.card ≤ 2 * 2 ^ m := by
  by_cases hm1 : m = 1
  · subst hm1
    have hsub : Q ⊆ ({2, 3} : Finset ℕ) := by
      intro p hp
      have := (hQ p hp).2
      simp only [mem_insert, mem_singleton]
      omega
    have hcard : Q.card ≤ 2 := (Finset.card_le_card hsub).trans (by decide)
    omega
  · have h2m : 2 ≤ m := by omega
    let N := 2 ^ m
    have h4 : 4 ≤ N := Nat.pow_le_pow_right (by decide : 0 < 2) h2m
    have hlt : ∀ p ∈ Q, N < p := by
      intro p hp
      obtain ⟨hpr, hlo, _⟩ := hQ p hp
      refine lt_of_le_of_ne hlo ?_
      intro heq
      have h2dvd : 2 ∣ p := heq ▸ dvd_pow_self 2 (by omega : m ≠ 0)
      rcases (Nat.dvd_prime hpr).mp h2dvd with h | h <;> omega
    have hdvd : (∏ p ∈ Q, p) ∣ (N + N).choose N :=
      prod_primes_dvd _ (fun p hp => (hQ p hp).1.prime) (fun p hp =>
        (hQ p hp).1.dvd_choose_add (hlt p hp) (hlt p hp) (by
          have hhi := (hQ p hp).2.2
          rw [pow_succ] at hhi
          dsimp [N]; omega))
    have hcap := Nat.le_of_dvd (Nat.choose_pos (Nat.le_add_right N N)) hdvd
    have hwt : (2 ^ m) ^ Q.card ≤ ∏ p ∈ Q, p := by
      simpa only [Finset.prod_const] using Finset.prod_le_prod' (fun p hp => (hQ p hp).2.1)
    have hexp : 2 ^ (m * Q.card) ≤ 2 ^ (2 * 2 ^ m) := by
      calc 2 ^ (m * Q.card) = (2 ^ m) ^ Q.card := pow_mul 2 m Q.card
        _ ≤ (N + N).choose N := hwt.trans hcap
        _ ≤ 2 ^ (N + N) := Nat.choose_le_two_pow (N + N) N
        _ = 2 ^ (2 * 2 ^ m) := by dsimp [N]; rw [two_mul]
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hexp

private lemma low_digits_card (p i : ℕ) (hp : 2 ≤ p) (hi : i < p) :
    ∀ s : ℕ, 1 ≤ s → (lowSet p i s).card ≤ ((p + 1) / 2) ^ (s - 1) := by
  intro s hs
  obtain ⟨d, rfl⟩ : ∃ d, s = d + 1 := ⟨s - 1, by omega⟩
  clear hs
  simp only [Nat.add_sub_cancel]
  induction d with
  | zero =>
    simp only [pow_zero]
    have hsub : lowSet p i 1 ⊆ {i} := by
      intro u hu
      rcases mem_lowSet.mp hu with ⟨hu_r, hu_mod, _⟩
      have hlt : u < p := by simpa only [pow_one] using hu_r
      rw [Nat.mod_eq_of_lt hlt] at hu_mod
      exact mem_singleton.mpr hu_mod
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
  | succ d ih =>
    set S1 := lowSet p i (d + 1 + 1)
    set S0 := lowSet p i (d + 1)
    have hpd_pos : 0 < p ^ (d + 1) := pow_pos (by omega) (d + 1)
    have hinj : Set.InjOn (fun u => (u / p ^ (d + 1), u % p ^ (d + 1))) (S1 : Set ℕ) := by
      intro u₁ _ u₂ _ heq
      have h1 : u₁ / p ^ (d + 1) = u₂ / p ^ (d + 1) := (Prod.mk.inj heq).1
      have h2 : u₁ % p ^ (d + 1) = u₂ % p ^ (d + 1) := (Prod.mk.inj heq).2
      have hd1 := Nat.div_add_mod u₁ (p ^ (d + 1))
      have hd2 := Nat.div_add_mod u₂ (p ^ (d + 1))
      rw [h1, h2] at hd1
      exact hd1.symm.trans hd2
    have himg : S1.image (fun u => (u / p ^ (d + 1), u % p ^ (d + 1))) ⊆
        range ((p + 1) / 2) ×ˢ S0 := by
      intro x hx
      rcases mem_image.mp hx with ⟨u, huS1, rfl⟩
      rcases mem_lowSet.mp huS1 with ⟨hu_lt', hu_i, hu_dig⟩
      have hq_lt : u / p ^ (d + 1) < p := by
        rw [pow_succ] at hu_lt'
        exact (Nat.div_lt_iff_lt_mul hpd_pos).mpr (by simpa [mul_comm] using hu_lt')
      have htop : 2 * (u / p ^ (d + 1)) < p := by
        have h := hu_dig (d + 1) (mem_Ico.mpr ⟨by omega, by omega⟩)
        rwa [Nat.mod_eq_of_lt hq_lt] at h
      refine mem_product.mpr ⟨mem_range.mpr (by omega), mem_lowSet.mpr ⟨Nat.mod_lt u hpd_pos, ?_, ?_⟩⟩
      · have hp_dvd : p ∣ p ^ (d + 1) := dvd_pow_self p (by omega)
        rwa [Nat.mod_mod_of_dvd u hp_dvd]
      · intro r hr
        rcases mem_Ico.mp hr with ⟨hr1, hr2⟩
        have hdig := hu_dig r (mem_Ico.mpr ⟨hr1, by omega⟩)
        have hpr_pos : 0 < p ^ r := pow_pos (by omega) r
        have hpr_dvd : p ^ (r + 1) ∣ p ^ (d + 1) := Nat.pow_dvd_pow p (by omega)
        have hmod_eq : (u % p ^ (d + 1)) / p ^ r % p = (u / p ^ r) % p := by
          have h1 : (u % p ^ (d + 1)) % p ^ (r + 1) = u % p ^ (r + 1) :=
            Nat.mod_mod_of_dvd u hpr_dvd
          have h2 : ∀ a : ℕ, (a % p ^ (r + 1)) / p ^ r = (a / p ^ r) % p := by
            intro a
            have hdiv := Nat.div_add_mod a (p ^ (r + 1))
            have hmod_lt := Nat.mod_lt a (pow_pos (by omega : 0 < p) (r + 1))
            have ha_div : a / p ^ r = (a % p ^ (r + 1)) / p ^ r + p * (a / p ^ (r + 1)) := by
              have hmul : p ^ (r + 1) * (a / p ^ (r + 1)) = p ^ r * (p * (a / p ^ (r + 1))) := by
                rw [pow_succ]; ring
              conv_lhs => rw [← hdiv, add_comm, hmul]
              exact Nat.add_mul_div_left _ _ hpr_pos
            rw [ha_div, Nat.add_mul_mod_self_left]
            have hlt_p : (a % p ^ (r + 1)) / p ^ r < p := by
              rw [Nat.div_lt_iff_lt_mul hpr_pos, ← pow_succ']
              exact hmod_lt
            exact (Nat.mod_eq_of_lt hlt_p).symm
          rw [← h2 (u % p ^ (d + 1)), h1, h2 u]
        rwa [hmod_eq]
    calc S1.card
        = (S1.image (fun u => (u / p ^ (d + 1), u % p ^ (d + 1)))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (range ((p + 1) / 2) ×ˢ S0).card := Finset.card_le_card himg
      _ = ((p + 1) / 2) * S0.card := by rw [Finset.card_product, Finset.card_range]
      _ ≤ ((p + 1) / 2) * ((p + 1) / 2) ^ d := Nat.mul_le_mul_left _ ih
      _ = ((p + 1) / 2) ^ (d + 1) := (pow_succ' _ _).symm

private lemma affine_residue_fiber_le (T M q u : ℕ) (hM1 : 1 ≤ M) (_hq : 0 < q) (hcop : Nat.Coprime M q) :
    ((range T).filter (fun t => (M * (t + 1) - 1) % q = u)).card ≤ T / q + 1 := by
  set S := (range T).filter (fun t => (M * (t + 1) - 1) % q = u)
  by_cases hne : S.Nonempty
  · let t₀ := S.min' hne
    have ht₀S : t₀ ∈ S := S.min'_mem hne
    have ht₀_mod : (M * (t₀ + 1) - 1) % q = u := (mem_filter.mp ht₀S).2
    have hdvd_diff : ∀ t ∈ S, t₀ ≤ t ∧ q ∣ t - t₀ := by
      intro t ht
      have hle : t₀ ≤ t := S.min'_le t ht
      have ht_mod : (M * (t + 1) - 1) % q = u := (mem_filter.mp ht).2
      have hme : M * (t₀ + 1) - 1 ≡ M * (t + 1) - 1 [MOD q] := ht₀_mod.trans ht_mod.symm
      have hge1 : 1 ≤ M * (t₀ + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t₀) |>.trans' hM1
      have hge2 : M * (t₀ + 1) ≤ M * (t + 1) := Nat.mul_le_mul_left M (Nat.succ_le_succ hle)
      have hsub : (M * (t + 1) - 1) - (M * (t₀ + 1) - 1) = M * (t - t₀) := by
        have hmul : M * (t - t₀) + M * (t₀ + 1) = M * (t + 1) := by
          rw [← Nat.mul_add]; congr 1; omega
        omega
      have hdvd_mul : q ∣ M * (t - t₀) := by
        rw [← hsub]
        exact (Nat.modEq_iff_dvd' (by omega)).mp hme
      exact ⟨hle, hcop.symm.dvd_of_dvd_mul_left hdvd_mul⟩
    have hinj : Set.InjOn (fun t => (t - t₀) / q) (S : Set ℕ) := by
      intro t₁ ht₁ t₂ ht₂ heq
      dsimp only at heq
      obtain ⟨hle1, hd1⟩ := hdvd_diff t₁ ht₁
      obtain ⟨hle2, hd2⟩ := hdvd_diff t₂ ht₂
      have hdiff : t₁ - t₀ = t₂ - t₀ := by
        calc t₁ - t₀ = q * ((t₁ - t₀) / q) := (Nat.mul_div_cancel' hd1).symm
          _ = q * ((t₂ - t₀) / q) := by rw [heq]
          _ = t₂ - t₀ := Nat.mul_div_cancel' hd2
      omega
    have himg : S.image (fun t => (t - t₀) / q) ⊆ range (T / q + 1) := by
      intro z hz
      rcases mem_image.mp hz with ⟨t, htS, rfl⟩
      have htT : t < T := mem_range.mp (mem_filter.mp htS).1
      have hle : (t - t₀) / q ≤ T / q := Nat.div_le_div_right (by omega : t - t₀ ≤ T)
      exact mem_range.mpr (by omega)
    calc S.card = (S.image (fun t => (t - t₀) / q)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (range (T / q + 1)).card := Finset.card_le_card himg
      _ = T / q + 1 := Finset.card_range _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

private lemma single_prime_bad_le {T M p i s : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hi : i < p) (hM_pos : 1 ≤ M) (hiM : i < M)
    (hcop : Nat.Coprime M p) (hs : 1 ≤ s) (hps_le : p ^ s ≤ T) :
    (((range T).filter (fun t =>
        p ∣ M * (t + 1) - 1 - i ∧ ∀ j : ℕ, 2 ≤ j → 2 * ((M * (t + 1) - 1) % p ^ j) < p ^ j)).card : ℚ) ≤
      (2 * (T : ℚ) / (p : ℚ)) * ((2 : ℚ) / 3) ^ (s - 1) := by
  let U := lowSet p i s
  let A := (range T).filter (fun t =>
    p ∣ M * (t + 1) - 1 - i ∧ ∀ j : ℕ, 2 ≤ j → 2 * ((M * (t + 1) - 1) % p ^ j) < p ^ j)
  have hsub : A ⊆ U.biUnion (fun u => (range T).filter (fun t => (M * (t + 1) - 1) % p ^ s = u)) := by
    intro t ht
    rcases mem_filter.mp ht with ⟨htT, hdvd, hnoc⟩
    let n := M * (t + 1) - 1
    let u := n % p ^ s
    have hps_pos : 0 < p ^ s := pow_pos hp.pos s
    have hu_lt : u < p ^ s := Nat.mod_lt n hps_pos
    have hp_ps : p ∣ p ^ s := dvd_pow_self p (by omega)
    have hu_mod : u % p = i := by
      have hn_ge : i ≤ n := by
        have : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
        dsimp only [n]; omega
      have h1 : u % p = n % p := Nat.mod_mod_of_dvd n hp_ps
      rw [h1]
      obtain ⟨q, hq⟩ := hdvd
      have hn_eq : n = i + p * q := by omega
      rw [hn_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
    have hu_dig : ∀ r ∈ Ico 1 s, 2 * ((u / p ^ r) % p) < p := by
      intro r hr
      rcases mem_Ico.mp hr with ⟨hr1, hrs⟩
      have hnoc_r := hnoc (r + 1) (by omega)
      have hpr1_dvd : p ^ (r + 1) ∣ p ^ s := Nat.pow_dvd_pow p (by omega)
      have hmod_eq : u % p ^ (r + 1) = n % p ^ (r + 1) := Nat.mod_mod_of_dvd n hpr1_dvd
      have hdiv_ge : p ^ r * ((u / p ^ r) % p) ≤ u % p ^ (r + 1) := by
        have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
        have h1 : (u % p ^ (r + 1)) / p ^ r = (u / p ^ r) % p := by
          have hdiv := Nat.div_add_mod u (p ^ (r + 1))
          have hmlt := Nat.mod_lt u (pow_pos hp.pos (r + 1))
          have hu_div : u / p ^ r = (u % p ^ (r + 1)) / p ^ r + p * (u / p ^ (r + 1)) := by
            have hmul : p ^ (r + 1) * (u / p ^ (r + 1)) = p ^ r * (p * (u / p ^ (r + 1))) := by
              rw [pow_succ]; ring
            conv_lhs => rw [← hdiv, add_comm, hmul]
            exact Nat.add_mul_div_left _ _ hpr_pos
          rw [hu_div, Nat.add_mul_mod_self_left]
          have hltp : (u % p ^ (r + 1)) / p ^ r < p := by
            rw [Nat.div_lt_iff_lt_mul hpr_pos, ← pow_succ']; exact hmlt
          exact (Nat.mod_eq_of_lt hltp).symm
        rw [← h1]
        exact Nat.mul_div_le (u % p ^ (r + 1)) (p ^ r)
      have hmul_lt : p ^ r * (2 * ((u / p ^ r) % p)) < p ^ r * p := by
        have h1 : 2 * (p ^ r * ((u / p ^ r) % p)) = p ^ r * (2 * ((u / p ^ r) % p)) := by ring
        have h2 : p ^ (r + 1) = p ^ r * p := pow_succ p r
        rw [hmod_eq] at hdiv_ge
        dsimp only [n] at hdiv_ge
        omega
      exact Nat.lt_of_mul_lt_mul_left hmul_lt
    exact mem_biUnion.mpr ⟨u, mem_lowSet.mpr ⟨hu_lt, hu_mod, hu_dig⟩,
      mem_filter.mpr ⟨htT, rfl⟩⟩
  have hps_pos : 0 < p ^ s := pow_pos hp.pos s
  have hcard_nat : A.card ≤ U.card * (T / p ^ s + 1) := by
    calc A.card
        ≤ (U.biUnion (fun u => (range T).filter (fun t => (M * (t + 1) - 1) % p ^ s = u))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ u ∈ U, ((range T).filter (fun t => (M * (t + 1) - 1) % p ^ s = u)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ U, (T / p ^ s + 1) :=
          Finset.sum_le_sum fun u _ =>
            affine_residue_fiber_le T M (p ^ s) u hM_pos hps_pos (hcop.pow_right s)
      _ = U.card * (T / p ^ s + 1) := by simp
  have hU_card : U.card ≤ ((p + 1) / 2) ^ (s - 1) :=
    low_digits_card p i hp.two_le hi s hs
  have hTdiv : T / p ^ s + 1 ≤ 2 * (T / p ^ s) := by
    have h1 : 1 ≤ T / p ^ s := (Nat.le_div_iff_mul_le hps_pos).mpr (by simpa using hps_le)
    omega
  have hnat_le : A.card ≤ ((p + 1) / 2) ^ (s - 1) * (2 * (T / p ^ s)) :=
    hcard_nat.trans (Nat.mul_le_mul hU_card hTdiv)
  have hpQ : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos
  have hpsQ : (0 : ℚ) < ((p : ℚ) ^ s) := pow_pos hpQ s
  have hdivQ : ((T / p ^ s : ℕ) : ℚ) ≤ (T : ℚ) / (p : ℚ) ^ s := by
    rw [le_div_iff₀ hpsQ]
    exact_mod_cast Nat.div_mul_le_self T (p ^ s)
  have hhalfQ : (((p + 1) / 2 : ℕ) : ℚ) ≤ ((p : ℚ) + 1) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 2)]
    have h1 : ((p + 1) / 2) * 2 ≤ p + 1 := Nat.div_mul_le_self (p + 1) 2
    exact_mod_cast h1
  have hratio : (((p : ℚ) + 1) / 2) / (p : ℚ) ≤ (2 : ℚ) / 3 := by
    have hp3Q : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
    rw [div_le_div_iff₀ hpQ (by norm_num : (0 : ℚ) < 3)]
    linarith
  have hpow_split : (p : ℚ) ^ s = (p : ℚ) * (p : ℚ) ^ (s - 1) := by
    conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
  calc (A.card : ℚ)
      ≤ (((p + 1) / 2 : ℕ) : ℚ) ^ (s - 1) * (2 * ((T / p ^ s : ℕ) : ℚ)) := by
        exact_mod_cast hnat_le
    _ ≤ (((p : ℚ) + 1) / 2) ^ (s - 1) * (2 * ((T : ℚ) / (p : ℚ) ^ s)) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hhalfQ _)
          (mul_le_mul_of_nonneg_left hdivQ (by norm_num)) (by positivity) (by positivity)
    _ = (2 * (T : ℚ) / (p : ℚ)) * ((((p : ℚ) + 1) / 2) / (p : ℚ)) ^ (s - 1) := by
        rw [hpow_split, div_mul_eq_div_div, div_pow (((p : ℚ) + 1) / 2) (p : ℚ)]
        ring
    _ ≤ (2 * (T : ℚ) / (p : ℚ)) * ((2 : ℚ) / 3) ^ (s - 1) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hratio _) (by positivity)

private lemma geom_half_sum_le (K : ℕ) :
    ∑ r ∈ range K, ((1 : ℚ) / 2) ^ r ≤ 2 := by
  have h : ∑ r ∈ range K, ((1 : ℚ) / 2) ^ r = 2 - 2 * ((1 : ℚ) / 2) ^ K := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h]
  have : (0 : ℚ) ≤ 2 * ((1 : ℚ) / 2) ^ K := by positivity
  linarith

theorem solution_aux :
    OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R2.H1 := by
  classical
  intro k h d B M L hd hB hM hM_supp
  dsimp only
  set T := 2 ^ (d * L)
  set Bad := (range T).filter (fun t =>
    (∀ p : ℕ, p.Prime → 2 ^ L < p → ∀ i ≤ k, p ∣ M * (t + 1) - 1 - i →
      ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)) ∧
    ¬ ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, p ∣ M * (t + 1) - 1 - i →
      ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j))
  by_cases hL2 : L < 2
  · have h2L_le_B : 2 ^ L ≤ B := by
      have : 2 ^ L ≤ 2 := by
        interval_cases L <;> norm_num
      omega
    have hempty : Bad = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro t ht
      rcases (mem_filter.mp ht).2 with ⟨hpass, hfail⟩
      exact hfail (fun p hp hBp i hi hdvd => hpass p hp (by omega) i hi hdvd)
    rw [hempty, Finset.card_empty, mul_zero]
    exact Nat.zero_le T
  have hL : 2 ≤ L := by omega
  -- Cover Bad by shells m ∈ Ico 1 L, primes p ∈ Q m, residues i ≤ k
  let Q (m : ℕ) : Finset ℕ :=
    (Ico (2 ^ m) (2 ^ (m + 1))).filter (fun p => p.Prime ∧ B < p)
  let E (p i : ℕ) : Finset ℕ :=
    (range T).filter (fun t =>
      p ∣ M * (t + 1) - 1 - i ∧ ∀ j : ℕ, 2 ≤ j → 2 * ((M * (t + 1) - 1) % p ^ j) < p ^ j)
  have hcover : Bad ⊆ (Ico 1 L).biUnion (fun m => (Q m).biUnion (fun p => (range (k + 1)).biUnion (fun i => E p i))) := by
    intro t ht
    rcases mem_filter.mp ht with ⟨htT, hpass, hfail⟩
    push_neg at hfail
    obtain ⟨p, hp, hBp, i, hi, hdvd, hnoc⟩ := hfail
    have hp_le : p ≤ 2 ^ L := by
      by_contra hgt
      push_neg at hgt
      obtain ⟨j, hj2, hcarry⟩ := hpass p hp hgt i hi hdvd
      have := hnoc j hj2
      omega
    have hp_lt : p < 2 ^ L := by
      refine lt_of_le_of_ne hp_le ?_
      intro heq
      have h2dvd : 2 ∣ p := heq ▸ dvd_pow_self 2 (by omega : L ≠ 0)
      rcases (Nat.dvd_prime hp).mp h2dvd with h | h <;> omega
    let m := Nat.log 2 p
    have hm1 : 1 ≤ m := by
      have h3 : 2 ^ 1 ≤ p := by omega
      exact Nat.le_log_of_pow_le (by decide) h3
    have hmL : m < L := Nat.log_lt_of_lt_pow hp.ne_zero hp_lt
    have hp_lo : 2 ^ m ≤ p := Nat.pow_log_le_self 2 hp.ne_zero
    have hp_hi : p < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) p
    refine mem_biUnion.mpr ⟨m, mem_Ico.mpr ⟨hm1, hmL⟩, mem_biUnion.mpr ⟨p, ?_, ?_⟩⟩
    · exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hp_lo, hp_hi⟩, hp, hBp⟩
    · exact mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), mem_filter.mpr ⟨htT, hdvd, hnoc⟩⟩
  -- Bound each shell m in ℚ
  have hshell : ∀ m ∈ Ico 1 L,
      (((Q m).biUnion (fun p => (range (k + 1)).biUnion (fun i => E p i))).card : ℚ) ≤
        4 * ((k + 1 : ℕ) : ℚ) * (T : ℚ) * (1 / (m : ℚ)) * ((2 : ℚ) / 3) ^ (d * L / (m + 1) - 1) := by
    intro m hm
    rcases mem_Ico.mp hm with ⟨hm1, hmL⟩
    let s := d * L / (m + 1)
    have hs_ge_d : d ≤ s := by
      dsimp only [s]
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.mul_le_mul_left d (by omega : m + 1 ≤ L))
    have hs1 : 1 ≤ s := by omega
    have hper_p : ∀ p ∈ Q m,
        (((range (k + 1)).biUnion (fun i => E p i)).card : ℚ) ≤
          ((k + 1 : ℕ) : ℚ) * (2 * (T : ℚ) / (2 ^ m : ℚ)) * ((2 : ℚ) / 3) ^ (s - 1) := by
      intro p hpQ
      rcases mem_filter.mp hpQ with ⟨hpIco, hp, hBp⟩
      rcases mem_Ico.mp hpIco with ⟨hp_lo, hp_hi⟩
      have hps_le : p ^ s ≤ T := by
        calc p ^ s ≤ (2 ^ (m + 1)) ^ s := Nat.pow_le_pow_left hp_hi.le s
          _ = 2 ^ ((m + 1) * s) := (pow_mul 2 (m + 1) s).symm
          _ ≤ 2 ^ (d * L) := Nat.pow_le_pow_right (by decide) (Nat.mul_div_le (d * L) (m + 1))
      have hndvd : ¬ p ∣ M := fun hdvd => by have := hM_supp p hp hdvd; omega
      have hcop : Nat.Coprime M p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
      have hcard_le : ((range (k + 1)).biUnion (fun i => E p i)).card ≤
          ∑ i ∈ range (k + 1), (E p i).card := Finset.card_biUnion_le
      have h2m_pos : (0 : ℚ) < (2 ^ m : ℚ) := by positivity
      have hp_ge_2m : (2 ^ m : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_lo
      calc (((range (k + 1)).biUnion (fun i => E p i)).card : ℚ)
          ≤ ∑ i ∈ range (k + 1), ((E p i).card : ℚ) := by exact_mod_cast hcard_le
        _ ≤ ∑ _i ∈ range (k + 1), ((2 * (T : ℚ) / (p : ℚ)) * ((2 : ℚ) / 3) ^ (s - 1)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hik : i ≤ k := by have := mem_range.mp hi; omega
            exact single_prime_bad_le hp (by omega) (by omega) (by omega) (by omega) hcop hs1 hps_le
        _ = ((k + 1 : ℕ) : ℚ) * ((2 * (T : ℚ) / (p : ℚ)) * ((2 : ℚ) / 3) ^ (s - 1)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ((k + 1 : ℕ) : ℚ) * ((2 * (T : ℚ) / (2 ^ m : ℚ)) * ((2 : ℚ) / 3) ^ (s - 1)) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) h2m_pos hp_ge_2m)
                (by positivity)) (by positivity)
        _ = ((k + 1 : ℕ) : ℚ) * (2 * (T : ℚ) / (2 ^ m : ℚ)) * ((2 : ℚ) / 3) ^ (s - 1) := by ring
    have hQm_nat : m * (Q m).card ≤ 2 * 2 ^ m :=
      dyadic_prime_card hm1 fun p hpQ => by
        rcases mem_filter.mp hpQ with ⟨hpIco, hp, _⟩
        exact ⟨hp, (mem_Ico.mp hpIco).1, (mem_Ico.mp hpIco).2⟩
    have hmQ_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (by omega)
    have hQm_div : ((Q m).card : ℚ) / (2 ^ m : ℚ) ≤ 2 / (m : ℚ) := by
      have h2m_pos : (0 : ℚ) < (2 ^ m : ℚ) := by positivity
      rw [div_le_div_iff₀ h2m_pos hmQ_pos]
      have hcast : (m : ℚ) * ((Q m).card : ℚ) ≤ 2 * (2 ^ m : ℚ) := by exact_mod_cast hQm_nat
      linarith
    have hbiU_le : ((Q m).biUnion (fun p => (range (k + 1)).biUnion (fun i => E p i))).card ≤
        ∑ p ∈ Q m, ((range (k + 1)).biUnion (fun i => E p i)).card := Finset.card_biUnion_le
    calc (((Q m).biUnion (fun p => (range (k + 1)).biUnion (fun i => E p i))).card : ℚ)
        ≤ ∑ p ∈ Q m, (((range (k + 1)).biUnion (fun i => E p i)).card : ℚ) := by exact_mod_cast hbiU_le
      _ ≤ ∑ _p ∈ Q m, (((k + 1 : ℕ) : ℚ) * (2 * (T : ℚ) / (2 ^ m : ℚ)) * ((2 : ℚ) / 3) ^ (s - 1)) :=
          Finset.sum_le_sum hper_p
      _ = ((Q m).card : ℚ) * (((k + 1 : ℕ) : ℚ) * (2 * (T : ℚ) / (2 ^ m : ℚ)) * ((2 : ℚ) / 3) ^ (s - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (2 * ((k + 1 : ℕ) : ℚ) * (T : ℚ) * ((2 : ℚ) / 3) ^ (s - 1)) * (((Q m).card : ℚ) / (2 ^ m : ℚ)) := by ring
      _ ≤ (2 * ((k + 1 : ℕ) : ℚ) * (T : ℚ) * ((2 : ℚ) / 3) ^ (s - 1)) * (2 / (m : ℚ)) :=
          mul_le_mul_of_nonneg_left hQm_div (by positivity)
      _ = 4 * ((k + 1 : ℕ) : ℚ) * (T : ℚ) * (1 / (m : ℚ)) * ((2 : ℚ) / 3) ^ (s - 1) := by ring
  -- Group m ∈ Ico 1 L by r = Nat.log 2 (L / (m + 1))
  let R := Nat.log 2 L + 1
  let block (r : ℕ) : Finset ℕ :=
    (Ico 1 L).filter (fun m => Nat.log 2 (L / (m + 1)) = r)
  have hpart : (Ico 1 L : Finset ℕ) = (range R).biUnion block := by
    ext m
    simp only [mem_biUnion, mem_range, block, mem_filter]
    constructor
    · intro hm
      have hle : L / (m + 1) ≤ L := Nat.div_le_self L (m + 1)
      have hlog : Nat.log 2 (L / (m + 1)) ≤ Nat.log 2 L := Nat.log_mono_right hle
      exact ⟨Nat.log 2 (L / (m + 1)), by omega, hm, rfl⟩
    · rintro ⟨_, _, hm, _⟩; exact hm
  have hdisj : Set.PairwiseDisjoint (↑(range R)) block := by
    intro r₁ _ r₂ _ hne
    change Disjoint (block r₁) (block r₂)
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    exact hne ((mem_filter.mp hm1).2.symm.trans (mem_filter.mp hm2).2)
  have hblock_sum : ∀ r ∈ range R,
      ∑ m ∈ block r, ((1 / (m : ℚ)) * ((2 : ℚ) / 3) ^ (d * L / (m + 1) - 1)) ≤
        2 * ((2 : ℚ) / 3) ^ (d - 1) * ((1 : ℚ) / 2) ^ r := by
    intro r _
    by_cases hne : (block r).Nonempty
    · let a := L / 2 ^ (r + 1)
      let b := L / 2 ^ r
      have ha1 : 1 ≤ a := by
        obtain ⟨m, hm⟩ := hne
        rcases mem_filter.mp hm with ⟨hmI, hlog⟩
        rcases mem_Ico.mp hmI with ⟨hm1, hmL⟩
        have hpos_div : 0 < L / (m + 1) := Nat.div_pos (by omega) (by omega)
        have h2r_le : 2 ^ r ≤ L / (m + 1) := hlog ▸ Nat.pow_log_le_self 2 hpos_div.ne'
        have hmul : 2 ^ r * (m + 1) ≤ L := (Nat.le_div_iff_mul_le (by omega)).mp h2r_le
        have h2r1_le : 2 ^ (r + 1) ≤ L := by
          have : 2 ^ (r + 1) = 2 ^ r * 2 := pow_succ 2 r
          have : 2 ^ r * 2 ≤ 2 ^ r * (m + 1) := Nat.mul_le_mul_left _ (by omega)
          omega
        exact (Nat.le_div_iff_mul_le (pow_pos (by decide) _)).mpr (by simpa using h2r1_le)
      have hsub_ab : block r ⊆ Ico a b := by
        intro m hm
        rcases mem_filter.mp hm with ⟨hmI, hlog⟩
        rcases mem_Ico.mp hmI with ⟨hm1, hmL⟩
        have hpos_div : 0 < L / (m + 1) := Nat.div_pos (by omega) (by omega)
        have h2r_le : 2 ^ r ≤ L / (m + 1) := hlog ▸ Nat.pow_log_le_self 2 hpos_div.ne'
        have h2r1_gt : L / (m + 1) < 2 ^ (r + 1) := hlog ▸ Nat.lt_pow_succ_log_self (by decide) _
        have hmul_le : 2 ^ r * (m + 1) ≤ L := (Nat.le_div_iff_mul_le (by omega)).mp h2r_le
        have hmul_gt : L < 2 ^ (r + 1) * (m + 1) := by
          have := (Nat.div_lt_iff_lt_mul (by omega : 0 < m + 1)).mp h2r1_gt
          linarith
        have hmb : m + 1 ≤ b := (Nat.le_div_iff_mul_le (pow_pos (by decide) _)).mpr (by simpa [mul_comm] using hmul_le)
        have ham : a < m + 1 := (Nat.div_lt_iff_lt_mul (pow_pos (by decide) _)).mpr (by simpa [mul_comm] using hmul_gt)
        exact mem_Ico.mpr ⟨by omega, by omega⟩
      have hb_le : b ≤ 2 * a + 1 := by
        have hdiv_r : 2 ^ r * b + L % 2 ^ r = L := Nat.div_add_mod L (2 ^ r)
        have hdiv_r1 : 2 ^ (r + 1) * a + L % 2 ^ (r + 1) = L := Nat.div_add_mod L (2 ^ (r + 1))
        have hrem_r1 : L % 2 ^ (r + 1) < 2 ^ (r + 1) := Nat.mod_lt L (pow_pos (by decide) _)
        have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := pow_succ 2 r
        have hmul : 2 ^ r * b < 2 ^ r * (2 * a + 2) := by
          have : 2 ^ (r + 1) * a = 2 ^ r * (2 * a) := by rw [hpow]; ring
          have : 2 ^ r * (2 * a + 2) = 2 ^ r * (2 * a) + 2 ^ (r + 1) := by rw [hpow]; ring
          omega
        have := Nat.lt_of_mul_lt_mul_left hmul
        omega
      have hterm : ∀ m ∈ block r,
          (1 / (m : ℚ)) * ((2 : ℚ) / 3) ^ (d * L / (m + 1) - 1) ≤
            (1 / (a : ℚ)) * (((2 : ℚ) / 3) ^ (d - 1) * ((1 : ℚ) / 2) ^ r) := by
        intro m hm
        have hm_ab := mem_Ico.mp (hsub_ab hm)
        rcases mem_filter.mp hm with ⟨hmI, hlog⟩
        rcases mem_Ico.mp hmI with ⟨_, hmL⟩
        have hpos_div : 0 < L / (m + 1) := Nat.div_pos (by omega) (by omega)
        have h2r_le : 2 ^ r ≤ L / (m + 1) := hlog ▸ Nat.pow_log_le_self 2 hpos_div.ne'
        have hmul_le : 2 ^ r * (m + 1) ≤ L := (Nat.le_div_iff_mul_le (by omega)).mp h2r_le
        have hdm_le : d * (r + 1) ≤ d * L / (m + 1) := by
          have hr1 : r + 1 ≤ 2 ^ r := Nat.succ_le_of_lt (Nat.lt_two_pow_self)
          have h1 : d * (r + 1) * (m + 1) ≤ d * L := by
            calc d * (r + 1) * (m + 1) ≤ d * 2 ^ r * (m + 1) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left d hr1)
              _ = d * (2 ^ r * (m + 1)) := by ring
              _ ≤ d * L := Nat.mul_le_mul_left d hmul_le
          exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
        have hexp_ge : (d - 1) + d * r ≤ d * L / (m + 1) - 1 := by
          have : d * (r + 1) = d + d * r := by ring
          omega
        have hpow_le : ((2 : ℚ) / 3) ^ (d * L / (m + 1) - 1) ≤
            ((2 : ℚ) / 3) ^ (d - 1) * ((1 : ℚ) / 2) ^ r := by
          have hd2 : ((2 : ℚ) / 3) ^ d ≤ (1 : ℚ) / 2 := by
            calc ((2 : ℚ) / 3) ^ d ≤ ((2 : ℚ) / 3) ^ 2 :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
              _ ≤ (1 : ℚ) / 2 := by norm_num
          calc ((2 : ℚ) / 3) ^ (d * L / (m + 1) - 1)
              ≤ ((2 : ℚ) / 3) ^ ((d - 1) + d * r) :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_ge
            _ = ((2 : ℚ) / 3) ^ (d - 1) * (((2 : ℚ) / 3) ^ d) ^ r := by
                rw [pow_add, pow_mul]
            _ ≤ ((2 : ℚ) / 3) ^ (d - 1) * ((1 : ℚ) / 2) ^ r :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd2 r) (by positivity)
        have haQ_pos : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr (by omega)
        have hm_ge_a : (a : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm_ab.1
        exact mul_le_mul (one_div_le_one_div_of_le haQ_pos hm_ge_a) hpow_le (by positivity) (by positivity)
      have hcard_br : ((block r).card : ℚ) ≤ 2 * (a : ℚ) := by
        have h1 : (block r).card ≤ (Ico a b).card := Finset.card_le_card hsub_ab
        rw [Nat.card_Ico] at h1
        have h2 : b - a ≤ 2 * a := by omega
        exact_mod_cast h1.trans h2
      have haQ_pos : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr (by omega)
      calc ∑ m ∈ block r, ((1 / (m : ℚ)) * ((2 : ℚ) / 3) ^ (d * L / (m + 1) - 1))
          ≤ ∑ _m ∈ block r, ((1 / (a : ℚ)) * (((2 : ℚ) / 3) ^ (d - 1) * ((1 : ℚ) / 2) ^ r)) :=
            Finset.sum_le_sum hterm
        _ = ((block r).card : ℚ) * ((1 / (a : ℚ)) * (((2 : ℚ) / 3) ^ (d - 1) * ((1 : ℚ) / 2) ^ r)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (a : ℚ)) * ((1 / (a : ℚ)) * (((2 : ℚ) / 3) ^ (d - 1) * ((1 : ℚ) / 2) ^ r)) :=
            mul_le_mul_of_nonneg_right hcard_br (by positivity)
        _ = 2 * ((2 : ℚ) / 3) ^ (d - 1) * ((1 : ℚ) / 2) ^ r := by field_simp
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      positivity
  -- Assemble total bound in ℚ
  have hsum_Ico : ∑ m ∈ Ico 1 L, ((1 / (m : ℚ)) * ((2 : ℚ) / 3) ^ (d * L / (m + 1) - 1)) ≤
      4 * ((2 : ℚ) / 3) ^ (d - 1) := by
    rw [hpart, Finset.sum_biUnion hdisj]
    calc ∑ r ∈ range R, ∑ m ∈ block r, ((1 / (m : ℚ)) * ((2 : ℚ) / 3) ^ (d * L / (m + 1) - 1))
        ≤ ∑ r ∈ range R, (2 * ((2 : ℚ) / 3) ^ (d - 1) * ((1 : ℚ) / 2) ^ r) :=
          Finset.sum_le_sum hblock_sum
      _ = (2 * ((2 : ℚ) / 3) ^ (d - 1)) * ∑ r ∈ range R, ((1 : ℚ) / 2) ^ r := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * ((2 : ℚ) / 3) ^ (d - 1)) * 2 :=
          mul_le_mul_of_nonneg_left (geom_half_sum_le R) (by positivity)
      _ = 4 * ((2 : ℚ) / 3) ^ (d - 1) := by ring
  have hBad_Q : (Bad.card : ℚ) ≤ 16 * ((k + 1 : ℕ) : ℚ) * (T : ℚ) * ((2 : ℚ) / 3) ^ (d - 1) := by
    have hcard_le : Bad.card ≤
        ∑ m ∈ Ico 1 L, ((Q m).biUnion (fun p => (range (k + 1)).biUnion (fun i => E p i))).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    calc (Bad.card : ℚ)
        ≤ ∑ m ∈ Ico 1 L, (((Q m).biUnion (fun p => (range (k + 1)).biUnion (fun i => E p i))).card : ℚ) := by
          exact_mod_cast hcard_le
      _ ≤ ∑ m ∈ Ico 1 L, (4 * ((k + 1 : ℕ) : ℚ) * (T : ℚ) * (1 / (m : ℚ)) * ((2 : ℚ) / 3) ^ (d * L / (m + 1) - 1)) :=
          Finset.sum_le_sum hshell
      _ = (4 * ((k + 1 : ℕ) : ℚ) * (T : ℚ)) *
            ∑ m ∈ Ico 1 L, ((1 / (m : ℚ)) * ((2 : ℚ) / 3) ^ (d * L / (m + 1) - 1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring
      _ ≤ (4 * ((k + 1 : ℕ) : ℚ) * (T : ℚ)) * (4 * ((2 : ℚ) / 3) ^ (d - 1)) :=
          mul_le_mul_of_nonneg_left hsum_Ico (by positivity)
      _ = 16 * ((k + 1 : ℕ) : ℚ) * (T : ℚ) * ((2 : ℚ) / 3) ^ (d - 1) := by ring
  -- Exponent comparison: 2^h * 16 * (k + 1) * (2/3)^(d - 1) ≤ 1
  let c := Nat.clog 2 (8 * (k + 1))
  have hc_ge : 8 * (k + 1) ≤ 2 ^ c := Nat.le_pow_clog (by decide) (8 * (k + 1))
  have hd_ge : 2 * (h + c + 1) ≤ d - 1 := by omega
  have h23_le : ((2 : ℚ) / 3) ^ (d - 1) ≤ ((1 : ℚ) / 2) ^ (h + c + 1) := by
    calc ((2 : ℚ) / 3) ^ (d - 1)
        ≤ ((2 : ℚ) / 3) ^ (2 * (h + c + 1)) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hd_ge
      _ = (((2 : ℚ) / 3) ^ 2) ^ (h + c + 1) := pow_mul _ 2 _
      _ ≤ ((1 : ℚ) / 2) ^ (h + c + 1) :=
          pow_le_pow_left₀ (by positivity) (by norm_num) _
  have hfinal_Q : ((2 ^ h * Bad.card : ℕ) : ℚ) ≤ (T : ℚ) := by
    have hcoeff : (2 : ℚ) ^ h * (16 * ((k + 1 : ℕ) : ℚ)) * ((1 : ℚ) / 2) ^ (h + c + 1) ≤ 1 := by
      have hcQ : 8 * ((k + 1 : ℕ) : ℚ) ≤ (2 : ℚ) ^ c := by exact_mod_cast hc_ge
      have h1 : (2 : ℚ) ^ h * (16 * ((k + 1 : ℕ) : ℚ)) ≤ (2 : ℚ) ^ (h + c + 1) := by
        rw [pow_add, pow_add, pow_one]
        nlinarith [pow_pos (by norm_num : (0 : ℚ) < 2) h]
      calc (2 : ℚ) ^ h * (16 * ((k + 1 : ℕ) : ℚ)) * ((1 : ℚ) / 2) ^ (h + c + 1)
          ≤ (2 : ℚ) ^ (h + c + 1) * ((1 : ℚ) / 2) ^ (h + c + 1) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 1 := by rw [← mul_pow]; norm_num
    push_cast
    calc (2 : ℚ) ^ h * (Bad.card : ℚ)
        ≤ (2 : ℚ) ^ h * (16 * ((k + 1 : ℕ) : ℚ) * (T : ℚ) * ((2 : ℚ) / 3) ^ (d - 1)) :=
          mul_le_mul_of_nonneg_left hBad_Q (by positivity)
      _ ≤ (2 : ℚ) ^ h * (16 * ((k + 1 : ℕ) : ℚ) * (T : ℚ) * ((1 : ℚ) / 2) ^ (h + c + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h23_le (by positivity)) (by positivity)
      _ = ((2 : ℚ) ^ h * (16 * ((k + 1 : ℕ) : ℚ)) * ((1 : ℚ) / 2) ^ (h + c + 1)) * (T : ℚ) := by ring
      _ ≤ 1 * (T : ℚ) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = (T : ℚ) := one_mul _
  exact_mod_cast hfinal_Q

end OMA.Proof_Erdos396_Up90000_H1

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R2.H1 :=
  OMA.Proof_Erdos396_Up90000_H1.solution_aux
