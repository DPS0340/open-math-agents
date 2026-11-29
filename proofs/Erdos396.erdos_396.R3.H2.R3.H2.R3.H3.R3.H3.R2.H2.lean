import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3_H3_R2

/-!
# Proof of Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R3.H3.R2.H2

Exact characterization of prime powers `p ^ e` making `p ^ e ∣ n + 1` force
`∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ padicValNat p n.centralBinom` for all `n > k`:
- (`←`): If `k + 1 < p ^ e` and `padicValNat p (k + 1)! ≤ e`, then for any `n > k` with `p ^ e ∣ n + 1`,
  each `i ≤ k` has `padicValNat p (i + 1) < e`, so `padicValNat p (n - i) = padicValNat p (i + 1)`,
  giving LHS `= padicValNat p (k + 1)! ≤ e`. Meanwhile `n % p ^ j = p ^ j - 1` for every
  `1 ≤ j ≤ e`, giving at least `e` Kummer carries in `n.centralBinom`.
- (`→`): If `p ^ e ≤ k + 1`, test `n = p ^ m + p ^ e - 1` (`m = max (e + 2) (k + 2)`): `p ^ e ∣ n + 1`,
  Kummer carries occur only for `j ∈ Ico 1 (e + 1)` or `j = m + 1` (at most `e + 1`), yet at
  `i = p ^ e - 1 ≤ k` we have `n - i = p ^ m` with valuation `m ≥ e + 2`, contradiction.
  Once `k + 1 < p ^ e`, testing `n = p ^ e - 1 > k` has `padicValNat p n.centralBinom ≤ e` and
  LHS `= padicValNat p (k + 1)!`, giving `padicValNat p (k + 1)! ≤ e`.
-/

namespace OMA.Proof_Erdos396_Up97531_H2

open Finset

private lemma central_carry_count (n p b : ℕ) (hp : p.Prime) (hb : Nat.log p (2 * n) < b) :
    padicValNat p n.centralBinom =
      ((Ico 1 b).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  have : Fact p.Prime := ⟨hp⟩
  simpa only [Nat.centralBinom, two_mul] using
    padicValNat_choose' (p := p) (n := n) (k := n) (b := b) (by simpa only [two_mul] using hb)

private lemma sum_val_eq_fact {k n p e : ℕ} (hp : p.Prime) (hkn : k < n) (hke : k + 1 < p ^ e)
    (hdvd : p ^ e ∣ n + 1) :
    ∑ i ∈ range (k + 1), padicValNat p (n - i) = padicValNat p (k + 1).factorial := by
  have : Fact p.Prime := ⟨hp⟩
  have hterm : ∀ i ∈ range (k + 1), padicValNat p (n - i) = padicValNat p (i + 1) := by
    intro i hi
    have hik : i ≤ k := by have := mem_range.mp hi; omega
    set a := padicValNat p (i + 1)
    have hpa_le : p ^ a ≤ i + 1 := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have ha_lt_e : a < e := by
      by_contra hge
      push Not at hge
      have := Nat.pow_le_pow_right hp.pos hge
      omega
    have hpa1_dvd : p ^ (a + 1) ∣ n + 1 :=
      (pow_dvd_pow p ha_lt_e).trans hdvd
    have hpa_dvd_i : p ^ a ∣ i + 1 := pow_padicValNat_dvd
    have hpa1_ndvd_i : ¬ p ^ (a + 1) ∣ i + 1 := pow_succ_padicValNat_not_dvd (by omega)
    have hpa_dvd_ni : p ^ a ∣ n - i := by
      have h1 : p ^ a ∣ n + 1 := (pow_dvd_pow p (Nat.le_succ a)).trans hpa1_dvd
      simpa only [show n + 1 - (i + 1) = n - i by omega] using Nat.dvd_sub h1 hpa_dvd_i
    have hpa1_ndvd_ni : ¬ p ^ (a + 1) ∣ n - i := by
      intro hd
      have hsub := Nat.dvd_sub hpa1_dvd hd
      rw [show n + 1 - (n - i) = i + 1 by omega] at hsub
      exact hpa1_ndvd_i hsub
    have hge : a ≤ padicValNat p (n - i) := by
      rw [← Nat.factorization_def _ hp]
      exact (hp.pow_dvd_iff_le_factorization (by omega)).mp hpa_dvd_ni
    have hlt : padicValNat p (n - i) < a + 1 := by
      by_contra hle
      push Not at hle
      have hd : p ^ (a + 1) ∣ n - i := by
        rw [← Nat.factorization_def _ hp] at hle
        exact (hp.pow_dvd_iff_le_factorization (by omega)).mpr hle
      exact hpa1_ndvd_ni hd
    omega
  rw [sum_congr rfl hterm]
  have hprod : ∏ i ∈ range (k + 1), (i + 1) = (k + 1).factorial :=
    Finset.prod_range_add_one_eq_factorial (k + 1)
  rw [← hprod, ← Nat.factorization_def _ hp]
  have hrew : ∀ i ∈ range (k + 1), padicValNat p (i + 1) = (i + 1).factorization p :=
    fun i _ => (Nat.factorization_def (i + 1) hp).symm
  rw [sum_congr rfl hrew, Nat.factorization_prod (fun i _ => Nat.succ_ne_zero i),
    Finsupp.finsetSum_apply]

theorem solution_aux :
    OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3_H3_R2.H2 := by
  intro k p e hp
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hall
    -- Step 1: prove k + 1 < p ^ e
    have hke : k + 1 < p ^ e := by
      by_contra hge
      push Not at hge
      let m := max (e + 2) (k + 2)
      let n := p ^ m + p ^ e - 1
      have hpe_pos : 1 ≤ p ^ e := pow_pos hp.pos e
      have hpm_gt : k < p ^ m := by
        have h1 : m < 2 ^ m := Nat.lt_two_pow_self
        have h2 : 2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hp.two_le m
        dsimp [m] at *; omega
      have hkn : k < n := by dsimp [n]; omega
      have hdvd : p ^ e ∣ n + 1 := by
        have hn1 : n + 1 = p ^ m + p ^ e := by dsimp [n]; omega
        rw [hn1]
        exact dvd_add (pow_dvd_pow p (by dsimp [m]; omega)) dvd_rfl
      have hle_tot := hall n hkn hdvd
      -- Lower bound LHS by single term i = p ^ e - 1 ≤ k
      have hi_mem : p ^ e - 1 ∈ range (k + 1) := mem_range.mpr (by omega)
      have hni_eq : n - (p ^ e - 1) = p ^ m := by dsimp [n]; omega
      have hlhs_ge : m ≤ ∑ i ∈ range (k + 1), padicValNat p (n - i) := by
        calc m = padicValNat p (p ^ m) := by rw [padicValNat.prime_pow]
          _ = padicValNat p (n - (p ^ e - 1)) := by rw [hni_eq]
          _ ≤ ∑ i ∈ range (k + 1), padicValNat p (n - i) :=
              Finset.single_le_sum (f := fun i => padicValNat p (n - i)) (fun _ _ => Nat.zero_le _) hi_mem
      -- Upper bound RHS ≤ e + 1 via Kummer carries
      let b := m + 2
      have h2n_lt : 2 * n < p ^ b := by
        have hpm_le : p ^ e ≤ p ^ m := Nat.pow_le_pow_right hp.pos (by dsimp [m]; omega)
        have hpb : p ^ b = p ^ 2 * p ^ m := by
          dsimp [b]; rw [← pow_add, show 2 + m = m + 2 by omega]
        have hp2 : 4 ≤ p ^ 2 := by
          calc 4 = 2 ^ 2 := by decide
            _ ≤ p ^ 2 := Nat.pow_le_pow_left hp.two_le 2
        have h4 : 4 * p ^ m ≤ p ^ 2 * p ^ m := Nat.mul_le_mul_right _ hp2
        dsimp [n] at *; omega
      have hb : Nat.log p (2 * n) < b :=
        Nat.log_lt_of_lt_pow (by omega) h2n_lt
      rw [central_carry_count n p b hp hb] at hle_tot
      have hsub : (Ico 1 b).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) ⊆
          insert (m + 1) (Ico 1 (e + 1)) := by
        intro j hj
        rcases mem_filter.mp hj with ⟨hjIco, hcarry⟩
        rcases mem_Ico.mp hjIco with ⟨hj1, hjb⟩
        by_cases hje : j ≤ e
        · exact mem_insert_of_mem (mem_Ico.mpr ⟨hj1, by omega⟩)
        · by_cases hjm : j = m + 1
          · exact mem_insert.mpr (Or.inl hjm)
          · exfalso
            have hj_le_m : j ≤ m := by dsimp [b] at hjb; omega
            have hmod : n % p ^ j = p ^ e - 1 := by
              have hsplit : p ^ m = p ^ j * p ^ (m - j) := by
                rw [← pow_add, show j + (m - j) = m by omega]
              have hn_eq : n = p ^ j * p ^ (m - j) + (p ^ e - 1) := by
                dsimp [n]; rw [hsplit]; omega
              have hlt : p ^ e - 1 < p ^ j := by
                have := Nat.pow_le_pow_right hp.pos (show e ≤ j by omega)
                omega
              rw [hn_eq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]
            rw [hmod] at hcarry
            have hpj_ge : 2 * p ^ e ≤ p ^ j := by
              calc 2 * p ^ e ≤ p * p ^ e := Nat.mul_le_mul_right _ hp.two_le
                _ = p ^ (e + 1) := (pow_succ' p e).symm
                _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos (by omega)
            omega
      have hrhs_le : ((Ico 1 b).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card ≤ e + 1 := by
        calc ((Ico 1 b).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card
            ≤ (insert (m + 1) (Ico 1 (e + 1))).card := card_le_card hsub
          _ ≤ (Ico 1 (e + 1)).card + 1 := card_insert_le _ _
          _ = e + 1 := by rw [Nat.card_Ico]; omega
      dsimp [m] at hlhs_ge
      omega
    -- Step 2: prove padicValNat p (k + 1).factorial ≤ e by testing n = p ^ e - 1
    refine ⟨hke, ?_⟩
    let n := p ^ e - 1
    have hpe_pos : 1 ≤ p ^ e := pow_pos hp.pos e
    have hkn : k < n := by dsimp [n]; omega
    have hdvd : p ^ e ∣ n + 1 := by
      have : n + 1 = p ^ e := by dsimp [n]; omega
      rw [this]
    have hle := hall n hkn hdvd
    rw [sum_val_eq_fact hp hkn hke hdvd] at hle
    have h2n_lt : 2 * n < p ^ (e + 1) := by
      have : 2 * p ^ e ≤ p * p ^ e := Nat.mul_le_mul_right _ hp.two_le
      rw [pow_succ']
      dsimp [n]
      omega
    have hb : Nat.log p (2 * n) < e + 1 :=
      Nat.log_lt_of_lt_pow (by omega) h2n_lt
    rw [central_carry_count n p (e + 1) hp hb] at hle
    have hcard_le : ((Ico 1 (e + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card ≤ e := by
      calc ((Ico 1 (e + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card
          ≤ (Ico 1 (e + 1)).card := card_le_card (filter_subset _ _)
        _ = e := by rw [Nat.card_Ico]; omega
    exact hle.trans hcard_le
  · rintro ⟨hke, hfact_le⟩ n hkn hdvd
    rw [sum_val_eq_fact hp hkn hke hdvd]
    let b := max (Nat.log p (2 * n) + 1) (e + 1)
    have hb : Nat.log p (2 * n) < b := by dsimp [b]; omega
    rw [central_carry_count n p b hp hb]
    have hsub : Ico 1 (e + 1) ⊆ (Ico 1 b).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
      intro j hj
      rcases mem_Ico.mp hj with ⟨hj1, hje⟩
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hj1, by dsimp [b]; omega⟩, ?_⟩
      have hpj_dvd : p ^ j ∣ n + 1 := (pow_dvd_pow p (by omega)).trans hdvd
      obtain ⟨q, hq⟩ := hpj_dvd
      have hq_pos : 1 ≤ q := by
        by_contra h0
        have hq0 : q = 0 := by omega
        rw [hq0, mul_zero] at hq
        omega
      have hpj_ge2 : 2 ≤ p ^ j := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj1
      have hn_eq : n = p ^ j * (q - 1) + (p ^ j - 1) := by
        have hmul : p ^ j * (q - 1) + p ^ j = p ^ j * q := by
          rw [← Nat.mul_succ]; congr 1; omega
        omega
      have hmod : n % p ^ j = p ^ j - 1 := by
        rw [hn_eq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      omega
    have he_le : e ≤ ((Ico 1 b).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
      calc e = (Ico 1 (e + 1)).card := by rw [Nat.card_Ico]; omega
        _ ≤ _ := card_le_card hsub
    exact hfact_le.trans he_le

end OMA.Proof_Erdos396_Up97531_H2

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3_H3_R2.H2 :=
  OMA.Proof_Erdos396_Up97531_H2.solution_aux
