import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1

open Finset
open scoped Classical

private lemma card_ap_sq_sub {M i p u₁ u₂ : ℕ} (hp : p.Prime) (hcop : Nat.Coprime (p ^ 2) M)
    (hiM : i + 1 ≤ M) (hle : u₁ ≤ u₂)
    (hd1 : p ^ 2 ∣ M * (u₁ + 1) - 1 - i) (hd2 : p ^ 2 ∣ M * (u₂ + 1) - 1 - i)
    (hdiv_eq : u₁ / p ^ 2 = u₂ / p ^ 2) : u₁ = u₂ := by
  have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
  have hdiff_eq : (M * (u₂ + 1) - 1 - i) - (M * (u₁ + 1) - 1 - i) = M * (u₂ - u₁) := by
    have h1 : i + 1 ≤ M * (u₁ + 1) := le_trans hiM (Nat.le_mul_of_pos_right M (by omega))
    have h2 : M * (u₁ + 1) ≤ M * (u₂ + 1) := Nat.mul_le_mul_left M (by omega)
    have hmul_sub : M * (u₂ + 1) - M * (u₁ + 1) = M * (u₂ - u₁) := by
      rw [← Nat.mul_sub_left_distrib]
      congr 1
      omega
    omega
  have hdvd_diff : p ^ 2 ∣ M * (u₂ - u₁) := by
    rw [← hdiff_eq]
    exact Nat.dvd_sub hd2 hd1
  have hdvd_u : p ^ 2 ∣ u₂ - u₁ := hcop.dvd_of_dvd_mul_left hdvd_diff
  have hlt_p2 : u₂ - u₁ < p ^ 2 := by
    have hm1_ge : p ^ 2 * (u₁ / p ^ 2) ≤ u₁ := Nat.mul_div_le u₁ (p ^ 2)
    have hq2 : p ^ 2 * (u₂ / p ^ 2) + u₂ % p ^ 2 = u₂ := Nat.div_add_mod u₂ (p ^ 2)
    have hm2 : u₂ % p ^ 2 < p ^ 2 := Nat.mod_lt u₂ hp2_pos
    rw [← hdiv_eq] at hq2
    omega
  have hzero : u₂ - u₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_u hlt_p2
  omega

private lemma card_ap_sq_le {T M i p : ℕ} (hp : p.Prime) (hcop : Nat.Coprime (p ^ 2) M)
    (hiM : i + 1 ≤ M) :
    ((range T).filter (fun u => p ^ 2 ∣ M * (u + 1) - 1 - i)).card ≤ T / p ^ 2 + 1 := by
  let S := (range T).filter (fun u => p ^ 2 ∣ M * (u + 1) - 1 - i)
  have hinj : Set.InjOn (fun u => u / p ^ 2) (S : Set ℕ) := by
    intro u₁ hu₁ u₂ hu₂ hdiv_eq
    simp only [S, mem_coe, mem_filter, mem_range] at hu₁ hu₂
    rcases le_total u₁ u₂ with hle | hle
    · exact card_ap_sq_sub hp hcop hiM hle hu₁.2 hu₂.2 hdiv_eq
    · exact (card_ap_sq_sub hp hcop hiM hle hu₂.2 hu₁.2 hdiv_eq.symm).symm
  have hmaps : ∀ u ∈ S, u / p ^ 2 ∈ range (T / p ^ 2 + 1) := by
    intro u hu
    rw [mem_range]
    have huT : u < T := (mem_range.mp (mem_filter.mp hu).1)
    exact Nat.lt_succ_of_le (Nat.div_le_div_right huT.le)
  exact (Finset.card_le_card_of_injOn (fun u => u / p ^ 2) hmaps hinj).trans (by simp)

private lemma sum_inv_sq_telescope (B d : ℕ) (hB : 1 ≤ B) :
    ∑ m ∈ Ioc B (B + d), (1 / ((m : ℚ) ^ 2)) ≤ 1 / (B : ℚ) := by
  have hstep : ∀ d : ℕ, ∑ m ∈ Ioc B (B + d), (1 / ((m - 1 : ℕ) : ℚ) - 1 / (m : ℚ)) =
      1 / (B : ℚ) - 1 / ((B + d : ℕ) : ℚ) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show B + (d + 1) = (B + d) + 1 by omega, Finset.sum_Ioc_succ_top (Nat.le_add_right B d), ih]
      have hsub : ((B + d + 1 - 1 : ℕ) : ℚ) = ((B + d : ℕ) : ℚ) := by norm_cast
      rw [hsub]
      ring
  calc ∑ m ∈ Ioc B (B + d), (1 / ((m : ℚ) ^ 2))
      ≤ ∑ m ∈ Ioc B (B + d), (1 / ((m - 1 : ℕ) : ℚ) - 1 / (m : ℚ)) := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [mem_Ioc] at hm
        have hm1_pos : (0 : ℚ) < ((m - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < m - 1)
        have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
        have hcast : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        rw [hcast]
        have hm1_pos' : (0 : ℚ) < (m : ℚ) - 1 := by linarith
        rw [div_sub_div _ _ hm1_pos'.ne' hm_pos.ne']
        have hnum : 1 * (m : ℚ) - ((m : ℚ) - 1) * 1 = 1 := by ring
        rw [hnum]
        exact one_div_le_one_div_of_le (mul_pos hm1_pos' hm_pos) (by nlinarith)
    _ = 1 / (B : ℚ) - 1 / ((B + d : ℕ) : ℚ) := hstep d
    _ ≤ 1 / (B : ℚ) := by
        have : (0 : ℚ) ≤ 1 / ((B + d : ℕ) : ℚ) := by positivity
        linarith

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro k hk5 C hC2
  let B₀ := 2 * C * (k + 1) + 2
  refine ⟨B₀, fun B hBge => ?_⟩
  have hBB0 : 2 * C * (k + 1) + 2 ≤ B := (le_max_left _ _).trans hBge
  have hB2k : 2 * k ≤ B := (le_max_right _ _).trans hBge
  let M := B.factorial ^ (k + 1)
  have hM_ge : k + 2 ≤ M := by
    have hB10 : 10 ≤ B := by omega
    have hfac : B ≤ B.factorial := Nat.self_le_factorial B
    have hpow : B ^ 2 ≤ M :=
      (Nat.pow_le_pow_left hfac 2).trans (Nat.pow_le_pow_right (Nat.factorial_pos B) (by omega : 2 ≤ k + 1))
    nlinarith
  let W := 2 * C * (k + 1)
  let T₀ := W * W * M + 1
  refine ⟨T₀, fun T hTge => ?_⟩
  have hT_WM : W * W * M ≤ T := by omega
  let Smax := max B (Nat.sqrt (M * T))
  let Pset := (Ioc B Smax).filter Nat.Prime
  let Bad := (range T).filter (fun u =>
    let n := B.factorial ^ (k + 1) * (u + 1) - 1
    ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ n - i)
  have hBad_sub : Bad ⊆ (range (k + 1)).biUnion (fun i =>
      Pset.biUnion (fun p => (range T).filter (fun u => p ^ 2 ∣ M * (u + 1) - 1 - i))) := by
    intro u hu
    obtain ⟨huT, i, hik, p, hp, hBp, hdvd⟩ := mem_filter.mp hu
    rw [mem_range] at huT
    have hni_pos : 0 < M * (u + 1) - 1 - i := by
      have : k + 2 ≤ M * (u + 1) := le_trans hM_ge (Nat.le_mul_of_pos_right M (by omega))
      omega
    have hp2_le : p ^ 2 ≤ M * T := by
      have h1 : p ^ 2 ≤ M * (u + 1) - 1 - i := Nat.le_of_dvd hni_pos hdvd
      have h2 : M * (u + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
      omega
    have hp_sqrt : p ≤ Nat.sqrt (M * T) := Nat.le_sqrt.mpr (by nlinarith)
    have hp_Smax : p ≤ Smax := hp_sqrt.trans (le_max_right _ _)
    refine mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), mem_biUnion.mpr ⟨p, ?_, ?_⟩⟩
    · exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hBp, hp_Smax⟩, hp⟩
    · exact mem_filter.mpr ⟨mem_range.mpr huT, hdvd⟩
  have hcard_each : ∀ i ∈ range (k + 1), ∀ p ∈ Pset,
      ((range T).filter (fun u => p ^ 2 ∣ M * (u + 1) - 1 - i)).card ≤ T / p ^ 2 + 1 := by
    intro i hi p hpP
    rw [mem_range] at hi
    obtain ⟨hpIoc, hp⟩ := mem_filter.mp hpP
    have hBp : B < p := (mem_Ioc.mp hpIoc).1
    have hnot_fac : ¬ p ∣ B.factorial := fun hdf => by
      have := (hp.dvd_factorial).mp hdf
      omega
    have hcop_pM : Nat.Coprime p M :=
      (hp.coprime_iff_not_dvd.mpr hnot_fac).pow_right (k + 1)
    exact card_ap_sq_le hp (hcop_pM.pow_left 2) (by omega)
  have hcard1 : Bad.card ≤ ∑ i ∈ range (k + 1), ∑ p ∈ Pset, (T / p ^ 2 + 1) := by
    calc Bad.card
        ≤ ((range (k + 1)).biUnion (fun i =>
            Pset.biUnion (fun p => (range T).filter (fun u => p ^ 2 ∣ M * (u + 1) - 1 - i)))).card :=
          card_le_card hBad_sub
      _ ≤ ∑ i ∈ range (k + 1), (Pset.biUnion (fun p =>
            (range T).filter (fun u => p ^ 2 ∣ M * (u + 1) - 1 - i))).card := card_biUnion_le
      _ ≤ ∑ i ∈ range (k + 1), ∑ p ∈ Pset, ((range T).filter (fun u => p ^ 2 ∣ M * (u + 1) - 1 - i)).card :=
          Finset.sum_le_sum (fun i _ => card_biUnion_le)
      _ ≤ ∑ i ∈ range (k + 1), ∑ p ∈ Pset, (T / p ^ 2 + 1) :=
          Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun p hp => hcard_each i hi p hp))
  have hcard2 : ∑ i ∈ range (k + 1), ∑ p ∈ Pset, (T / p ^ 2 + 1) ≤
      (k + 1) * (∑ m ∈ Ioc B Smax, (T / m ^ 2) + Smax) := by
    rw [Finset.sum_const, card_range, smul_eq_mul]
    refine Nat.mul_le_mul_left (k + 1) ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have hsubP : Pset ⊆ Ioc B Smax := filter_subset _ _
    have hPcard : Pset.card ≤ Smax :=
      (card_le_card hsubP).trans (by rw [Nat.card_Ioc]; omega)
    exact Nat.add_le_add (Finset.sum_le_sum_of_subset hsubP) hPcard
  have hSmax_eq : Smax = B + (Smax - B) := by
    have : B ≤ Smax := le_max_left _ _
    omega
  have hsum_q : ∑ m ∈ Ioc B Smax, ((T / m ^ 2 : ℕ) : ℚ) ≤ (T : ℚ) / (B : ℚ) := by
    rw [hSmax_eq]
    calc ∑ m ∈ Ioc B (B + (Smax - B)), ((T / m ^ 2 : ℕ) : ℚ)
        ≤ ∑ m ∈ Ioc B (B + (Smax - B)), (T : ℚ) * (1 / ((m : ℚ) ^ 2)) := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [mul_one_div]
          exact Nat.cast_div_le
      _ = (T : ℚ) * ∑ m ∈ Ioc B (B + (Smax - B)), (1 / ((m : ℚ) ^ 2)) := (Finset.mul_sum _ _ _).symm
      _ ≤ (T : ℚ) * (1 / (B : ℚ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_telescope B (Smax - B) (by omega)) (by positivity)
      _ = (T : ℚ) / (B : ℚ) := by ring
  have hW_pos : 1 ≤ W := by dsimp [W]; nlinarith
  have hSmax_bound : W * Smax ≤ T := by
    rcases le_total (Nat.sqrt (M * T)) B with hle | hge
    · have hS_B : Smax = B := max_eq_left hle
      rw [hS_B]
      have hM_ge_B : B ≤ M :=
        (Nat.self_le_factorial B).trans (Nat.le_self_pow (by omega : k + 1 ≠ 0) _)
      nlinarith
    · have hS_sq : Smax = Nat.sqrt (M * T) := max_eq_right hge
      rw [hS_sq]
      have hsq_le : Nat.sqrt (M * T) * Nat.sqrt (M * T) ≤ M * T := Nat.sqrt_le (M * T)
      have hprod_sq : (W * Nat.sqrt (M * T)) * (W * Nat.sqrt (M * T)) ≤ T * T := by
        calc (W * Nat.sqrt (M * T)) * (W * Nat.sqrt (M * T))
            = W * W * (Nat.sqrt (M * T) * Nat.sqrt (M * T)) := by ring
          _ ≤ W * W * (M * T) := Nat.mul_le_mul_left _ hsq_le
          _ = (W * W * M) * T := by ring
          _ ≤ T * T := Nat.mul_le_mul_right T hT_WM
      nlinarith
  have hfinal_q : (C : ℚ) * (Bad.card : ℚ) ≤ (T : ℚ) := by
    have hB_pos : (0 : ℚ) < (B : ℚ) := by exact_mod_cast (by omega : 0 < B)
    have hCB : (2 * C * (k + 1) : ℚ) ≤ (B : ℚ) := by exact_mod_cast (by omega : 2 * C * (k + 1) ≤ B)
    have hdiv_le : (C : ℚ) * (k + 1 : ℚ) * ((T : ℚ) / (B : ℚ)) ≤ (T : ℚ) / 2 := by
      rw [← mul_div_assoc]
      exact (div_le_iff₀ hB_pos).mpr (by nlinarith)
    have hS_q : (C : ℚ) * (k + 1 : ℚ) * (Smax : ℚ) ≤ (T : ℚ) / 2 := by
      have hq : (2 * C * (k + 1) : ℚ) * (Smax : ℚ) ≤ (T : ℚ) := by
        exact_mod_cast hSmax_bound
      linarith
    have hBad_q : (Bad.card : ℚ) ≤ ((k : ℚ) + 1) * (((T : ℚ) / (B : ℚ)) + (Smax : ℚ)) := by
      have hc12 : (Bad.card : ℚ) ≤ (((k + 1) * (∑ m ∈ Ioc B Smax, (T / m ^ 2) + Smax) : ℕ) : ℚ) := by
        exact_mod_cast hcard1.trans hcard2
      push_cast at hc12
      nlinarith
    nlinarith
  exact_mod_cast hfinal_q
