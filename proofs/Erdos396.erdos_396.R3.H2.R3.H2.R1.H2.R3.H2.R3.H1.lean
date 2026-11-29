import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R3.H1 := by
  intro p k n hp hkn hdv
  have : Fact p.Prime := ⟨hp⟩
  have hterm : ∀ i ∈ Finset.range (k + 1), padicValNat p (n - i) = padicValNat p (i + 1) := by
    intro i hi
    rw [Finset.mem_range] at hi
    set v := padicValNat p (i + 1)
    have hvd : p ^ v ∣ i + 1 := pow_padicValNat_dvd
    have hpv_le : p ^ v ≤ i + 1 := Nat.le_of_dvd (by omega) hvd
    have hlt_pow : i + 1 < p ^ (k + 1) := by
      have h1 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
      have h2 : 2 ^ (k + 1) ≤ p ^ (k + 1) := Nat.pow_le_pow_left hp.two_le (k + 1)
      omega
    have hv_lt : v < k + 1 := by
      by_contra! hge
      have := Nat.pow_le_pow_right hp.pos hge
      omega
    have hsum : (n - i) + (i + 1) = n + 1 := by omega
    have hdv_v : p ^ v ∣ n + 1 := dvd_trans (pow_dvd_pow p (by omega : v ≤ k + 1)) hdv
    have hdv_ni : p ^ v ∣ n - i := (Nat.dvd_add_left hvd).mp (hsum ▸ hdv_v)
    have hndv_ni : ¬ p ^ (v + 1) ∣ n - i := by
      intro hbad
      have hdv_v1 : p ^ (v + 1) ∣ n + 1 := dvd_trans (pow_dvd_pow p hv_lt) hdv
      have hdv_i1 : p ^ (v + 1) ∣ i + 1 := (Nat.dvd_add_right hbad).mp (hsum ▸ hdv_v1)
      have hle_v : v + 1 ≤ v := (padicValNat_dvd_iff_le (by omega : i + 1 ≠ 0)).mp hdv_i1
      omega
    have hge_v : v ≤ padicValNat p (n - i) := (padicValNat_dvd_iff_le (by omega : n - i ≠ 0)).mp hdv_ni
    have hnot_gt : ¬ v + 1 ≤ padicValNat p (n - i) := fun hgt =>
      hndv_ni ((padicValNat_dvd_iff_le (by omega : n - i ≠ 0)).mpr hgt)
    omega
  rw [Finset.sum_congr rfl hterm]
  have hsum_fac : ∀ m : ℕ, ∑ i ∈ Finset.range m, padicValNat p (i + 1) = padicValNat p m.factorial := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Nat.factorial_succ, mul_comm,
        padicValNat.mul (Nat.factorial_ne_zero m) (by omega)]
  rw [hsum_fac (k + 1)]
  exact padicValNat_factorial_le p (k + 1)
