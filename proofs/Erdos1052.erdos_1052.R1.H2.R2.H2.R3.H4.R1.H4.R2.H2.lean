import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1_H4_R2

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R2.H2.R3.H4.R1.H4.R2.H2

For any odd prime `q`:
- If `e` is even, `q ^ e ≡ 1 (mod 4)`, so `1 + q ^ e ≡ 2 (mod 4)` and `padicValNat 2 (1 + q ^ e) = 1`.
- If `e` is odd, `1 + q ^ e = (1 + q) * t` for an odd `t`, so `(1 + q) ∣ (1 + q ^ e)` and
  `padicValNat 2 (1 + q ^ e) = padicValNat 2 (1 + q)`.
-/

namespace OMA.Proof_Erdos1052_Up107483_H2

private lemma two_val_one_add_odd_pow_even {q e : ℕ} (hq : Odd q) (he : Even e) :
    (1 + q ^ e).factorization 2 = 1 := by
  obtain ⟨m, rfl⟩ := he
  obtain ⟨t, rfl⟩ := hq
  have hmod4 : ∀ j : ℕ, (2 * t + 1) ^ (j + j) % 4 = 1 := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      have hstep : (2 * t + 1) ^ (j + 1 + (j + 1)) =
          (2 * t + 1) ^ (j + j) * (4 * (t * t + t) + 1) := by ring
      rw [hstep, Nat.mul_mod, ih]
      omega
  have h1mod4 : (1 + (2 * t + 1) ^ (m + m)) % 4 = 2 := by
    have := hmod4 m
    omega
  have hne : 1 + (2 * t + 1) ^ (m + m) ≠ 0 := by positivity
  have h2dvd : 2 ^ 1 ∣ 1 + (2 * t + 1) ^ (m + m) := by omega
  have h4ndvd : ¬ 2 ^ 2 ∣ 1 + (2 * t + 1) ^ (m + m) := by omega
  have hge1 : 1 ≤ (1 + (2 * t + 1) ^ (m + m)).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp h2dvd
  have hlt2 : ¬ 2 ≤ (1 + (2 * t + 1) ^ (m + m)).factorization 2 := fun h =>
    h4ndvd ((Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr h)
  omega

private lemma one_add_pow_odd_eq_mul_odd {q e : ℕ} (hq : Odd q) (he : Odd e) :
    ∃ t : ℕ, Odd t ∧ 1 + q ^ e = (1 + q) * t := by
  obtain ⟨m, rfl⟩ := he
  obtain ⟨r, rfl⟩ := hq
  induction m with
  | zero =>
    exact ⟨1, ⟨0, by ring⟩, by ring⟩
  | succ m ih =>
    obtain ⟨t, ⟨k, rfl⟩, ht⟩ := ih
    refine ⟨(2 * k + 1) + (2 * r + 1) ^ (2 * m + 1) * (2 * r), ?_, ?_⟩
    · exact ⟨k + (2 * r + 1) ^ (2 * m + 1) * r, by ring⟩
    · have hid :
          1 + (2 * r + 1) ^ (2 * (m + 1) + 1) =
            (1 + (2 * r + 1) ^ (2 * m + 1)) +
              (1 + (2 * r + 1)) * ((2 * r + 1) ^ (2 * m + 1) * (2 * r)) := by ring
      rw [hid, ht]
      ring

private lemma two_val_one_add_odd_pow_odd {q e : ℕ} (hq : Odd q) (he : Odd e) :
    (1 + q) ∣ 1 + q ^ e ∧ (1 + q ^ e).factorization 2 = (1 + q).factorization 2 := by
  obtain ⟨t, ht_odd, ht_eq⟩ := one_add_pow_odd_eq_mul_odd hq he
  refine ⟨⟨t, ht_eq⟩, ?_⟩
  have hq0 : 1 + q ≠ 0 := by omega
  have ht0 : t ≠ 0 := by
    obtain ⟨k, rfl⟩ := ht_odd
    omega
  have ht2 : ¬ 2 ∣ t := by
    obtain ⟨k, rfl⟩ := ht_odd
    omega
  rw [ht_eq, Nat.factorization_mul hq0 ht0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd ht2, add_zero]

theorem solution_aux :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1_H4_R2.H2 := by
  intro q e hq hq2
  have hodd : Odd q := hq.odd_of_ne_two hq2
  constructor
  · intro he
    rw [← Nat.factorization_def (1 + q ^ e) Nat.prime_two]
    exact two_val_one_add_odd_pow_even hodd he
  · intro ho
    obtain ⟨hdvd, hfac⟩ := two_val_one_add_odd_pow_odd hodd ho
    refine ⟨hdvd, ?_⟩
    rw [← Nat.factorization_def (1 + q ^ e) Nat.prime_two,
        ← Nat.factorization_def (1 + q) Nat.prime_two]
    exact hfac

end OMA.Proof_Erdos1052_Up107483_H2

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R1_H4_R2.H2 :=
  OMA.Proof_Erdos1052_Up107483_H2.solution_aux
