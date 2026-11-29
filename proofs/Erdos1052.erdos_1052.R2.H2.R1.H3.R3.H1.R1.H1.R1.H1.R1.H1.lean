import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1_H1_R1

/-!
Proof of `Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H1.R1.H1.R1.H1.R1.H1`:
Product divisibility, exponential count bound `(2a+1)^|T| ≤ 2^a + 1`, odd-`a` factor of `3`,
and even-`a` `p % 4 = 1 ∧ (1 + p).factorization 2 = 1` for primitive Fermat-root primes in `T`.
-/

namespace OMA.Proof_Erdos1052_Up80213_H1

open Finset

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

theorem solution_aux :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1_H1_R1.H1 := by
  intro a ha5 T hT
  have hprod_dvd : (∏ p ∈ T, p) ∣ 2 ^ a + 1 :=
    prod_distinct_primes_dvd (fun p hp => (hT p hp).1) (fun p hp => (hT p hp).2.1)
  have hpow_le_prod : (2 * a + 1) ^ T.card ≤ ∏ p ∈ T, p := by
    calc (2 * a + 1) ^ T.card = ∏ _p ∈ T, (2 * a + 1) := (prod_const _).symm
      _ ≤ ∏ p ∈ T, p := prod_le_prod' fun p hp => (hT p hp).2.2.2.2
  have hpos : 0 < 2 ^ a + 1 := Nat.succ_pos _
  refine ⟨⟨hprod_dvd, le_trans hpow_le_prod (Nat.le_of_dvd hpos hprod_dvd)⟩, ?_, ?_⟩
  · intro hodd
    have h3_dvd : 3 ∣ 2 ^ a + 1 := by
      simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow 2 1
    have h3_not : 3 ∉ T := by
      intro h3
      have := (hT 3 h3).2.2.2.2
      omega
    have hcop3 : Nat.Coprime 3 (∏ p ∈ T, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hp_pr := (hT p hp).1
      have hp_ge := (hT p hp).2.2.2.2
      exact (Nat.coprime_primes Nat.prime_three hp_pr).mpr (by omega)
    have h3prod_dvd : 3 * ∏ p ∈ T, p ∣ 2 ^ a + 1 :=
      hcop3.mul_dvd_of_dvd_of_dvd h3_dvd hprod_dvd
    have h3pow_le : 3 * (2 * a + 1) ^ T.card ≤ 2 ^ a + 1 :=
      le_trans (Nat.mul_le_mul_left 3 hpow_le_prod) (Nat.le_of_dvd hpos h3prod_dvd)
    exact ⟨h3_dvd, h3_not, h3pow_le⟩
  · intro heven p hp
    rcases hT p hp with ⟨_, _, _, h2a_dvd, hp_ge⟩
    obtain ⟨k, hk⟩ := heven
    have h4_dvd : 4 ∣ p - 1 := dvd_trans ⟨k, by omega⟩ h2a_dvd
    obtain ⟨m, hm⟩ := h4_dvd
    have hp4 : p % 4 = 1 := by omega
    have h2_dvd : 2 ∣ 1 + p := ⟨2 * m + 1, by omega⟩
    have h4_not : ¬ 4 ∣ 1 + p := by
      intro h4
      have := Nat.mod_eq_zero_of_dvd h4
      omega
    have hge1 : 1 ≤ (1 + p).factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2_dvd
    have hlt2 : ¬ 2 ≤ (1 + p).factorization 2 := fun h =>
      h4_not ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr h)
    exact ⟨hp4, by omega⟩

end OMA.Proof_Erdos1052_Up80213_H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1_H1_R1.H1 :=
  OMA.Proof_Erdos1052_Up80213_H1.solution_aux
