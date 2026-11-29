import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3_H1_R2

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H3.R3.H1.R2.H1

From `8 ∣ p - 1` and `8 ∣ r - 1` (with `p, r` odd primes), `(1 + p) / 2 ≡ 1 [MOD 4]` and
`ordCompl[2] (1 + p) = (1 + p) / 2` (and similarly for `r`). Combining `p * r ∣ 2^a + 1`
with `ordCompl[2] (1 + p) * ordCompl[2] (1 + r) ∣ ∏ q ∈ S, ordCompl[2] (1 + q)` and
cancelling `p * r` from `(2^a + 1) * ∏ q ∈ S, ordCompl[2] (1 + q) ∣ c * ∏ q ∈ S, q`
yields `((1 + p) / 2) * ((1 + r) / 2) ∣ c * ∏ q ∈ (S.erase p).erase r, q`.
Finally, no prime `l ∈ (S.erase p).erase r` can divide `g = gcd ((1 + p) / 2) ((1 + r) / 2)`
(otherwise `l ^ 2` divides `c * ∏ q ∈ (S.erase p).erase r, q` while `¬ l ∣ c` and `l` appears
only once in the product), so `g ^ 2` is coprime to `∏ q ∈ (S.erase p).erase r, q` and hence
`g ^ 2 ∣ c`.
-/

namespace OMA.Proof_Erdos1052_Up91901_H1

open Finset

private lemma half_succ_props {p : ℕ} (hp : p.Prime) (h8 : 8 ∣ p - 1) :
    ((1 + p) / 2) % 4 = 1 ∧ ordCompl[2] (1 + p) = (1 + p) / 2 := by
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨k, hk⟩ := h8
  have hp_eq : p = 8 * k + 1 := by omega
  have h1p : 1 + p = 2 * (4 * k + 1) := by omega
  have hhalf : (1 + p) / 2 = 4 * k + 1 := by omega
  refine ⟨by omega, ?_⟩
  have hnot2 : ¬ 2 ∣ 4 * k + 1 := by omega
  have hfac : (1 + p).factorization 2 = 1 := by
    rw [h1p, Nat.factorization_mul (by decide : 2 ≠ 0) (by omega), Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd hnot2, add_zero]
  rw [hfac, pow_one]

theorem solution_aux :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3_H1_R2.H1 := by
  intro c a _hc _ha S hS hdvd p r hpS hrS hpr hpr_dvd h8p h8r
  have hp_prime : p.Prime := (hS p hpS).1
  have hr_prime : r.Prime := (hS r hrS).1
  have hne : p ≠ r := ne_of_lt hpr
  obtain ⟨hp_mod, hp_ord⟩ := half_succ_props hp_prime h8p
  obtain ⟨hr_mod, hr_ord⟩ := half_succ_props hr_prime h8r
  have hpair_sub : ({p, r} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hord_dvd : ((1 + p) / 2) * ((1 + r) / 2) ∣ ∏ q ∈ S, ordCompl[2] (1 + q) := by
    rw [← hp_ord, ← hr_ord]
    have hpair_prod : ordCompl[2] (1 + p) * ordCompl[2] (1 + r) =
        ∏ q ∈ ({p, r} : Finset ℕ), ordCompl[2] (1 + q) :=
      (Finset.prod_pair (f := fun q => ordCompl[2] (1 + q)) hne).symm
    rw [hpair_prod]
    exact Finset.prod_dvd_prod_of_subset _ _ (fun q => ordCompl[2] (1 + q)) hpair_sub
  have hS_split : ∏ q ∈ S, q = (p * r) * ∏ q ∈ (S.erase p).erase r, q := by
    have hr_er : r ∈ S.erase p := mem_erase.mpr ⟨hne.symm, hrS⟩
    calc ∏ q ∈ S, q = p * ∏ q ∈ S.erase p, q := (Finset.mul_prod_erase S (fun x => x) hpS).symm
      _ = p * (r * ∏ q ∈ (S.erase p).erase r, q) := by
          rw [← Finset.mul_prod_erase (S.erase p) (fun x => x) hr_er]
      _ = (p * r) * ∏ q ∈ (S.erase p).erase r, q := by ring
  have hmul_dvd : (p * r) * (((1 + p) / 2) * ((1 + r) / 2)) ∣
      (p * r) * (c * ∏ q ∈ (S.erase p).erase r, q) := by
    have h1 := (Nat.mul_dvd_mul hpr_dvd hord_dvd).trans hdvd
    rw [hS_split] at h1
    simpa only [mul_left_comm, mul_assoc] using h1
  have hhalf_dvd : ((1 + p) / 2) * ((1 + r) / 2) ∣ c * ∏ q ∈ (S.erase p).erase r, q :=
    (Nat.mul_dvd_mul_iff_left (Nat.mul_pos hp_prime.pos hr_prime.pos)).mp hmul_dvd
  set g := ((1 + p) / 2).gcd ((1 + r) / 2)
  have hg2_dvd_prod : g ^ 2 ∣ c * ∏ q ∈ (S.erase p).erase r, q := by
    rw [sq]
    exact (Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)).trans hhalf_dvd
  have hcop_g : g.Coprime (∏ q ∈ (S.erase p).erase r, q) := by
    refine Nat.Coprime.prod_right fun l hl => ?_
    have hlS : l ∈ S := mem_of_mem_erase (mem_of_mem_erase hl)
    have hl_prime : l.Prime := (hS l hlS).1
    have hl_ndvd_c : ¬ l ∣ c := fun hlc => (hS l hlS).2 (dvd_mul_of_dvd_right hlc _)
    refine (hl_prime.coprime_iff_not_dvd.mpr ?_).symm
    intro hlg
    have hl2_dvd : l * l ∣ c * ∏ q ∈ (S.erase p).erase r, q :=
      (Nat.mul_dvd_mul hlg hlg).trans (by simpa only [sq] using hg2_dvd_prod)
    have hsplit_l : c * ∏ q ∈ (S.erase p).erase r, q =
        l * (c * ∏ q ∈ ((S.erase p).erase r).erase l, q) := by
      rw [← Finset.mul_prod_erase ((S.erase p).erase r) (fun x => x) hl]
      ring
    rw [hsplit_l] at hl2_dvd
    have hl_dvd_rest : l ∣ c * ∏ q ∈ ((S.erase p).erase r).erase l, q :=
      (Nat.mul_dvd_mul_iff_left hl_prime.pos).mp hl2_dvd
    rcases hl_prime.dvd_mul.mp hl_dvd_rest with h | h
    · exact hl_ndvd_c h
    · obtain ⟨x, hx, hlx⟩ := (hl_prime.prime.dvd_finsetProd_iff _).mp h
      have hx_ne : x ≠ l := (mem_erase.mp hx).1
      have hxS : x ∈ S := mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hx))
      have hx_prime : x.Prime := (hS x hxS).1
      exact hx_ne ((Nat.prime_dvd_prime_iff_eq hl_prime hx_prime).mp hlx).symm
  have hg2_dvd_c : g ^ 2 ∣ c := (hcop_g.pow_left 2).dvd_of_dvd_mul_right hg2_dvd_prod
  exact ⟨hp_mod, hr_mod, hhalf_dvd, hg2_dvd_c⟩

end OMA.Proof_Erdos1052_Up91901_H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3_H1_R2.H1 :=
  OMA.Proof_Erdos1052_Up91901_H1.solution_aux
