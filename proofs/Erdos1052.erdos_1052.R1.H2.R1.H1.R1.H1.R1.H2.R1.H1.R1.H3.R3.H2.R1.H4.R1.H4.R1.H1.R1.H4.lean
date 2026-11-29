import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-!
# Unique Supplier of `127` and Sub-`30000` Finite Catalogue
-/

namespace Supplier127Helper

open Finset

private def badPrimes : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 41, 43, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113]

private def primes173 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173]

private lemma primes173_prime : ∀ d ∈ primes173, d.Prime ∧ d ≤ 173 := by
  decide +kernel

private def checkM (i j m : ℕ) : Bool :=
  decide (1 ≤ m ∧ m ≤ 118 ∧
    (∀ d ∈ primes173, (254 * m - 1) % d ≠ 0) ∧
    ¬ 27 ∣ m ∧
    (i = 71 ∨ j = 71 → ¬ 9 ∣ m) ∧
    (i = 61 → ¬ 31 ∣ m) ∧
    (j = 73 → ¬ 37 ∣ m) ∧
    (∀ p ∈ badPrimes, p ∣ m → p = i ∨ p = j))

private lemma badPrimes_props :
    ∀ p ∈ badPrimes, p.Prime ∧ p ≠ 2 ∧ p ≤ 113 ∧
      (47 + 1 : ℕ).factorization p = 0 ∧
      (3 ^ 5 * 257 * 37 * 31 * 47 : ℕ).factorization p = 0 := by
  decide +kernel

set_option maxRecDepth 32768 in
private lemma catalog_61_71 :
    ∀ m : Fin 119, checkM 61 71 m.val = true →
      254 * m.val - 1 ∈ ({761, 1523, 9397, 15493} : Finset ℕ) := by
  decide +kernel

set_option maxRecDepth 32768 in
private lemma catalog_61_73 :
    ∀ m : Fin 119, checkM 61 73 m.val = true →
      254 * m.val - 1 ∈ ({761, 1523, 15493, 18287, 18541} : Finset ℕ) := by
  decide +kernel

set_option maxRecDepth 32768 in
private lemma catalog_71_73 :
    ∀ m : Fin 119, checkM 71 73 m.val = true →
      254 * m.val - 1 ∈ ({761, 1523, 7873, 18541} : Finset ℕ) := by
  decide +kernel

private lemma rhs_val {a : ℕ} {R : Finset ℕ} (pr : ∀ r ∈ R, 47 < r ∧ r.Prime)
    (bal : (2 ^ a + 1) * 2 ^ 27 * (47 + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (a + 1) * (3 ^ 5 * 257 * 37 * 31 * 47) * (∏ r ∈ R, r))
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (2 ^ a + 1).factorization p + (47 + 1 : ℕ).factorization p +
      ∑ r ∈ R, (r + 1).factorization p =
      (3 ^ 5 * 257 * 37 * 31 * 47 : ℕ).factorization p + (if p ∈ R then 1 else 0) := by
  have h1 : 2 ^ a + 1 ≠ 0 := by positivity
  have h2 : (2 ^ 27 : ℕ) ≠ 0 := by positivity
  have h3 : (47 + 1 : ℕ) ≠ 0 := by decide
  have h4 : (∏ r ∈ R, (r + 1)) ≠ 0 := (Finset.prod_pos fun r _ => Nat.succ_pos r).ne'
  have h5 : (2 ^ (a + 1) : ℕ) ≠ 0 := by positivity
  have h6 : (3 ^ 5 * 257 * 37 * 31 * 47 : ℕ) ≠ 0 := by decide
  have h7 : (∏ r ∈ R, r) ≠ 0 := (Finset.prod_pos fun r hr => (pr r hr).2.pos).ne'
  have hv := congrArg (fun x : ℕ => x.factorization p) bal
  rw [Nat.factorization_mul (by positivity) h4, Finsupp.add_apply,
    Nat.factorization_mul (by positivity) h3, Finsupp.add_apply,
    Nat.factorization_mul h1 h2, Finsupp.add_apply,
    Nat.factorization_prod (fun _ _ => Nat.succ_ne_zero _), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by positivity) h7, Finsupp.add_apply,
    Nat.factorization_mul h5 h6, Finsupp.add_apply,
    Nat.factorization_prod (fun r hr => (pr r hr).2.ne_zero), Finsupp.finsetSum_apply] at hv
  have hp2a : (2 ^ 27 : ℕ).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hd =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd))
  have hp2b : (2 ^ (a + 1) : ℕ).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hd =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd))
  have hsimple : (∑ r ∈ R, r.factorization p) = if p ∈ R then 1 else 0 := by
    calc (∑ r ∈ R, r.factorization p) = ∑ r ∈ R, (if r = p then 1 else 0) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [(pr r hr).2.factorization, Finsupp.single_apply]
      _ = if p ∈ R then 1 else 0 := by simp
  rw [hp2a, hp2b, hsimple] at hv
  simp only [Nat.succ_eq_add_one] at hv
  omega

private lemma not_dvd_127_two_pow_add_one (a : ℕ) : ¬ 127 ∣ 2 ^ a + 1 := by
  intro hd
  have hz : ((2 ^ a + 1 : ℕ) : ZMod 127) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  rw [← Nat.div_add_mod a 7, pow_add, pow_mul,
    show (2 : ZMod 127) ^ 7 = 1 by decide, one_pow, one_mul] at hz
  have hlt : a % 7 < 7 := Nat.mod_lt a (by decide)
  interval_cases (a % 7) <;> revert hz <;> decide

theorem main_thm :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1.H4 := by
  intro a i j R pr bal charges hit hR
  have hmemR : ∀ x ∈ ({i, j, 127} : Finset ℕ), x ∈ R := by
    intro x hx
    rw [← hR] at hx
    exact (Finset.mem_filter.mp hx).1
  have h127_in : 127 ∈ R := hmemR 127 (by simp)
  have hi_in : i ∈ R := hmemR i (by simp)
  have hj_in : j ∈ R := hmemR j (by simp)
  have hv127 := rhs_val pr bal 127 (by decide) (by decide)
  rw [Nat.factorization_eq_zero_of_not_dvd (not_dvd_127_two_pow_add_one a),
    show (47 + 1 : ℕ).factorization 127 = 0 by decide +kernel,
    show (3 ^ 5 * 257 * 37 * 31 * 47 : ℕ).factorization 127 = 0 by decide +kernel,
    if_pos h127_in] at hv127
  have hsum127 : ∑ r ∈ R, (r + 1).factorization 127 = 1 := by omega
  have hex : ∃ q ∈ R, 0 < (q + 1).factorization 127 := by
    by_contra! hall
    have hz : ∑ r ∈ R, (r + 1).factorization 127 = 0 :=
      Finset.sum_eq_zero fun r hr => Nat.eq_zero_of_le_zero (hall r hr)
    omega
  obtain ⟨q, hqR, hqpos⟩ := hex
  have h127_dvd : 127 ∣ q + 1 := by
    by_contra hnd
    rw [Nat.factorization_eq_zero_of_not_dvd hnd] at hqpos
    omega
  have hq_odd : Odd q := (pr q hqR).2.odd_of_ne_two (by have := (pr q hqR).1; omega)
  have h2_dvd : 2 ∣ q + 1 := by
    obtain ⟨k, hk⟩ := hq_odd
    exact ⟨k + 1, by omega⟩
  have h254_dvd : 254 ∣ q + 1 := by
    simpa using (by decide : Nat.Coprime 2 127).mul_dvd_of_dvd_of_dvd h2_dvd h127_dvd
  have hq_gt : 127 < q := by
    have := Nat.le_of_dvd (by omega) h254_dvd
    omega
  have huniq : ∀ r ∈ R, 127 < r → 127 ∣ r + 1 → r = q := by
    intro r hrR _ hrdvd
    by_contra hne
    have hrpos : 0 < (r + 1).factorization 127 :=
      (by decide : Nat.Prime 127).factorization_pos_of_dvd (by omega) hrdvd
    have hqr : r ∈ R.erase q := Finset.mem_erase.mpr ⟨hne, hrR⟩
    have hle1 := Finset.single_le_sum (f := fun x : ℕ => (x + 1).factorization 127)
      (fun _ _ => Nat.zero_le _) hqr
    have hle2 := Finset.sum_erase_add R (fun x : ℕ => (x + 1).factorization 127) hqR
    omega
  refine ⟨q, hqR, hq_gt, h127_dvd, huniq, ?_⟩
  by_cases hq3 : 30000 ≤ q
  · exact Or.inl hq3
  · right
    let m : ℕ := (q + 1) / 254
    have hm_eq : q + 1 = 254 * m := (Nat.mul_div_cancel' h254_dvd).symm
    have hm1 : 1 ≤ m := by omega
    have hm118 : m ≤ 118 := by omega
    have hq_val : q = 254 * m - 1 := by omega
    have hno27 : ¬ 27 ∣ m := fun h27 => charges.1 q hqR (hm_eq ▸ h27.mul_left 254)
    have hno9 : i = 71 ∨ j = 71 → ¬ 9 ∣ m := by
      intro h71 h9
      have h71_in : 71 ∈ R := by
        rcases h71 with rfl | rfl
        · exact hi_in
        · exact hj_in
      have hsub : ({71, q} : Finset ℕ) ⊆ R.filter (fun r => 9 ∣ r + 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨h71_in, by decide⟩
        · exact Finset.mem_filter.mpr ⟨hqR, hm_eq ▸ h9.mul_left 254⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair (by omega)] at hcard
      have := charges.2
      omega
    have hno31 : i = 61 → ¬ 31 ∣ m := by
      rintro rfl h31
      have hv31 := rhs_val pr bal 31 (by decide) (by decide)
      have h31_not : 31 ∉ R := fun h => by have := (pr 31 h).1; omega
      rw [show (47 + 1 : ℕ).factorization 31 = 0 by decide +kernel,
        show (3 ^ 5 * 257 * 37 * 31 * 47 : ℕ).factorization 31 = 1 by decide +kernel,
        if_neg h31_not] at hv31
      have h61pos : 0 < (61 + 1 : ℕ).factorization 31 := by decide +kernel
      have hq31pos : 0 < (q + 1).factorization 31 :=
        (by decide : Nat.Prime 31).factorization_pos_of_dvd (by omega) (hm_eq ▸ h31.mul_left 254)
      have h61q : 61 ∈ R.erase q := Finset.mem_erase.mpr ⟨by omega, hi_in⟩
      have hle1 := Finset.single_le_sum (f := fun x : ℕ => (x + 1).factorization 31)
        (fun _ _ => Nat.zero_le _) h61q
      have hle2 := Finset.sum_erase_add R (fun x : ℕ => (x + 1).factorization 31) hqR
      omega
    have hno37 : j = 73 → ¬ 37 ∣ m := by
      rintro rfl h37
      have hv37 := rhs_val pr bal 37 (by decide) (by decide)
      have h37_not : 37 ∉ R := fun h => by have := (pr 37 h).1; omega
      rw [show (47 + 1 : ℕ).factorization 37 = 0 by decide +kernel,
        show (3 ^ 5 * 257 * 37 * 31 * 47 : ℕ).factorization 37 = 1 by decide +kernel,
        if_neg h37_not] at hv37
      have h73pos : 0 < (73 + 1 : ℕ).factorization 37 := by decide +kernel
      have hq37pos : 0 < (q + 1).factorization 37 :=
        (by decide : Nat.Prime 37).factorization_pos_of_dvd (by omega) (hm_eq ▸ h37.mul_left 254)
      have h73q : 73 ∈ R.erase q := Finset.mem_erase.mpr ⟨by omega, hj_in⟩
      have hle1 := Finset.single_le_sum (f := fun x : ℕ => (x + 1).factorization 37)
        (fun _ _ => Nat.zero_le _) h73q
      have hle2 := Finset.sum_erase_add R (fun x : ℕ => (x + 1).factorization 37) hqR
      omega
    have hbad : ∀ p ∈ badPrimes, p ∣ m → p = i ∨ p = j := by
      intro p hp_mem hp_dvd
      obtain ⟨hp_pr, hp2, hp113, hf48, hfrhs⟩ := badPrimes_props p hp_mem
      have hvp := rhs_val pr bal p hp_pr hp2
      rw [hf48, hfrhs] at hvp
      have hqp_pos : 0 < (q + 1).factorization p :=
        hp_pr.factorization_pos_of_dvd (by omega) (hm_eq ▸ hp_dvd.mul_left 254)
      have hle := Finset.single_le_sum (f := fun x : ℕ => (x + 1).factorization p)
        (fun _ _ => Nat.zero_le _) hqR
      have hp_in : p ∈ R := by
        by_contra hp_not
        rw [if_neg hp_not] at hvp
        omega
      have hp_filt : p ∈ ({i, j, 127} : Finset ℕ) := by
        rw [← hR]
        exact Finset.mem_filter.mpr ⟨hp_in, by omega⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp_filt
      rcases hp_filt with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
    have h173 : ∀ d ∈ primes173, (254 * m - 1) % d ≠ 0 := by
      intro d hd_mem hmod0
      obtain ⟨hd_pr, hd_le⟩ := primes173_prime d hd_mem
      have hdvd : d ∣ q := hq_val ▸ Nat.dvd_of_mod_eq_zero hmod0
      have heq := (Nat.prime_dvd_prime_iff_eq hd_pr (pr q hqR).2).mp hdvd
      have : 253 ≤ q := by omega
      omega
    have hchk : checkM i j m = true := by
      unfold checkM
      exact decide_eq_true ⟨hm1, hm118, h173, hno27, hno9, hno31, hno37, hbad⟩
    let mf : Fin 119 := ⟨m, by omega⟩
    rw [hq_val]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hit
    rcases hit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa using catalog_61_71 mf hchk
    · simpa using catalog_61_73 mf hchk
    · simpa using catalog_71_73 mf hchk

end Supplier127Helper

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1.H4 :=
  Supplier127Helper.main_thm
