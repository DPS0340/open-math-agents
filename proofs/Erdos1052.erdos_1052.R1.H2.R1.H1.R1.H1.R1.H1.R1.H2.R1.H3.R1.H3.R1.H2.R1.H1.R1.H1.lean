import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1

namespace OMA.SevenModFiveMatching

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

private theorem exists_prime_mod5_23 :
    ∀ n : ℕ, (n % 5 = 2 ∨ n % 5 = 3) → ∃ s : ℕ, s.Prime ∧ s ∣ n ∧ (s % 5 = 2 ∨ s % 5 = 3) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hne1 : n ≠ 1 := by omega
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hne1
    by_cases h23 : p % 5 = 2 ∨ p % 5 = 3
    · exact ⟨p, hp, hpn, h23⟩
    · rcases hpn with ⟨k, rfl⟩
      have hpos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp at hn
        · exact hk
      have hlt : k < p * k := by
        simpa [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hpos
      have hm : (p * k) % 5 = ((p % 5) * (k % 5)) % 5 := Nat.mul_mod p k 5
      have hp5 : p % 5 < 5 := Nat.mod_lt p (by decide)
      have hk5 : k % 5 < 5 := Nat.mod_lt k (by decide)
      have hk23 : k % 5 = 2 ∨ k % 5 = 3 := by
        have hpr : p % 5 = 0 ∨ p % 5 = 1 ∨ p % 5 = 4 := by omega
        rcases hpr with h0 | h1 | h4
        · rw [h0, zero_mul, Nat.zero_mod] at hm; omega
        · rw [h1, one_mul, Nat.mod_mod] at hm; omega
        · rw [h4] at hm
          interval_cases hv : k % 5 <;> simp_all
      obtain ⟨s, hsp, hsk, hs23⟩ := ih k hlt hk23
      exact ⟨s, hsp, hsk.trans (dvd_mul_left k p), hs23⟩

private theorem fermat_prime_mod_eight {t r : ℕ} (ht : 2 ≤ t) (hrp : r.Prime) (hr2 : r ≠ 2)
    (hrF : r ∣ 2 ^ (2 ^ t) + 1) : r % 8 = 1 := by
  letI : Fact r.Prime := ⟨hrp⟩
  have hz : ((2 ^ (2 ^ t) + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hrF
  have hneg : (2 : ZMod r) ^ (2 ^ t) = -1 := by
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have h1 : (2 : ZMod r) ^ (2 ^ (t + 1)) = 1 := by
    rw [pow_succ, pow_mul, hneg]
    norm_num
  have hne1 : (-1 : ZMod r) ≠ 1 := by
    intro h
    have h2z : ((2 : ℕ) : ZMod r) = 0 := by
      push_cast
      linear_combination -h
    have hd2 : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp h2z
    have hle : r ≤ 2 := Nat.le_of_dvd (by decide) hd2
    have hge : 2 ≤ r := hrp.two_le
    omega
  have hdvd : orderOf (2 : ZMod r) ∣ 2 ^ (t + 1) := orderOf_dvd_of_pow_eq_one h1
  obtain ⟨k, hk, hord⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have hkeq : k = t + 1 := by
    by_contra hne
    have hkle : k ≤ t := by omega
    have hdt : orderOf (2 : ZMod r) ∣ 2 ^ t := hord.symm ▸ pow_dvd_pow 2 hkle
    have hp1 : (2 : ZMod r) ^ (2 ^ t) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdt
    rw [hneg] at hp1
    exact hne1 hp1
  have h2nz : (2 : ZMod r) ≠ 0 := by
    intro h
    have hd2 : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h)
    have hle : r ≤ 2 := Nat.le_of_dvd (by decide) hd2
    have hge : 2 ≤ r := hrp.two_le
    omega
  have hdiv : 2 ^ (t + 1) ∣ r - 1 := by
    rw [← hkeq, ← hord]
    exact ZMod.orderOf_dvd_card_sub_one h2nz
  have h8 : 8 ∣ r - 1 := by
    have h23 : 2 ^ 3 ∣ 2 ^ (t + 1) := Nat.pow_dvd_pow 2 (by omega : 3 ≤ t + 1)
    exact (show 8 ∣ 2 ^ (t + 1) from h23).trans hdiv
  have hr1 : 1 ≤ r := hrp.one_lt.le
  omega

end OMA.SevenModFiveMatching

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
  classical
  intro t Q ht hQ F E
  obtain ⟨S1, _, S3, S4, _, _, _, _⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts
      (fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.1⟩)
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow (e := 5) Nat.prime_three)
      E
  let A := Q.filter (fun r => r ∣ F ∧ r % 5 = 3 ∧ r % 3 ≠ 2)
  let B := Q.filter (fun s => ¬ s ∣ F ∧ (s % 5 = 2 ∨ s % 5 = 3))
  have hex : ∀ r ∈ A, ∃ s ∈ B, s ∣ r + 1 := by
    intro r hr
    obtain ⟨hrQ, hrF, hr5, hr3n2⟩ := Finset.mem_filter.mp hr
    obtain ⟨hrp, hr2, hr3⟩ := hQ r hrQ
    have hr8 : r % 8 = 1 := OMA.SevenModFiveMatching.fermat_prime_mod_eight ht hrp hr2 hrF
    let m := (r + 1) / 2
    have hm_eq : 2 * m = r + 1 := by dsimp [m]; omega
    have hm_odd : m % 2 = 1 := by dsimp [m]; omega
    have hm_mod5 : m % 5 = 2 := by dsimp [m]; omega
    obtain ⟨s, hsp, hsm, hs23⟩ :=
      OMA.SevenModFiveMatching.exists_prime_mod5_23 m (Or.inl hm_mod5)
    have hsr : s ∣ r + 1 := hsm.trans ⟨2, by rw [mul_comm, hm_eq]⟩
    have hs2 : s ≠ 2 := by
      rintro rfl
      have : m % 2 = 0 := Nat.mod_eq_zero_of_dvd hsm
      omega
    have hs3 : s ≠ 3 := by
      rintro rfl
      have hr3_1 : r % 3 = 1 := by
        have hnd3 : ¬ 3 ∣ r := by
          intro h3r
          exact hr3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hrp).mp h3r).symm
        omega
      have : (r + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd hsr
      omega
    have hs3' : s ∉ ({3} : Finset ℕ) := by simpa using hs3
    have hsQ : s ∈ Q := S1 s hsp hs2 hs3' r hrQ hsr
    have hsNF : ¬ s ∣ F := fun hF => S4 s hsp hs2 hs3' hF r hrQ hsr
    exact ⟨s, Finset.mem_filter.mpr ⟨hsQ, hsNF, hs23⟩, hsr⟩
  choose! f hfB hfdvd using hex
  refine Finset.card_le_card_of_injOn f (fun r hr => hfB r hr) (fun r1 hr1 r2 hr2 heq => ?_)
  have hsB : f r1 ∈ B := hfB r1 hr1
  have hsQ : f r1 ∈ Q := (Finset.mem_filter.mp hsB).1
  obtain ⟨hsp, hs2, hs3⟩ := hQ (f r1) hsQ
  have hs3' : f r1 ∉ ({3} : Finset ℕ) := by simpa using hs3
  exact S3 (f r1) hsp hs2 hs3' r1 (Finset.mem_filter.mp hr1).1 r2 (Finset.mem_filter.mp hr2).1
    (hfdvd r1 hr1) (heq ▸ hfdvd r2 hr2)
