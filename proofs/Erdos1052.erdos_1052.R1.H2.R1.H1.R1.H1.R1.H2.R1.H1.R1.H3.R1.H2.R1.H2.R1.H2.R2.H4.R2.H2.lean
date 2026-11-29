import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R2

/-!
Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R2.H2 (k in {383, 397, 409, 419}).
Eliminates all four residue classes via binary modular exponentiation (`powMod`) and
unitary-perfect squarefree prime-factor chains (`facts` from `R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1`).
-/

namespace OMA.TinyBundle_383_397_409_419

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)

private def powMod (a e m : ℕ) : ℕ :=
  if m = 0 then 0 else go (a % m) e 1
where
  go (base exp acc : ℕ) : ℕ :=
    if exp = 0 then acc
    else
      let acc' := if exp % 2 = 1 then (acc * base) % m else acc
      go ((base * base) % m) (exp / 2) acc'
  termination_by exp

private lemma powMod_go_modEq (m : ℕ) (base exp acc : ℕ) :
    powMod.go m base exp acc ≡ acc * base ^ exp [MOD m] := by
  induction exp using Nat.strong_induction_on generalizing base acc with
  | h e ih =>
    unfold powMod.go
    split_ifs with he0 hodd
    · subst he0
      simp [Nat.ModEq]
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide)
      have h1 := ih (e / 2) hlt ((base * base) % m) ((acc * base) % m)
      have h2 : (acc * base) % m * ((base * base) % m) ^ (e / 2) ≡
          (acc * base) * (base * base) ^ (e / 2) [MOD m] :=
        (Nat.mod_modEq _ _).mul ((Nat.mod_modEq _ _).pow _)
      have h3 : (acc * base) * (base * base) ^ (e / 2) = acc * base ^ e := by
        have hdecomp : e = 2 * (e / 2) + 1 := by omega
        conv_rhs => rw [hdecomp, pow_succ, pow_mul, sq]
        ring
      exact h1.trans (h3 ▸ h2)
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide)
      have h1 := ih (e / 2) hlt ((base * base) % m) acc
      have h2 : acc * ((base * base) % m) ^ (e / 2) ≡ acc * (base * base) ^ (e / 2) [MOD m] :=
        Nat.ModEq.mul_left acc ((Nat.mod_modEq _ _).pow _)
      have h3 : acc * (base * base) ^ (e / 2) = acc * base ^ e := by
        have hdecomp : e = 2 * (e / 2) := by omega
        conv_rhs => rw [hdecomp, pow_mul, sq]
      exact h1.trans (h3 ▸ h2)

private lemma powMod_go_lt (m : ℕ) (hm : 0 < m) (base exp acc : ℕ) (hacc : acc < m) :
    powMod.go m base exp acc < m := by
  induction exp using Nat.strong_induction_on generalizing base acc with
  | h e ih =>
    unfold powMod.go
    split_ifs with he0 hodd
    · exact hacc
    · exact ih (e / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide))
        ((base * base) % m) ((acc * base) % m) (Nat.mod_lt _ hm)
    · exact ih (e / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide))
        ((base * base) % m) acc hacc

private lemma powMod_eq (a e m : ℕ) (hm : 1 < m) :
    powMod a e m = a ^ e % m := by
  have hm0 : m ≠ 0 := by omega
  have hmpos : 0 < m := by omega
  unfold powMod
  rw [if_neg hm0]
  have hlt : powMod.go m (a % m) e 1 < m := powMod_go_lt m hmpos (a % m) e 1 hm
  have hmeq : powMod.go m (a % m) e 1 ≡ a ^ e [MOD m] := by
    have h1 := powMod_go_modEq m (a % m) e 1
    rw [one_mul] at h1
    exact h1.trans ((Nat.mod_modEq a m).pow e)
  rw [← Nat.mod_eq_of_lt hlt]
  exact hmeq

private lemma dvd_two_pow_add_one_of_powMod {d p : ℕ} (hp : 1 < p)
    (h : powMod 2 d p = p - 1) : p ∣ 2 ^ d + 1 := by
  have hmod : 2 ^ d % p = p - 1 := by rwa [← powMod_eq 2 d p hp]
  have h1 : (2 ^ d + 1) % p = 0 := by
    rw [Nat.add_mod, hmod]
    have : p - 1 + 1 % p = p := by rw [Nat.mod_eq_of_lt hp]; omega
    rw [this, Nat.mod_self]
  exact Nat.dvd_of_mod_eq_zero h1

private lemma two_pow_add_one_dvd_of_mod {m d : ℕ} (hmd : m % (2 * d) = d) :
    2 ^ d + 1 ∣ 2 ^ m + 1 := by
  have hm : m = d * (2 * (m / (2 * d)) + 1) := by have hdm := Nat.div_add_mod m (2 * d); linarith
  rw [hm, pow_mul]
  have hodd : Odd (2 * (m / (2 * d)) + 1) := ⟨m / (2 * d), rfl⟩
  simpa using hodd.nat_add_dvd_pow_add_pow (2 ^ d) 1

private lemma setup_facts {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) :
    ∃ (P : Finset ℕ),
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1) := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  rw [ha] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ n.factorization 3 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨S1, S2, S3, _, _, S6, _, _⟩ := facts hP hK E
  refine ⟨(n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)), ?_, ?_, ?_, ?_⟩
  · intro c hc h2 h3 p hp hd; exact S1 c hc h2 (by simp [h3]) p hp hd
  · intro c hc h2 h3 hd; exact S2 c hc h2 (by simp [h3]) hd
  · intro c hc h2 h3 p hp p' hp' h1 h2'; exact S3 c hc h2 (by simp [h3]) p hp p' hp' h1 h2'
  · intro c hc h2 h3 p hp hsq; exact S6 c hc h2 (by simp [h3]) p hp hsq


private theorem refute_383 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hmod : padicValNat 2 n % 6128 = 3064) : False := by
  obtain ⟨P, S1, S2, S3, _⟩ := setup_facts h hiff
  have hd : 2 ^ 3064 + 1 ∣ 2 ^ padicValNat 2 n + 1 := two_pow_add_one_dvd_of_mod hmod
  have h257 : 257 ∈ P := S2 257 (by norm_num) (by decide) (by decide)
    ((dvd_two_pow_add_one_of_powMod (by decide) (by decide +kernel)).trans hd)
  have h43 : 43 ∈ P := S1 43 (by norm_num) (by decide) (by decide) 257 h257 (by decide)
  have h122561 : 122561 ∈ P := S2 122561 (by norm_num) (by decide) (by decide)
    ((dvd_two_pow_add_one_of_powMod (by decide) (by decide +kernel)).trans hd)
  exact absurd (S3 11 (by norm_num) (by decide) (by decide) 43 h43 122561 h122561 (by decide) (by decide)) (by decide)


private theorem refute_397 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hmod : padicValNat 2 n % 6352 = 3176) : False := by
  obtain ⟨P, S1, S2, S3, _⟩ := setup_facts h hiff
  have hd : 2 ^ 3176 + 1 ∣ 2 ^ padicValNat 2 n + 1 := two_pow_add_one_dvd_of_mod hmod
  have h38113 : 38113 ∈ P := S2 38113 (by norm_num) (by decide) (by decide)
    ((dvd_two_pow_add_one_of_powMod (by decide) (by decide +kernel)).trans hd)
  have h19 : 19 ∈ P := S1 19 (by norm_num) (by decide) (by decide) 38113 h38113 (by decide)
  have h59 : 59 ∈ P := S1 59 (by norm_num) (by decide) (by decide) 38113 h38113 (by decide)
  exact absurd (S3 5 (by norm_num) (by decide) (by decide) 19 h19 59 h59 (by decide) (by decide)) (by decide)


private theorem refute_409 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hmod : padicValNat 2 n % 6544 = 3272) : False := by
  obtain ⟨P, S1, S2, S3, _⟩ := setup_facts h hiff
  have hd : 2 ^ 3272 + 1 ∣ 2 ^ padicValNat 2 n + 1 := two_pow_add_one_dvd_of_mod hmod
  have h261761 : 261761 ∈ P := S2 261761 (by norm_num) (by decide) (by decide)
    ((dvd_two_pow_add_one_of_powMod (by decide) (by decide +kernel)).trans hd)
  have h43627 : 43627 ∈ P := S1 43627 (by norm_num) (by decide) (by decide) 261761 h261761 (by decide)
  have h13 : 13 ∈ P := S1 13 (by norm_num) (by decide) (by decide) 43627 h43627 (by decide)
  have h839 : 839 ∈ P := S1 839 (by norm_num) (by decide) (by decide) 43627 h43627 (by decide)
  exact absurd (S3 7 (by norm_num) (by decide) (by decide) 13 h13 839 h839 (by decide) (by decide)) (by decide)


private theorem refute_419 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hmod : padicValNat 2 n % 6704 = 3352) : False := by
  obtain ⟨P, _, S2, _, S6⟩ := setup_facts h hiff
  have hd : 2 ^ 3352 + 1 ∣ 2 ^ padicValNat 2 n + 1 := two_pow_add_one_dvd_of_mod hmod
  have h80449 : 80449 ∈ P := S2 80449 (by norm_num) (by decide) (by decide)
    ((dvd_two_pow_add_one_of_powMod (by decide) (by decide +kernel)).trans hd)
  exact S6 5 (by norm_num) (by decide) (by decide) 80449 h80449 (by decide)

end OMA.TinyBundle_383_397_409_419

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R2.H2 := by
  refine ⟨0, fun n h hiff hk => ?_⟩
  obtain ⟨k, hkmem, hmod⟩ := hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hkmem
  rcases hkmem with rfl | rfl | rfl | rfl
  · exact False.elim (OMA.TinyBundle_383_397_409_419.refute_383 h hiff (by simpa using hmod))
  · exact False.elim (OMA.TinyBundle_383_397_409_419.refute_397 h hiff (by simpa using hmod))
  · exact False.elim (OMA.TinyBundle_383_397_409_419.refute_409 h hiff (by simpa using hmod))
  · exact False.elim (OMA.TinyBundle_383_397_409_419.refute_419 h hiff (by simpa using hmod))
