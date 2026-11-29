import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R3_H3_R2
import Mathlib

namespace OMAE396Kummer

open Finset

private lemma carry_eq (p n j : ℕ) (hp : 0 < p) :
    (2 * n) / p ^ j - 2 * (n / p ^ j) = if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0 := by
  set d := p ^ j
  have hpos : 0 < d := pow_pos hp j
  have hdm : d * (n / d) + n % d = n := Nat.div_add_mod n d
  have hlt : n % d < d := Nat.mod_lt n hpos
  split_ifs with h
  · have h1 : 2 * n = d * (2 * (n / d) + 1) + (2 * (n % d) - d) := by
      have : 2 * (d * (n / d) + n % d) = 2 * n := by rw [hdm]
      have hd : d * (2 * (n / d) + 1) = 2 * (d * (n / d)) + d := by ring
      omega
    have hrem : (2 * (n % d) - d) / d = 0 := Nat.div_eq_of_lt (by omega)
    have h2 : (2 * n) / d = 2 * (n / d) + 1 := by
      rw [h1, Nat.mul_add_div hpos, hrem, add_zero]
    omega
  · have h1 : 2 * n = d * (2 * (n / d)) + 2 * (n % d) := by
      have : 2 * (d * (n / d) + n % d) = 2 * n := by rw [hdm]
      have hd : d * (2 * (n / d)) = 2 * (d * (n / d)) := by ring
      omega
    have hrem : (2 * (n % d)) / d = 0 := Nat.div_eq_of_lt (by omega)
    have h2 : (2 * n) / d = 2 * (n / d) := by
      rw [h1, Nat.mul_add_div hpos, hrem, add_zero]
    omega

private lemma centralBinom_factorization_eq_carries {p k : ℕ} (hp : p.Prime) :
    k.centralBinom.factorization p =
      ((Icc 1 (Nat.log p (2 * k))).filter (fun j => p ^ j ≤ 2 * (k % p ^ j))).card := by
  have : Fact p.Prime := ⟨hp⟩
  have hmul : k.centralBinom * (k.factorial * k.factorial) = (2 * k).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    have hsub : 2 * k - k = k := by omega
    rw [hsub] at h
    linarith
  have hfac : k.centralBinom.factorization p + 2 * k.factorial.factorization p =
      (2 * k).factorial.factorization p := by
    have h := congrArg (fun x : ℕ => x.factorization p) hmul
    rw [Nat.factorization_mul (Nat.centralBinom_ne_zero k) (mul_ne_zero (Nat.factorial_ne_zero k) (Nat.factorial_ne_zero k)),
      Finsupp.add_apply,
      Nat.factorization_mul (Nat.factorial_ne_zero k) (Nat.factorial_ne_zero k),
      Finsupp.add_apply] at h
    omega
  set b := Nat.log p (2 * k) + 1
  have hlt2 : Nat.log p (2 * k) < b := Nat.lt_succ_self _
  have hlt1 : Nat.log p k < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hlt2
  have h2k : (2 * k).factorial.factorization p = ∑ j ∈ Ico 1 b, (2 * k) / p ^ j := by
    rw [Nat.factorization_def _ hp, padicValNat_factorial hlt2]
  have hk : k.factorial.factorization p = ∑ j ∈ Ico 1 b, k / p ^ j := by
    rw [Nat.factorization_def _ hp, padicValNat_factorial hlt1]
  have hle_term : ∀ j ∈ Ico 1 b, 2 * (k / p ^ j) ≤ (2 * k) / p ^ j := by
    intro j _
    have hpos : 0 < p ^ j := pow_pos hp.pos j
    have hdm := Nat.div_add_mod k (p ^ j)
    have h1 : p ^ j * (2 * (k / p ^ j)) ≤ 2 * k := by
      calc p ^ j * (2 * (k / p ^ j)) = 2 * (p ^ j * (k / p ^ j)) := by ring
        _ ≤ 2 * k := Nat.mul_le_mul_left 2 (Nat.mul_div_le k (p ^ j))
    exact (Nat.le_div_iff_mul_le hpos).mpr (by rw [mul_comm]; exact h1)
  have hsub_sum : ∑ j ∈ Ico 1 b, ((2 * k) / p ^ j - 2 * (k / p ^ j)) +
      2 * ∑ j ∈ Ico 1 b, (k / p ^ j) = ∑ j ∈ Ico 1 b, (2 * k) / p ^ j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj => Nat.sub_add_cancel (hle_term j hj)
  have hcb : k.centralBinom.factorization p = ∑ j ∈ Ico 1 b, ((2 * k) / p ^ j - 2 * (k / p ^ j)) := by
    omega
  have hIco : Ico 1 b = Icc 1 (Nat.log p (2 * k)) := rfl
  rw [hcb, hIco, Finset.card_filter]
  exact Finset.sum_congr rfl fun j _ => carry_eq p k j hp.pos

private lemma step_value {p m j : ℕ} (hp2 : 2 < p)
    (hm : p ∣ m) (hj : j + 1 < p) :
    (m + (j + 1)).centralBinom.factorization p = (m + j).centralBinom.factorization p +
      (2 * (m + j) + 1).factorization p := by
  have hden : ¬ p ∣ m + j + 1 := by
    rw [Nat.add_assoc, Nat.dvd_add_right hm]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hj
  have htwo : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) hp2
  have h := congrArg (fun x : ℕ => x.factorization p) (Nat.succ_mul_centralBinom_succ (m + j))
  change ((m + j + 1) * (m + j + 1).centralBinom).factorization p =
    (2 * (2 * (m + j) + 1) * (m + j).centralBinom).factorization p at h
  rw [Nat.factorization_mul (by omega) (Nat.centralBinom_ne_zero _), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hden, zero_add,
    Nat.factorization_mul (by positivity) (Nat.centralBinom_ne_zero _), Finsupp.add_apply,
    Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd htwo, zero_add] at h
  simpa [Nat.add_assoc, Nat.add_comm ((2 * (m + j) + 1).factorization p)] using h

private lemma shifted_value {p m : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hm : p ∣ m)
    (i : ℕ) (hi : i < p) :
    (m + i).centralBinom.factorization p = m.centralBinom.factorization p +
      (if p ≤ 2 * i then (2 * m + p).factorization p else 0) := by
  have hpodd := hp.odd_of_ne_two (by omega)
  induction i with
  | zero => simp [show ¬ p ≤ 0 by omega]
  | succ j ih =>
    rw [step_value hp2 hm hi, ih (by omega)]
    by_cases heq : 2 * j + 1 = p
    · have hleft : ¬ p ≤ 2 * j := by omega
      have hright : p ≤ 2 * (j + 1) := by omega
      simp [hleft, hright, show 2 * (m + j) + 1 = 2 * m + p by omega]
    · have hlow : ¬ p ∣ 2 * j + 1 := by
        intro hd
        exact heq (Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by omega))
      have hn : ¬ p ∣ 2 * (m + j) + 1 := by
        rw [show 2 * (m + j) + 1 = 2 * m + (2 * j + 1) by ring, Nat.dvd_add_right (dvd_mul_of_dvd_right hm 2)]
        exact hlow
      have hiff : p ≤ 2 * (j + 1) ↔ p ≤ 2 * j := by obtain ⟨u, hu⟩ := hpodd; omega
      simp [hiff, Nat.factorization_eq_zero_of_not_dvd hn]

private lemma shift_capped {p m i : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hm : p ∣ m)
    (hm0 : m ≠ 0) (hi : i < p) :
    (m.factorization p ≤ (m + i).centralBinom.factorization p) ↔
      m.factorization p ≤ m.centralBinom.factorization p + (if p ≤ 2 * i then 1 else 0) := by
  rw [shifted_value hp hp2 hm i hi]
  by_cases hpi : p ≤ 2 * i
  · simp only [if_pos hpi]
    have hplus : p ∣ 2 * m + p := dvd_add (dvd_mul_of_dvd_right hm 2) (dvd_refl p)
    have h1 := (hp.dvd_iff_one_le_factorization (by have := hp.pos; omega : 2 * m + p ≠ 0)).mp hplus
    by_cases hhigh : 2 ≤ m.factorization p
    · obtain ⟨v, hv⟩ := (hp.pow_dvd_iff_le_factorization hm0).mpr hhigh
      have hs : 2 * m + p = p * (p * (2 * v) + 1) := by rw [hv]; ring
      have hu : ¬ p ∣ p * (2 * v) + 1 := by simpa [Nat.dvd_add_right (dvd_mul_right p (2 * v))] using hp.not_dvd_one
      rw [hs, Nat.factorization_mul hp.ne_zero (by positivity), Finsupp.add_apply,
        hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hu, add_zero]
    · omega
  · simp [hpi]

theorem main :
    ∀ m p i : ℕ, p.Prime → 0 < m → i + 1 < p → p ∣ m →
      (padicValNat p m ≤ m.centralBinom.factorization p + (if p ≤ 2 * i then 1 else 0) ↔
        padicValNat p m ≤
          ((Icc 1 (Nat.log p (2 * (m + i)))).filter
            fun j => p ^ j ≤ 2 * ((m + i) % p ^ j)).card) := by
  intro m p i hp hm hi hpm
  rw [← centralBinom_factorization_eq_carries hp, ← Nat.factorization_def m hp]
  by_cases hp2 : p = 2
  · subst hp2
    have hi0 : i = 0 := by omega
    subst hi0
    simp
  · have hgt2 : 2 < p := by have := hp.two_le; omega
    exact (shift_capped hp hgt2 hpm hm.ne' (by omega)).symm

end OMAE396Kummer

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R3_H3_R2.H1 := by
  exact OMAE396Kummer.main
