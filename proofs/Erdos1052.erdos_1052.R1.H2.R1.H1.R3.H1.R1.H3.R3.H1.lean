import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1_H3_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R1.H3.R3.H1

Credit: @DPS0340
-/

namespace W44P_Erdos1052_R1H2R1H1R3H1R1H3R3H1

open scoped BigOperators

private lemma pow_one_add_le (x : ℚ) (hx0 : 0 ≤ x) :
    ∀ k : ℕ, (k : ℚ) * x ≤ 1 / 2 → (1 + x) ^ k ≤ 1 + 2 * (k : ℚ) * x
  | 0, _ => by simp
  | k + 1, hk => by
    have hk' : (k : ℚ) * x ≤ 1 / 2 := by
      have : ((k : ℚ) + 1) * x ≤ 1 / 2 := by simpa [Nat.cast_succ] using hk
      nlinarith
    have ih := pow_one_add_le x hx0 k hk'
    have hmul : (1 + x) ^ (k + 1) ≤ (1 + 2 * (k : ℚ) * x) * (1 + x) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ih (by linarith)
    have hkx : 2 * (k : ℚ) * x * x ≤ x := by nlinarith
    push_cast
    linarith

theorem sol : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1_H3_R3.H1 := by
  intro K
  refine ⟨max 128 (5000 * (K + 3) * (K + 1)), ?_⟩
  intro S hSne hScard hnot
  by_contra hall
  push Not at hall
  have h1 : ∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q := fun q hq => by
    have hgt := hall q hq
    have h128 : 128 ≤ max 128 (5000 * (K + 3) * (K + 1)) := le_max_left _ _
    have hK : K + 3 ≤ max 128 (5000 * (K + 3) * (K + 1)) := by
      have : K + 3 ≤ 5000 * (K + 3) * (K + 1) := by nlinarith
      exact this.trans (le_max_right _ _)
    omega
  apply hnot
  refine ⟨h1, ?_⟩
  set x : ℚ := 1 / (4000 * ((K : ℚ) + 1))
  have hx0 : 0 ≤ x := by positivity
  have hterm : ∀ q ∈ S, ((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ)) ≤ 1 + x := by
    intro q hq
    have hgt := hall q hq
    have hM : 5000 * (K + 3) * (K + 1) < q := lt_of_le_of_lt (le_max_right _ _) hgt
    have hqR : (5000 * ((K : ℚ) + 3) * ((K : ℚ) + 1)) < (q : ℚ) := by
      have h' : ((5000 * (K + 3) * (K + 1) : ℕ) : ℚ) < (q : ℚ) := Nat.cast_lt.mpr hM
      push_cast at h'; exact h'
    have hSR : (S.card : ℚ) ≤ (K : ℚ) := Nat.cast_le.mpr hScard
    have hden_pos : 0 < (q : ℚ) - 2 - (S.card : ℚ) := by
      have hq' : ((S.card : ℚ) + 3) ≤ (q : ℚ) := by
        have := Nat.cast_le (α := ℚ).mpr (h1 q hq).2; push_cast at this; exact this
      linarith
    rw [div_le_iff₀ hden_pos]
    have hKpos : (0 : ℚ) < 4000 * ((K : ℚ) + 1) := by positivity
    have hkey : ((S.card : ℚ) + 3) * (4000 * ((K : ℚ) + 1)) ≤ (q : ℚ) - 2 - (S.card : ℚ) := by
      have hle1 : ((S.card : ℚ) + 3) * (4000 * ((K : ℚ) + 1)) ≤
          ((K : ℚ) + 3) * (4000 * ((K : ℚ) + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) hKpos.le
      have hle2 : ((K : ℚ) + 3) * (4000 * ((K : ℚ) + 1)) + 2 + (S.card : ℚ) ≤
          5000 * ((K : ℚ) + 3) * ((K : ℚ) + 1) := by
        have hK0 : (0 : ℚ) ≤ (K : ℚ) := Nat.cast_nonneg K
        have h1' : (S.card : ℚ) + 2 ≤ 1000 * ((K : ℚ) + 3) * ((K : ℚ) + 1) := by
          have hmul1 : (K : ℚ) + 3 ≤ ((K : ℚ) + 3) * ((K : ℚ) + 1) := by
            have := mul_le_mul_of_nonneg_left (show (1 : ℚ) ≤ (K : ℚ) + 1 by linarith)
              (show (0 : ℚ) ≤ (K : ℚ) + 3 by linarith)
            linarith
          linarith
        linarith
      linarith
    have hkey2 : ((S.card : ℚ) + 3) ≤ x * ((q : ℚ) - 2 - (S.card : ℚ)) := by
      dsimp only [x]
      rw [one_div_mul_eq_div, le_div_iff₀ hKpos]
      exact hkey
    linarith
  have hprod_le : ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ (1 + x) ^ S.card := by
    calc ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ)))
        ≤ ∏ _q ∈ S, (1 + x) := Finset.prod_le_prod (fun q hq => by
          have := (h1 q hq).2
          have hden : (0 : ℚ) < (q : ℚ) - 2 - (S.card : ℚ) := by
            have hq' : ((S.card : ℚ) + 3) ≤ (q : ℚ) := by
              have h' := Nat.cast_le (α := ℚ).mpr this; push_cast at h'; exact h'
            linarith
          exact div_nonneg (by positivity) hden.le) hterm
      _ = (1 + x) ^ S.card := by simp
  have hSx : (S.card : ℚ) * x ≤ 1 / 2 := by
    have hSR : (S.card : ℚ) ≤ (K : ℚ) := Nat.cast_le.mpr hScard
    have hKpos : (0 : ℚ) < 4000 * ((K : ℚ) + 1) := by positivity
    dsimp only [x]
    rw [mul_one_div, div_le_iff₀ hKpos]
    linarith
  have hpow := pow_one_add_le x hx0 S.card hSx
  have hbound : 1 + 2 * (S.card : ℚ) * x ≤ 2101 / 2097 := by
    have hSR : (S.card : ℚ) ≤ (K : ℚ) := Nat.cast_le.mpr hScard
    have hKpos : (0 : ℚ) < 4000 * ((K : ℚ) + 1) := by positivity
    have h2Sx : 2 * (S.card : ℚ) * x ≤ 1 / 2000 := by
      dsimp only [x]
      rw [mul_one_div, div_le_iff₀ hKpos]
      linarith
    linarith
  exact hprod_le.trans (hpow.trans hbound)

end W44P_Erdos1052_R1H2R1H1R3H1R1H3R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1_H3_R3.H1 :=
  W44P_Erdos1052_R1H2R1H1R3H1R1H3R3H1.sol
