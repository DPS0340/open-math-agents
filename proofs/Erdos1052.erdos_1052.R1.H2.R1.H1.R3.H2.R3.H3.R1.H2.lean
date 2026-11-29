import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3_H3_R1
import Mathlib

namespace OMA.Batch26_KW

private lemma one_add_pow_le (K : ℕ) :
    let x : ℚ := 1 / (2097 * ((K : ℚ) + 1))
    ∀ m : ℕ, m ≤ K → (1 + x) ^ m ≤ 1 + 2 * (m : ℚ) * x := by
  intro x m hm
  have hx0 : 0 ≤ x := by positivity
  induction m with
  | zero => simp
  | succ m ih =>
    have ihm := ih (Nat.le_of_succ_le hm)
    have hstep : (1 + x) ^ (m + 1) ≤ (1 + 2 * (m : ℚ) * x) * (1 + x) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ihm (by linarith)
    have hmx : 2 * (m : ℚ) * x ≤ 1 := by
      have hmK : (m : ℚ) ≤ (K : ℚ) := by exact_mod_cast (Nat.le_of_succ_le hm)
      have hden : (0 : ℚ) < 2097 * ((K : ℚ) + 1) := by positivity
      dsimp only [x]
      rw [mul_one_div, div_le_one hden]
      linarith
    have hsq : 2 * (m : ℚ) * x * x ≤ x := by nlinarith
    have hpush : ((m + 1 : ℕ) : ℚ) = (m : ℚ) + 1 := by push_cast; ring
    rw [hpush]
    nlinarith

end OMA.Batch26_KW

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3_H3_R1.H2 := by
  intro K
  refine ⟨2097 * (K + 1) * (K + 3) + K + 128, ?_⟩
  intro S _ hcard hneg
  by_contra hno
  push_neg at hno
  apply hneg
  refine ⟨fun z hz => ?_, ?_⟩
  · have hlt := hno z hz
    omega
  · set x : ℚ := 1 / (2097 * ((K : ℚ) + 1))
    have hx0 : 0 ≤ x := by positivity
    have hterm : ∀ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 1 + x := by
      intro z hz
      have hlt : 2097 * (K + 1) * (K + 3) + K + 128 < z := hno z hz
      have hltQ : (2097 : ℚ) * ((K : ℚ) + 1) * ((K : ℚ) + 3) + (K : ℚ) + 128 < (z : ℚ) := by
        exact_mod_cast hlt
      have hcQ : (S.card : ℚ) ≤ (K : ℚ) := by exact_mod_cast hcard
      have hden : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ) := by nlinarith
      rw [div_le_iff₀ hden]
      have hK1 : (0 : ℚ) < 2097 * ((K : ℚ) + 1) := by positivity
      have hmul : (S.card : ℚ) + 3 ≤ x * ((z : ℚ) - 2 - (S.card : ℚ)) := by
        dsimp only [x]
        rw [one_div_mul_eq_div, le_div_iff₀ hK1]
        nlinarith
      linarith
    have hnonneg : ∀ z ∈ S, (0 : ℚ) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
      intro z hz
      have hlt := hno z hz
      have hden : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ) := by
        have h1 : S.card + 2 < z := by omega
        have h2 : ((S.card + 2 : ℕ) : ℚ) < (z : ℚ) := by exact_mod_cast h1
        push_cast at h2; linarith
      exact div_nonneg (by positivity) (le_of_lt hden)
    have hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ (1 + x) ^ S.card := by
      calc ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))
          ≤ ∏ _z ∈ S, (1 + x) := Finset.prod_le_prod hnonneg hterm
        _ = (1 + x) ^ S.card := by rw [Finset.prod_const]
    have hpow : (1 + x) ^ S.card ≤ (1 + x) ^ K := pow_le_pow_right₀ (by linarith) hcard
    have hbern : (1 + x) ^ K ≤ 1 + 2 * (K : ℚ) * x := OMA.Batch26_KW.one_add_pow_le K K le_rfl
    have hfin : 1 + 2 * (K : ℚ) * x ≤ 2101 / 2097 := by
      have hK1 : (0 : ℚ) < 2097 * ((K : ℚ) + 1) := by positivity
      dsimp only [x]
      have hfrac : 2 * (K : ℚ) * (1 / (2097 * ((K : ℚ) + 1))) ≤ 2 / 2097 := by
        rw [mul_one_div, div_le_div_iff₀ hK1 (by norm_num : (0 : ℚ) < 2097)]
        linarith
      linarith
    linarith
