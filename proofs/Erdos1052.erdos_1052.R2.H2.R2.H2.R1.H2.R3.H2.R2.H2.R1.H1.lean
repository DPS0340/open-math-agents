import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H2_R2_H2_R1
import Mathlib

/-!
Proof of `Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R3.H2.R2.H2.R1.H1`:
Elementary algebraic inequality:
If `U = 0`, then `p ≤ 2 ≤ 5 * D * (U + 1)`.
Otherwise let `g = x * D - (x + 1) * U ≥ 1`. Then `U < D`, so `x ≤ x * (D - U) = U + g ≤ g * (U + 1)`.
Expanding `(x * D * p * q - (x + 1) * U * (p + 1) * (q + 1)) * p ≤ 2 * x * D * p * q` with `p ≤ q`
yields `g * p * q ≤ 5 * x * D * q ≤ 5 * g * D * (U + 1) * q`, whence `p ≤ 5 * D * (U + 1)`.
-/

namespace OMA.Proof_Erdos1052_Up85957_H1

theorem solution_aux :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H2_R2_H2_R1.H1 := by
  intro x D U p q hp hpq hlt hgap
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hpq_pos : 0 < p * q := Nat.mul_pos hp hq
  have hxD_pos : 0 < x * D := by
    by_contra h0
    have : x * D = 0 := by omega
    rw [this, zero_mul, zero_mul] at hlt
    exact Nat.not_lt_zero _ hlt
  have hD_pos : 0 < D := by
    by_contra h0
    have : D = 0 := by omega
    rw [this, mul_zero] at hxD_pos; omega
  have hx_pos : 0 < x := by
    by_contra h0
    have : x = 0 := by omega
    rw [this, zero_mul] at hxD_pos; omega
  by_cases hU0 : U = 0
  · subst hU0
    simp only [mul_zero, zero_mul, Nat.sub_zero] at hgap
    have hA_pos : 0 < x * D * p * q := Nat.mul_pos (Nat.mul_pos hxD_pos hp) hq
    have hp2 : p ≤ 2 := by
      have : x * D * p * q * p ≤ x * D * p * q * 2 := by linarith
      exact Nat.le_of_mul_le_mul_left this hA_pos
    nlinarith
  · have hU_pos : 0 < U := by omega
    have hxU_lt_xD : (x + 1) * U < x * D := by
      have h1 : (x + 1) * U * (p * q) < x * D * (p * q) := by
        have h2 : (x + 1) * U * (p * q) ≤ (x + 1) * U * (p + 1) * (q + 1) := by
          have : p * q ≤ (p + 1) * (q + 1) := by nlinarith
          calc (x + 1) * U * (p * q) ≤ (x + 1) * U * ((p + 1) * (q + 1)) := Nat.mul_le_mul_left _ this
            _ = (x + 1) * U * (p + 1) * (q + 1) := by ring
        have h3 : x * D * p * q = x * D * (p * q) := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right h1
    set g := x * D - (x + 1) * U
    have hg_pos : 1 ≤ g := by omega
    have hUD : U < D := by nlinarith
    have hx_le_g : x ≤ g * (U + 1) := by
      have hg_eq : g + (x + 1) * U = x * D := Nat.sub_add_cancel (le_of_lt hxU_lt_xD)
      have h1 : x * (D - U) = U + g := by
        have hmul : x * (D - U) + x * U = x * D := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hUD)]
        nlinarith
      have h2 : x ≤ x * (D - U) := Nat.le_mul_of_pos_right x (by omega)
      have h3 : U + g ≤ g * (U + 1) := by nlinarith
      omega
    have hgap_div : x * D * p * q - (x + 1) * U * (p + 1) * (q + 1) ≤ 2 * (x * D * q) := by
      have h1 : (x * D * p * q - (x + 1) * U * (p + 1) * (q + 1)) * p ≤ (2 * (x * D * q)) * p := by
        calc
          (x * D * p * q - (x + 1) * U * (p + 1) * (q + 1)) * p ≤ 2 * (x * D * p * q) := hgap
          _ = 2 * (x * D * q) * p := by ring
      exact Nat.le_of_mul_le_mul_right h1 hp
    have hexpand : x * D * p * q ≤ 2 * (x * D * q) + (x + 1) * U * (p + 1) * (q + 1) := by omega
    have hgpq : g * p * q ≤ 2 * (x * D * q) + (x + 1) * U * (p + q + 1) := by
      have hid : g * p * q + (x + 1) * U * (p * q) = x * D * p * q := by
        have hg_eq : g + (x + 1) * U = x * D := Nat.sub_add_cancel (le_of_lt hxU_lt_xD)
        calc
          g * p * q + (x + 1) * U * (p * q) = (g + (x + 1) * U) * (p * q) := by ring
          _ = x * D * (p * q) := by rw [hg_eq]
          _ = x * D * p * q := by ring
      have hB : (x + 1) * U * (p + 1) * (q + 1) = (x + 1) * U * (p * q) + (x + 1) * U * (p + q + 1) := by ring
      omega
    have h3q : (x + 1) * U * (p + q + 1) ≤ x * D * (3 * q) := by
      have h1 : p + q + 1 ≤ 3 * q := by omega
      exact Nat.mul_le_mul (le_of_lt hxU_lt_xD) h1
    have h5 : g * p * q ≤ 5 * (x * D) * q := by
      calc
        g * p * q ≤ 2 * (x * D * q) + x * D * (3 * q) := le_trans hgpq (Nat.add_le_add_left h3q _)
        _ = 5 * (x * D) * q := by ring
    have h5' : g * p ≤ 5 * (x * D) := Nat.le_of_mul_le_mul_right h5 hq
    have hfin : g * p ≤ g * (5 * D * (U + 1)) := by
      calc
        g * p ≤ 5 * (x * D) := h5'
        _ ≤ 5 * (g * (U + 1) * D) := Nat.mul_le_mul_left 5 (Nat.mul_le_mul_right D hx_le_g)
        _ = g * (5 * D * (U + 1)) := by ring
    exact Nat.le_of_mul_le_mul_left hfin hg_pos

end OMA.Proof_Erdos1052_Up85957_H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H2_R2_H2_R1.H1 :=
  OMA.Proof_Erdos1052_Up85957_H1.solution_aux
