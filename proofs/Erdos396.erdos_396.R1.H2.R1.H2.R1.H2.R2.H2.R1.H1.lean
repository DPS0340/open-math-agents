import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R2.H2.R1.H1

Credit: @DPS0340
-/

namespace W73P_Erdos396_R1H2R1H2R1H2R2H2R1H1

theorem sol : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro c p d hc hd hle hlt
  have hsub : p + d - p = d := by omega
  rw [hsub]
  have h2c : (2 * c - 1) * d + d = 2 * c * d := by
    cases c with
    | zero => omega
    | succ k =>
      have : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [this]; ring
  have hcd_lt : c * d < p := by
    have : c * d ≤ (2 * c - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  have h2cd_le : 2 * (c * d) ≤ p + d := by
    have : (2 * c - 1) * d + d = 2 * (c * d) := by
      calc (2 * c - 1) * d + d = (2 * c - 1 + 1) * d := by ring
        _ = (2 * c) * d := by congr 1; omega
        _ = 2 * (c * d) := by ring
    omega
  exact ⟨by omega, hcd_lt, by linarith, h2cd_le⟩

end W73P_Erdos396_R1H2R1H2R1H2R2H2R1H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R1.H1 :=
  W73P_Erdos396_R1H2R1H2R1H2R2H2R1H1.sol
