import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R3
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R2.H2.R3.H2

Credit: @DPS0340
-/

namespace W76P_Erdos396_R1H2R1H2R1H2R2H2R3H2

theorem sol : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R3.H2 := by
  intro i t p hi hp hdvd
  set M := (2431 * Nat.factorial 18) / (i + 1)
  have hM_pos : 1 ≤ M := by
    dsimp only [M]
    interval_cases i <;> decide
  have hM_dvd : ∀ q : ℕ, q.Prime → q ≤ 17 → q ∣ M := by
    intro q hq hq17
    dsimp only [M]
    interval_cases q <;> first | (exfalso; revert hq; decide) | (interval_cases i <;> decide)
  have hgt17 : 18 ≤ p := by
    by_contra hle
    have hp17 : p ≤ 17 := by omega
    have hdM : p ∣ M * (t + 1) := dvd_mul_of_dvd_left (hM_dvd p hp hp17) (t + 1)
    have hpos : 1 ≤ M * (t + 1) := Nat.mul_pos hM_pos (Nat.succ_pos t)
    have hsub : M * (t + 1) - (M * (t + 1) - 1) = 1 := by omega
    have hd1 : p ∣ 1 := hsub ▸ Nat.dvd_sub hdM hdvd
    exact hp.not_dvd_one hd1
  exact ⟨by omega, hp.odd_of_ne_two (by omega)⟩

end W76P_Erdos396_R1H2R1H2R1H2R2H2R3H2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R3.H2 :=
  W76P_Erdos396_R1H2R1H2R1H2R2H2R3H2.sol
