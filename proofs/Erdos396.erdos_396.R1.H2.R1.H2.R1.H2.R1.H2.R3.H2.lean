import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R3
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R1.H2.R3.H2

Credit: @DPS0340
-/

namespace W68P_Erdos396_R1H2R1H2R1H2R1H2R3H2

theorem sol : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R3.H2 := by
  intro B u i p hB hi hp hpB hpdvd
  dsimp only
  let M : ℕ := 2431 * Nat.factorial 18
  let K : ℕ := B.factorial * (u + 1)
  have hi1_dvd : i + 1 ∣ M :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial (by omega) (by omega)) 2431
  have hMq : (i + 1) * (M / (i + 1)) = M := Nat.mul_div_cancel' hi1_dvd
  have hq_pos : 1 ≤ M / (i + 1) * K :=
    Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd (by positivity) hi1_dvd) (by omega))
      (Nat.mul_pos (Nat.factorial_pos B) (by omega))
  have hMK_ge : i + 1 ≤ M * K := by
    calc i + 1 = (i + 1) * 1 := (mul_one _).symm
      _ ≤ (i + 1) * (M / (i + 1) * K) := Nat.mul_le_mul_left _ hq_pos
      _ = M * K := by rw [← mul_assoc, hMq]
  have hni_eq : (i + 1) * (M / (i + 1) * K - 1) = (M * K - 1) - i := by
    rw [Nat.mul_sub, mul_one, ← mul_assoc, hMq]
    omega
  have hp_ni : p ∣ (M * K - 1) - i := hni_eq ▸ dvd_mul_of_dvd_right hpdvd (i + 1)
  refine ⟨hp_ni, fun r => ?_⟩
  obtain ⟨t, ht⟩ := hp_ni
  have hn_eq : M * K - 1 = p * t + i := by omega
  have hdiv1 : ((M * K - 1) - i) / p = t := by
    rw [ht, Nat.mul_div_right t hp.pos]
  have hdiv2 : (M * K - 1) / p = t := by
    rw [hn_eq, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hdiv_eq : ((M * K - 1) - i) / p = (M * K - 1) / p := hdiv1.trans hdiv2.symm
  rw [hdiv_eq, Nat.div_div_eq_div_mul, ← pow_succ']

end W68P_Erdos396_R1H2R1H2R1H2R1H2R3H2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R3.H2 :=
  W68P_Erdos396_R1H2R1H2R1H2R1H2R3H2.sol
