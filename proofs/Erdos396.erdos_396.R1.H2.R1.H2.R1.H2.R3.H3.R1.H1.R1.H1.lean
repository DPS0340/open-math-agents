import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R3_H3_R1_H1_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R3.H3.R1.H1.R1.H1

Credit: @DPS0340
-/

namespace W26P_Erdos396_R1H2R1H2R1H2R3H3R1H1R1H1

theorem sol : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R3_H3_R1_H1_R1.H1 := by
  intro q h x hx
  by_contra hnu
  rcases Nat.eq_zero_or_pos x with rfl | hx_pos
  · simp at hx; subst hx
    exact h 2 Nat.prime_two (dvd_zero _)
  · have hx_gt1 : 1 < x := by
      have : x ≠ 1 := fun h1 => hnu (h1 ▸ isUnit_one)
      omega
    obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd hx_gt1.ne'
    exact h p hp ((mul_dvd_mul hpx hpx).trans hx)

end W26P_Erdos396_R1H2R1H2R1H2R3H3R1H1R1H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R3_H3_R1_H1_R1.H1 :=
  W26P_Erdos396_R1H2R1H2R1H2R3H3R1H1R1H1.sol
