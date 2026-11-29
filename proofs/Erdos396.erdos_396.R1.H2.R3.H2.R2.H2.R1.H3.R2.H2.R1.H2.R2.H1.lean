import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2_H2_R1_H2_R2
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1.H3.R2.H2.R1.H2.R2.H1

Credit: @DPS0340
-/

namespace W78P_Erdos396_R1H2R3H2R2H2R1H3R2H2R1H2R2H1

theorem sol : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2_H2_R1_H2_R2.H1 := by
  intro p X hp
  refine Finset.card_le_card fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_Ico] at hj ⊢
  refine ⟨⟨hj.1.1, ?_⟩, hj.2⟩
  have h2p : 2 ≤ p := hp.two_le
  have hmod_pos : 0 < (X / p ^ (j - 1)) % p := by omega
  have hdiv_pos : 0 < X / p ^ (j - 1) := by
    by_contra h0
    have hze : X / p ^ (j - 1) = 0 := Nat.eq_zero_of_not_pos h0
    rw [hze, Nat.zero_mod] at hmod_pos
    omega
  have hpow_le : p ^ (j - 1) ≤ X := by
    by_contra hgt
    have hlt : X < p ^ (j - 1) := by omega
    rw [Nat.div_eq_of_lt hlt] at hdiv_pos
    omega
  have hlog : j - 1 ≤ Nat.log p X := Nat.le_log_of_pow_le hp.one_lt hpow_le
  omega

end W78P_Erdos396_R1H2R3H2R2H2R1H3R2H2R1H2R2H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2_H2_R1_H2_R2.H1 :=
  W78P_Erdos396_R1H2R3H2R2H2R1H3R2H2R1H2R2H1.sol
