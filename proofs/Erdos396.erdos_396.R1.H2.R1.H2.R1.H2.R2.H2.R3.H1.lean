import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R3
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R2.H2.R3.H1

Credit: @DPS0340
-/

namespace W76P_Erdos396_R1H2R1H2R1H2R2H2R3H1

theorem sol : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R3.H1 := by
  intro c p d hc hd hp hrp h1 h2
  dsimp only
  have hsub : p + 2 * d - p = 2 * d := Nat.add_sub_cancel_left p (2 * d)
  rw [hsub]
  have hlt : p < p + 2 * d := by omega
  have hlow : p ≤ 2 * (c * (2 * d)) := by linarith
  have hhi : 2 * (c * (2 * d)) ≤ p + 2 * d := by
    have : (4 * c - 2) * d + 2 * d = 4 * c * d := by
      calc (4 * c - 2) * d + 2 * d = (4 * c - 2 + 2) * d := by ring
        _ = (4 * c) * d := by congr 1; omega
        _ = 4 * c * d := by ring
    linarith
  have hcr : c * (2 * d) < p := by
    by_cases hc1 : c = 1
    · subst hc1
      have h2dp : 2 * d ≤ p := by simpa using h2
      have hne : p ≠ 2 * d := by
        intro heq
        have h2dvd : 2 ∣ p := ⟨d, heq⟩
        rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h21 | h2p
        · omega
        · have h4 : p + 2 * d = 4 := by omega
          rw [h4] at hrp
          exact absurd hrp (by decide)
      omega
    · have hltc : 2 * c < 4 * c - 2 := by omega
      have hmul : 2 * c * d < (4 * c - 2) * d := Nat.mul_lt_mul_of_pos_right hltc (by omega)
      linarith
  exact ⟨hlt, hcr, hlow, hhi⟩

end W76P_Erdos396_R1H2R1H2R1H2R2H2R3H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R3.H1 :=
  W76P_Erdos396_R1H2R1H2R1H2R2H2R3H1.sol
