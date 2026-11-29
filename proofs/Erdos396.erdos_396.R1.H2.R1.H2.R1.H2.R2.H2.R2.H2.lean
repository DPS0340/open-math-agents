import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R2
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R2.H2.R2.H2

Credit: @DPS0340
-/

namespace W74P_Erdos396_R1H2R1H2R1H2R2H2R2H2

theorem sol : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R2.H2 := by
  intro c N p hc hp hrp hpN h1 h2
  dsimp only
  set r := N / p
  have hpr : p * r = N := Nat.mul_div_cancel' hpN
  have hp_pos : 0 < p := hp.pos
  have h1' : (2 * c - 1) * r ≤ 2 * c * p := by
    have : p * ((2 * c - 1) * r) ≤ p * (2 * c * p) := by
      calc p * ((2 * c - 1) * r) = (2 * c - 1) * (p * r) := by ring
        _ = (2 * c - 1) * N := by rw [hpr]
        _ ≤ 2 * c * p ^ 2 := h1
        _ = p * (2 * c * p) := by ring
    exact Nat.le_of_mul_le_mul_left this hp_pos
  have h2' : (2 * c + 1) * p ≤ 2 * c * r := by
    have : p * ((2 * c + 1) * p) ≤ p * (2 * c * r) := by
      calc p * ((2 * c + 1) * p) = (2 * c + 1) * p ^ 2 := by ring
        _ ≤ 2 * c * N := h2
        _ = 2 * c * (p * r) := by rw [hpr]
        _ = p * (2 * c * r) := by ring
    exact Nat.le_of_mul_le_mul_left this hp_pos
  have hlt : p < r := by
    have : 2 * c * p < 2 * c * r := by nlinarith
    exact (Nat.mul_lt_mul_left (by omega : 0 < 2 * c)).mp this
  have hlow : p ≤ 2 * (c * (r - p)) := by
    have hsub : 2 * (c * (r - p)) + 2 * c * p = 2 * c * r := by
      rw [← mul_assoc, ← Nat.mul_add, Nat.sub_add_cancel hlt.le]
    nlinarith
  have hhi : 2 * (c * (r - p)) ≤ r := by
    have hsub : 2 * (c * (r - p)) + 2 * c * p = 2 * c * r := by
      rw [← mul_assoc, ← Nat.mul_add, Nat.sub_add_cancel hlt.le]
    have h2c : (2 * c - 1) * r + r = 2 * c * r := by
      calc (2 * c - 1) * r + r = (2 * c - 1 + 1) * r := by ring
        _ = (2 * c) * r := by congr 1; omega
    omega
  have hcr : c * (r - p) < p := by
    by_cases hc1 : c = 1
    · subst hc1
      have hr2p : r ≤ 2 * p := by simpa using h1'
      have hne : r ≠ 2 * p := by
        intro heq
        have hdvd : 2 ∣ r := ⟨p, heq⟩
        rcases hrp.eq_one_or_self_of_dvd 2 hdvd with h21 | h2r
        · omega
        · have := hp.two_le; omega
      omega
    · have hc2 : 2 ≤ c := by omega
      have hmul : (2 * c - 1) * (c * r) < (2 * c - 1) * ((c + 1) * p) := by
        have hstep1 : (2 * c - 1) * (c * r) ≤ 2 * c ^ 2 * p := by
          calc (2 * c - 1) * (c * r) = c * ((2 * c - 1) * r) := by ring
            _ ≤ c * (2 * c * p) := Nat.mul_le_mul_left c h1'
            _ = 2 * c ^ 2 * p := by ring
        have hcoef : 2 * c ^ 2 < (2 * c - 1) * (c + 1) := by
          have : (2 * c - 1) * (c + 1) + (c + 1) = 2 * c * (c + 1) := by
            calc (2 * c - 1) * (c + 1) + (c + 1) = (2 * c - 1 + 1) * (c + 1) := by ring
              _ = 2 * c * (c + 1) := by congr 1; omega
          nlinarith
        have hstep2 : 2 * c ^ 2 * p < (2 * c - 1) * (c + 1) * p :=
          Nat.mul_lt_mul_of_pos_right hcoef hp_pos
        linarith [show (2 * c - 1) * (c + 1) * p = (2 * c - 1) * ((c + 1) * p) by ring]
      have hcr_lt : c * r < (c + 1) * p := (Nat.mul_lt_mul_left (by omega : 0 < 2 * c - 1)).mp hmul
      have hsub : c * (r - p) + c * p = c * r := by rw [← Nat.mul_add, Nat.sub_add_cancel hlt.le]
      nlinarith
  exact ⟨hpr, hlt, hcr, hlow, hhi⟩

end W74P_Erdos396_R1H2R1H2R1H2R2H2R2H2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R2.H2 :=
  W74P_Erdos396_R1H2R1H2R1H2R2H2R2H2.sol
