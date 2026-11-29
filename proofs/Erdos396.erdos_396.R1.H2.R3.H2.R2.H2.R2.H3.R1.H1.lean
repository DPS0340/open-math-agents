import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R1.H1 := by
  intro p m hp
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
  refine ⟨fun ⟨⟨hj1, _⟩, hle⟩ => ⟨⟨hj1, ?_⟩, hle⟩, fun ⟨⟨hj1, _⟩, hle⟩ => ⟨⟨hj1, ?_⟩, hle⟩⟩
  · exact Nat.le_log_of_pow_le hp (hle.trans (Nat.mul_le_mul_left 2 (Nat.mod_le m (p ^ j))))
  · have hlt : j < p ^ j := Nat.lt_pow_self hp
    have h2m : p ^ j ≤ 2 * m := hle.trans (Nat.mul_le_mul_left 2 (Nat.mod_le m (p ^ j)))
    omega
