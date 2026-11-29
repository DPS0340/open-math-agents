import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R3
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R2.H1.R3.H1

Credit: @DPS0340
-/

namespace W45P_Erdos396_R1H2R1H2R2H2R2H1R2H1R3H1

private lemma carry_dvd_aux : ∀ p v j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (v % p ^ j) → p ∣ v.centralBinom := by
  intro p v j hp hj hcarry
  have hv_ne : v.centralBinom ≠ 0 := (Nat.centralBinom_pos v).ne'
  rw [hp.dvd_iff_one_le_factorization hv_ne, Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' (b := max (j + 1) (Nat.log p (v + v) + 1)) hp (by omega)]
  refine Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj, by omega⟩, ?_⟩⟩
  have hmod : v % p ^ j + v % p ^ j = 2 * (v % p ^ j) := by omega
  omega

theorem sol : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R3.H1 := by
  intro m p j hp hj h
  exact carry_dvd_aux p m j hp hj h

end W45P_Erdos396_R1H2R1H2R2H2R2H1R2H1R3H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R3.H1 :=
  W45P_Erdos396_R1H2R1H2R2H2R2H1R2H1R3H1.sol
