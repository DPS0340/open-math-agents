import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3_H3_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H2.R3.H3.R3.H2

Credit: @DPS0340
-/

namespace W43P_Erdos1052_R1H2R1H1R3H2R3H3R3H2

open scoped BigOperators

theorem sol : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3_H3_R3.H2 := by
  intro n S P F hSP hsq hfac hFsub
  have hFP : F ⊆ P := by
    intro p hp
    obtain ⟨hp2, hp_pf⟩ := Finset.mem_erase.mp (hFsub hp)
    exact Finset.mem_filter.mpr ⟨hp_pf, hp2,
      hfac p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)⟩
  refine ⟨hFP, Disjoint.mono_right hFP hSP, ?_⟩
  set m := 2 ^ padicValNat 2 n + 1
  have hm0 : m ≠ 0 := by positivity
  have hfac1 : ∀ p ∈ m.primeFactors, m.factorization p = 1 := by
    intro p hpF
    have hp := Nat.prime_of_mem_primeFactors hpF
    have h1 : 1 ≤ m.factorization p :=
      (hp.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hpF)
    by_contra hne
    have h2 : 2 ≤ m.factorization p := by omega
    have hdvd : p * p ∣ m := by
      rw [← sq]
      exact dvd_trans (pow_dvd_pow p h2) (Nat.ordProj_dvd m p)
    exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hdvd))
  calc ∏ p ∈ F, p = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
        Finset.prod_congr rfl fun p hp => by rw [hfac1 p hp, pow_one]
    _ = m := (Nat.prod_primeFactors_pow_factorization hm0).symm

end W43P_Erdos1052_R1H2R1H1R3H2R3H3R3H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3_H3_R3.H2 :=
  W43P_Erdos1052_R1H2R1H1R3H2R3H3R3H2.sol
