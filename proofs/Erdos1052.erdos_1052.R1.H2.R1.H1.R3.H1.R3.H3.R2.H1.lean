import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3_H3_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R3.H3.R2.H1

Credit: @DPS0340
-/

namespace W36P_Erdos1052_R1H2R1H1R3H1R3H3R2H1

open scoped BigOperators

theorem sol : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3_H3_R2.H1 := by
  intro n hn S hS hlt
  have hn0 : n ≠ 0 := hn.2.ne'
  have hsub : S ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨hpp, hp2, hp2d⟩ := (hS p).mp hp
    exact Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hpp, dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hp2d, hn0⟩⟩
  have hge2 : ∀ z ∈ S, 2 ≤ n.factorization z := fun z hz => by
    obtain ⟨hzp, _, hz2d⟩ := (hS z).mp hz
    exact (hzp.pow_dvd_iff_le_factorization hn0).mp hz2d
  refine ⟨hsub, hge2, ?_⟩
  have hpart : S ∪ ((n.primeFactors.erase 2) \ S) = n.primeFactors.erase 2 :=
    Finset.union_sdiff_of_subset hsub
  have hprod_eq : ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) =
      (∏ z ∈ S, (1 + ((z : ℚ) ^ n.factorization z)⁻¹)) *
      ∏ p ∈ (n.primeFactors.erase 2) \ S, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) := by
    conv_lhs => rw [← hpart]
    exact Finset.prod_union Finset.disjoint_sdiff
  have hge1 : 1 ≤ ∏ p ∈ (n.primeFactors.erase 2) \ S, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
    Finset.prod_induction _ (fun x : ℚ => 1 ≤ x) (fun _ _ ha hb => by nlinarith) le_rfl
      fun p _ => by
        have : (0 : ℚ) ≤ ((p : ℚ) ^ n.factorization p)⁻¹ := by positivity
        linarith
  have hS_nonneg : 0 ≤ ∏ z ∈ S, (1 + ((z : ℚ) ^ n.factorization z)⁻¹) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hle : ∏ z ∈ S, (1 + ((z : ℚ) ^ n.factorization z)⁻¹) ≤
      ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) := by
    rw [hprod_eq]
    exact le_mul_of_one_le_right hS_nonneg hge1
  exact lt_of_le_of_lt hle hlt

end W36P_Erdos1052_R1H2R1H1R3H1R3H3R2H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3_H3_R2.H1 :=
  W36P_Erdos1052_R1H2R1H1R3H1R3H3R2H1.sol
