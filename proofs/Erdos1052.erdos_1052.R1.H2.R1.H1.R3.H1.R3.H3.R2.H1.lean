import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3_H3_R2
import Mathlib

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3_H3_R2.H1 := by
  intro n hn S hS hlt2
  have hn0 : n ≠ 0 := hn.2.ne'
  have hsub : S ⊆ n.primeFactors.erase 2 := by
    intro z hz
    obtain ⟨hzp, hz2, hzsq⟩ := (hS z).mp hz
    have hzd : z ∣ n := (dvd_pow_self z (by decide : 2 ≠ 0)).trans hzsq
    exact Finset.mem_erase.mpr ⟨hz2, Nat.mem_primeFactors.mpr ⟨hzp, hzd, hn0⟩⟩
  have hge2 : ∀ z ∈ S, 2 ≤ n.factorization z := by
    intro z hz
    obtain ⟨hzp, _, hzsq⟩ := (hS z).mp hz
    exact (hzp.pow_dvd_iff_le_factorization hn0).mp hzsq
  have hrest_ge1 : 1 ≤ ∏ p ∈ (n.primeFactors.erase 2) \ S, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
    Finset.one_le_prod fun p _ => le_add_of_nonneg_right (by positivity)
  have hS_nonneg : 0 ≤ ∏ z ∈ S, (1 + ((z : ℚ) ^ n.factorization z)⁻¹) :=
    Finset.prod_nonneg fun z _ => by positivity
  have hprod_le :
      ∏ z ∈ S, (1 + ((z : ℚ) ^ n.factorization z)⁻¹) ≤
      ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) := by
    rw [← Finset.prod_sdiff hsub]
    nlinarith [mul_le_mul_of_nonneg_right hrest_ge1 hS_nonneg]
  exact ⟨hsub, hge2, lt_of_le_of_lt hprod_le hlt2⟩
