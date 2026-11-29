import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R1_H1_R2
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R3.H1.R1.H1.R2.H1

Credit: @DPS0340
-/

namespace W79P_Erdos142_variantslowerR1H2R3H1R1H1R2H2R3H1R1H1R2H1

open scoped BigOperators

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R1_H1_R2.H1 := by
  classical
  intro A r hAne hsumset
  let P := A ×ˢ A
  let S := P.image (fun p => p.1 + p.2)
  have hmaps : (P : Set (ℕ × ℕ)).MapsTo (fun p => p.1 + p.2) S := fun p hp =>
    Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hp))
  have hcard : P.card = ∑ s ∈ S, (P.filter (fun p => p.1 + p.2 = s)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hSne : S.Nonempty := by
    obtain ⟨a, ha⟩ := hAne
    exact ⟨a + a, Finset.mem_image.mpr ⟨(a, a), Finset.mem_product.mpr ⟨ha, ha⟩, rfl⟩⟩
  obtain ⟨s₀, hs₀S, hs₀max⟩ := Finset.exists_max_image S (fun s => (P.filter (fun p => p.1 + p.2 = s)).card) hSne
  have hPcard : P.card = A.card ^ 2 := by
    dsimp only [P]; rw [Finset.card_product, sq]
  have hle : A.card ^ 2 ≤ S.card * (P.filter (fun p => p.1 + p.2 = s₀)).card := by
    calc A.card ^ 2 = P.card := hPcard.symm
      _ = ∑ s ∈ S, (P.filter (fun p => p.1 + p.2 = s)).card := hcard
      _ ≤ ∑ _s ∈ S, (P.filter (fun p => p.1 + p.2 = s₀)).card := Finset.sum_le_sum hs₀max
      _ = S.card * (P.filter (fun p => p.1 + p.2 = s₀)).card := by simp
  have hsq : (A.card ^ 2) ^ 2 ≤ (S.card * (P.filter (fun p => p.1 + p.2 = s₀)).card) ^ 2 :=
    Nat.pow_le_pow_left hle 2
  have hApos : 0 < A.card ^ 2 := pow_pos hAne.card_pos 2
  have hmul : A.card ^ 2 * A.card ^ 2 ≤ A.card ^ 2 * (r * (P.filter (fun p => p.1 + p.2 = s₀)).card ^ 2) := by
    calc A.card ^ 2 * A.card ^ 2 = (A.card ^ 2) ^ 2 := by ring
      _ ≤ S.card ^ 2 * (P.filter (fun p => p.1 + p.2 = s₀)).card ^ 2 := by
          simpa [mul_pow] using hsq
      _ ≤ (r * A.card ^ 2) * (P.filter (fun p => p.1 + p.2 = s₀)).card ^ 2 :=
          Nat.mul_le_mul_right _ hsumset
      _ = A.card ^ 2 * (r * (P.filter (fun p => p.1 + p.2 = s₀)).card ^ 2) := by ring
  exact ⟨s₀, Nat.le_of_mul_le_mul_left hmul hApos⟩

end W79P_Erdos142_variantslowerR1H2R3H1R1H1R2H2R3H1R1H1R2H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R1_H1_R2.H1 :=
  W79P_Erdos142_variantslowerR1H2R3H1R1H1R2H2R3H1R1H1R2H1.sol
