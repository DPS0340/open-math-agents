import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H1_R2
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R2.H2.R1.H1.R2.H1

Credit: @DPS0340
-/

namespace W55P_Erdos142_variantslowerR1H2R3H1R2H1R2H2R1H1R2H1

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H1_R2.H1 := by
  intro k N hk A hA hnoAP
  let S : Finset ℕ := A.image (· + 1)
  have hScard : S.card = A.card := Finset.card_image_of_injective A (fun _ _ h => by omega)
  have hSsub : S ⊆ Finset.Icc 1 N := by
    intro y hy
    obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hy
    have hxN : x < N := Finset.mem_range.mp (hA hxA)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hfree : (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞) := by
    intro t ht ⟨a, d, hcard, hteq⟩
    by_contra hgt
    have hdpos : 0 < d := by
      by_contra hd0
      have hd_eq : d = 0 := by omega
      subst hd_eq
      have ht1 : t = {a} := Set.Subset.antisymm
        (by rw [hteq]; rintro _ ⟨i, _, rfl⟩; simp)
        (by rw [hteq]; rintro _ rfl; exact ⟨0, by exact_mod_cast (by omega : 0 < k), by simp⟩)
      have hcard1 : ENat.card t = 1 := by rw [ht1]; simp [ENat.card_eq_coe_fintype_card]
      rw [hcard1] at hcard
      have hk2 : (2 : ℕ∞) ≤ (k : ℕ∞) := by exact_mod_cast hk
      rw [← hcard] at hk2
      exact absurd hk2 (by norm_num)
    have haS : a ∈ S := by
      have hmem : a + 0 • d ∈ t := by
        rw [hteq]; exact ⟨0, by exact_mod_cast (by omega : 0 < k), rfl⟩
      simpa using Finset.mem_coe.mp (ht hmem)
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (hSsub haS)).1
    refine hnoAP ⟨a - 1, d, hdpos, fun i hi => ?_⟩
    have hmem : a + i • d ∈ t := by rw [hteq]; exact ⟨i, by exact_mod_cast hi, rfl⟩
    have hiS : a + i * d ∈ S := by simpa [smul_eq_mul] using Finset.mem_coe.mp (ht hmem)
    obtain ⟨x, hxA, hxeq⟩ := Finset.mem_image.mp hiS
    have : a - 1 + i * d = x := by omega
    rwa [this]
  have hb : BddAbove {Finset.card T | (T : Finset ℕ) (_ : T ⊆ Finset.Icc 1 N) (_ : (T : Set ℕ).IsAPOfLengthFree k)} := by
    refine ⟨N, ?_⟩
    rintro m ⟨T, hT, _, rfl⟩
    exact (Finset.card_le_card hT).trans (by simp)
  rw [← hScard]
  exact le_csSup hb ⟨S, hSsub, hfree, rfl⟩

end W55P_Erdos142_variantslowerR1H2R3H1R2H1R2H2R1H1R2H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H1_R2.H1 :=
  W55P_Erdos142_variantslowerR1H2R3H1R2H1R2H2R1H1R2H1.sol
