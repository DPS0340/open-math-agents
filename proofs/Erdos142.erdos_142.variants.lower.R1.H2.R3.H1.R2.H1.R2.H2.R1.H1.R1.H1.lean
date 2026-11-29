import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H1_R1

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R2.H2.R1.H1.R1.H1

Shifting a `k`-AP-free subset `A ⊆ Finset.range N` by `+ 1` yields a `k`-AP-free subset
`S ⊆ Finset.Icc 1 N` of the same cardinality, hence `A.card = S.card ≤ Erdos142.r k N`.
-/

namespace OMA.Proof_Erdos142_Up90951_H1

open Erdos142

theorem solution_aux :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H1_R1.H1 := by
  intro k N hk A hA hfree
  let S : Finset ℕ := A.image (· + 1)
  have hScard : S.card = A.card :=
    Finset.card_image_of_injOn fun x _ y _ hxy => Nat.succ.inj hxy
  have hSsub : S ⊆ Finset.Icc 1 N := by
    intro n hn
    obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hn
    have hlt : x < N := Finset.mem_range.mp (hA hxA)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hSfree : (S : Set ℕ).IsAPOfLengthFree k := by
    intro t ht hAP
    exfalso
    obtain ⟨a, d, hcard, heq⟩ := hAP
    have hk_ne : (k : ℕ∞) ≠ 1 := by
      intro h1
      have : k = 1 := by exact_mod_cast h1
      omega
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      subst hd0
      have ht1 : t = {a} := by
        rw [heq]; ext z
        simp only [smul_zero, add_zero, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, _, rfl⟩; rfl
        · rintro rfl; exact ⟨0, by exact_mod_cast (show 0 < k by omega), rfl⟩
      rw [ht1] at hcard
      simp only [ENat.card_eq_coe_natCard, Nat.card_unique, Nat.cast_one] at hcard
      exact hk_ne hcard.symm
    have hmemS : ∀ i < k, a + i * d ∈ S := by
      intro i hi
      have hmemt : a + i * d ∈ t := by
        rw [heq]
        exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩
      exact Finset.mem_coe.mp (ht hmemt)
    have h0S := hmemS 0 (by omega)
    have ha_ge : 1 ≤ a := (Finset.mem_Icc.mp (hSsub (by simpa using h0S))).1
    refine hfree ⟨a - 1, d, hd_pos, fun i hi => ?_⟩
    obtain ⟨x, hxA, hxeq⟩ := Finset.mem_image.mp (hmemS i hi)
    have hx : x = a - 1 + i * d := by omega
    rwa [← hx]
  rw [← hScard]
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨T, hT, -, rfl⟩
    exact (Finset.card_le_card hT).trans_eq (by simp [Nat.card_Icc])
  · exact ⟨S, hSsub, hSfree, rfl⟩

end OMA.Proof_Erdos142_Up90951_H1

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H1_R1.H1 :=
  OMA.Proof_Erdos142_Up90951_H1.solution_aux
