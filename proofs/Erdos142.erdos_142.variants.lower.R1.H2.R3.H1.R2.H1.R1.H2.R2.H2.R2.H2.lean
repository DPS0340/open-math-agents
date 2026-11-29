import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R2

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H2.R2.H2.R2.H2

Partitioning any `k`-AP-free subset `S ⊆ Finset.Icc 1 N` (`N ≤ q * M`) into `q` consecutive
blocks of length `M` and shifting each block down into `Finset.Icc 1 M` preserves `k`-AP-freeness,
giving `S.card ≤ q * Erdos142.r k M` and hence `Erdos142.r k N ≤ q * Erdos142.r k M`.
-/

namespace OMA.Proof_Erdos142_Up91386_H2

open Erdos142 Finset

theorem solution_aux :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R2.H2 := by
  classical
  intro k q M N hN
  unfold Erdos142.r
  refine csSup_le' ?_
  rintro _ ⟨S, hSsub, hSfree, rfl⟩
  let B (j : ℕ) : Finset ℕ := S.filter (fun x => j * M + 1 ≤ x ∧ x ≤ (j + 1) * M)
  have hcov : S ⊆ (range q).biUnion B := by
    intro x hx
    have hxI := Finset.mem_Icc.mp (hSsub hx)
    have hM_pos : 0 < M := by
      by_contra h0
      have hM0 : M = 0 := by omega
      rw [hM0, mul_zero] at hN
      omega
    set j := (x - 1) / M
    have hj_lt : j < q := (Nat.div_lt_iff_lt_mul hM_pos).mpr (by omega)
    have hdiv : M * j + (x - 1) % M = x - 1 := Nat.div_add_mod (x - 1) M
    have hmod : (x - 1) % M < M := Nat.mod_lt (x - 1) hM_pos
    have hjm : j * M = M * j := mul_comm j M
    have hmul : (j + 1) * M = M * j + M := by ring
    exact mem_biUnion.mpr ⟨j, mem_range.mpr hj_lt, mem_filter.mpr ⟨hx, by omega, by omega⟩⟩
  have hB_le : ∀ j ∈ range q, (B j).card ≤ Erdos142.r k M := by
    intro j _
    let T : Finset ℕ := (B j).image (fun x => x - j * M)
    have hinj : Set.InjOn (fun x => x - j * M) (B j : Set ℕ) := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hx1 := (mem_filter.mp (mem_coe.mp hx)).2.1
      have hy1 := (mem_filter.mp (mem_coe.mp hy)).2.1
      omega
    have hTcard : T.card = (B j).card := Finset.card_image_of_injOn hinj
    have hTsub : T ⊆ Finset.Icc 1 M := by
      intro y hy
      rcases mem_image.mp hy with ⟨x, hx, rfl⟩
      have hxB := (mem_filter.mp hx).2
      have hmul : (j + 1) * M = j * M + M := by ring
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hTfree : (T : Set ℕ).IsAPOfLengthFree k := by
      intro t ht hAP
      obtain ⟨a, d, hcard, heq⟩ := hAP
      let t' : Set ℕ := (fun y => y + j * M) '' t
      have ht'_sub : t' ⊆ (S : Set ℕ) := by
        rintro z ⟨y, hy, rfl⟩
        have hyT : y ∈ T := Finset.mem_coe.mp (ht hy)
        rcases mem_image.mp hyT with ⟨x, hxB, hxy⟩
        have hx1 := (mem_filter.mp hxB).2.1
        have hxeq : y + j * M = x := by omega
        change y + j * M ∈ (S : Set ℕ)
        rw [hxeq]
        exact Finset.mem_coe.mpr (mem_filter.mp hxB).1
      have ht'_AP : t'.IsAPOfLength k := by
        refine ⟨a + j * M, d, ?_, ?_⟩
        · have h_inj : Function.Injective (fun y : ℕ => y + j * M) := fun a b h => by dsimp only at h; omega
          have henc : ENat.card t' = ENat.card t := ENat.card_image_of_injective (fun y => y + j * M) t h_inj
          exact henc.trans hcard
        · ext z
          simp only [t', Set.mem_image, heq, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨y, ⟨i, hi, rfl⟩, rfl⟩
            exact ⟨i, hi, by simp [smul_eq_mul]; ring⟩
          · rintro ⟨i, hi, rfl⟩
            exact ⟨a + i • d, ⟨i, hi, rfl⟩, by simp [smul_eq_mul]; ring⟩
      exact hSfree t' ht'_sub ht'_AP
    rw [← hTcard]
    apply le_csSup
    · refine ⟨M, ?_⟩
      rintro _ ⟨U, hU, -, rfl⟩
      exact (Finset.card_le_card hU).trans_eq (by simp [Nat.card_Icc])
    · exact ⟨T, hTsub, hTfree, rfl⟩
  calc S.card ≤ ((range q).biUnion B).card := Finset.card_le_card hcov
    _ ≤ ∑ j ∈ range q, (B j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ range q, Erdos142.r k M := Finset.sum_le_sum hB_le
    _ = q * Erdos142.r k M := by simp

end OMA.Proof_Erdos142_Up91386_H2

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R2.H2 :=
  OMA.Proof_Erdos142_Up91386_H2.solution_aux
