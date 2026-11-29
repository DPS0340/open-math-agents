import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R2_H2_R1

/-!
# Proof of Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R1.H2.R2.H2.R1.H1

Maximize `score(U) = (E'(U).card : ℝ) - (η / 2) * n * U.card` over `U ⊆ V`, where
`E'(U) = E.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U)`.
- Comparing `U` with `V` gives `(E'(U).card : ℝ) ≥ (η / 2) * n ^ 2`.
- Because `E ⊆ V.offDiag` and `E` is symmetric, erasing `v ∈ U` removes exactly
  `2 * (E'(U).filter (fun e => e.1 = v)).card` directed edges, so maximality forces
  `(E'(U).filter (fun e => e.1 = v)).card ≥ (η / 4) * n`.
-/

namespace OMA.Proof_Erdos101_Up90763_H1

open EuclideanGeometry Finset
open scoped Classical

theorem solution_aux :
    OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R2_H2_R1.H1 := by
  intro η hη n V E hVn hEsub hEsym hEcard
  let Eof (U : Finset ℝ²) : Finset (ℝ² × ℝ²) := E.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U)
  let score (U : Finset ℝ²) : ℝ := ((Eof U).card : ℝ) - (η / 2) * (n : ℝ) * (U.card : ℝ)
  have hne : V.powerset.Nonempty := ⟨V, mem_powerset.mpr Subset.rfl⟩
  obtain ⟨U, hU_mem, hU_max⟩ := Finset.exists_max_image V.powerset score hne
  have hUV : U ⊆ V := mem_powerset.mp hU_mem
  refine ⟨U, hUV, ?_, ?_⟩
  · have hcmp := hU_max V (mem_powerset.mpr Subset.rfl)
    dsimp only [score] at hcmp
    have hEofV : Eof V = E := by
      ext e
      simp only [Eof, mem_filter, and_iff_left_iff_imp]
      intro he
      have h := mem_offDiag.mp (hEsub he)
      exact ⟨h.1, h.2.1⟩
    rw [hEofV] at hcmp
    have hVnR : (V.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hVn
    have hnnU : (0 : ℝ) ≤ (η / 2) * (n : ℝ) * (U.card : ℝ) := by positivity
    have hmulV : (η / 2) * (n : ℝ) * (V.card : ℝ) ≤ (η / 2) * (n : ℝ) ^ 2 := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hVnR (by positivity)
    linarith
  · intro v hvU
    have hcmp := hU_max (U.erase v) (mem_powerset.mpr ((erase_subset v U).trans hUV))
    dsimp only [score] at hcmp
    set E' := Eof U
    let D1 := E'.filter (fun e => e.1 = v)
    let D2 := E'.filter (fun e => e.2 = v)
    have hdisj : Disjoint D1 D2 := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      have heE : e ∈ E := (mem_filter.mp (mem_filter.mp he1).1).1
      have hne_e : e.1 ≠ e.2 := (mem_offDiag.mp (hEsub heE)).2.2
      exact hne_e ((mem_filter.mp he1).2.trans (mem_filter.mp he2).2.symm)
    have hcard_eq : D1.card = D2.card := by
      refine Finset.card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
      · intro e he
        rcases mem_filter.mp he with ⟨heE', he1⟩
        rcases mem_filter.mp heE' with ⟨heE, h1U, h2U⟩
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hEsym e.1 e.2 heE, h2U, h1U⟩, he1⟩
      · intro e₁ _ e₂ _ h
        exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro e he
        rcases mem_filter.mp he with ⟨heE', he2⟩
        rcases mem_filter.mp heE' with ⟨heE, h1U, h2U⟩
        exact ⟨(e.2, e.1), mem_filter.mpr ⟨mem_filter.mpr ⟨hEsym e.1 e.2 heE, h2U, h1U⟩, he2⟩, rfl⟩
    have hpart_eq : E' = Eof (U.erase v) ∪ (D1 ∪ D2) := by
      ext e
      simp only [E', Eof, D1, D2, mem_union, mem_filter, mem_erase]
      tauto
    have hdisj_er : Disjoint (Eof (U.erase v)) (D1 ∪ D2) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases mem_filter.mp he1 with ⟨_, h1, h2⟩
      have h1ne := (mem_erase.mp h1).1
      have h2ne := (mem_erase.mp h2).1
      rcases mem_union.mp he2 with h | h
      · exact h1ne (mem_filter.mp h).2
      · exact h2ne (mem_filter.mp h).2
    have hcard_sum : E'.card = (Eof (U.erase v)).card + 2 * D1.card := by
      have h1 : E'.card = (Eof (U.erase v)).card + (D1 ∪ D2).card := by
        conv_lhs => rw [hpart_eq]
        exact Finset.card_union_of_disjoint hdisj_er
      rw [Finset.card_union_of_disjoint hdisj, ← hcard_eq] at h1
      omega
    have hcard_sumR : (E'.card : ℝ) = ((Eof (U.erase v)).card : ℝ) + 2 * (D1.card : ℝ) := by
      exact_mod_cast hcard_sum
    have hUcardR : ((U.erase v).card : ℝ) + 1 = (U.card : ℝ) := by
      exact_mod_cast Finset.card_erase_add_one hvU
    have hmul : (η / 2) * (n : ℝ) * ((U.erase v).card : ℝ) + (η / 2) * (n : ℝ) =
        (η / 2) * (n : ℝ) * (U.card : ℝ) := by
      rw [← hUcardR]; ring
    linarith

end OMA.Proof_Erdos101_Up90763_H1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R2_H2_R1.H1 :=
  OMA.Proof_Erdos101_Up90763_H1.solution_aux
