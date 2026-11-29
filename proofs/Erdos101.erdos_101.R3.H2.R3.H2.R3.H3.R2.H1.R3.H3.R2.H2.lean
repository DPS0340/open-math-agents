import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R2

/-!
# Proof of Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R2.H1.R3.H3.R2.H2

Take a maximal subset `R ⊆ Q` whose elements determine pairwise distinct lines through `v`
and pairwise distinct lines through `w`. By maximality every `q ∈ Q` shares either
`line[ℝ, v, q] = line[ℝ, v, p]` or `line[ℝ, w, q] = line[ℝ, w, p]` with some `p ∈ R`.
Since `NonCollinearFor 5 T` caps every line `line[ℝ, u, p]` at 4 points of `T`, each `p ∈ R`
covers at most `4 + 4 = 8` points of `Q`, giving `Q.card ≤ 8 * R.card`.
-/

namespace OMA.Proof_Erdos101_Up98082_H2

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

theorem solution_aux :
    OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R2.H2 := by
  intro T Q v w hcap hQT
  have hline_cap : ∀ u p : ℝ², (T.filter (fun q => q ∈ line[ℝ, u, p])).card ≤ 4 := by
    intro u p
    by_contra! h
    obtain ⟨U, hs, hn⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from h)
    apply hcap (U : Set ℝ²) (Finset.coe_subset.mpr (hs.trans (Finset.filter_subset ..)))
      U.finite_toSet (by simpa using hn)
    apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
    refine ⟨u, p -ᵥ u, ?_⟩
    intro x hx
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hs hx)).2
    exact ⟨t, ht.symm⟩
  let ind (R : Finset ℝ²) : Prop :=
    ∀ p ∈ R, ∀ q ∈ R, p ≠ q → line[ℝ, v, p] ≠ line[ℝ, v, q] ∧ line[ℝ, w, p] ≠ line[ℝ, w, q]
  let C := @Finset.filter (Finset ℝ²) ind (fun _ => Classical.propDecidable _) Q.powerset
  have hmemC : ∀ R : Finset ℝ², R ∈ C ↔ R ⊆ Q ∧ ind R := by
    intro R
    dsimp only [C]
    rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _), Finset.mem_powerset]
  have hempty : (∅ : Finset ℝ²) ∈ C :=
    (hmemC ∅).mpr ⟨empty_subset Q, fun _ h => (notMem_empty _ h).elim⟩
  obtain ⟨R, hRC, hRmax⟩ := Finset.exists_max_image C Finset.card ⟨∅, hempty⟩
  obtain ⟨hRQ, hRind⟩ := (hmemC R).mp hRC
  refine ⟨R, hRQ, hRind, ?_⟩
  have hcov : Q ⊆ R.biUnion (fun p =>
      Q.filter (fun q => line[ℝ, v, q] = line[ℝ, v, p] ∨ line[ℝ, w, q] = line[ℝ, w, p])) := by
    intro q hqQ
    by_cases hqR : q ∈ R
    · exact mem_biUnion.mpr ⟨q, hqR, mem_filter.mpr ⟨hqQ, Or.inl rfl⟩⟩
    · have hnotC : insert q R ∉ C := by
        intro hinsC
        have hle := hRmax (insert q R) hinsC
        rw [Finset.card_insert_of_notMem hqR] at hle
        omega
      have hex : ∃ p ∈ R, line[ℝ, v, q] = line[ℝ, v, p] ∨ line[ℝ, w, q] = line[ℝ, w, p] := by
        by_contra hno
        push Not at hno
        apply hnotC
        refine (hmemC (insert q R)).mpr ⟨insert_subset hqQ hRQ, ?_⟩
        intro x hx y hy hxy
        rcases mem_insert.mp hx with rfl | hxR <;> rcases mem_insert.mp hy with rfl | hyR
        · exact (hxy rfl).elim
        · exact hno y hyR
        · exact ⟨(hno x hxR).1.symm, (hno x hxR).2.symm⟩
        · exact hRind x hxR y hyR hxy
      obtain ⟨p, hpR, hor⟩ := hex
      exact mem_biUnion.mpr ⟨p, hpR, mem_filter.mpr ⟨hqQ, hor⟩⟩
  have hper_p : ∀ p ∈ R,
      (Q.filter (fun q => line[ℝ, v, q] = line[ℝ, v, p] ∨ line[ℝ, w, q] = line[ℝ, w, p])).card ≤ 8 := by
    intro p _
    have hsub : Q.filter (fun q => line[ℝ, v, q] = line[ℝ, v, p] ∨ line[ℝ, w, q] = line[ℝ, w, p]) ⊆
        (T.filter (fun q => q ∈ line[ℝ, v, p])) ∪ (T.filter (fun q => q ∈ line[ℝ, w, p])) := by
      intro q hq
      rcases mem_filter.mp hq with ⟨hqQ, hv | hw⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨hQT hqQ, hv ▸ right_mem_affineSpan_pair ℝ v q⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hQT hqQ, hw ▸ right_mem_affineSpan_pair ℝ w q⟩)
    calc (Q.filter (fun q => line[ℝ, v, q] = line[ℝ, v, p] ∨ line[ℝ, w, q] = line[ℝ, w, p])).card
        ≤ ((T.filter (fun q => q ∈ line[ℝ, v, p])) ∪ (T.filter (fun q => q ∈ line[ℝ, w, p]))).card :=
          Finset.card_le_card hsub
      _ ≤ (T.filter (fun q => q ∈ line[ℝ, v, p])).card +
            (T.filter (fun q => q ∈ line[ℝ, w, p])).card := Finset.card_union_le _ _
      _ ≤ 4 + 4 := Nat.add_le_add (hline_cap v p) (hline_cap w p)
      _ = 8 := rfl
  calc Q.card
      ≤ (R.biUnion (fun p =>
          Q.filter (fun q => line[ℝ, v, q] = line[ℝ, v, p] ∨ line[ℝ, w, q] = line[ℝ, w, p]))).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ p ∈ R, (Q.filter (fun q => line[ℝ, v, q] = line[ℝ, v, p] ∨ line[ℝ, w, q] = line[ℝ, w, p])).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ R, 8 := Finset.sum_le_sum hper_p
    _ = R.card * 8 := by rw [Finset.sum_const, smul_eq_mul]
    _ = 8 * R.card := Nat.mul_comm _ _

end OMA.Proof_Erdos101_Up98082_H2

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R2.H2 :=
  OMA.Proof_Erdos101_Up98082_H2.solution_aux
