import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R1

/-!
# Proof of Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R2.H1.R3.H3.R1.H2

1. For `p ∈ {v, w}`, if `u₁, u₂ ∈ S` lie on the same ray `line[ℝ, p, u₁] = line[ℝ, p, u₂]` with
   `u₁ ≠ u₂`, then `Disjoint (W u₁) (W u₂)`, contradicting `a ∈ W u₁ ∩ W u₂`. Hence `u ↦ line[ℝ, v, u]`
   and `u ↦ line[ℝ, w, u]` are injective on `S`.
2. For each ray `L = line[ℝ, a, u₀]` (`u₀ ∈ S`), the witness `b ∈ B` (`b ≠ a`, `u₀ ∈ line[ℝ, a, b]`)
   satisfies `L = line[ℝ, a, b]` (since `u₀ ∈ T \ B` and `a ∈ B` give `u₀ ≠ a`), so `{a, b} ⊆ B`
   lies on `L` disjointly from `S.filter (fun u => line[ℝ, a, u] = L) ⊆ T \ B`. By `NonCollinearFor 5`,
   `|T.filter (· ∈ L)| ≤ 4`, so each fiber has card `≤ 2`, giving `S.card ≤ 2 * (S.image _).card`.
-/

namespace OMA.Proof_Erdos101_Up97003_H2

open EuclideanGeometry Finset
open scoped BigOperators Classical

private lemma line_cap (T : Finset ℝ²) (hcap : NonCollinearFor 5 (T : Set ℝ²)) (x y : ℝ²) :
    (T.filter (fun p => p ∈ line[ℝ, x, y])).card ≤ 4 := by
  by_contra! h
  obtain ⟨U, hs, hn⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from h)
  apply hcap (U : Set ℝ²) (Finset.coe_subset.mpr (hs.trans (Finset.filter_subset ..)))
    U.finite_toSet (by simpa using hn)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨x, y -ᵥ x, ?_⟩
  intro p hp
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hs hp)).2
  exact ⟨t, ht.symm⟩

theorem solution_aux :
    OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R1.H2 := by
  intro T B S W v w a hcap hBT hS haB hprop
  refine ⟨?_, ?_, ?_⟩
  · refine card_image_of_injOn fun u₁ hu1 u₂ hu2 heq => ?_
    by_contra hne
    have hdisj := (hprop u₁ hu1).2.2.1 u₁ (hS hu1) u₂ (hS hu2) hne
      (right_mem_affineSpan_pair ℝ v u₁) (heq ▸ right_mem_affineSpan_pair ℝ v u₂)
    exact Finset.disjoint_left.mp hdisj (hprop u₁ hu1).1 (hprop u₂ hu2).1
  · refine card_image_of_injOn fun u₁ hu1 u₂ hu2 heq => ?_
    by_contra hne
    have hdisj := (hprop u₁ hu1).2.2.2 u₁ (hS hu1) u₂ (hS hu2) hne
      (right_mem_affineSpan_pair ℝ w u₁) (heq ▸ right_mem_affineSpan_pair ℝ w u₂)
    exact Finset.disjoint_left.mp hdisj (hprop u₁ hu1).1 (hprop u₂ hu2).1
  · let P := S.image (fun u => line[ℝ, a, u])
    rw [card_eq_sum_card_fiberwise (f := fun u => line[ℝ, a, u]) (s := S) (t := P)
      (fun u hu => mem_image_of_mem _ hu)]
    calc ∑ L ∈ P, (S.filter (fun u => line[ℝ, a, u] = L)).card
        ≤ ∑ _L ∈ P, 2 := by
          refine sum_le_sum fun L hLP => ?_
          rcases mem_image.mp hLP with ⟨u₀, hu₀S, rfl⟩
          obtain ⟨b, hbB, hba, hu₀_ab⟩ := (hprop u₀ hu₀S).2.1
          have hau0 : a ≠ u₀ := fun h => (mem_sdiff.mp (hS hu₀S)).2 (h ▸ haB)
          have hL_eq : line[ℝ, a, u₀] = line[ℝ, a, b] :=
            affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ a b) hu₀_ab hau0
          let F := S.filter (fun u => line[ℝ, a, u] = line[ℝ, a, u₀])
          have hdisj : Disjoint F ({a, b} : Finset ℝ²) := by
            rw [Finset.disjoint_right]
            intro x hx hxF
            have hxS : x ∈ S := (mem_filter.mp hxF).1
            have hxNotB : x ∉ B := (mem_sdiff.mp (hS hxS)).2
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hxNotB haB
            · exact hxNotB hbB
          have hsub : F ∪ ({a, b} : Finset ℝ²) ⊆ T.filter (fun p => p ∈ line[ℝ, a, b]) := by
            intro x hx
            rcases mem_union.mp hx with hxF | hxab
            · rcases mem_filter.mp hxF with ⟨hxS, hxL⟩
              have hxT : x ∈ T := (mem_sdiff.mp (hS hxS)).1
              have hx_on : x ∈ line[ℝ, a, b] := by
                rw [← hL_eq, ← hxL]
                exact right_mem_affineSpan_pair ℝ a x
              exact mem_filter.mpr ⟨hxT, hx_on⟩
            · simp only [mem_insert, mem_singleton] at hxab
              rcases hxab with hx | hx
              · rw [hx]; exact mem_filter.mpr ⟨hBT haB, left_mem_affineSpan_pair ℝ a b⟩
              · rw [hx]; exact mem_filter.mpr ⟨hBT hbB, right_mem_affineSpan_pair ℝ a b⟩
          have hcard2 : ({a, b} : Finset ℝ²).card = 2 := card_pair hba.symm
          have hle4 := (card_le_card hsub).trans (line_cap T hcap a b)
          rw [card_union_of_disjoint hdisj, hcard2] at hle4
          change F.card ≤ 2
          omega
      _ = 2 * P.card := by simp [mul_comm]

end OMA.Proof_Erdos101_Up97003_H2

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R1.H2 :=
  OMA.Proof_Erdos101_Up97003_H2.solution_aux
