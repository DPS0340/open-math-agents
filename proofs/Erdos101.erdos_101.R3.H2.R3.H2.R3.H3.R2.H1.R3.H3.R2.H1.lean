import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R2
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R2.H1.R3.H3.R2.H1

Credit: @DPS0340
-/

namespace W70P_Erdos101_R3H2R3H2R3H3R2H1R3H3R2H1

open EuclideanGeometry
open scoped BigOperators Classical

private lemma card_on_line_le4 {T : Finset ℝ²} (hnc : NonCollinearFor 5 (T : Set ℝ²))
    (u v : ℝ²) : (T.filter (fun p => p ∈ line[ℝ, u, v])).card ≤ 4 := by
  classical
  by_contra hgt
  push Not at hgt
  obtain ⟨A, hAF, hAcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ (T.filter (fun p => p ∈ line[ℝ, u, v])).card by omega)
  have hAT : (A : Set ℝ²) ⊆ (T : Set ℝ²) := fun x hx =>
    Finset.mem_coe.mpr (Finset.mem_filter.mp (hAF (Finset.mem_coe.mp hx))).1
  have hAnc : (A : Set ℝ²).ncard = 5 := by rw [Set.ncard_coe_finset, hAcard]
  refine hnc (A : Set ℝ²) hAT A.finite_toSet hAnc ?_
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨u, v - u, fun q hq => ?_⟩
  have hqL : q ∈ line[ℝ, u, v] := (Finset.mem_filter.mp (hAF (Finset.mem_coe.mp hq))).2
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hqL
  simp only [AffineMap.lineMap_apply, vsub_eq_sub] at hr
  exact ⟨r, hr.symm⟩

theorem sol : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R2.H1 := by
  classical
  intro T B A W hnc hBT hATB hW
  have hdeg_b : ∀ b ∈ B, (A.filter (fun q => b ∈ W q)).card ≤ 2 * B.card := by
    intro b hbB
    have hcov : A.filter (fun q => b ∈ W q) ⊆
        (B.erase b).biUnion (fun d => A.filter (fun q => q ∈ line[ℝ, b, d])) := by
      intro q hq
      obtain ⟨hqA, hbq⟩ := Finset.mem_filter.mp hq
      obtain ⟨_, d, hdB, hdb, hqbd⟩ := (hW q hqA).2 b hbq
      exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_erase.mpr ⟨hdb, hdB⟩, Finset.mem_filter.mpr ⟨hqA, hqbd⟩⟩
    have hline2 : ∀ d ∈ B.erase b, (A.filter (fun q => q ∈ line[ℝ, b, d])).card ≤ 2 := by
      intro d hd
      obtain ⟨hdb, hdB⟩ := Finset.mem_erase.mp hd
      let F := A.filter (fun q => q ∈ line[ℝ, b, d])
      let BD : Finset ℝ² := {b, d}
      have hdisj : Disjoint F BD := by
        rw [Finset.disjoint_left]
        intro x hxF hxBD
        have hxNotB : x ∉ B := (Finset.mem_sdiff.mp (hATB (Finset.mem_filter.mp hxF).1)).2
        simp only [BD, Finset.mem_insert, Finset.mem_singleton] at hxBD
        rcases hxBD with rfl | rfl <;> exact hxNotB ‹_›
      have hsub : F ∪ BD ⊆ T.filter (fun p => p ∈ line[ℝ, b, d]) := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxF | hxBD
        · obtain ⟨hxA, hxL⟩ := Finset.mem_filter.mp hxF
          exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hATB hxA)).1, hxL⟩
        · simp only [BD, Finset.mem_insert, Finset.mem_singleton] at hxBD
          rcases hxBD with h1 | h2
          · rw [h1]; exact Finset.mem_filter.mpr ⟨hBT hbB, left_mem_affineSpan_pair ℝ b d⟩
          · rw [h2]; exact Finset.mem_filter.mpr ⟨hBT hdB, right_mem_affineSpan_pair ℝ b d⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hdb.symm] at hcard
      have hle4 := card_on_line_le4 hnc b d
      dsimp only [F] at hcard
      omega
    calc (A.filter (fun q => b ∈ W q)).card
        ≤ ((B.erase b).biUnion fun d => A.filter (fun q => q ∈ line[ℝ, b, d])).card := Finset.card_le_card hcov
      _ ≤ ∑ d ∈ B.erase b, (A.filter (fun q => q ∈ line[ℝ, b, d])).card := Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ B.erase b, 2 := Finset.sum_le_sum hline2
      _ = 2 * (B.erase b).card := by simp [mul_comm]
      _ ≤ 2 * B.card := Nat.mul_le_mul_left 2 (Finset.card_erase_le)
  have hnbhd : ∀ S ⊆ A, ∀ p ∈ S, (S.filter (fun q => ¬ Disjoint (W p) (W q))).card ≤ 8 * B.card := by
    intro S hSA p hpS
    have hcov : S.filter (fun q => ¬ Disjoint (W p) (W q)) ⊆
        (W p).biUnion (fun b => A.filter (fun q => b ∈ W q)) := by
      intro q hq
      obtain ⟨hqS, hnd⟩ := Finset.mem_filter.mp hq
      obtain ⟨b, hbp, hbq⟩ := Finset.not_disjoint_iff.mp hnd
      exact Finset.mem_biUnion.mpr ⟨b, hbp, Finset.mem_filter.mpr ⟨hSA hqS, hbq⟩⟩
    calc (S.filter (fun q => ¬ Disjoint (W p) (W q))).card
        ≤ ((W p).biUnion fun b => A.filter (fun q => b ∈ W q)).card := Finset.card_le_card hcov
      _ ≤ ∑ b ∈ W p, (A.filter (fun q => b ∈ W q)).card := Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ W p, 2 * B.card := Finset.sum_le_sum fun b hb => hdeg_b b ((hW p (hSA hpS)).2 b hb).1
      _ = (W p).card * (2 * B.card) := by simp
      _ = 8 * B.card := by rw [(hW p (hSA hpS)).1]; ring
  suffices hrec : ∀ n : ℕ, ∀ S ⊆ A, S.card ≤ n →
      ∃ Q ⊆ S, (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → Disjoint (W p) (W q)) ∧ S.card ≤ 8 * B.card * Q.card by
    exact hrec A.card A Finset.Subset.rfl le_rfl
  intro n
  induction n with
  | zero =>
    intro S _ hS0
    have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS0)
    subst hSe
    exact ⟨∅, Finset.Subset.rfl, by simp, by simp⟩
  | succ n ih =>
    intro S hSA hSle
    by_cases hSe : S = ∅
    · subst hSe; exact ⟨∅, Finset.Subset.rfl, by simp, by simp⟩
    obtain ⟨p, hpS⟩ := Finset.nonempty_iff_ne_empty.mpr hSe
    let N := S.filter (fun q => ¬ Disjoint (W p) (W q))
    have hpN : p ∈ N := by
      refine Finset.mem_filter.mpr ⟨hpS, fun hdisj => ?_⟩
      have hpos : 0 < (W p).card := by rw [(hW p (hSA hpS)).1]; omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
      exact Finset.disjoint_left.mp hdisj hb hb
    have hN_le : N.card ≤ 8 * B.card := hnbhd S hSA p hpS
    let S' := S \ N
    have hS'_lt : S'.card < S.card := Finset.card_lt_card (Finset.sdiff_ssubset (Finset.filter_subset _ _) ⟨p, hpN⟩)
    obtain ⟨Q', hQ'S', hQ'disj, hQ'card⟩ := ih S' (Finset.sdiff_subset.trans hSA) (by omega)
    have hpNotQ' : p ∉ Q' := fun hpQ' => (Finset.mem_sdiff.mp (hQ'S' hpQ')).2 hpN
    refine ⟨insert p Q', ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hpS
      · exact (Finset.mem_sdiff.mp (hQ'S' hx')).1
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact absurd rfl hxy
      · have hyNotN := (Finset.mem_sdiff.mp (hQ'S' hy')).2
        simp only [N, Finset.mem_filter, not_and, not_not] at hyNotN
        exact hyNotN (Finset.mem_sdiff.mp (hQ'S' hy')).1
      · have hxNotN := (Finset.mem_sdiff.mp (hQ'S' hx')).2
        simp only [N, Finset.mem_filter, not_and, not_not] at hxNotN
        exact (hxNotN (Finset.mem_sdiff.mp (hQ'S' hx')).1).symm
      · exact hQ'disj x hx' y hy' hxy
    · have hS_eq : S.card = S'.card + N.card := by
        have h := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun q => ¬ Disjoint (W p) (W q)) S)
        dsimp only [S', N]; omega
      rw [Finset.card_insert_of_notMem hpNotQ']
      calc S.card = S'.card + N.card := hS_eq
        _ ≤ 8 * B.card * Q'.card + 8 * B.card := Nat.add_le_add hQ'card hN_le
        _ = 8 * B.card * (Q'.card + 1) := by ring

end W70P_Erdos101_R3H2R3H2R3H3R2H1R3H3R2H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R2.H1 :=
  W70P_Erdos101_R3H2R3H2R3H3R2H1R3H3R2H1.sol
