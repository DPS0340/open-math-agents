import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1_H2_R3

/-!
# Proof of Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R3.H2.R1.H2.R3.H1

For each `p ∈ U` (`Disjoint U B`), `Gen B p` supplies four anchors `a, b, c, d ∈ B` with
`a ≠ b`, `c ≠ d`, `line[ℝ, a, b] ≠ line[ℝ, c, d]`, and `p ∈ line[ℝ, a, b] ∩ line[ℝ, c, d]`.
Setting `S p = {a, b, c, d}` gives `S p ⊆ B`, `p ∉ S p`, `Gen (S p) p`, and `(S p).card ≤ 4`.
Moreover, any `p ∈ U` with `b₀ ∈ S p` lies on some secant `line[ℝ, b₀, x]` with `x ∈ B.erase b₀`;
by `NonCollinearFor 5 (T : Set ℝ²)` each such secant holds at most `4 - 2 = 2` points of `U`,
yielding `(U.filter (fun p => b₀ ∈ S p)).card ≤ 2 * (B.erase b₀).card ≤ 2 * B.card`.
-/

namespace OMA.Proof_Erdos101_Up88206_H1

open EuclideanGeometry Finset
open scoped Classical

private lemma line_card (S : Finset ℝ²) (hcap : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra h
  push Not at h
  obtain ⟨U, hs, hn⟩ := Finset.exists_subset_card_eq
    (show 5 ≤ (S.filter (fun p => p ∈ line[ℝ, a, b])).card by omega)
  apply hcap (U : Set ℝ²) (Finset.coe_subset.mpr (hs.trans (Finset.filter_subset _ _)))
    U.finite_toSet (by simpa using hn)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hs hp)).2
  exact ⟨u, hu.symm⟩

theorem solution_aux :
    OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1_H2_R3.H1 := by
  intro T B U hcap hBT hUT hdis hgen
  have hpick : ∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d] := by
    intro p hp
    rcases hgen p hp with hpB | hex
    · exact absurd hpB (Finset.disjoint_left.mp hdis hp)
    · exact hex
  choose ax hax bx hbx cx hcx dx hdx hab hcd hne hpl1 hpl2 using hpick
  let S : ℝ² → Finset ℝ² := fun p =>
    if h : p ∈ U then {ax p h, bx p h, cx p h, dx p h} else ∅
  refine ⟨S, ?_, ?_⟩
  · intro p hp
    have hSp : S p = {ax p hp, bx p hp, cx p hp, dx p hp} := dif_pos hp
    have hsub : S p ⊆ B := by
      rw [hSp]
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hax p hp
      · exact hbx p hp
      · exact hcx p hp
      · exact hdx p hp
    have hpnot : p ∉ S p := fun h => Finset.disjoint_left.mp hdis hp (hsub h)
    have hgenS : p ∈ S p ∨ ∃ a ∈ S p, ∃ b ∈ S p, ∃ c ∈ S p, ∃ d ∈ S p,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d] := by
      right
      refine ⟨ax p hp, ?_, bx p hp, ?_, cx p hp, ?_, dx p hp, ?_,
        hab p hp, hcd p hp, hne p hp, hpl1 p hp, hpl2 p hp⟩ <;>
        simp [hSp]
    have hcard4 : (S p).card ≤ 4 := by
      rw [hSp]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right
        ((card_insert_le _ _).trans (Nat.add_le_add_right
          ((card_insert_le _ _).trans (by simp)) 1)) 1)
    exact ⟨hsub, hpnot, hgenS, hcard4⟩
  · intro b₀ hb₀
    have hcov : U.filter (fun p => b₀ ∈ S p) ⊆
        (B.erase b₀).biUnion (fun x => U.filter (fun p => p ∈ line[ℝ, b₀, x])) := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hpU, hb₀S⟩
      rw [show S p = {ax p hpU, bx p hpU, cx p hpU, dx p hpU} from dif_pos hpU] at hb₀S
      simp only [mem_insert, mem_singleton] at hb₀S
      rcases hb₀S with h1 | h2 | h3 | h4
      · refine mem_biUnion.mpr ⟨bx p hpU, mem_erase.mpr ⟨(h1 ▸ hab p hpU).symm, hbx p hpU⟩,
          mem_filter.mpr ⟨hpU, h1 ▸ hpl1 p hpU⟩⟩
      · refine mem_biUnion.mpr ⟨ax p hpU, mem_erase.mpr ⟨h2 ▸ hab p hpU, hax p hpU⟩,
          mem_filter.mpr ⟨hpU, ?_⟩⟩
        rw [h2, Set.pair_comm]; exact hpl1 p hpU
      · refine mem_biUnion.mpr ⟨dx p hpU, mem_erase.mpr ⟨(h3 ▸ hcd p hpU).symm, hdx p hpU⟩,
          mem_filter.mpr ⟨hpU, h3 ▸ hpl2 p hpU⟩⟩
      · refine mem_biUnion.mpr ⟨cx p hpU, mem_erase.mpr ⟨h4 ▸ hcd p hpU, hcx p hpU⟩,
          mem_filter.mpr ⟨hpU, ?_⟩⟩
        rw [h4, Set.pair_comm]; exact hpl2 p hpU
    have heach : ∀ x ∈ B.erase b₀, (U.filter (fun p => p ∈ line[ℝ, b₀, x])).card ≤ 2 := by
      intro x hx
      have hne_xb : x ≠ b₀ := (mem_erase.mp hx).1
      have hxB : x ∈ B := (mem_erase.mp hx).2
      set A := U.filter (fun p => p ∈ line[ℝ, b₀, x])
      have hdisA : Disjoint A ({b₀, x} : Finset ℝ²) := by
        rw [disjoint_left]
        intro p hpA hpbx
        have hpU := (mem_filter.mp hpA).1
        simp only [mem_insert, mem_singleton] at hpbx
        rcases hpbx with rfl | rfl
        · exact Finset.disjoint_left.mp hdis hpU hb₀
        · exact Finset.disjoint_left.mp hdis hpU hxB
      have hsubT : A ∪ {b₀, x} ⊆ T.filter (fun p => p ∈ line[ℝ, b₀, x]) := by
        intro p hp
        rcases mem_union.mp hp with hpA | hpbx
        · rcases mem_filter.mp hpA with ⟨hpU, hpl⟩
          exact mem_filter.mpr ⟨hUT hpU, hpl⟩
        · simp only [mem_insert, mem_singleton] at hpbx
          rcases hpbx with hp1 | hp2
          · rw [hp1]; exact mem_filter.mpr ⟨hBT hb₀, left_mem_affineSpan_pair ℝ b₀ x⟩
          · rw [hp2]; exact mem_filter.mpr ⟨hBT hxB, right_mem_affineSpan_pair ℝ b₀ x⟩
      have h4 := line_card T hcap b₀ x
      have hle := card_le_card hsubT
      rw [card_union_of_disjoint hdisA, card_pair hne_xb.symm] at hle
      omega
    calc (U.filter (fun p => b₀ ∈ S p)).card
        ≤ ((B.erase b₀).biUnion (fun x => U.filter (fun p => p ∈ line[ℝ, b₀, x]))).card :=
          card_le_card hcov
      _ ≤ ∑ x ∈ B.erase b₀, (U.filter (fun p => p ∈ line[ℝ, b₀, x])).card := card_biUnion_le
      _ ≤ ∑ _x ∈ B.erase b₀, 2 := sum_le_sum heach
      _ = 2 * (B.erase b₀).card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * B.card := Nat.mul_le_mul_left 2 (card_le_card (erase_subset b₀ B))

end OMA.Proof_Erdos101_Up88206_H1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1_H2_R3.H1 :=
  OMA.Proof_Erdos101_Up88206_H1.solution_aux
