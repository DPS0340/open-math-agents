import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R3_H3_R2
import Mathlib

/-!
Proof of `Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R3.H3.R2.H1`:
1. At most `|V|` lines in `G` are vertical (each vertical line has constant first coordinate,
   giving an injection into `V.image (· 0)`). For `|V| ≥ ⌈4 / ε⌉ + 1`, deleting vertical lines
   leaves `G₀ ⊆ G` with `|G₀| ≥ (3 * ε / 4) * |V|^2`.
2. Minimum-degree peeling on `W ⊆ V` (minimizing `W.card` subject to
   `|G_W| ≥ |G₀| - (ε / 4) * |V| * (|V| - |W|)`) yields `U' i = U i ∩ W` and `G' = G_W`
   satisfying all required density, cardinality, non-verticality, and degree bounds.
-/

namespace OMA.Proof_Erdos101_Up84255_H1

open Finset EuclideanGeometry
open scoped BigOperators Classical

private lemma line_eq_of_mem_pair {p₁ p₂ x y : ℝ²} (hxy : x ≠ y)
    (hx : x ∈ line[ℝ, p₁, p₂]) (hy : y ∈ line[ℝ, p₁, p₂]) :
    line[ℝ, x, y] = line[ℝ, p₁, p₂] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hx hy
  rcases hx with ⟨tx, rfl⟩
  rcases hy with ⟨ty, rfl⟩
  have htxy : tx ≠ ty := fun h => hxy (by rw [h])
  have hsub : ty - tx ≠ 0 := sub_ne_zero.mpr (Ne.symm htxy)
  apply le_antisymm
  · rw [affineSpan_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨tx, rfl⟩
    · rw [Set.mem_singleton_iff.mp hz]
      exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨ty, rfl⟩
  · rw [affineSpan_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨-tx / (ty - tx), ?_⟩
      ext i; simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hsub]; ring
    · rw [Set.mem_singleton_iff.mp hz, SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨(1 - tx) / (ty - tx), ?_⟩
      ext i; simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hsub]; ring

private lemma vertical_line_eq {L₁ L₂ : AffineSubspace ℝ ℝ²}
    {p₁ q₁ p₂ q₂ : ℝ²} (hL₁ : L₁ = line[ℝ, p₁, q₁]) (hL₂ : L₂ = line[ℝ, p₂, q₂])
    (hne₁ : p₁ ≠ q₁) (hne₂ : p₂ ≠ q₂)
    (hx₁ : p₁ 0 = q₁ 0) (hx₂ : p₂ 0 = q₂ 0) (hxeq : p₁ 0 = p₂ 0) :
    L₁ = L₂ := by
  have hmem : ∀ (a b x : ℝ²), a ≠ b → a 0 = b 0 → (x ∈ line[ℝ, a, b] ↔ x 0 = a 0) := by
    intro a b x hab h0
    constructor
    · intro hx
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hx
      rcases hx with ⟨t, rfl⟩
      simp [AffineMap.lineMap_apply_module, h0]
      ring
    · intro hx0
      have h1ne : b 1 - a 1 ≠ 0 := by
        intro h1
        apply hab
        ext i
        fin_cases i
        · exact h0
        · show a 1 = b 1; linarith
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨(x 1 - a 1) / (b 1 - a 1), ?_⟩
      ext i
      fin_cases i
      · simp [AffineMap.lineMap_apply_module, h0, hx0]; ring
      · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change (1 - (x 1 - a 1) / (b 1 - a 1)) * a 1 + (x 1 - a 1) / (b 1 - a 1) * b 1 = x 1
        field_simp [h1ne]
        ring
  rw [hL₁, hL₂]
  ext x
  rw [hmem p₁ q₁ x hne₁ hx₁, hmem p₂ q₂ x hne₂ hx₂, hxeq]

private lemma line_eq_of_two_mem {V : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (V : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    L = line[ℝ, p, q] := by
  rcases hL with ⟨⟨u, _, v, _, _, rfl⟩, _⟩
  exact (line_eq_of_mem_pair hpq hp hq).symm

theorem solution_aux :
    OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R3_H3_R2.H1 := by
  intro ε hε
  refine ⟨Nat.ceil (4 / ε) + 1, ?_⟩
  intro V U hVN hUsub hUdisj G hG hGcard
  have hVpos : (0 : ℝ) < (V.card : ℝ) := by
    have : 0 < V.card := by omega
    exact_mod_cast this
  have hV_ge_4eps : 4 / ε ≤ (V.card : ℝ) := by
    have h1 : (Nat.ceil (4 / ε) : ℝ) ≤ (V.card : ℝ) := by
      exact_mod_cast (show Nat.ceil (4 / ε) ≤ V.card by omega)
    exact le_trans (Nat.le_ceil _) h1
  have hV_le_q : (V.card : ℝ) ≤ (ε / 4) * (V.card : ℝ) ^ 2 := by
    have h1 : 4 ≤ ε * (V.card : ℝ) := by
      have := (div_le_iff₀ hε).mp hV_ge_4eps
      linarith
    nlinarith
  let nonVert : AffineSubspace ℝ ℝ² → Prop :=
    fun L => ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0
  let G₀ := G.filter nonVert
  let G_vert := G.filter (fun L => ¬ nonVert L)
  -- Step 1: Bound vertical lines |G_vert| ≤ |V|
  have hGvert_le : G_vert.card ≤ V.card := by
    have hpick : ∀ L ∈ G_vert, ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0 := by
      intro L hL
      have hnv := (Finset.mem_filter.mp hL).2
      simp only [nonVert, not_forall, not_not] at hnv
      rcases hnv with ⟨p, hpV, q, hqV, hpL, hqL, hpq, h0⟩
      exact ⟨p, hpV, q, hqV, hpL, hqL, hpq, h0⟩
    choose px hpxV qx hqxV hpxL hqxL hpqx hx0 using hpick
    let φ : AffineSubspace ℝ ℝ² → ℝ := fun L => if h : L ∈ G_vert then (px L h) 0 else 0
    have hinj : Set.InjOn φ G_vert := by
      intro L₁ hL₁ L₂ hL₂ heq
      rw [Finset.mem_coe] at hL₁ hL₂
      simp only [φ, dif_pos hL₁, dif_pos hL₂] at heq
      have h1 := line_eq_of_two_mem (hG L₁ (Finset.mem_filter.mp hL₁).1).1 (hpxL L₁ hL₁) (hqxL L₁ hL₁) (hpqx L₁ hL₁)
      have h2 := line_eq_of_two_mem (hG L₂ (Finset.mem_filter.mp hL₂).1).1 (hpxL L₂ hL₂) (hqxL L₂ hL₂) (hpqx L₂ hL₂)
      exact vertical_line_eq h1 h2 (hpqx L₁ hL₁) (hpqx L₂ hL₂) (hx0 L₁ hL₁) (hx0 L₂ hL₂) heq
    have himg : G_vert.image φ ⊆ V.image (fun p => p 0) := by
      intro x hx
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hx
      simp only [φ, dif_pos hL]
      exact Finset.mem_image.mpr ⟨px L hL, hpxV L hL, rfl⟩
    calc
      G_vert.card = (G_vert.image φ).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (V.image (fun p => p 0)).card := Finset.card_le_card himg
      _ ≤ V.card := Finset.card_image_le
  have hG0_card : (3 * ε / 4) * (V.card : ℝ) ^ 2 ≤ (G₀.card : ℝ) := by
    have hsplit : G₀.card + G_vert.card = G.card :=
      Finset.card_filter_add_card_filter_not nonVert
    have hsplitR : (G₀.card : ℝ) + (G_vert.card : ℝ) = (G.card : ℝ) := by exact_mod_cast hsplit
    have hGvR : (G_vert.card : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hGvert_le
    linarith
  -- Step 2: Minimum-degree peeling on W ⊆ V
  let G_of : Finset ℝ² → Finset (AffineSubspace ℝ ℝ²) := fun W =>
    G₀.filter (fun L => ∀ i, ∃ p ∈ U i ∩ W, p ∈ L)
  let Good : Finset (Finset ℝ²) :=
    V.powerset.filter (fun W =>
      (G₀.card : ℝ) - (ε / 4) * (V.card : ℝ) * ((V.card : ℝ) - (W.card : ℝ)) ≤ ((G_of W).card : ℝ))
  have hGV : G_of V = G₀ := by
    ext L
    simp only [G_of, Finset.mem_filter, and_iff_left_iff_imp]
    intro hL i
    obtain ⟨p, hpU, hpL⟩ := (hG L (Finset.mem_filter.mp hL).1).2 i
    exact ⟨p, Finset.mem_inter.mpr ⟨hpU, hUsub i hpU⟩, hpL⟩
  have hV_good : V ∈ Good := by
    simp only [Good, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.Subset.refl V, ?_⟩
    rw [hGV]; ring_nf; exact le_rfl
  obtain ⟨W, hW_mem, hW_min⟩ := Finset.exists_min_image Good Finset.card ⟨V, hV_good⟩
  rcases Finset.mem_filter.mp hW_mem with ⟨hW_pow, hW_ineq⟩
  have hW_sub : W ⊆ V := Finset.mem_powerset.mp hW_pow
  let U' : Fin 4 → Finset ℝ² := fun i => U i ∩ W
  let G' := G_of W
  have hG'_card_half : (ε / 2) * (V.card : ℝ) ^ 2 ≤ (G'.card : ℝ) := by
    have hW_nn : (0 : ℝ) ≤ (W.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  -- Each point p ∈ U' i lies on at most |V| lines of G' (picking a point in U (i+1))
  have hdeg_le_V : ∀ (i : Fin 4) (p : ℝ²), p ∈ U' i →
      (G'.filter (fun L => p ∈ L)).card ≤ V.card := by
    intro i p hp
    let j : Fin 4 := i + 1
    have hij : i ≠ j := by fin_cases i <;> decide
    have hpick_q : ∀ L ∈ G'.filter (fun L => p ∈ L), ∃ q ∈ U j, q ∈ L := by
      intro L hL
      have hLG : L ∈ G := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).1).1
      exact (hG L hLG).2 j
    choose qx hqxU hqxL using hpick_q
    let ψ : AffineSubspace ℝ ℝ² → ℝ² := fun L => if h : L ∈ G'.filter (fun L => p ∈ L) then qx L h else p
    have hinj : Set.InjOn ψ (G'.filter (fun L => p ∈ L)) := by
      intro L₁ hL₁ L₂ hL₂ heq
      rw [Finset.mem_coe] at hL₁ hL₂
      simp only [ψ, dif_pos hL₁, dif_pos hL₂] at heq
      have hpU : p ∈ U i := (Finset.mem_inter.mp hp).1
      have hpq₁ : p ≠ qx L₁ hL₁ := fun h =>
        Finset.disjoint_left.mp (hUdisj i j hij) hpU (h ▸ hqxU L₁ hL₁)
      have hpq₂ : p ≠ qx L₂ hL₂ := fun h =>
        Finset.disjoint_left.mp (hUdisj i j hij) hpU (h ▸ hqxU L₂ hL₂)
      have hL₁_4 := (hG L₁ (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hL₁).1).1).1).1
      have hL₂_4 := (hG L₂ (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hL₂).1).1).1).1
      have he1 := line_eq_of_two_mem hL₁_4 (Finset.mem_filter.mp hL₁).2 (hqxL L₁ hL₁) hpq₁
      have he2 := line_eq_of_two_mem hL₂_4 (Finset.mem_filter.mp hL₂).2 (hqxL L₂ hL₂) hpq₂
      rw [he1, he2, heq]
    have himg : (G'.filter (fun L => p ∈ L)).image ψ ⊆ V := by
      intro x hx
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hx
      simp only [ψ, dif_pos hL]
      exact hUsub j (hqxU L hL)
    calc
      (G'.filter (fun L => p ∈ L)).card = ((G'.filter (fun L => p ∈ L)).image ψ).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ V.card := Finset.card_le_card himg
  refine ⟨U', G', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact Finset.inter_subset_left
  · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  · nlinarith
  · intro i
    have hcov : G' ⊆ (U' i).biUnion (fun p => G'.filter (fun L => p ∈ L)) := by
      intro L hL
      obtain ⟨p, hp, hpL⟩ := (Finset.mem_filter.mp hL).2 i
      exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hL, hpL⟩⟩
    have hcard : G'.card ≤ (U' i).card * V.card := by
      calc
        G'.card ≤ ((U' i).biUnion (fun p => G'.filter (fun L => p ∈ L))).card := Finset.card_le_card hcov
        _ ≤ ∑ p ∈ U' i, (G'.filter (fun L => p ∈ L)).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ U' i, V.card := Finset.sum_le_sum fun p hp => hdeg_le_V i p hp
        _ = (U' i).card * V.card := by rw [Finset.sum_const, smul_eq_mul]
    have hcardR : (G'.card : ℝ) ≤ ((U' i).card : ℝ) * (V.card : ℝ) := by exact_mod_cast hcard
    nlinarith
  · intro L hL i; exact (Finset.mem_filter.mp hL).2 i
  · intro L hL; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2
  · intro i p hp
    have hpW : p ∈ W := (Finset.mem_inter.mp hp).2
    by_contra hlt
    push_neg at hlt
    let W' := W.erase p
    have hW'_sub : W' ⊆ V := (Finset.erase_subset p W).trans hW_sub
    have hW'_card : W'.card + 1 = W.card := Finset.card_erase_add_one hpW
    have hcov : G_of W ⊆ G_of W' ∪ G'.filter (fun L => p ∈ L) := by
      intro L hL
      by_cases hpL : p ∈ L
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hpL⟩)
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hL).1, ?_⟩)
        intro j
        obtain ⟨q, hq, hqL⟩ := (Finset.mem_filter.mp hL).2 j
        rcases Finset.mem_inter.mp hq with ⟨hqU, hqW⟩
        have hqp : q ≠ p := fun h => hpL (h ▸ hqL)
        exact ⟨q, Finset.mem_inter.mpr ⟨hqU, Finset.mem_erase.mpr ⟨hqp, hqW⟩⟩, hqL⟩
    have hle : (G_of W).card ≤ (G_of W').card + (G'.filter (fun L => p ∈ L)).card :=
      (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have hleR : ((G_of W).card : ℝ) ≤ ((G_of W').card : ℝ) + ((G'.filter (fun L => p ∈ L)).card : ℝ) := by
      exact_mod_cast hle
    have hW'_cardR : (W'.card : ℝ) + 1 = (W.card : ℝ) := by exact_mod_cast hW'_card
    have hW'_good : W' ∈ Good := by
      simp only [Good, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨hW'_sub, ?_⟩
      nlinarith
    have hmin := hW_min W' hW'_good
    omega

end OMA.Proof_Erdos101_Up84255_H1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R3_H3_R2.H1 :=
  OMA.Proof_Erdos101_Up84255_H1.solution_aux
