import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2_H3_R2
import Mathlib

/-!
Proof of `Erdos101.erdos_101.R3.H2.R2.H2.R1.H2.R2.H3.R2.H1`:
Absorb all exceptional (vertical or anchor-incident) four-point lines in `L_bad = L_all \ L_good`:
1. `|L_bad| ≤ |T| + |B| * |T|` (at most `|T|` vertical lines by constant x-coordinate, and
   at most `|B| * |T|` anchor-incident lines by injective `(b, q)` pairs).
2. Add one 3-point triangle `A_L ⊆ T ∩ L` per `L ∈ L_bad` into `G₁` and `D₁`.
   Every new 3-clique in `G \ G₁` uses one of the `≤ 3 * |L_bad|` added pairs and one
   third vertex in `T`, yielding at most `3 * (|T| + |B| * |T|) * |T|` extra triangles.
-/

namespace OMA.Proof_Erdos101_Up84529_H1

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

private lemma line_eq_of_two_mem {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    L = line[ℝ, p, q] := by
  rcases hL with ⟨⟨u, _, v, _, _, rfl⟩, _⟩
  exact (line_eq_of_mem_pair hpq hp hq).symm

theorem solution_aux :
    OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2_H3_R2.H1 := by
  intro T B L_all L_good hBT hLgsub hLall hLbad G₁ D₁ hD1cov hD1card
  let L_bad := L_all \ L_good
  -- Step 1: Bound |L_bad| ≤ |T| + |B| * |T|
  let L_anc := L_bad.filter (fun L => ∃ b ∈ B, b ∈ L)
  let L_vert := L_bad.filter (fun L => ∃ p ∈ T, ∃ q ∈ T, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
  have hLbad_sub : L_bad ⊆ L_vert ∪ L_anc := by
    intro L hL
    rcases hLbad L hL with hanc | hvert
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hanc⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hvert⟩)
  have hLvert_le : L_vert.card ≤ T.card := by
    have hpick : ∀ L ∈ L_vert, ∃ p ∈ T, ∃ q ∈ T, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0 :=
      fun L hL => (Finset.mem_filter.mp hL).2
    choose px hpxT qx hqxT hpxL hqxL hpqx hx0 using hpick
    let φ : AffineSubspace ℝ ℝ² → ℝ := fun L => if h : L ∈ L_vert then (px L h) 0 else 0
    have hinj : Set.InjOn φ L_vert := by
      intro L₁ hL₁ L₂ hL₂ heq
      rw [Finset.mem_coe] at hL₁ hL₂
      simp only [φ, dif_pos hL₁, dif_pos hL₂] at heq
      have h1 := line_eq_of_two_mem (hLall L₁ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hL₁).1).1)
        (hpxL L₁ hL₁) (hqxL L₁ hL₁) (hpqx L₁ hL₁)
      have h2 := line_eq_of_two_mem (hLall L₂ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hL₂).1).1)
        (hpxL L₂ hL₂) (hqxL L₂ hL₂) (hpqx L₂ hL₂)
      exact vertical_line_eq h1 h2 (hpqx L₁ hL₁) (hpqx L₂ hL₂) (hx0 L₁ hL₁) (hx0 L₂ hL₂) heq
    have himg : L_vert.image φ ⊆ T.image (fun p => p 0) := by
      intro x hx
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hx
      simp only [φ, dif_pos hL]
      exact Finset.mem_image.mpr ⟨px L hL, hpxT L hL, rfl⟩
    calc
      L_vert.card = (L_vert.image φ).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (T.image (fun p => p 0)).card := Finset.card_le_card himg
      _ ≤ T.card := Finset.card_image_le
  have hLanc_le : L_anc.card ≤ B.card * T.card := by
    have hpick : ∀ L ∈ L_anc, ∃ b ∈ B, ∃ q ∈ T, b ∈ L ∧ q ∈ L ∧ b ≠ q := by
      intro L hL
      obtain ⟨b, hbB, hbL⟩ := (Finset.mem_filter.mp hL).2
      have h4 := (hLall L (Finset.mem_sdiff.mp (Finset.mem_filter.mp hL).1).1).2
      rw [Set.inter_comm] at h4
      have hfin : ((T : Set ℝ²) ∩ (L : Set ℝ²)).Finite := (T.finite_toSet).subset Set.inter_subset_left
      have hcard_ge : 2 ≤ ((T : Set ℝ²) ∩ (L : Set ℝ²)).ncard := by omega
      have hpair : ∃ q ∈ (T : Set ℝ²) ∩ (L : Set ℝ²), q ≠ b := by
        by_contra hall
        push Not at hall
        have hsub : (T : Set ℝ²) ∩ (L : Set ℝ²) ⊆ {b} := fun x hx => Set.mem_singleton_iff.mpr (hall x hx)
        have hle := Set.ncard_le_ncard hsub (Set.finite_singleton b)
        rw [Set.ncard_singleton] at hle
        omega
      obtain ⟨q, ⟨hqT, hqL⟩, hqb⟩ := hpair
      exact ⟨b, hbB, q, hqT, hbL, hqL, hqb.symm⟩
    choose bx hbxB qx hqxT hbxL hqxL hne using hpick
    let ψ : AffineSubspace ℝ ℝ² → ℝ² × ℝ² := fun L =>
      if h : L ∈ L_anc then (bx L h, qx L h) else (0, 0)
    have hinj : Set.InjOn ψ L_anc := by
      intro L₁ hL₁ L₂ hL₂ heq
      rw [Finset.mem_coe] at hL₁ hL₂
      simp only [ψ, dif_pos hL₁, dif_pos hL₂, Prod.mk.injEq] at heq
      have h1 := line_eq_of_two_mem (hLall L₁ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hL₁).1).1)
        (hbxL L₁ hL₁) (hqxL L₁ hL₁) (hne L₁ hL₁)
      have h2 := line_eq_of_two_mem (hLall L₂ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hL₂).1).1)
        (hbxL L₂ hL₂) (hqxL L₂ hL₂) (hne L₂ hL₂)
      rw [h1, h2, heq.1, heq.2]
    have himg : L_anc.image ψ ⊆ B ×ˢ T := by
      intro x hx
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hx
      simp only [ψ, dif_pos hL, Finset.mem_product]
      exact ⟨hbxB L hL, hqxT L hL⟩
    calc
      L_anc.card = (L_anc.image ψ).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (B ×ˢ T).card := Finset.card_le_card himg
      _ = B.card * T.card := Finset.card_product B T
  have hLbad_le : L_bad.card ≤ T.card + B.card * T.card :=
    (Finset.card_le_card hLbad_sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hLvert_le hLanc_le))
  -- Step 2: Choose one 3-element subset A_L ⊆ T on each L ∈ L_bad
  have htri : ∀ L ∈ L_bad, ∃ A : Finset T, A.card = 3 ∧ ∀ p ∈ A, (p : ℝ²) ∈ L := by
    intro L hL
    have h4 := (hLall L (Finset.mem_sdiff.mp hL).1).2
    let S : Finset T := (Finset.univ : Finset T).filter (fun p => (p : ℝ²) ∈ L)
    have hScard : S.card = 4 := by
      have himg : S.image (fun p : T => (p : ℝ²)) = T.filter (fun p => p ∈ L) := by
        ext x
        simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
        constructor
        · rintro ⟨a, ha, haL, rfl⟩; exact ⟨ha, haL⟩
        · rintro ⟨hxT, hxL⟩; exact ⟨x, hxT, hxL, rfl⟩
      have hcard_eq : S.card = (T.filter (fun p => p ∈ L)).card := by
        rw [← himg]
        exact (Finset.card_image_of_injective _ Subtype.val_injective).symm
      rw [hcard_eq]
      have hset : ((T.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (T : Set ℝ²) := by
        ext x; simp [and_comm]
      rw [← Set.ncard_coe_finset, hset]
      exact h4
    obtain ⟨A, hAS, hA3⟩ := Finset.exists_subset_card_eq (show 3 ≤ S.card by omega)
    exact ⟨A, hA3, fun p hp => (Finset.mem_filter.mp (hAS hp)).2⟩
  choose AL hAL3 hALmem using htri
  obtain ⟨A_of, hA3, hAmemL⟩ :
      ∃ f : AffineSubspace ℝ ℝ² → Finset T,
        (∀ L ∈ L_bad, (f L).card = 3) ∧ (∀ L ∈ L_bad, ∀ p ∈ f L, (p : ℝ²) ∈ L) :=
    ⟨fun L => if h : L ∈ L_bad then AL L h else ∅,
      fun L hL => by simp only [dif_pos hL]; exact hAL3 L hL,
      fun L hL p hp => by simp only [dif_pos hL] at hp; exact hALmem L hL p hp⟩
  obtain ⟨G, hG_adj⟩ :
      ∃ G : SimpleGraph T,
        ∀ u v : T, G.Adj u v ↔ G₁.Adj u v ∨ (u ≠ v ∧ ∃ L ∈ L_bad, u ∈ A_of L ∧ v ∈ A_of L) := by
    refine ⟨{
      Adj := fun u v => G₁.Adj u v ∨ (u ≠ v ∧ ∃ L ∈ L_bad, u ∈ A_of L ∧ v ∈ A_of L)
      symm := ⟨fun u v h => by
        rcases h with h1 | ⟨hne, L, hL, hu, hv⟩
        · exact Or.inl (G₁.symm.symm u v h1)
        · exact Or.inr ⟨hne.symm, L, hL, hv, hu⟩⟩
      loopless := ⟨fun u h => by
        rcases h with h1 | ⟨hne, _⟩
        · exact G₁.loopless.irrefl u h1
        · exact hne rfl⟩
    }, fun _ _ => Iff.rfl⟩
  let D_bad : Finset (Finset T) := L_bad.image A_of
  let D : Finset (Finset T) := D₁ ∪ D_bad
  refine ⟨G, D, ?_, ?_, ?_⟩
  · intro L hL
    by_cases hLg : L ∈ L_good
    · obtain ⟨A, hAD1, hAcl, hAmem⟩ := hD1cov L hLg
      have hAcl' := SimpleGraph.mem_cliqueFinset_iff.mp hAcl
      refine ⟨A, Finset.mem_union_left _ hAD1, SimpleGraph.mem_cliqueFinset_iff.mpr ⟨?_, hAcl'.2⟩, hAmem⟩
      intro u hu v hv huv
      exact (hG_adj u v).mpr (Or.inl (hAcl'.1 hu hv huv))
    · have hLb : L ∈ L_bad := Finset.mem_sdiff.mpr ⟨hL, hLg⟩
      refine ⟨A_of L, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨L, hLb, rfl⟩),
        SimpleGraph.mem_cliqueFinset_iff.mpr ⟨?_, hA3 L hLb⟩, hAmemL L hLb⟩
      intro u hu v hv huv
      exact (hG_adj u v).mpr (Or.inr ⟨huv, L, hLb, hu, hv⟩)
  · have hsum : L_good.card + L_bad.card = L_all.card := by
      dsimp only [L_bad]
      rw [add_comm, Finset.card_sdiff_add_card_eq_card hLgsub]
    calc
      D.card = (D₁ ∪ D_bad).card := rfl
      _ ≤ D₁.card + D_bad.card := Finset.card_union_le _ _
      _ ≤ L_good.card + L_bad.card := Nat.add_le_add hD1card Finset.card_image_le
      _ = L_all.card := hsum
  · -- Bound extra 3-cliques in (G.cliqueFinset 3 \ D) \ (G₁.cliqueFinset 3 \ D₁)
    let E_new : Finset (Finset T) := L_bad.biUnion (fun L => (A_of L).powersetCard 2)
    let NewTri : Finset (Finset T) :=
      E_new.biUnion (fun e => (Finset.univ : Finset T).image (fun w => insert w e))
    have hsub : G.cliqueFinset 3 \ D ⊆ (G₁.cliqueFinset 3 \ D₁) ∪ NewTri := by
      intro C hC
      rcases Finset.mem_sdiff.mp hC with ⟨hCG, hCnD⟩
      by_cases hCG1 : C ∈ G₁.cliqueFinset 3
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hCG1, fun h => hCnD (Finset.mem_union_left _ h)⟩)
      · refine Finset.mem_union_right _ ?_
        rw [SimpleGraph.mem_cliqueFinset_iff] at hCG hCG1
        have hnot_cl : ¬ G₁.IsClique (C : Set T) := fun hcl => hCG1 ⟨hcl, hCG.2⟩
        simp only [SimpleGraph.IsClique, Set.Pairwise, Finset.mem_coe, not_forall] at hnot_cl
        rcases hnot_cl with ⟨u, huC, v, hvC, huv, hnadj⟩
        have hadjG : G.Adj u v := hCG.1 huC hvC huv
        rcases (hG_adj u v).mp hadjG with h1 | ⟨_, L, hLb, huA, hvA⟩
        · exact absurd h1 hnadj
        · have huv_mem : ({u, v} : Finset T) ∈ E_new := by
            refine Finset.mem_biUnion.mpr ⟨L, hLb, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx2
              · exact huA
              · rw [Finset.mem_singleton.mp hx2]; exact hvA
            · exact Finset.card_pair huv
          have huv_sub : ({u, v} : Finset T) ⊆ C := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx2
            · exact huC
            · rw [Finset.mem_singleton.mp hx2]; exact hvC
          have hC3 : C.card = 3 := hCG.2
          have hsdiff_card : (C \ {u, v}).card = 1 := by
            have := Finset.card_sdiff_add_card_eq_card huv_sub
            have h2 := Finset.card_pair huv
            omega
          obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hsdiff_card
          have hC_eq : insert w ({u, v} : Finset T) = C := by
            have h1 := Finset.sdiff_union_of_subset huv_sub
            rw [hw_eq, Finset.singleton_union] at h1
            exact h1
          exact Finset.mem_biUnion.mpr ⟨{u, v}, huv_mem, Finset.mem_image.mpr ⟨w, Finset.mem_univ w, hC_eq⟩⟩
    have hEnew_card : E_new.card ≤ 3 * L_bad.card := by
      calc
        E_new.card ≤ ∑ L ∈ L_bad, ((A_of L).powersetCard 2).card := Finset.card_biUnion_le
        _ = ∑ L ∈ L_bad, 3 := by
          apply Finset.sum_congr rfl
          intro L hL
          rw [Finset.card_powersetCard, hA3 L hL]
          decide
        _ = 3 * L_bad.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hNewTri_card : NewTri.card ≤ 3 * (T.card + B.card * T.card) * T.card := by
      have hunivT : (Finset.univ : Finset T).card = T.card := by simp
      calc
        NewTri.card ≤ ∑ e ∈ E_new, ((Finset.univ : Finset T).image (fun w => insert w e)).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ E_new, T.card := Finset.sum_le_sum fun e _ =>
          Finset.card_image_le.trans (le_of_eq hunivT)
        _ = E_new.card * T.card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (3 * L_bad.card) * T.card := Nat.mul_le_mul_right _ hEnew_card
        _ ≤ 3 * (T.card + B.card * T.card) * T.card := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hLbad_le)
    calc
      (G.cliqueFinset 3 \ D).card
          ≤ ((G₁.cliqueFinset 3 \ D₁) ∪ NewTri).card := Finset.card_le_card hsub
      _ ≤ (G₁.cliqueFinset 3 \ D₁).card + NewTri.card := Finset.card_union_le _ _
      _ ≤ (G₁.cliqueFinset 3 \ D₁).card + 3 * (T.card + B.card * T.card) * T.card :=
          Nat.add_le_add_left hNewTri_card _

end OMA.Proof_Erdos101_Up84529_H1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2_H3_R2.H1 :=
  OMA.Proof_Erdos101_Up84529_H1.solution_aux
