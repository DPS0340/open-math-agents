import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R3_H2_R1

/-!
# Proof of Erdos101.erdos_101.R2.H1.R2.H2.R3.H2.R1.H3.R3.H2.R1.H1

1. Every line `L ∈ A` determines a unique affine parameter `t ∈ ℝ \ {0, 1}` with
   `P L 2 = (1 - t) • P L 0 + t • P L 1`, partitioning `A` into 3 order types
   `t < 0`, `0 < t < 1`, `1 < t`. By pigeonhole some class `A1 ⊆ A` has `|A1| ≥ (ρ / 3) * |S| ^ 2`.
2. Let `live B := ⋃ i : Fin 4, B.image (fun M => P M i) ⊆ S`. Choosing `A₀ ⊆ A1` of minimum
   cardinality satisfying `|A1| - |A₀| ≤ (ρ / 6) * |S| * (|S| - |live A₀|)` gives
   `|A₀| ≥ (ρ / 6) * |S| ^ 2` and every `P L i` (`L ∈ A₀`) has degree `≥ (ρ / 6) * |S|` in `A₀`,
   since deleting all lines through a low-degree vertex strictly drops `|live B|` by at least `1`
   (by pairwise disjointness of `V 0, ..., V 3`).
-/

namespace OMA.Proof_Erdos101_Up98119_H1

open EuclideanGeometry Finset
open scoped Classical BigOperators

private lemma exists_unique_param {S : Finset ℝ²} {V : Fin 4 → Finset ℝ²}
    (hdisj : ∀ i j, i ≠ j → Disjoint (V i) (V j))
    {L : AffineSubspace ℝ ℝ²} {P : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (∀ i, P L i ∈ V i ∧ P L i ∈ L ∧ ((V i).filter fun p => p ∈ L).card = 1)) :
    ∃ t : ℝ, P L 2 = (1 - t) • P L 0 + t • P L 1 ∧ (t < 0 ∨ (0 < t ∧ t < 1) ∨ 1 < t) := by
  have h01 : P L 0 ≠ P L 1 := fun h =>
    Finset.disjoint_left.mp (hdisj 0 1 (by decide)) (hL.2 0).1 (h ▸ (hL.2 1).1)
  have h02 : P L 0 ≠ P L 2 := fun h =>
    Finset.disjoint_left.mp (hdisj 0 2 (by decide)) (hL.2 0).1 (h ▸ (hL.2 2).1)
  have h12 : P L 1 ≠ P L 2 := fun h =>
    Finset.disjoint_left.mp (hdisj 1 2 (by decide)) (hL.2 1).1 (h ▸ (hL.2 2).1)
  have hspan : line[ℝ, P L 0, P L 1] = L := by
    obtain ⟨⟨_, _, _, _, _, rfl⟩, _⟩ := hL.1
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne (hL.2 0).2.1 (hL.2 1).2.1 h01
  have hmem : P L 2 ∈ line[ℝ, P L 0, P L 1] := hspan.symm ▸ (hL.2 2).2.1
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hmem
  obtain ⟨t, ht⟩ := hmem
  have hpt : P L 2 = (1 - t) • P L 0 + t • P L 1 := by
    rw [← ht, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    module
  have ht0 : t ≠ 0 := by
    intro h0
    apply h02
    rw [hpt, h0]; simp
  have ht1 : t ≠ 1 := by
    intro h1
    apply h12
    rw [hpt, h1]; simp
  refine ⟨t, hpt, ?_⟩
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · exact Or.inl hlt
  · exact False.elim (ht0 rfl)
  · rcases lt_trichotomy t 1 with hlt1 | rfl | hgt1
    · exact Or.inr (Or.inl ⟨hgt, hlt1⟩)
    · exact False.elim (ht1 rfl)
    · exact Or.inr (Or.inr hgt1)

private lemma param_unique {x y w : ℝ²} (hxy : x ≠ y) {t₁ t₂ : ℝ}
    (h1 : w = (1 - t₁) • x + t₁ • y) (h2 : w = (1 - t₂) • x + t₂ • y) : t₁ = t₂ := by
  have hyx : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hdiff : (t₁ - t₂) • (y - x) = 0 := by
    calc (t₁ - t₂) • (y - x) = ((1 - t₁) • x + t₁ • y) - ((1 - t₂) • x + t₂ • y) := by module
      _ = w - w := by rw [← h1, ← h2]
      _ = 0 := sub_self w
  exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hyx)

theorem solution_aux :
    OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R3_H2_R1.H1 := by
  intro ρ hρ S V hVS hdisj A P hAcard hA
  let ordCond (s : Fin 3) (t : ℝ) : Prop :=
    (s = 0 ∧ t < 0) ∨ (s = 1 ∧ 0 < t ∧ t < 1) ∨ (s = 2 ∧ 1 < t)
  let cls (s : Fin 3) (L : AffineSubspace ℝ ℝ²) : Prop :=
    ∃ t : ℝ, P L 2 = (1 - t) • P L 0 + t • P L 1 ∧ ordCond s t
  let As (s : Fin 3) : Finset (AffineSubspace ℝ ℝ²) := A.filter (cls s)
  have hcover : A ⊆ As 0 ∪ As 1 ∪ As 2 := by
    intro L hL
    obtain ⟨t, ht, hcase⟩ := exists_unique_param hdisj (hA L hL)
    rcases hcase with h0 | h1 | h2
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hL, ⟨t, ht, Or.inl ⟨rfl, h0⟩⟩⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hL, ⟨t, ht, Or.inr (Or.inl ⟨rfl, h1⟩)⟩⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hL, ⟨t, ht, Or.inr (Or.inr ⟨rfl, h2⟩)⟩⟩)
  have hsum_ge : A.card ≤ (As 0).card + (As 1).card + (As 2).card := by
    calc A.card ≤ (As 0 ∪ As 1 ∪ As 2).card := card_le_card hcover
      _ ≤ (As 0 ∪ As 1).card + (As 2).card := card_union_le _ _
      _ ≤ (As 0).card + (As 1).card + (As 2).card :=
          Nat.add_le_add_right (card_union_le _ _) _
  have hsum_R : (A.card : ℝ) ≤ ((As 0).card : ℝ) + ((As 1).card : ℝ) + ((As 2).card : ℝ) := by
    exact_mod_cast hsum_ge
  have hex_s : ∃ s : Fin 3, (ρ / 3) * (S.card : ℝ) ^ 2 ≤ ((As s).card : ℝ) := by
    by_contra! hlt
    have h0 := hlt 0
    have h1 := hlt 1
    have h2 := hlt 2
    linarith
  obtain ⟨s, hA1card⟩ := hex_s
  let A1 : Finset (AffineSubspace ℝ ℝ²) := As s
  have hA1sub : A1 ⊆ A := filter_subset _ _
  let live (B : Finset (AffineSubspace ℝ ℝ²)) : Finset ℝ² :=
    (Finset.univ : Finset (Fin 4)).biUnion (fun i => B.image (fun M => P M i))
  have hlive_sub : ∀ B ⊆ A1, live B ⊆ S := by
    intro B hBA1 p hp
    rcases mem_biUnion.mp hp with ⟨i, _, himg⟩
    rcases mem_image.mp himg with ⟨M, hMB, rfl⟩
    exact hVS i ((hA M (hA1sub (hBA1 hMB))).2 i).1
  have hlive_card_le : ∀ B ⊆ A1, ((live B).card : ℝ) ≤ (S.card : ℝ) := fun B hB =>
    Nat.cast_le.mpr (card_le_card (hlive_sub B hB))
  let C : Finset (Finset (AffineSubspace ℝ ℝ²)) :=
    A1.powerset.filter (fun B =>
      (A1.card : ℝ) - (B.card : ℝ) ≤
        (ρ / 6) * (S.card : ℝ) * ((S.card : ℝ) - ((live B).card : ℝ)))
  have hA1_in : A1 ∈ C := by
    refine mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, ?_⟩
    rw [sub_self]
    have hnn : (0 : ℝ) ≤ (S.card : ℝ) - ((live A1).card : ℝ) :=
      sub_nonneg.mpr (hlive_card_le A1 Subset.rfl)
    positivity
  obtain ⟨A₀, hA₀C, hA₀min⟩ := exists_min_image C Finset.card ⟨A1, hA1_in⟩
  rcases mem_filter.mp hA₀C with ⟨hA₀pow, hA₀pot⟩
  have hA₀sub1 : A₀ ⊆ A1 := mem_powerset.mp hA₀pow
  have hA₀sub : A₀ ⊆ A := hA₀sub1.trans hA1sub
  have hA₀card : (ρ / 6) * (S.card : ℝ) ^ 2 ≤ (A₀.card : ℝ) := by
    have hlive_nn : (0 : ℝ) ≤ ((live A₀).card : ℝ) := Nat.cast_nonneg _
    have hS_nn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    have hstep : (ρ / 6) * (S.card : ℝ) * ((S.card : ℝ) - ((live A₀).card : ℝ)) ≤
        (ρ / 6) * (S.card : ℝ) ^ 2 := by
      have : (ρ / 6) * (S.card : ℝ) * ((live A₀).card : ℝ) ≥ 0 := by positivity
      nlinarith
    linarith
  have hA₀deg : ∀ L ∈ A₀, ∀ i : Fin 4,
      (ρ / 6) * (S.card : ℝ) ≤ ((A₀.filter fun M => P M i = P L i).card : ℝ) := by
    intro L hLA₀ i
    by_contra! hlt
    let p := P L i
    let B := A₀.filter (fun M => P M i ≠ p)
    have hBA₀ : B ⊆ A₀ := filter_subset _ _
    have hBA1 : B ⊆ A1 := hBA₀.trans hA₀sub1
    have hLnotB : L ∉ B := by
      intro hLB
      exact (mem_filter.mp hLB).2 rfl
    have hB_lt : B.card < A₀.card := by
      refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hBA₀, ?_⟩)
      intro heq
      exact hLnotB (heq ▸ hLA₀)
    have hcard_split :
        (A₀.filter fun M => P M i = p).card + B.card = A₀.card := by
      have h := Finset.sum_filter_add_sum_filter_not A₀ (fun M => P M i = p) (fun _ => (1 : ℕ))
      simpa only [Finset.card_eq_sum_ones] using h
    have hcard_diff : (A₀.card : ℝ) - (B.card : ℝ) = ((A₀.filter fun M => P M i = p).card : ℝ) := by
      have hR : ((A₀.filter fun M => P M i = p).card : ℝ) + (B.card : ℝ) = (A₀.card : ℝ) := by
        exact_mod_cast hcard_split
      linarith
    have hp_in : p ∈ live A₀ :=
      mem_biUnion.mpr ⟨i, mem_univ i, mem_image.mpr ⟨L, hLA₀, rfl⟩⟩
    have hp_not : p ∉ live B := by
      intro hpB
      rcases mem_biUnion.mp hpB with ⟨j, _, himg⟩
      rcases mem_image.mp himg with ⟨M, hMB, hMp⟩
      by_cases hji : j = i
      · subst hji
        exact (mem_filter.mp hMB).2 hMp
      · have hpi : p ∈ V i := ((hA L (hA₀sub hLA₀)).2 i).1
        have hpj : p ∈ V j := hMp ▸ ((hA M (hA₀sub (hBA₀ hMB))).2 j).1
        exact Finset.disjoint_left.mp (hdisj i j (Ne.symm hji)) hpi hpj
    have hlive_sub_erase : live B ⊆ (live A₀).erase p := by
      intro q hq
      refine mem_erase.mpr ⟨fun hqp => hp_not (hqp ▸ hq), ?_⟩
      rcases mem_biUnion.mp hq with ⟨j, hj, himg⟩
      rcases mem_image.mp himg with ⟨M, hMB, rfl⟩
      exact mem_biUnion.mpr ⟨j, hj, mem_image.mpr ⟨M, hBA₀ hMB, rfl⟩⟩
    have hlive_drop : (live B).card + 1 ≤ (live A₀).card := by
      have h1 := card_le_card hlive_sub_erase
      rw [card_erase_of_mem hp_in] at h1
      have hpos : 0 < (live A₀).card := card_pos.mpr ⟨p, hp_in⟩
      omega
    have hlive_drop_R : ((live B).card : ℝ) + 1 ≤ ((live A₀).card : ℝ) := by
      exact_mod_cast hlive_drop
    have hB_in : B ∈ C := by
      refine mem_filter.mpr ⟨mem_powerset.mpr hBA1, ?_⟩
      have hSnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
      have hmul_le :
          (ρ / 6) * (S.card : ℝ) * ((S.card : ℝ) - ((live A₀).card : ℝ)) +
            (ρ / 6) * (S.card : ℝ) ≤
          (ρ / 6) * (S.card : ℝ) * ((S.card : ℝ) - ((live B).card : ℝ)) := by
        have hstep : (S.card : ℝ) - ((live A₀).card : ℝ) + 1 ≤ (S.card : ℝ) - ((live B).card : ℝ) := by
          linarith
        have hcoeff : 0 ≤ (ρ / 6) * (S.card : ℝ) := by positivity
        nlinarith
      linarith
    exact not_lt_of_ge (hA₀min B hB_in) hB_lt
  have hA₀ord : ∀ L ∈ A₀, ∀ t : ℝ, P L 2 = (1 - t) • P L 0 + t • P L 1 →
      (s = 0 ∧ t < 0) ∨ (s = 1 ∧ 0 < t ∧ t < 1) ∨ (s = 2 ∧ 1 < t) := by
    intro L hLA₀ t ht
    obtain ⟨t₀, ht₀, hcond⟩ := (mem_filter.mp (hA₀sub1 hLA₀)).2
    have h01 : P L 0 ≠ P L 1 := fun h =>
      Finset.disjoint_left.mp (hdisj 0 1 (by decide)) ((hA L (hA₀sub hLA₀)).2 0).1
        (h ▸ ((hA L (hA₀sub hLA₀)).2 1).1)
    have hteq : t = t₀ := param_unique h01 ht ht₀
    rwa [hteq]
  exact ⟨s, A₀, hA₀sub, hA₀card, hA₀deg, hA₀ord⟩

end OMA.Proof_Erdos101_Up98119_H1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R3_H2_R1.H1 :=
  OMA.Proof_Erdos101_Up98119_H1.solution_aux
