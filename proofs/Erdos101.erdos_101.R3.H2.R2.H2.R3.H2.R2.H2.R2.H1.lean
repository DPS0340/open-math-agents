import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R2

open EuclideanGeometry Finset
open scoped Classical

private lemma peel_step
    (m t : ℕ) (T : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)) :
    ∀ (u : ℕ) (U : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)),
      U.card = u →
      U ⊆ T → L ⊆ A →
      (∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²)) →
      2 * t ^ 2 ≤ 2 * m * L.card + (t - U.card) * t →
      U.card ≤ t →
      ∃ (U' : Finset ℝ²) (L' : Finset (AffineSubspace ℝ ℝ²)),
        U' ⊆ T ∧ L' ⊆ A ∧
        (∀ l ∈ L', l ∈ linesWithPointsFor 4 (U' : Set ℝ²)) ∧
        2 * t ^ 2 ≤ 2 * m * L'.card + (t - U'.card) * t ∧
        U'.card ≤ t ∧
        (∀ p ∈ U', t ≤ 2 * m * (L'.filter (p ∈ ·)).card) := by
  intro u
  induction u with
  | zero =>
    intro U L hcard hUT hLA hL4 hinv hUt
    have hU0 : U = ∅ := Finset.card_eq_zero.mp hcard
    subst hU0
    exact ⟨∅, L, hUT, hLA, hL4, hinv, hUt, by simp⟩
  | succ u ih =>
    intro U L hcard hUT hLA hL4 hinv hUt
    by_cases hbad : ∃ p ∈ U, 2 * m * (L.filter (p ∈ ·)).card < t
    · obtain ⟨p, hpU, hlt⟩ := hbad
      let U1 := U.erase p
      let L1 := L.filter (fun l => p ∉ l)
      have hcard1 : U1.card = u := by
        dsimp [U1]
        rw [Finset.card_erase_of_mem hpU, hcard]
        omega
      have hLsplit : (L.filter (p ∈ ·)).card + L1.card = L.card :=
        Finset.card_filter_add_card_filter_not (fun l => p ∈ l)
      have hL4_1 : ∀ l ∈ L1, l ∈ linesWithPointsFor 4 (U1 : Set ℝ²) := by
        intro l hl1
        obtain ⟨hlL, hp_not⟩ := Finset.mem_filter.mp hl1
        obtain ⟨⟨a, haU, b, hbU, hab, hspan⟩, hnc⟩ := hL4 l hlL
        have hap : a ≠ p := by
          rintro rfl
          apply hp_not
          rw [← hspan]
          exact subset_affineSpan ℝ {a, b} (by simp)
        have hbp : b ≠ p := by
          rintro rfl
          apply hp_not
          rw [← hspan]
          exact subset_affineSpan ℝ {a, b} (by simp)
        have haU1 : a ∈ (U1 : Set ℝ²) := Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hap, Finset.mem_coe.mp haU⟩)
        have hbU1 : b ∈ (U1 : Set ℝ²) := Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hbp, Finset.mem_coe.mp hbU⟩)
        have hint : (↑l ∩ (U1 : Set ℝ²)) = (↑l ∩ (U : Set ℝ²)) := by
          ext x
          simp only [Set.mem_inter_iff, SetLike.mem_coe, U1, Finset.mem_erase]
          constructor
          · rintro ⟨hxl, -, hxU⟩
            exact ⟨hxl, hxU⟩
          · rintro ⟨hxl, hxU⟩
            refine ⟨hxl, ?_, hxU⟩
            rintro rfl
            exact hp_not hxl
        exact ⟨⟨a, haU1, b, hbU1, hab, hspan⟩, by rw [hint, hnc]⟩
      have hsub_step : t - u = (t - (u + 1)) + 1 := by omega
      have hinv1 : 2 * t ^ 2 ≤ 2 * m * L1.card + (t - U1.card) * t := by
        rw [hcard1, hsub_step]
        rw [hcard] at hinv
        nlinarith
      exact ih U1 L1 hcard1 ((Finset.erase_subset p U).trans hUT)
        ((Finset.filter_subset _ L).trans hLA) hL4_1 hinv1 (by omega)
    · push_neg at hbad
      exact ⟨U, L, hUT, hLA, hL4, hinv, hUt, hbad⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R2.H1 := by
  intro m hm T A hA4 hdense
  have hinit : 2 * T.card ^ 2 ≤ 2 * m * A.card + (T.card - T.card) * T.card := by
    simp only [Nat.sub_self, zero_mul, add_zero]
    calc 2 * T.card ^ 2 ≤ 2 * (m * A.card) := Nat.mul_le_mul_left 2 hdense
      _ = 2 * m * A.card := (Nat.mul_assoc 2 m A.card).symm
  obtain ⟨U, L, hUT, hLA, hL4, hinv, hUt, hdeg⟩ :=
    peel_step m T.card T A T.card T A rfl (Subset.refl _) (Subset.refl _) hA4 hinit (le_refl _)
  have hTL : T.card ^ 2 ≤ 2 * m * L.card := by
    have hk : (T.card - U.card) * T.card ≤ T.card ^ 2 := by
      calc (T.card - U.card) * T.card ≤ T.card * T.card := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        _ = T.card ^ 2 := (sq T.card).symm
    omega
  have hLU2 : L.card ≤ U.card ^ 2 := by
    have hsub : L ⊆ (U ×ˢ U).image (fun pq : ℝ² × ℝ² => affineSpan ℝ {pq.1, pq.2}) := by
      intro l hl
      obtain ⟨⟨a, haU, b, hbU, -, rfl⟩, -⟩ := hL4 l hl
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_coe.mp haU, Finset.mem_coe.mp hbU⟩, rfl⟩
    calc L.card ≤ ((U ×ˢ U).image (fun pq : ℝ² × ℝ² => affineSpan ℝ {pq.1, pq.2})).card := Finset.card_le_card hsub
      _ ≤ (U ×ˢ U).card := Finset.card_image_le
      _ = U.card ^ 2 := by rw [Finset.card_product, sq]
  have hTU : T.card ≤ 2 * m * U.card := by
    have hsq : T.card ^ 2 ≤ (2 * m * U.card) ^ 2 := by
      calc T.card ^ 2 ≤ 2 * m * L.card := hTL
        _ ≤ 2 * m * U.card ^ 2 := Nat.mul_le_mul_left (2 * m) hLU2
        _ ≤ (2 * m) ^ 2 * U.card ^ 2 := by
          apply Nat.mul_le_mul_right
          rw [sq]
          exact Nat.le_mul_of_pos_left _ (by omega)
        _ = (2 * m * U.card) ^ 2 := by ring
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq
  exact ⟨U, L, hUT, hLA, hTU, hTL, hL4, hdeg⟩
