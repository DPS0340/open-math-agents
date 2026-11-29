import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R2_H3_R2

-- Credit: @DPS0340

namespace OMA.Proof_Erdos101_Gem9

open EuclideanGeometry Finset
open scoped BigOperators Classical

theorem solution_aux : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R2_H3_R2.H1 := by
  intro η hη
  refine ⟨η ^ 2 / 4, by positivity, ⌈2 / η ^ 2⌉₊ + 1, ?_⟩
  intro n X Y E hN hX hY hEsub hEcard
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
  have h2_le : (2 : ℝ) ≤ η ^ 2 * (n : ℝ) := by
    have h1 : (2 / η ^ 2 : ℝ) ≤ (n : ℝ) := by
      have hceil : (2 / η ^ 2 : ℝ) ≤ (⌈2 / η ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have hle : (⌈2 / η ^ 2⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show ⌈2 / η ^ 2⌉₊ ≤ n by omega)
      exact hceil.trans hle
    have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg η)
    have hne : η ^ 2 ≠ 0 := by positivity
    rw [mul_div_cancel₀ 2 hne] at hmul
    exact hmul
  let deg : ℝ² → ℕ := fun t => (X.filter (fun x => (x, t) ∈ E)).card
  have hsum_deg : ∑ t ∈ Y, deg t = E.card := by
    have h1 : ∑ t ∈ Y, deg t = ∑ t ∈ Y, ∑ x ∈ X, if (x, t) ∈ E then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      simp [deg]
    have hprod_sum : (∑ p ∈ X ×ˢ Y, if p ∈ E then 1 else 0) =
        ∑ x ∈ X, ∑ t ∈ Y, if (x, t) ∈ E then 1 else 0 := by
      rw [Finset.sum_product]
    rw [h1, Finset.sum_comm, ← hprod_sum]
    have h2 : (∑ p ∈ X ×ˢ Y, if p ∈ E then 1 else 0) = ((X ×ˢ Y).filter (fun p => p ∈ E)).card := by
      rw [Finset.card_filter]
    rw [h2]
    congr 1
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hEsub h, h⟩⟩
  have hE_le_sq : (E.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 : E.card ≤ X.card * Y.card := by
      simpa [Finset.card_product] using Finset.card_le_card hEsub
    have h2 : X.card * Y.card ≤ n * n := Nat.mul_le_mul hX hY
    have h3 : (E.card : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast (h1.trans h2)
    simpa [sq] using h3
  have hCS : (E.card : ℝ) ^ 2 ≤ (n : ℝ) * ∑ t ∈ Y, (deg t : ℝ) ^ 2 := by
    have h0 : (∑ t ∈ Y, (deg t : ℝ)) ^ 2 ≤ (Y.card : ℝ) * ∑ t ∈ Y, (deg t : ℝ) ^ 2 := by
      have hnn : (0 : ℝ) ≤ ∑ a ∈ Y, ∑ b ∈ Y, ((deg a : ℝ) - (deg b : ℝ)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ a ∈ Y, ∑ b ∈ Y, ((deg a : ℝ) - (deg b : ℝ)) ^ 2 =
          2 * ((Y.card : ℝ) * ∑ t ∈ Y, (deg t : ℝ) ^ 2 - (∑ t ∈ Y, (deg t : ℝ)) ^ 2) := by
        have hterm : ∀ a b : ℝ², ((deg a : ℝ) - (deg b : ℝ)) ^ 2 =
            (deg a : ℝ) ^ 2 - 2 * ((deg a : ℝ) * (deg b : ℝ)) + (deg b : ℝ) ^ 2 := fun a b => by ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      linarith
    have hEeq : (∑ t ∈ Y, (deg t : ℝ)) = (E.card : ℝ) := by exact_mod_cast hsum_deg
    rw [hEeq] at h0
    have hYn : (Y.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hY
    have hsum_nn : 0 ≤ ∑ t ∈ Y, (deg t : ℝ) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    exact h0.trans (mul_le_mul_of_nonneg_right hYn hsum_nn)
  have hsum_sq_lb : η ^ 2 * (n : ℝ) ^ 3 ≤ ∑ t ∈ Y, (deg t : ℝ) ^ 2 := by
    have hsq : η ^ 2 * (n : ℝ) ^ 4 ≤ (E.card : ℝ) ^ 2 := by
      have hnn : 0 ≤ η * (n : ℝ) ^ 2 := by positivity
      have hmul := mul_le_mul hEcard hEcard hnn (by positivity)
      linarith
    have hle : η ^ 2 * (n : ℝ) ^ 4 ≤ (n : ℝ) * ∑ t ∈ Y, (deg t : ℝ) ^ 2 := hsq.trans hCS
    nlinarith
  let common : ℝ² × ℝ² → ℕ := fun c => (Y.filter (fun t => (c.1, t) ∈ E ∧ (c.2, t) ∈ E)).card
  let P := (X ×ˢ X).filter (fun c => c.1 ≠ c.2)
  have hS_eq : (∑ c ∈ P, (common c : ℝ)) = (∑ t ∈ Y, (deg t : ℝ) ^ 2) - (E.card : ℝ) := by
    have hnat : ∑ c ∈ P, common c + E.card = ∑ t ∈ Y, (deg t) ^ 2 := by
      have hL : ∑ c ∈ P, common c =
          ∑ t ∈ Y, ((X ×ˢ X).filter (fun c => c.1 ≠ c.2 ∧ (c.1, t) ∈ E ∧ (c.2, t) ∈ E)).card := by
        have h1 : ∀ c ∈ P, common c = ∑ t ∈ Y, if (c.1, t) ∈ E ∧ (c.2, t) ∈ E then 1 else 0 := by
          intro c _; simp [common]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        simp only [P, Finset.sum_filter]
        rw [Finset.card_filter]
        apply Finset.sum_congr rfl
        intro c _
        by_cases hne : c.1 ≠ c.2 <;> simp [hne]
      rw [hL, ← hsum_deg, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t _
      let Ft := X.filter (fun x => (x, t) ∈ E)
      have hFt_card : Ft.card = deg t := rfl
      have hdisj : Disjoint
          ((X ×ˢ X).filter (fun c => c.1 ≠ c.2 ∧ (c.1, t) ∈ E ∧ (c.2, t) ∈ E))
          (Ft.image (fun x => (x, x))) := by
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        rcases Finset.mem_image.mp hc2 with ⟨x, _, rfl⟩
        exact (Finset.mem_filter.mp hc1).2.1 rfl
      have hunion :
          ((X ×ˢ X).filter (fun c => c.1 ≠ c.2 ∧ (c.1, t) ∈ E ∧ (c.2, t) ∈ E)) ∪
            (Ft.image (fun x => (x, x))) = Ft ×ˢ Ft := by
        ext ⟨x, y⟩
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
          Prod.mk.injEq, Ft]
        constructor
        · rintro (⟨⟨hx, hy⟩, _, hxt, hyt⟩ | ⟨z, ⟨hz, hzt⟩, rfl, rfl⟩)
          · exact ⟨⟨hx, hxt⟩, ⟨hy, hyt⟩⟩
          · exact ⟨⟨hz, hzt⟩, ⟨hz, hzt⟩⟩
        · rintro ⟨⟨hx, hxt⟩, ⟨hy, hyt⟩⟩
          by_cases hxy : x = y
          · subst hxy
            exact Or.inr ⟨x, ⟨hx, hxt⟩, rfl, rfl⟩
          · exact Or.inl ⟨⟨hx, hy⟩, hxy, hxt, hyt⟩
      have hdiag : (Ft.image (fun x => (x, x))).card = deg t := by
        rw [Finset.card_image_of_injective Ft (fun _ _ h => (Prod.mk.inj h).1)]
      have hprod : (Ft ×ˢ Ft).card = (deg t) ^ 2 := by
        rw [Finset.card_product, sq]
      rw [← hprod, ← hunion, Finset.card_union_of_disjoint hdisj, hdiag]
    have hreal : (∑ c ∈ P, (common c : ℝ)) + (E.card : ℝ) = ∑ t ∈ Y, (deg t : ℝ) ^ 2 := by
      exact_mod_cast hnat
    linarith
  have hS_lb : (η ^ 2 / 2) * (n : ℝ) ^ 3 ≤ ∑ c ∈ P, (common c : ℝ) := by
    have hE_half : (E.card : ℝ) ≤ (η ^ 2 / 2) * (n : ℝ) ^ 3 := by
      have hmul : (n : ℝ) ^ 2 ≤ (η ^ 2 / 2) * (n : ℝ) ^ 3 := by nlinarith
      exact hE_le_sq.trans hmul
    linarith
  let κ : ℝ := η ^ 2 / 4
  let G := (X ×ˢ X).filter (fun c => c.1 ≠ c.2 ∧ κ * (n : ℝ) ≤ (common c : ℝ))
  let B := (X ×ˢ X).filter (fun c => c.1 ≠ c.2 ∧ ¬ κ * (n : ℝ) ≤ (common c : ℝ))
  have hP_eq : P = G ∪ B := by
    ext c
    simp only [P, G, B, Finset.mem_union, Finset.mem_filter]
    tauto
  have hGB_disj : Disjoint G B := by
    rw [Finset.disjoint_left]
    intro c hcG hcB
    exact (Finset.mem_filter.mp hcB).2.2 (Finset.mem_filter.mp hcG).2.2
  have hsum_split : ∑ c ∈ P, (common c : ℝ) = (∑ c ∈ G, (common c : ℝ)) + ∑ c ∈ B, (common c : ℝ) := by
    rw [hP_eq, Finset.sum_union hGB_disj]
  have hG_ub : ∑ c ∈ G, (common c : ℝ) ≤ (G.card : ℝ) * (n : ℝ) := by
    calc ∑ c ∈ G, (common c : ℝ)
        ≤ ∑ _c ∈ G, (n : ℝ) := Finset.sum_le_sum fun c _ => by
            have hle : common c ≤ n := (Finset.card_filter_le _ _).trans hY
            exact_mod_cast hle
      _ = (G.card : ℝ) * (n : ℝ) := by simp
  have hB_ub : ∑ c ∈ B, (common c : ℝ) ≤ κ * (n : ℝ) ^ 3 := by
    have hB_card : (B.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h1 : B.card ≤ (X ×ˢ X).card := Finset.card_filter_le _ _
      have h2 : (X ×ˢ X).card = X.card * X.card := Finset.card_product X X
      have h3 : X.card * X.card ≤ n * n := Nat.mul_le_mul hX hX
      have h4 : (B.card : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast (h1.trans (h2.le.trans h3))
      simpa [sq] using h4
    have hsumB : ∑ c ∈ B, (common c : ℝ) ≤ (B.card : ℝ) * (κ * (n : ℝ)) := by
      calc ∑ c ∈ B, (common c : ℝ)
          ≤ ∑ _c ∈ B, (κ * (n : ℝ)) := Finset.sum_le_sum fun c hc =>
              le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hc).2.2)
        _ = (B.card : ℝ) * (κ * (n : ℝ)) := by simp
    have hκn_nn : 0 ≤ κ * (n : ℝ) := by positivity
    calc ∑ c ∈ B, (common c : ℝ)
        ≤ (B.card : ℝ) * (κ * (n : ℝ)) := hsumB
      _ ≤ (n : ℝ) ^ 2 * (κ * (n : ℝ)) := mul_le_mul_of_nonneg_right hB_card hκn_nn
      _ = κ * (n : ℝ) ^ 3 := by ring
  have hfinal : κ * (n : ℝ) ^ 3 ≤ (G.card : ℝ) * (n : ℝ) := by
    dsimp only [κ] at hB_ub ⊢
    linarith
  have hgoal : κ * (n : ℝ) ^ 2 ≤ (G.card : ℝ) := by
    nlinarith
  simpa only [κ, G, common] using hgoal

end OMA.Proof_Erdos101_Gem9

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R2_H3_R2.H1 :=
  OMA.Proof_Erdos101_Gem9.solution_aux
