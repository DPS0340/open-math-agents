import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R2_H2_R1_H1_R1
import Mathlib

/-!
Proof of `Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R2.H2.R2.H2.R1.H1.R1.H1`:
Order-type dichotomy (`0 < a < 1, 0 < b < 1` vs `1 < a, b < 0`, since `b e : ℝˣ` implies `a e ≠ 1`)
followed by simultaneous three-coordinate minimum-degree core peeling.
-/

namespace OMA.Proof_Erdos101_Up83093_H1

open Finset EuclideanGeometry
open scoped BigOperators Classical

private lemma tri_min_deg_peel {S : Finset ℝ²} (T : Finset (S × S × S)) (c : ℝ) (hc : 0 ≤ c) :
    ∃ T₁ ⊆ T,
      (T.card : ℝ) - 3 * c * (S.card : ℝ) ^ 2 ≤ (T₁.card : ℝ) ∧
      ∀ e ∈ T₁,
        c * (S.card : ℝ) ≤ ((T₁.filter (fun e' => e'.1 = e.1)).card : ℝ) ∧
        c * (S.card : ℝ) ≤ ((T₁.filter (fun e' => e'.2.1 = e.2.1)).card : ℝ) ∧
        c * (S.card : ℝ) ≤ ((T₁.filter (fun e' => e'.2.2 = e.2.2)).card : ℝ) := by
  let D : ℝ := c * (S.card : ℝ)
  let V1 (U : Finset (S × S × S)) : Finset S := (U.image Prod.fst)
  let V2 (U : Finset (S × S × S)) : Finset S := (U.image (fun e => e.2.1))
  let V3 (U : Finset (S × S × S)) : Finset S := (U.image (fun e => e.2.2))
  let pot (U : Finset (S × S × S)) : ℕ := (V1 U).card + (V2 U).card + (V3 U).card
  have haux : ∀ k : ℕ, ∀ U : Finset (S × S × S), U ⊆ T → pot U ≤ k →
      ∃ T₁ ⊆ U,
        (U.card : ℝ) - (pot U - pot T₁ : ℕ) * D ≤ (T₁.card : ℝ) ∧
        ∀ e ∈ T₁,
          D ≤ ((T₁.filter (fun e' => e'.1 = e.1)).card : ℝ) ∧
          D ≤ ((T₁.filter (fun e' => e'.2.1 = e.2.1)).card : ℝ) ∧
          D ≤ ((T₁.filter (fun e' => e'.2.2 = e.2.2)).card : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro U _ hpot0
      refine ⟨U, Subset.refl _, by simp, fun e he => ?_⟩
      exfalso
      have h1 : 1 ≤ (V1 U).card := Finset.card_pos.mpr ⟨e.1, Finset.mem_image.mpr ⟨e, he, rfl⟩⟩
      dsimp only [pot] at hpot0
      omega
    | succ k ih =>
      intro U hUT hpot
      by_cases hgood : ∀ e ∈ U,
          D ≤ ((U.filter (fun e' => e'.1 = e.1)).card : ℝ) ∧
          D ≤ ((U.filter (fun e' => e'.2.1 = e.2.1)).card : ℝ) ∧
          D ≤ ((U.filter (fun e' => e'.2.2 = e.2.2)).card : ℝ)
      · exact ⟨U, Subset.refl _, by simp, hgood⟩
      · push Not at hgood
        obtain ⟨e₀, he₀U, hbad⟩ := hgood
        have hstep : ∃ U' ⊆ U, pot U' < pot U ∧ (U.card : ℝ) - D ≤ (U'.card : ℝ) := by
          by_cases h1 : ((U.filter (fun e' => e'.1 = e₀.1)).card : ℝ) < D
          · let U' := U.filter (fun e' => e'.1 ≠ e₀.1)
            refine ⟨U', filter_subset _ _, ?_, ?_⟩
            · have hsub1 : V1 U' ⊂ V1 U := by
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨Finset.image_subset_image (filter_subset _ _), fun heq => ?_⟩
                have hmem : e₀.1 ∈ V1 U' := heq ▸ Finset.mem_image.mpr ⟨e₀, he₀U, rfl⟩
                obtain ⟨e', he', heq'⟩ := Finset.mem_image.mp hmem
                exact (mem_filter.mp he').2 heq'
              have hsub2 : V2 U' ⊆ V2 U := Finset.image_subset_image (filter_subset _ _)
              have hsub3 : V3 U' ⊆ V3 U := Finset.image_subset_image (filter_subset _ _)
              have hc1 := Finset.card_lt_card hsub1
              have hc2 := Finset.card_le_card hsub2
              have hc3 := Finset.card_le_card hsub3
              dsimp only [pot]; omega
            · have hpart := Finset.card_filter_add_card_filter_not (s := U) (p := fun e' => e'.1 = e₀.1)
              have hR : ((U.filter (fun e' => e'.1 = e₀.1)).card : ℝ) + (U'.card : ℝ) = (U.card : ℝ) := by
                exact_mod_cast hpart
              linarith
          · push Not at h1
            by_cases h2 : ((U.filter (fun e' => e'.2.1 = e₀.2.1)).card : ℝ) < D
            · let U' := U.filter (fun e' => e'.2.1 ≠ e₀.2.1)
              refine ⟨U', filter_subset _ _, ?_, ?_⟩
              · have hsub1 : V1 U' ⊆ V1 U := Finset.image_subset_image (filter_subset _ _)
                have hsub2 : V2 U' ⊂ V2 U := by
                  rw [Finset.ssubset_iff_subset_ne]
                  refine ⟨Finset.image_subset_image (filter_subset _ _), fun heq => ?_⟩
                  have hmem : e₀.2.1 ∈ V2 U' := heq ▸ Finset.mem_image.mpr ⟨e₀, he₀U, rfl⟩
                  obtain ⟨e', he', heq'⟩ := Finset.mem_image.mp hmem
                  exact (mem_filter.mp he').2 heq'
                have hsub3 : V3 U' ⊆ V3 U := Finset.image_subset_image (filter_subset _ _)
                have hc1 := Finset.card_le_card hsub1
                have hc2 := Finset.card_lt_card hsub2
                have hc3 := Finset.card_le_card hsub3
                dsimp only [pot]; omega
              · have hpart := Finset.card_filter_add_card_filter_not (s := U) (p := fun e' => e'.2.1 = e₀.2.1)
                have hR : ((U.filter (fun e' => e'.2.1 = e₀.2.1)).card : ℝ) + (U'.card : ℝ) = (U.card : ℝ) := by
                  exact_mod_cast hpart
                linarith
            · push Not at h2
              have h3 : ((U.filter (fun e' => e'.2.2 = e₀.2.2)).card : ℝ) < D := hbad h1 h2
              let U' := U.filter (fun e' => e'.2.2 ≠ e₀.2.2)
              refine ⟨U', filter_subset _ _, ?_, ?_⟩
              · have hsub1 : V1 U' ⊆ V1 U := Finset.image_subset_image (filter_subset _ _)
                have hsub2 : V2 U' ⊆ V2 U := Finset.image_subset_image (filter_subset _ _)
                have hsub3 : V3 U' ⊂ V3 U := by
                  rw [Finset.ssubset_iff_subset_ne]
                  refine ⟨Finset.image_subset_image (filter_subset _ _), fun heq => ?_⟩
                  have hmem : e₀.2.2 ∈ V3 U' := heq ▸ Finset.mem_image.mpr ⟨e₀, he₀U, rfl⟩
                  obtain ⟨e', he', heq'⟩ := Finset.mem_image.mp hmem
                  exact (mem_filter.mp he').2 heq'
                have hc1 := Finset.card_le_card hsub1
                have hc2 := Finset.card_le_card hsub2
                have hc3 := Finset.card_lt_card hsub3
                dsimp only [pot]; omega
              · have hpart := Finset.card_filter_add_card_filter_not (s := U) (p := fun e' => e'.2.2 = e₀.2.2)
                have hR : ((U.filter (fun e' => e'.2.2 = e₀.2.2)).card : ℝ) + (U'.card : ℝ) = (U.card : ℝ) := by
                  exact_mod_cast hpart
                linarith
        obtain ⟨U', hU'U, hpot_lt, hcard_step⟩ := hstep
        obtain ⟨T₁, hT₁U', hcard_ih, hgood₁⟩ := ih U' (hU'U.trans hUT) (by omega)
        have hpot_T₁_le : pot T₁ ≤ pot U' := by
          have hc1 := Finset.card_le_card (Finset.image_subset_image (f := Prod.fst) hT₁U')
          have hc2 := Finset.card_le_card (Finset.image_subset_image (f := fun e : S × S × S => e.2.1) hT₁U')
          have hc3 := Finset.card_le_card (Finset.image_subset_image (f := fun e : S × S × S => e.2.2) hT₁U')
          dsimp only [pot, V1, V2, V3]; omega
        have hdiff_ge : (pot U' - pot T₁) + 1 ≤ pot U - pot T₁ := by omega
        have hdiff_R : ((pot U' - pot T₁ : ℕ) : ℝ) + 1 ≤ ((pot U - pot T₁ : ℕ) : ℝ) := by
          exact_mod_cast hdiff_ge
        have hD_nn : 0 ≤ D := by dsimp only [D]; positivity
        refine ⟨T₁, hT₁U'.trans hU'U, ?_, hgood₁⟩
        nlinarith
  obtain ⟨T₁, hT₁T, hcard, hgood⟩ := haux (pot T) T (Subset.refl _) (le_refl _)
  have hpot_le : pot T ≤ 3 * S.card := by
    have hcardS : Fintype.card S = S.card := Fintype.card_coe S
    have h1 : (V1 T).card ≤ S.card := by rw [← hcardS]; exact Finset.card_le_univ _
    have h2 : (V2 T).card ≤ S.card := by rw [← hcardS]; exact Finset.card_le_univ _
    have h3 : (V3 T).card ≤ S.card := by rw [← hcardS]; exact Finset.card_le_univ _
    dsimp only [pot]; omega
  have hdiff_le : ((pot T - pot T₁ : ℕ) : ℝ) ≤ 3 * (S.card : ℝ) := by
    have hnat : pot T - pot T₁ ≤ 3 * S.card := by omega
    exact_mod_cast hnat
  have hD_nn : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨T₁, hT₁T, ?_, hgood⟩
  have hmul : ((pot T - pot T₁ : ℕ) : ℝ) * D ≤ 3 * (S.card : ℝ) * D :=
    mul_le_mul_of_nonneg_right hdiff_le hD_nn
  dsimp only [D] at hmul hcard
  nlinarith

theorem solution_aux :
    OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R2_H2_R1_H1_R1.H1 := by
  intro S T₀ a b ρ₀ hρ₀ hcard hab
  let Tin := T₀.filter (fun e => (a e : ℝ) < 1)
  let Tout := T₀.filter (fun e => 1 < (a e : ℝ))
  have hcov : T₀ ⊆ Tin ∪ Tout := by
    intro e he
    have hb_ne : (b e : ℝ) ≠ 0 := (b e).ne_zero
    have hsum := (hab e he).2
    have ha_ne1 : (a e : ℝ) ≠ 1 := fun h => hb_ne (by linarith)
    simp only [mem_union, Tin, Tout, mem_filter]
    rcases lt_or_gt_of_ne ha_ne1 with hlt | hgt
    · exact Or.inl ⟨he, hlt⟩
    · exact Or.inr ⟨he, hgt⟩
  have hsum_card : (T₀.card : ℝ) ≤ (Tin.card : ℝ) + (Tout.card : ℝ) := by
    have hN : T₀.card ≤ Tin.card + Tout.card :=
      le_trans (card_le_card hcov) (card_union_le Tin Tout)
    exact_mod_cast hN
  by_cases hin : (ρ₀ / 2) * (S.card : ℝ) ^ 2 ≤ (Tin.card : ℝ)
  · obtain ⟨T₁, hT₁sub, hT₁card, hdeg⟩ := tri_min_deg_peel Tin (ρ₀ / 12) (by linarith)
    refine ⟨T₁, hT₁sub.trans (filter_subset _ _), by linarith, Or.inl ?_, hdeg⟩
    intro e he
    have heT : e ∈ T₀ := filter_subset _ _ (hT₁sub he)
    have ha_pos := (hab e heT).1
    have hsum := (hab e heT).2
    have ha_lt1 : (a e : ℝ) < 1 := (mem_filter.mp (hT₁sub he)).2
    exact ⟨ha_pos, ha_lt1, by linarith, by linarith⟩
  · have hout : (ρ₀ / 2) * (S.card : ℝ) ^ 2 ≤ (Tout.card : ℝ) := by linarith
    obtain ⟨T₁, hT₁sub, hT₁card, hdeg⟩ := tri_min_deg_peel Tout (ρ₀ / 12) (by linarith)
    refine ⟨T₁, hT₁sub.trans (filter_subset _ _), by linarith, Or.inr ?_, hdeg⟩
    intro e he
    have heT : e ∈ T₀ := filter_subset _ _ (hT₁sub he)
    have hsum := (hab e heT).2
    have ha_gt1 : 1 < (a e : ℝ) := (mem_filter.mp (hT₁sub he)).2
    exact ⟨ha_gt1, by linarith⟩

end OMA.Proof_Erdos101_Up83093_H1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R2_H2_R1_H1_R1.H1 :=
  OMA.Proof_Erdos101_Up83093_H1.solution_aux
