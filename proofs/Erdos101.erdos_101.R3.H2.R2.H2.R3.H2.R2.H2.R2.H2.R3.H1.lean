import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R2_H2_R3
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R2.H2.R2.H2.R3.H1

Credit: @DPS0340
-/

namespace W50P_Erdos101_R3H2R2H2R3H2R2H2R2H2R3H1

open EuclideanGeometry
open scoped BigOperators Classical

theorem sol : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R2_H2_R3.H1 := by
  classical
  intro S A hA
  have hL_card : ∀ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4 := by
    intro L hL
    have hnc : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := (hA L hL).2
    have hset : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext x; simp [and_comm]
    rw [← Set.ncard_coe_finset, hset, hnc]
  let good : (S → Fin 4) → AffineSubspace ℝ ℝ² → Prop :=
    fun c L => ∀ i : Fin 4, ∃ p : S, c p = i ∧ (p : ℝ²) ∈ L
  have hcount_L : ∀ L ∈ A,
      32 * ((Finset.univ : Finset (S → Fin 4)).filter (fun c => good c L)).card =
        3 * Fintype.card (S → Fin 4) := by
    intro L hL
    let SL : Finset S := Finset.univ.filter (fun p : S => (p : ℝ²) ∈ L)
    have hSL_card : SL.card = 4 := by
      have hbi : SL.card = (S.filter (fun p => p ∈ L)).card := by
        refine Finset.card_bij (fun p _ => (p : ℝ²)) ?_ ?_ ?_
        · intro p hp
          exact Finset.mem_filter.mpr ⟨p.2, (Finset.mem_filter.mp hp).2⟩
        · intro p₁ _ p₂ _ h; exact Subtype.ext h
        · intro x hx
          have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
          have hxL : x ∈ L := (Finset.mem_filter.mp hx).2
          exact ⟨⟨x, hxS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxL⟩, rfl⟩
      rw [hbi, hL_card L hL]
    let eL : Fin 4 ≃ SL := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSL_card])).symm
    let Φ : (S → Fin 4) ≃ (Fin 4 → Fin 4) × ({p : S // p ∉ SL} → Fin 4) :=
      { toFun := fun c => (fun j => c (eL j).1, fun q => c q.1)
        invFun := fun fg p => if h : p ∈ SL then fg.1 (eL.symm ⟨p, h⟩) else fg.2 ⟨p, h⟩
        left_inv := fun c => by
          funext p
          by_cases h : p ∈ SL
          · simp [h, eL.apply_symm_apply]
          · simp [h]
        right_inv := fun ⟨f, g⟩ => by
          ext j
          · simp [(eL j).2, eL.symm_apply_apply]
          · simp [j.2] }
    let R4 : Finset (Fin 4 → Fin 4) :=
      Finset.univ.filter (fun f : Fin 4 → Fin 4 => ∀ i : Fin 4, ∃ j : Fin 4, f j = i)
    have hR4 : R4.card = 24 := by decide
    have hF4 : Fintype.card (Fin 4 → Fin 4) = 256 := by simp [Fintype.card_fun, Fintype.card_fin]
    have hbij : ((Finset.univ : Finset (S → Fin 4)).filter (fun c => good c L)).card =
        (R4 ×ˢ (Finset.univ : Finset ({p : S // p ∉ SL} → Fin 4))).card := by
      refine Finset.card_bij (fun c _ => Φ c) ?_ ?_ ?_
      · intro c hc
        have hgc : good c L := (Finset.mem_filter.mp hc).2
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩, Finset.mem_univ _⟩
        obtain ⟨p, hcp, hpL⟩ := hgc i
        have hpSL : p ∈ SL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpL⟩
        refine ⟨eL.symm ⟨p, hpSL⟩, ?_⟩
        simpa [Φ, eL.apply_symm_apply] using hcp
      · intro c₁ _ c₂ _ h; exact Φ.injective h
      · intro fg hfg
        have hf : ∀ i : Fin 4, ∃ j : Fin 4, fg.1 j = i :=
          (Finset.mem_filter.mp (Finset.mem_product.mp hfg).1).2
        refine ⟨Φ.symm fg, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩, Φ.apply_symm_apply fg⟩
        obtain ⟨j, hj⟩ := hf i
        refine ⟨(eL j).1, ?_, (Finset.mem_filter.mp (eL j).2).2⟩
        simpa [Φ, (eL j).2, eL.symm_apply_apply] using hj
    have hcard_tot : Fintype.card (S → Fin 4) = 256 * Fintype.card ({p : S // p ∉ SL} → Fin 4) := by
      rw [Fintype.card_congr Φ, Fintype.card_prod, hF4]
    rw [hbij, Finset.card_product, hR4, Finset.card_univ, hcard_tot]
    ring
  have hsum : 3 * A.card * Fintype.card (S → Fin 4) =
      32 * ∑ c : S → Fin 4, (A.filter (fun L => good c L)).card := by
    calc 3 * A.card * Fintype.card (S → Fin 4)
        = ∑ _L ∈ A, (3 * Fintype.card (S → Fin 4)) := by simp; ring
      _ = ∑ L ∈ A, 32 * ((Finset.univ : Finset (S → Fin 4)).filter (fun c => good c L)).card :=
          Finset.sum_congr rfl fun L hL => (hcount_L L hL).symm
      _ = 32 * ∑ L ∈ A, ((Finset.univ : Finset (S → Fin 4)).filter (fun c => good c L)).card :=
          (Finset.mul_sum _ _ _).symm
      _ = 32 * ∑ c : S → Fin 4, (A.filter (fun L => good c L)).card := by
          congr 1
          simp_rw [Finset.card_filter]
          exact Finset.sum_comm
  have hne : (Finset.univ : Finset (S → Fin 4)).Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  obtain ⟨c₀, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun c : S → Fin 4 => (A.filter (fun L => good c L)).card) hne
  have hle_sum : ∑ c : S → Fin 4, (A.filter (fun L => good c L)).card ≤
      Fintype.card (S → Fin 4) * (A.filter (fun L => good c₀ L)).card := by
    calc ∑ c : S → Fin 4, (A.filter (fun L => good c L)).card
        ≤ ∑ _c : S → Fin 4, (A.filter (fun L => good c₀ L)).card :=
          Finset.sum_le_sum fun c _ => hmax c (Finset.mem_univ c)
      _ = Fintype.card (S → Fin 4) * (A.filter (fun L => good c₀ L)).card := by simp
  have hpos : 0 < Fintype.card (S → Fin 4) := Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩
  have hbound : 3 * A.card ≤ 32 * (A.filter (fun L => good c₀ L)).card := by
    have hmul : (3 * A.card) * Fintype.card (S → Fin 4) ≤
        (32 * (A.filter (fun L => good c₀ L)).card) * Fintype.card (S → Fin 4) := by
      calc (3 * A.card) * Fintype.card (S → Fin 4)
          = 32 * ∑ c : S → Fin 4, (A.filter (fun L => good c L)).card := hsum
        _ ≤ 32 * (Fintype.card (S → Fin 4) * (A.filter (fun L => good c₀ L)).card) :=
            Nat.mul_le_mul_left 32 hle_sum
        _ = (32 * (A.filter (fun L => good c₀ L)).card) * Fintype.card (S → Fin 4) := by ring
    exact Nat.le_of_mul_le_mul_right hmul hpos
  let P : Fin 4 → Finset ℝ² := fun i => S.filter (fun p => ∃ h : p ∈ S, c₀ ⟨p, h⟩ = i)
  refine ⟨P, fun i => Finset.filter_subset _ S, ?_, ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    obtain ⟨_, h₁, hc₁⟩ := Finset.mem_filter.mp hpi
    obtain ⟨_, _, hc₂⟩ := Finset.mem_filter.mp hpj
    exact hij (hc₁.symm.trans hc₂)
  · convert hbound using 3
    ext L
    simp only [Finset.mem_filter, good, P]
    constructor
    · rintro ⟨hLA, h⟩
      refine ⟨hLA, fun i => ?_⟩
      obtain ⟨p, ⟨hpS, _, hcp⟩, hpL⟩ := h i
      exact ⟨⟨p, hpS⟩, hcp, hpL⟩
    · rintro ⟨hLA, h⟩
      refine ⟨hLA, fun i => ?_⟩
      obtain ⟨p, hcp, hpL⟩ := h i
      exact ⟨p.1, ⟨p.2, p.2, hcp⟩, hpL⟩

end W50P_Erdos101_R3H2R2H2R3H2R2H2R2H2R3H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R2_H2_R3.H1 :=
  W50P_Erdos101_R3H2R2H2R3H2R2H2R2H2R3H1.sol
