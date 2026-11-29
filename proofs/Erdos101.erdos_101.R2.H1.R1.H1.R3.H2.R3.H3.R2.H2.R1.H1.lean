import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R2_H2_R1
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R3.H3.R2.H2.R1.H1

Credit: @DPS0340
-/

namespace W42P_Erdos101_R2H1R1H1R3H2R3H3R2H2R1H1

open EuclideanGeometry
open scoped Classical

private lemma peel_sym_pairs (η : ℝ) (n : ℕ) (V : Finset ℝ²) (E : Finset (ℝ² × ℝ²))
    (hsym : ∀ p q, (p, q) ∈ E → (q, p) ∈ E) :
    ∀ m : ℕ, ∀ U : Finset ℝ²,
      U.card = m → U ⊆ V →
      (E.card : ℝ) ≤ ((E.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U)).card : ℝ) +
        (η / 2) * (n : ℝ) * ((V \ U).card : ℝ) →
      ∃ U' ⊆ V,
        (E.card : ℝ) ≤ ((E.filter (fun e => e.1 ∈ U' ∧ e.2 ∈ U')).card : ℝ) +
          (η / 2) * (n : ℝ) * ((V \ U').card : ℝ) ∧
        ∀ v ∈ U', (η / 4) * (n : ℝ) ≤
          (((E.filter (fun e => e.1 ∈ U' ∧ e.2 ∈ U')).filter (fun e => e.1 = v)).card : ℝ)
  | 0, U, hm, hUV, hpot => by
    refine ⟨U, hUV, hpot, fun v hv => ?_⟩
    exact absurd (Finset.card_pos.mpr ⟨v, hv⟩) (by omega)
  | m + 1, U, hm, hUV, hpot => by
    classical
    let E' := E.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U)
    by_cases hgood : ∀ v ∈ U, (η / 4) * (n : ℝ) ≤ ((E'.filter (fun e => e.1 = v)).card : ℝ)
    · exact ⟨U, hUV, hpot, hgood⟩
    · push Not at hgood
      obtain ⟨v₀, hv₀, hdeg⟩ := hgood
      let U₁ := U.erase v₀
      let E₁ := E.filter (fun e => e.1 ∈ U₁ ∧ e.2 ∈ U₁)
      have hm₁ : U₁.card = m := by rw [Finset.card_erase_of_mem hv₀, hm]; omega
      have hU₁V : U₁ ⊆ V := (Finset.erase_subset _ _).trans hUV
      have hE₁sub : E₁ ⊆ E' := by
        intro e he
        obtain ⟨heE, h1, h2⟩ := Finset.mem_filter.mp he
        exact Finset.mem_filter.mpr ⟨heE, (Finset.mem_erase.mp h1).2, (Finset.mem_erase.mp h2).2⟩
      have hsdiff_sub : E' \ E₁ ⊆ E'.filter (fun e => e.1 = v₀) ∪ E'.filter (fun e => e.2 = v₀) := by
        intro e he
        obtain ⟨he', hnot⟩ := Finset.mem_sdiff.mp he
        obtain ⟨heE, h1, h2⟩ := Finset.mem_filter.mp he'
        by_cases h1v : e.1 = v₀
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he', h1v⟩)
        · by_cases h2v : e.2 = v₀
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he', h2v⟩)
          · exact absurd (Finset.mem_filter.mpr ⟨heE, Finset.mem_erase.mpr ⟨h1v, h1⟩, Finset.mem_erase.mpr ⟨h2v, h2⟩⟩) hnot
      have hswap_eq : (E'.filter (fun e => e.2 = v₀)).card = (E'.filter (fun e => e.1 = v₀)).card := by
        refine Finset.card_bij (fun e _ => e.swap) ?_ ?_ ?_
        · intro e he
          obtain ⟨he', h2⟩ := Finset.mem_filter.mp he
          obtain ⟨heE, h1U, h2U⟩ := Finset.mem_filter.mp he'
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hsym e.1 e.2 heE, h2U, h1U⟩, h2⟩
        · intro _ _ _ _ h; exact Prod.swap_injective h
        · intro e he
          obtain ⟨he', h1⟩ := Finset.mem_filter.mp he
          obtain ⟨heE, h1U, h2U⟩ := Finset.mem_filter.mp he'
          exact ⟨e.swap, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hsym e.1 e.2 heE, h2U, h1U⟩, h1⟩, Prod.swap_swap e⟩
      have hloss_nat : E'.card ≤ E₁.card + 2 * (E'.filter (fun e => e.1 = v₀)).card := by
        have hpart := Finset.card_sdiff_add_card_eq_card hE₁sub
        have hle := (Finset.card_le_card hsdiff_sub).trans (Finset.card_union_le _ _)
        omega
      have hloss_r : (E'.card : ℝ) ≤ (E₁.card : ℝ) + 2 * ((E'.filter (fun e => e.1 = v₀)).card : ℝ) := by
        exact_mod_cast hloss_nat
      have hsdiff_V : ((V \ U₁).card : ℝ) = ((V \ U).card : ℝ) + 1 := by
        have heq : V \ U₁ = insert v₀ (V \ U) := by
          ext x
          simp only [U₁, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
          have hv₀V : v₀ ∈ V := hUV hv₀
          constructor
          · rintro ⟨hxV, hnot⟩
            by_cases hxv : x = v₀
            · exact Or.inl hxv
            · exact Or.inr ⟨hxV, fun hxU => hnot ⟨hxv, hxU⟩⟩
          · rintro (rfl | ⟨hxV, hxnot⟩)
            · exact ⟨hv₀V, fun h => h.1 rfl⟩
            · exact ⟨hxV, fun h => hxnot h.2⟩
        have hv₀_not : v₀ ∉ V \ U := fun h => (Finset.mem_sdiff.mp h).2 hv₀
        rw [heq, Finset.card_insert_of_notMem hv₀_not, Nat.cast_add, Nat.cast_one]
      have hpot₁ : (E.card : ℝ) ≤ (E₁.card : ℝ) + (η / 2) * (n : ℝ) * ((V \ U₁).card : ℝ) := by
        rw [hsdiff_V]; linarith
      exact peel_sym_pairs η n V E hsym m U₁ hm₁ hU₁V hpot₁

theorem sol : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R2_H2_R1.H1 := by
  intro η hη n V E hVn hEsub hsym hEcard
  have hEeq : E.filter (fun e => e.1 ∈ V ∧ e.2 ∈ V) = E := by
    ext e
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro he
    have := Finset.mem_offDiag.mp (hEsub he)
    exact ⟨this.1, this.2.1⟩
  obtain ⟨U, hUV, hpot, hdeg⟩ :=
    peel_sym_pairs η n V E hsym V.card V rfl Finset.Subset.rfl (by rw [hEeq]; simp)
  have hsdiff_le : ((V \ U).card : ℝ) ≤ (n : ℝ) :=
    Nat.cast_le.mpr ((Finset.card_le_card Finset.sdiff_subset).trans hVn)
  have hmul : (η / 2) * (n : ℝ) * ((V \ U).card : ℝ) ≤ (η / 2) * (n : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsdiff_le (by positivity : (0 : ℝ) ≤ (η / 2) * (n : ℝ))
    linarith [show (η / 2) * (n : ℝ) * (n : ℝ) = (η / 2) * (n : ℝ) ^ 2 by ring]
  exact ⟨U, hUV, by linarith, hdeg⟩

end W42P_Erdos101_R2H1R1H1R3H2R3H3R2H2R1H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R2_H2_R1.H1 :=
  W42P_Erdos101_R2H1R1H1R3H2R3H3R2H2R1H1.sol
