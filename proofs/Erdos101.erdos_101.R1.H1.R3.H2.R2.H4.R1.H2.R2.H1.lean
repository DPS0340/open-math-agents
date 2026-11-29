import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H2_R2

/-!
# Proof of Erdos101.erdos_101.R1.H1.R3.H2.R2.H4.R1.H2.R2.H1

Minimum-degree induced subgraph extraction on symmetric off-diagonal directed pairs:
Let `E' U := E.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U)`. Among all subsets `U ⊆ V` satisfying
`|E| - |E' U| ≤ (δ / 2) * n * (|V| - |U|)` (which includes `U = V` since `E ⊆ V.offDiag`),
pick `U` of minimum cardinality.
1. `|E' U| ≥ |E| - (δ / 2) * n * |V| ≥ δ * n^2 - (δ / 2) * n^2 = (δ / 2) * n^2`.
2. If some `v ∈ U` had out-degree `< (δ / 4) * n` in `E' U`, then by symmetry of `E`,
   removing `v` deletes at most `2 * deg(v) < (δ / 2) * n` directed edges from `E' U`, so
   `U.erase v` still satisfies the potential inequality with strictly smaller cardinality,
   contradicting minimality of `U`.
-/

namespace OMA.Proof_Erdos101_Up94110_H1

open EuclideanGeometry Finset
open scoped Classical BigOperators

theorem solution_aux :
    OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H2_R2.H1 := by
  intro δ hδ n V E hVn hEoff hsym hEcard
  let ind (U : Finset ℝ²) : Finset (ℝ² × ℝ²) := E.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U)
  have hind_V : ind V = E := by
    ext ⟨a, b⟩
    simp only [ind, Finset.mem_filter, and_iff_left_iff_imp]
    intro hmem
    have hoff := Finset.mem_offDiag.mp (hEoff hmem)
    exact ⟨hoff.1, hoff.2.1⟩
  let GoodSub : Finset (Finset ℝ²) :=
    V.powerset.filter fun U =>
      (E.card : ℝ) - ((ind U).card : ℝ) ≤ (δ / 2) * (n : ℝ) * ((V.card : ℝ) - (U.card : ℝ))
  have hV_good : V ∈ GoodSub := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl V), ?_⟩
    rw [hind_V]; simp
  obtain ⟨U, hU_good, hU_min⟩ := Finset.exists_min_image GoodSub Finset.card ⟨V, hV_good⟩
  rcases Finset.mem_filter.mp hU_good with ⟨hU_pow, hU_pot⟩
  have hUV : U ⊆ V := Finset.mem_powerset.mp hU_pow
  have hE'_lb : (δ / 2) * (n : ℝ) ^ 2 ≤ ((ind U).card : ℝ) := by
    have hVnR : (V.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hVn
    have hUnn : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg _
    have hpot_ub : (δ / 2) * (n : ℝ) * ((V.card : ℝ) - (U.card : ℝ)) ≤ (δ / 2) * (n : ℝ) ^ 2 := by
      have h1 : (V.card : ℝ) - (U.card : ℝ) ≤ (n : ℝ) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (δ / 2) * (n : ℝ))
      linarith
    linarith
  refine ⟨U, hUV, hE'_lb, ?_⟩
  intro v hvU
  by_contra hlt_deg
  push Not at hlt_deg
  let U' := U.erase v
  have hU'_sub : U' ⊆ U := Finset.erase_subset v U
  have hind_sub : ind U' ⊆ ind U := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heE, h1, h2⟩
    exact Finset.mem_filter.mpr ⟨heE, hU'_sub h1, hU'_sub h2⟩
  have hdiff_sub : ind U \ ind U' ⊆
      (ind U).filter (fun e => e.1 = v) ∪ (ind U).filter (fun e => e.2 = v) := by
    intro e he
    rcases Finset.mem_sdiff.mp he with ⟨heU, heNot⟩
    rcases Finset.mem_filter.mp heU with ⟨heE, h1, h2⟩
    by_cases hv1 : e.1 = v
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heU, hv1⟩)
    · by_cases hv2 : e.2 = v
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heU, hv2⟩)
      · exfalso
        exact heNot (Finset.mem_filter.mpr ⟨heE, Finset.mem_erase.mpr ⟨hv1, h1⟩, Finset.mem_erase.mpr ⟨hv2, h2⟩⟩)
  have hsym_card : ((ind U).filter (fun e => e.2 = v)).card = ((ind U).filter (fun e => e.1 = v)).card := by
    refine Finset.card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
    · intro ⟨a, b⟩ he
      rcases Finset.mem_filter.mp he with ⟨heU, hb⟩
      rcases Finset.mem_filter.mp heU with ⟨heE, haU, hbU⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hsym a b heE, hbU, haU⟩, hb⟩
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
    · intro ⟨a, b⟩ he
      rcases Finset.mem_filter.mp he with ⟨heU, ha⟩
      rcases Finset.mem_filter.mp heU with ⟨heE, haU, hbU⟩
      exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hsym a b heE, hbU, haU⟩, ha⟩, rfl⟩
  have hdrop_nat : (ind U).card - (ind U').card ≤ 2 * ((ind U).filter (fun e => e.1 = v)).card := by
    rw [← Finset.card_sdiff_of_subset hind_sub]
    calc (ind U \ ind U').card
        ≤ ((ind U).filter (fun e => e.1 = v) ∪ (ind U).filter (fun e => e.2 = v)).card :=
            Finset.card_le_card hdiff_sub
      _ ≤ ((ind U).filter (fun e => e.1 = v)).card + ((ind U).filter (fun e => e.2 = v)).card :=
            Finset.card_union_le _ _
      _ = 2 * ((ind U).filter (fun e => e.1 = v)).card := by rw [hsym_card]; ring
  have hind_le : (ind U').card ≤ (ind U).card := Finset.card_le_card hind_sub
  have hdrop_real : ((ind U).card : ℝ) - ((ind U').card : ℝ) ≤
      2 * (((ind U).filter (fun e => e.1 = v)).card : ℝ) := by
    have h1 : (ind U).card ≤ (ind U').card + 2 * ((ind U).filter (fun e => e.1 = v)).card := by omega
    have h1R : ((ind U).card : ℝ) ≤ ((ind U').card : ℝ) + 2 * (((ind U).filter (fun e => e.1 = v)).card : ℝ) := by
      exact_mod_cast h1
    linarith
  have hU'_card : U'.card + 1 = U.card := by
    have hpos : 0 < U.card := Finset.card_pos.mpr ⟨v, hvU⟩
    dsimp only [U']
    rw [Finset.card_erase_of_mem hvU]
    omega
  have hU'_cardR : (U'.card : ℝ) + 1 = (U.card : ℝ) := by exact_mod_cast hU'_card
  have hU'_good : U' ∈ GoodSub := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hU'_sub.trans hUV), ?_⟩
    have hstep : (δ / 2) * (n : ℝ) * ((V.card : ℝ) - (U'.card : ℝ)) =
        (δ / 2) * (n : ℝ) * ((V.card : ℝ) - (U.card : ℝ)) + (δ / 2) * (n : ℝ) := by
      rw [← hU'_cardR]; ring
    linarith
  have hmin := hU_min U' hU'_good
  omega

end OMA.Proof_Erdos101_Up94110_H1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H2_R2.H1 :=
  OMA.Proof_Erdos101_Up94110_H1.solution_aux
