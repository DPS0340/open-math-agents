import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R3_H2_R1
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R1.H2.R3.H2.R1.H1

Credit: @DPS0340
-/

namespace W27P_Erdos101_R2H1R1H1R3H2R1H2R3H2R1H1

open EuclideanGeometry
open scoped BigOperators

private lemma exists_rainbow4 {α : Type*} [Fintype α] [DecidableEq α]
    (Q : Finset (α × α × α × α))
    (hdist : ∀ q ∈ Q, q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
      q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2) :
    ∃ χ : α → Fin 4, Q.card ≤ 256 *
      (Q.filter (fun q => χ q.1 = 0 ∧ χ q.2.1 = 1 ∧ χ q.2.2.1 = 2 ∧ χ q.2.2.2 = 3)).card := by
  classical
  have hfiber : ∀ q ∈ Q,
      ((Finset.univ : Finset (α → Fin 4)).filter
        (fun χ => χ q.1 = 0 ∧ χ q.2.1 = 1 ∧ χ q.2.2.1 = 2 ∧ χ q.2.2.2 = 3)).card * 256 =
      (Finset.univ : Finset (α → Fin 4)).card := by
    intro q hq
    obtain ⟨h12, h13, h14, h23, h24, h34⟩ := hdist q hq
    let T : Finset α := {q.1, q.2.1, q.2.2.1, q.2.2.2}
    have hTcard : T.card = 4 := by
      simp [T, Finset.card_insert_of_notMem, h12, h13, h14, h23, h24, h34]
    let A := (Finset.univ : Finset (α → Fin 4)).filter
      (fun χ => χ q.1 = 0 ∧ χ q.2.1 = 1 ∧ χ q.2.2.1 = 2 ∧ χ q.2.2.2 = 3)
    have hbij : A.card = Fintype.card ({x : α // x ∉ T} → Fin 4) := by
      refine Finset.card_bij (fun χ _ x => χ x.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro c₁ hc₁ c₂ hc₂ heq
        have h1 := (Finset.mem_filter.mp hc₁).2
        have h2 := (Finset.mem_filter.mp hc₂).2
        funext x
        by_cases hx : x ∈ T
        · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact h1.1.trans h2.1.symm
          · exact h1.2.1.trans h2.2.1.symm
          · exact h1.2.2.1.trans h2.2.2.1.symm
          · exact h1.2.2.2.trans h2.2.2.2.symm
        · exact congrFun heq ⟨x, hx⟩
      · intro g _
        refine ⟨fun x => if x = q.1 then 0 else if x = q.2.1 then 1 else
          if x = q.2.2.1 then 2 else if x = q.2.2.2 then 3 else
          if hx : x ∉ T then g ⟨x, hx⟩ else 0, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
          · simp
          · simp [Ne.symm h12]
          · simp [Ne.symm h13, Ne.symm h23]
          · simp [Ne.symm h14, Ne.symm h24, Ne.symm h34]
        · funext ⟨x, hx⟩
          have hx1 : x ≠ q.1 := fun h => hx (by simp [T, h])
          have hx2 : x ≠ q.2.1 := fun h => hx (by simp [T, h])
          have hx3 : x ≠ q.2.2.1 := fun h => hx (by simp [T, h])
          have hx4 : x ≠ q.2.2.2 := fun h => hx (by simp [T, h])
          simp [hx1, hx2, hx3, hx4, hx]
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin]
    have hcomp : Fintype.card {x : α // x ∉ T} + 4 = Fintype.card α := by
      rw [← hTcard, Fintype.card_subtype_compl, Fintype.card_coe]
      exact Nat.sub_add_cancel (Finset.card_le_univ T)
    rw [← hcomp, pow_add]
    norm_num
  have hsum : (∑ χ : α → Fin 4, (Q.filter (fun q => χ q.1 = 0 ∧ χ q.2.1 = 1 ∧ χ q.2.2.1 = 2 ∧ χ q.2.2.2 = 3)).card) * 256 =
      Q.card * (Finset.univ : Finset (α → Fin 4)).card := by
    have hswap : ∑ χ : α → Fin 4, (Q.filter (fun q => χ q.1 = 0 ∧ χ q.2.1 = 1 ∧ χ q.2.2.1 = 2 ∧ χ q.2.2.2 = 3)).card =
        ∑ q ∈ Q, ((Finset.univ : Finset (α → Fin 4)).filter
          (fun χ => χ q.1 = 0 ∧ χ q.2.1 = 1 ∧ χ q.2.2.1 = 2 ∧ χ q.2.2.2 = 3)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.sum_mul]
    calc ∑ q ∈ Q, ((Finset.univ : Finset (α → Fin 4)).filter
          (fun χ => χ q.1 = 0 ∧ χ q.2.1 = 1 ∧ χ q.2.2.1 = 2 ∧ χ q.2.2.2 = 3)).card * 256
        = ∑ _q ∈ Q, (Finset.univ : Finset (α → Fin 4)).card := Finset.sum_congr rfl hfiber
      _ = Q.card * (Finset.univ : Finset (α → Fin 4)).card := by simp
  have hne : (Finset.univ : Finset (α → Fin 4)).Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  obtain ⟨χ₀, _, hχ₀⟩ := Finset.exists_max_image (Finset.univ : Finset (α → Fin 4))
    (fun χ => (Q.filter (fun q => χ q.1 = 0 ∧ χ q.2.1 = 1 ∧ χ q.2.2.1 = 2 ∧ χ q.2.2.2 = 3)).card) hne
  have hle : ∑ χ : α → Fin 4, (Q.filter (fun q => χ q.1 = 0 ∧ χ q.2.1 = 1 ∧ χ q.2.2.1 = 2 ∧ χ q.2.2.2 = 3)).card ≤
      (Finset.univ : Finset (α → Fin 4)).card *
        (Q.filter (fun q => χ₀ q.1 = 0 ∧ χ₀ q.2.1 = 1 ∧ χ₀ q.2.2.1 = 2 ∧ χ₀ q.2.2.2 = 3)).card := by
    calc _ ≤ ∑ _χ : α → Fin 4, (Q.filter (fun q => χ₀ q.1 = 0 ∧ χ₀ q.2.1 = 1 ∧ χ₀ q.2.2.1 = 2 ∧ χ₀ q.2.2.2 = 3)).card :=
          Finset.sum_le_sum fun χ hχ => hχ₀ χ hχ
      _ = _ := by simp
  have hpos : 0 < (Finset.univ : Finset (α → Fin 4)).card := Finset.card_pos.mpr hne
  have hmul : Q.card * (Finset.univ : Finset (α → Fin 4)).card ≤
      (256 * (Q.filter (fun q => χ₀ q.1 = 0 ∧ χ₀ q.2.1 = 1 ∧ χ₀ q.2.2.1 = 2 ∧ χ₀ q.2.2.2 = 3)).card) *
        (Finset.univ : Finset (α → Fin 4)).card := by
    rw [← hsum]; nlinarith
  exact ⟨χ₀, Nat.le_of_mul_le_mul_right hmul hpos⟩

private lemma prune_4part {α : Type*} [Fintype α] [DecidableEq α]
    (χ : α → Fin 4) (d : ℝ) (hd : 0 ≤ d) (Q₀ : Finset (α × α × α × α))
    (hcol : ∀ q ∈ Q₀, χ q.1 = 0 ∧ χ q.2.1 = 1 ∧ χ q.2.2.1 = 2 ∧ χ q.2.2.2 = 3) :
    ∀ k : ℕ, ∀ A : Finset α, A.card = k → ∀ U : Finset (α × α × α × α),
      U ⊆ Q₀ → (∀ q ∈ U, q.1 ∈ A ∧ q.2.1 ∈ A ∧ q.2.2.1 ∈ A ∧ q.2.2.2 ∈ A) →
      ∃ V ⊆ U, ((U.card : ℝ) - (A.card : ℝ) * d ≤ (V.card : ℝ)) ∧
        (∀ q ∈ V, d ≤ ((V.filter (fun r => r.1 = q.1)).card : ℝ) ∧
                  d ≤ ((V.filter (fun r => r.2.1 = q.2.1)).card : ℝ) ∧
                  d ≤ ((V.filter (fun r => r.2.2.1 = q.2.2.1)).card : ℝ) ∧
                  d ≤ ((V.filter (fun r => r.2.2.2 = q.2.2.2)).card : ℝ)) := by
  classical
  intro k
  induction k with
  | zero =>
    intro A hA U _ hUA
    have hA0 : A = ∅ := Finset.card_eq_zero.mp hA
    have hU0 : U = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      have := (hUA q hq).1
      rw [hA0] at this; exact Finset.notMem_empty _ this
    refine ⟨∅, Finset.empty_subset _, by simp [hU0, hA], fun q hq => absurd hq (Finset.notMem_empty _)⟩
  | succ m ih =>
    intro A hA U hUQ hUA
    by_cases hgood : ∀ q ∈ U, d ≤ ((U.filter (fun r => r.1 = q.1)).card : ℝ) ∧
        d ≤ ((U.filter (fun r => r.2.1 = q.2.1)).card : ℝ) ∧
        d ≤ ((U.filter (fun r => r.2.2.1 = q.2.2.1)).card : ℝ) ∧
        d ≤ ((U.filter (fun r => r.2.2.2 = q.2.2.2)).card : ℝ)
    · refine ⟨U, Finset.Subset.rfl, ?_, hgood⟩
      have : (0 : ℝ) ≤ (A.card : ℝ) * d := mul_nonneg (Nat.cast_nonneg _) hd
      linarith
    · push Not at hgood
      obtain ⟨q, hqU, hbad⟩ := hgood
      have hbad_v : ∃ v ∈ A, ((U.filter (fun r => r.1 = v ∨ r.2.1 = v ∨ r.2.2.1 = v ∨ r.2.2.2 = v)).card : ℝ) < d := by
        have hcq := hcol q (hUQ hqU)
        by_cases h1 : ((U.filter (fun r => r.1 = q.1)).card : ℝ) < d
        · refine ⟨q.1, (hUA q hqU).1, ?_⟩
          have heq : U.filter (fun r => r.1 = q.1 ∨ r.2.1 = q.1 ∨ r.2.2.1 = q.1 ∨ r.2.2.2 = q.1) = U.filter (fun r => r.1 = q.1) := by
            ext r; simp only [Finset.mem_filter]; constructor
            · rintro ⟨hr, h1' | h2' | h3' | h4'⟩
              · exact ⟨hr, h1'⟩
              · have := hcol r (hUQ hr); rw [h2', hcq.1] at this; exact absurd this.2.1 (by decide)
              · have := hcol r (hUQ hr); rw [h3', hcq.1] at this; exact absurd this.2.2.1 (by decide)
              · have := hcol r (hUQ hr); rw [h4', hcq.1] at this; exact absurd this.2.2.2 (by decide)
            · rintro ⟨hr, h1'⟩; exact ⟨hr, Or.inl h1'⟩
          rwa [heq]
        · by_cases h2 : ((U.filter (fun r => r.2.1 = q.2.1)).card : ℝ) < d
          · refine ⟨q.2.1, (hUA q hqU).2.1, ?_⟩
            have heq : U.filter (fun r => r.1 = q.2.1 ∨ r.2.1 = q.2.1 ∨ r.2.2.1 = q.2.1 ∨ r.2.2.2 = q.2.1) = U.filter (fun r => r.2.1 = q.2.1) := by
              ext r; simp only [Finset.mem_filter]; constructor
              · rintro ⟨hr, h1' | h2' | h3' | h4'⟩
                · have := hcol r (hUQ hr); rw [h1', hcq.2.1] at this; exact absurd this.1 (by decide)
                · exact ⟨hr, h2'⟩
                · have := hcol r (hUQ hr); rw [h3', hcq.2.1] at this; exact absurd this.2.2.1 (by decide)
                · have := hcol r (hUQ hr); rw [h4', hcq.2.1] at this; exact absurd this.2.2.2 (by decide)
              · rintro ⟨hr, h2'⟩; exact ⟨hr, Or.inr (Or.inl h2')⟩
            rwa [heq]
          · by_cases h3 : ((U.filter (fun r => r.2.2.1 = q.2.2.1)).card : ℝ) < d
            · refine ⟨q.2.2.1, (hUA q hqU).2.2.1, ?_⟩
              have heq : U.filter (fun r => r.1 = q.2.2.1 ∨ r.2.1 = q.2.2.1 ∨ r.2.2.1 = q.2.2.1 ∨ r.2.2.2 = q.2.2.1) = U.filter (fun r => r.2.2.1 = q.2.2.1) := by
                ext r; simp only [Finset.mem_filter]; constructor
                · rintro ⟨hr, h1' | h2' | h3' | h4'⟩
                  · have := hcol r (hUQ hr); rw [h1', hcq.2.2.1] at this; exact absurd this.1 (by decide)
                  · have := hcol r (hUQ hr); rw [h2', hcq.2.2.1] at this; exact absurd this.2.1 (by decide)
                  · exact ⟨hr, h3'⟩
                  · have := hcol r (hUQ hr); rw [h4', hcq.2.2.1] at this; exact absurd this.2.2.2 (by decide)
                · rintro ⟨hr, h3'⟩; exact ⟨hr, Or.inr (Or.inr (Or.inl h3'))⟩
              rwa [heq]
            · have h4 : ((U.filter (fun r => r.2.2.2 = q.2.2.2)).card : ℝ) < d :=
                hbad (not_lt.mp h1) (not_lt.mp h2) (not_lt.mp h3)
              refine ⟨q.2.2.2, (hUA q hqU).2.2.2, ?_⟩
              have heq : U.filter (fun r => r.1 = q.2.2.2 ∨ r.2.1 = q.2.2.2 ∨ r.2.2.1 = q.2.2.2 ∨ r.2.2.2 = q.2.2.2) = U.filter (fun r => r.2.2.2 = q.2.2.2) := by
                ext r; simp only [Finset.mem_filter]; constructor
                · rintro ⟨hr, h1' | h2' | h3' | h4'⟩
                  · have := hcol r (hUQ hr); rw [h1', hcq.2.2.2] at this; exact absurd this.1 (by decide)
                  · have := hcol r (hUQ hr); rw [h2', hcq.2.2.2] at this; exact absurd this.2.1 (by decide)
                  · have := hcol r (hUQ hr); rw [h3', hcq.2.2.2] at this; exact absurd this.2.2.1 (by decide)
                  · exact ⟨hr, h4'⟩
                · rintro ⟨hr, h4'⟩; exact ⟨hr, Or.inr (Or.inr (Or.inr h4'))⟩
              rwa [heq]
      obtain ⟨v, hvA, hloss⟩ := hbad_v
      let A' := A.erase v
      let U' := U.filter (fun r => ¬ (r.1 = v ∨ r.2.1 = v ∨ r.2.2.1 = v ∨ r.2.2.2 = v))
      have hA'card : A'.card = m := by rw [Finset.card_erase_of_mem hvA, hA]; omega
      have hU'sub : U' ⊆ U := Finset.filter_subset _ _
      have hU'A' : ∀ r ∈ U', r.1 ∈ A' ∧ r.2.1 ∈ A' ∧ r.2.2.1 ∈ A' ∧ r.2.2.2 ∈ A' := by
        intro r hr
        obtain ⟨hrU, hnv⟩ := Finset.mem_filter.mp hr
        push Not at hnv
        have hrA := hUA r hrU
        exact ⟨Finset.mem_erase.mpr ⟨hnv.1, hrA.1⟩, Finset.mem_erase.mpr ⟨hnv.2.1, hrA.2.1⟩,
          Finset.mem_erase.mpr ⟨hnv.2.2.1, hrA.2.2.1⟩, Finset.mem_erase.mpr ⟨hnv.2.2.2, hrA.2.2.2⟩⟩
      obtain ⟨V, hVU', hVcard, hVdeg⟩ := ih A' hA'card U' (hU'sub.trans hUQ) hU'A'
      refine ⟨V, hVU'.trans hU'sub, ?_, hVdeg⟩
      have hsplit : (U.filter (fun r => r.1 = v ∨ r.2.1 = v ∨ r.2.2.1 = v ∨ r.2.2.2 = v)).card + U'.card = U.card :=
        Finset.card_filter_add_card_filter_not _
      have hsplitR : ((U.filter (fun r => r.1 = v ∨ r.2.1 = v ∨ r.2.2.1 = v ∨ r.2.2.2 = v)).card : ℝ) + (U'.card : ℝ) = (U.card : ℝ) := by
        exact_mod_cast hsplit
      have hAcardR : (A.card : ℝ) = (A'.card : ℝ) + 1 := by
        rw [hA, hA'card]; push_cast; ring
      nlinarith

theorem sol : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R3_H2_R1.H1 := by
  intro μ hμ W Q hQcard hQdist
  classical
  obtain ⟨χ, hχ⟩ := exists_rainbow4 Q hQdist
  let Q₀ := Q.filter (fun q => χ q.1 = 0 ∧ χ q.2.1 = 1 ∧ χ q.2.2.1 = 2 ∧ χ q.2.2.2 = 3)
  have hQ₀_sub : Q₀ ⊆ Q := Finset.filter_subset _ _
  have hQ₀_col : ∀ q ∈ Q₀, χ q.1 = 0 ∧ χ q.2.1 = 1 ∧ χ q.2.2.1 = 2 ∧ χ q.2.2.2 = 3 :=
    fun q hq => (Finset.mem_filter.mp hq).2
  have hQ₀_card : (μ / 256) * (W.card : ℝ) ^ 2 ≤ (Q₀.card : ℝ) := by
    have hχR : (Q.card : ℝ) ≤ 256 * (Q₀.card : ℝ) := by exact_mod_cast hχ
    linarith
  have hd_nn : 0 ≤ (μ / 512) * (W.card : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  obtain ⟨V, hVQ₀, hVcard, hVdeg⟩ := prune_4part χ ((μ / 512) * (W.card : ℝ)) hd_nn Q₀ hQ₀_col
    (Finset.univ : Finset W).card Finset.univ rfl Q₀ Finset.Subset.rfl
    (fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _, Finset.mem_univ _, Finset.mem_univ _⟩)
  have huniv : ((Finset.univ : Finset W).card : ℝ) = (W.card : ℝ) := by
    rw [Finset.card_univ, Fintype.card_coe]
  rw [huniv] at hVcard
  refine ⟨V, hVQ₀.trans hQ₀_sub, ?_, ⟨χ, fun q hq => hQ₀_col q (hVQ₀ hq)⟩, hVdeg⟩
  nlinarith

end W27P_Erdos101_R2H1R1H1R3H2R1H2R3H2R1H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R3_H2_R1.H1 :=
  W27P_Erdos101_R2H1R1H1R3H2R1H2R3H2R1H1.sol
