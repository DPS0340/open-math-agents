import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R2_H3_R1
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R2.H3.R1.H1

Credit: @DPS0340
-/

namespace W42P_Erdos101_R2H1R3H2R1H2R2H3R1H1

open EuclideanGeometry
open scoped BigOperators

private lemma exists_rainbow3 {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset (α × α × α)) (hdist : ∀ e ∈ F, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2) :
    ∃ c : α → Fin 3, F.card ≤ 27 * (F.filter (fun e => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)).card := by
  classical
  have hfiber : ∀ e ∈ F,
      ((Finset.univ : Finset (α → Fin 3)).filter (fun c => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)).card * 27 =
      (Finset.univ : Finset (α → Fin 3)).card := by
    intro e he
    obtain ⟨h12, h13, h23⟩ := hdist e he
    let T : Finset α := {e.1, e.2.1, e.2.2}
    have hTcard : T.card = 3 := by
      simp [T, Finset.card_insert_of_notMem, h12, h13, h23]
    let A := (Finset.univ : Finset (α → Fin 3)).filter (fun c => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)
    have hbij : A.card = Fintype.card ({x : α // x ∉ T} → Fin 3) := by
      refine Finset.card_bij (fun c _ x => c x.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro c₁ hc₁ c₂ hc₂ heq
        have h1 := (Finset.mem_filter.mp hc₁).2
        have h2 := (Finset.mem_filter.mp hc₂).2
        funext x
        by_cases hx : x ∈ T
        · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact h1.1.trans h2.1.symm
          · exact h1.2.1.trans h2.2.1.symm
          · exact h1.2.2.trans h2.2.2.symm
        · exact congrFun heq ⟨x, hx⟩
      · intro g _
        refine ⟨fun x => if x = e.1 then 0 else if x = e.2.1 then 1 else if x = e.2.2 then 2 else
          if hx : x ∉ T then g ⟨x, hx⟩ else 0, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
          · simp
          · simp [Ne.symm h12]
          · simp [Ne.symm h13, Ne.symm h23]
        · funext ⟨x, hx⟩
          have hx1 : x ≠ e.1 := fun h => hx (by simp [T, h])
          have hx2 : x ≠ e.2.1 := fun h => hx (by simp [T, h])
          have hx3 : x ≠ e.2.2 := fun h => hx (by simp [T, h])
          simp [hx1, hx2, hx3, hx]
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin]
    have hcomp : Fintype.card {x : α // x ∉ T} + 3 = Fintype.card α := by
      rw [← hTcard, Fintype.card_subtype_compl, Fintype.card_coe]
      exact Nat.sub_add_cancel (Finset.card_le_univ T)
    rw [← hcomp, pow_add]
    norm_num
  have hsum : (∑ c : α → Fin 3, (F.filter (fun e => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)).card) * 27 =
      F.card * (Finset.univ : Finset (α → Fin 3)).card := by
    have hswap : ∑ c : α → Fin 3, (F.filter (fun e => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)).card =
        ∑ e ∈ F, ((Finset.univ : Finset (α → Fin 3)).filter (fun c => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.sum_mul]
    calc ∑ e ∈ F, ((Finset.univ : Finset (α → Fin 3)).filter (fun c => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)).card * 27
        = ∑ _e ∈ F, (Finset.univ : Finset (α → Fin 3)).card := Finset.sum_congr rfl hfiber
      _ = F.card * (Finset.univ : Finset (α → Fin 3)).card := by simp
  have hne : (Finset.univ : Finset (α → Fin 3)).Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  obtain ⟨c₀, _, hc₀⟩ := Finset.exists_max_image (Finset.univ : Finset (α → Fin 3))
    (fun c => (F.filter (fun e => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)).card) hne
  have hle : ∑ c : α → Fin 3, (F.filter (fun e => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)).card ≤
      (Finset.univ : Finset (α → Fin 3)).card *
        (F.filter (fun e => c₀ e.1 = 0 ∧ c₀ e.2.1 = 1 ∧ c₀ e.2.2 = 2)).card := by
    calc _ ≤ ∑ _c : α → Fin 3, (F.filter (fun e => c₀ e.1 = 0 ∧ c₀ e.2.1 = 1 ∧ c₀ e.2.2 = 2)).card :=
          Finset.sum_le_sum fun c hc => hc₀ c hc
      _ = _ := by simp
  have hpos : 0 < (Finset.univ : Finset (α → Fin 3)).card := Finset.card_pos.mpr hne
  have hmul : F.card * (Finset.univ : Finset (α → Fin 3)).card ≤
      (27 * (F.filter (fun e => c₀ e.1 = 0 ∧ c₀ e.2.1 = 1 ∧ c₀ e.2.2 = 2)).card) *
        (Finset.univ : Finset (α → Fin 3)).card := by
    rw [← hsum]; nlinarith
  exact ⟨c₀, Nat.le_of_mul_le_mul_right hmul hpos⟩

private lemma prune_tripartite {α : Type*} [Fintype α] [DecidableEq α]
    (c : α → Fin 3) (d : ℝ) (hd : 0 ≤ d) (F₀ : Finset (α × α × α))
    (hcol : ∀ e ∈ F₀, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) :
    ∀ k : ℕ, ∀ A : Finset α, A.card = k → ∀ U : Finset (α × α × α),
      U ⊆ F₀ → (∀ e ∈ U, e.1 ∈ A ∧ e.2.1 ∈ A ∧ e.2.2 ∈ A) →
      ∃ V ⊆ U, ((U.card : ℝ) - (A.card : ℝ) * d ≤ (V.card : ℝ)) ∧
        (∀ e ∈ V, d ≤ ((V.filter (fun f => f.1 = e.1)).card : ℝ) ∧
                  d ≤ ((V.filter (fun f => f.2.1 = e.2.1)).card : ℝ) ∧
                  d ≤ ((V.filter (fun f => f.2.2 = e.2.2)).card : ℝ)) := by
  classical
  intro k
  induction k with
  | zero =>
    intro A hA U _ hUA
    have hA0 : A = ∅ := Finset.card_eq_zero.mp hA
    have hU0 : U = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      have := (hUA e he).1
      rw [hA0] at this; exact Finset.notMem_empty _ this
    refine ⟨∅, Finset.empty_subset _, by simp [hU0, hA], fun e he => absurd he (Finset.notMem_empty _)⟩
  | succ m ih =>
    intro A hA U hUF hUA
    by_cases hgood : ∀ e ∈ U, d ≤ ((U.filter (fun f => f.1 = e.1)).card : ℝ) ∧
        d ≤ ((U.filter (fun f => f.2.1 = e.2.1)).card : ℝ) ∧
        d ≤ ((U.filter (fun f => f.2.2 = e.2.2)).card : ℝ)
    · refine ⟨U, Finset.Subset.rfl, ?_, hgood⟩
      have : (0 : ℝ) ≤ (A.card : ℝ) * d := mul_nonneg (Nat.cast_nonneg _) hd
      linarith
    · push Not at hgood
      obtain ⟨e, heU, hbad⟩ := hgood
      have hbad_v : ∃ v ∈ A, ((U.filter (fun f => f.1 = v ∨ f.2.1 = v ∨ f.2.2 = v)).card : ℝ) < d := by
        have hce := hcol e (hUF heU)
        by_cases h1 : ((U.filter (fun f => f.1 = e.1)).card : ℝ) < d
        · refine ⟨e.1, (hUA e heU).1, ?_⟩
          have heq : U.filter (fun f => f.1 = e.1 ∨ f.2.1 = e.1 ∨ f.2.2 = e.1) = U.filter (fun f => f.1 = e.1) := by
            ext f; simp only [Finset.mem_filter]; constructor
            · rintro ⟨hf, h1' | h2' | h3'⟩
              · exact ⟨hf, h1'⟩
              · have := hcol f (hUF hf); rw [h2', hce.1] at this; exact absurd this.2.1 (by decide)
              · have := hcol f (hUF hf); rw [h3', hce.1] at this; exact absurd this.2.2 (by decide)
            · rintro ⟨hf, h1'⟩; exact ⟨hf, Or.inl h1'⟩
          rwa [heq]
        · by_cases h2 : ((U.filter (fun f => f.2.1 = e.2.1)).card : ℝ) < d
          · refine ⟨e.2.1, (hUA e heU).2.1, ?_⟩
            have heq : U.filter (fun f => f.1 = e.2.1 ∨ f.2.1 = e.2.1 ∨ f.2.2 = e.2.1) = U.filter (fun f => f.2.1 = e.2.1) := by
              ext f; simp only [Finset.mem_filter]; constructor
              · rintro ⟨hf, h1' | h2' | h3'⟩
                · have := hcol f (hUF hf); rw [h1', hce.2.1] at this; exact absurd this.1 (by decide)
                · exact ⟨hf, h2'⟩
                · have := hcol f (hUF hf); rw [h3', hce.2.1] at this; exact absurd this.2.2 (by decide)
              · rintro ⟨hf, h2'⟩; exact ⟨hf, Or.inr (Or.inl h2')⟩
            rwa [heq]
          · have h3 : ((U.filter (fun f => f.2.2 = e.2.2)).card : ℝ) < d :=
              hbad (not_lt.mp h1) (not_lt.mp h2)
            refine ⟨e.2.2, (hUA e heU).2.2, ?_⟩
            have heq : U.filter (fun f => f.1 = e.2.2 ∨ f.2.1 = e.2.2 ∨ f.2.2 = e.2.2) = U.filter (fun f => f.2.2 = e.2.2) := by
              ext f; simp only [Finset.mem_filter]; constructor
              · rintro ⟨hf, h1' | h2' | h3'⟩
                · have := hcol f (hUF hf); rw [h1', hce.2.2] at this; exact absurd this.1 (by decide)
                · have := hcol f (hUF hf); rw [h2', hce.2.2] at this; exact absurd this.2.1 (by decide)
                · exact ⟨hf, h3'⟩
              · rintro ⟨hf, h3'⟩; exact ⟨hf, Or.inr (Or.inr h3')⟩
            rwa [heq]
      obtain ⟨v, hvA, hloss⟩ := hbad_v
      let A' := A.erase v
      let U' := U.filter (fun f => ¬ (f.1 = v ∨ f.2.1 = v ∨ f.2.2 = v))
      have hA'card : A'.card = m := by rw [Finset.card_erase_of_mem hvA, hA]; omega
      have hU'sub : U' ⊆ U := Finset.filter_subset _ _
      have hU'A' : ∀ f ∈ U', f.1 ∈ A' ∧ f.2.1 ∈ A' ∧ f.2.2 ∈ A' := by
        intro f hf
        obtain ⟨hfU, hnv⟩ := Finset.mem_filter.mp hf
        push Not at hnv
        have hfA := hUA f hfU
        exact ⟨Finset.mem_erase.mpr ⟨hnv.1, hfA.1⟩, Finset.mem_erase.mpr ⟨hnv.2.1, hfA.2.1⟩, Finset.mem_erase.mpr ⟨hnv.2.2, hfA.2.2⟩⟩
      obtain ⟨V, hVU', hVcard, hVdeg⟩ := ih A' hA'card U' (hU'sub.trans hUF) hU'A'
      refine ⟨V, hVU'.trans hU'sub, ?_, hVdeg⟩
      have hsplit : (U.filter (fun f => f.1 = v ∨ f.2.1 = v ∨ f.2.2 = v)).card + U'.card = U.card :=
        Finset.card_filter_add_card_filter_not _
      have hsplitR : ((U.filter (fun f => f.1 = v ∨ f.2.1 = v ∨ f.2.2 = v)).card : ℝ) + (U'.card : ℝ) = (U.card : ℝ) := by
        exact_mod_cast hsplit
      have hAcardR : (A.card : ℝ) = (A'.card : ℝ) + 1 := by
        rw [hA, hA'card]; push_cast; ring
      nlinarith

theorem sol : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R2_H3_R1.H1 := by
  intro η₁ hη₁ S F hFcard hFdist
  classical
  obtain ⟨c, hc⟩ := exists_rainbow3 F hFdist
  let F₀ := F.filter (fun e => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)
  have hF₀_sub : F₀ ⊆ F := Finset.filter_subset _ _
  have hF₀_col : ∀ e ∈ F₀, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2 := fun e he => (Finset.mem_filter.mp he).2
  have hF₀_card : (η₁ / 27) * (S.card : ℝ) ^ 2 ≤ (F₀.card : ℝ) := by
    have hcR : (F.card : ℝ) ≤ 27 * (F₀.card : ℝ) := by exact_mod_cast hc
    linarith
  have hd_nn : 0 ≤ (η₁ / 54) * (S.card : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  obtain ⟨V, hVF₀, hVcard, hVdeg⟩ := prune_tripartite c ((η₁ / 54) * (S.card : ℝ)) hd_nn F₀ hF₀_col
    (Finset.univ : Finset S).card Finset.univ rfl F₀ Finset.Subset.rfl (fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _, Finset.mem_univ _⟩)
  have huniv : ((Finset.univ : Finset S).card : ℝ) = (S.card : ℝ) := by
    rw [Finset.card_univ, Fintype.card_coe]
  rw [huniv] at hVcard
  refine ⟨V, hVF₀.trans hF₀_sub, ?_, ⟨c, fun e he => hF₀_col e (hVF₀ he)⟩, hVdeg⟩
  nlinarith

end W42P_Erdos101_R2H1R3H2R1H2R2H3R1H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R2_H3_R1.H1 :=
  W42P_Erdos101_R2H1R3H2R1H2R2H3R1H1.sol
