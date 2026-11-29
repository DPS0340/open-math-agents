import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R1_H2_R2

/-!
# Proof of Erdos101.erdos_101.R2.H1.R3.H2.R3.H4.R1.H2.R2.H1

1. Averaging over all colorings `c : S → Fin 3`: each triple `e = (x, y, z) ∈ F` has pairwise
   distinct entries, so its `27` shift-cosets partition `S → Fin 3` equally; hence some coloring
   `c : S → Fin 3` produces a rainbow subfamily `F₁ ⊆ F` with `27 * F₁.card ≥ F.card`.
2. Maximizing `score(V) = (U(V).card : ℝ) - (η₁ / 54) * |S| * |V|` over `V : Finset S` where
   `U(V) = F₁.filter (fun e => e.1 ∈ V ∧ e.2.1 ∈ V ∧ e.2.2 ∈ V)`:
   - Comparing with `V = univ` yields `(U(V).card : ℝ) ≥ (η₁ / 54) * |S|^2`.
   - Because `F₁` is 3-colored, removing `x ∈ V` deletes only the triples using `x` in its
     unique color slot (`0`, `1`, or `2`), so maximality enforces all three degree lower bounds
     `≥ (η₁ / 54) * |S|`.
-/

namespace OMA.Proof_Erdos101_Up88487_H1

open Finset
open scoped Classical BigOperators

theorem solution_aux :
    OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R1_H2_R2.H1 := by
  intro η₁ hη₁ S F hF hdist
  -- Step 1: Random 3-coloring averaging gives rainbow F₁ ⊆ F with 27 * F₁.card ≥ F.card
  let rain (c : S → Fin 3) : Finset (S × S × S) :=
    F.filter (fun e => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)
  have hfiber : ∀ e ∈ F,
      27 * ((Finset.univ : Finset (S → Fin 3)).filter
        (fun c => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)).card =
        (Finset.univ : Finset (S → Fin 3)).card := by
    intro e he
    rcases hdist e he with ⟨h01, h02, h12⟩
    let cell (δ : Fin 3 × Fin 3 × Fin 3) : Finset (S → Fin 3) :=
      Finset.univ.filter (fun c => c e.1 = δ.1 ∧ c e.2.1 = δ.2.1 ∧ c e.2.2 = δ.2.2)
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3))) cell := by
      intro δ₁ _ δ₂ _ hne
      change Disjoint (cell δ₁) (cell δ₂)
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      rcases (mem_filter.mp hc1).2 with ⟨a1, b1, c1⟩
      rcases (mem_filter.mp hc2).2 with ⟨a2, b2, c2⟩
      apply hne
      exact Prod.ext (a1.symm.trans a2) (Prod.ext (b1.symm.trans b2) (c1.symm.trans c2))
    have hbiU : (Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3)).biUnion cell = Finset.univ := by
      ext c
      simp only [mem_biUnion, mem_univ, true_and, cell, mem_filter, iff_true]
      exact ⟨(c e.1, c e.2.1, c e.2.2), rfl, rfl, rfl⟩
    have hcell_eq : ∀ δ : Fin 3 × Fin 3 × Fin 3, (cell δ).card = (cell (0, 1, 2)).card := by
      intro δ
      let φ : (S → Fin 3) → (S → Fin 3) := fun c w =>
        if w = e.1 then c w - δ.1
        else if w = e.2.1 then c w - δ.2.1 + 1
        else if w = e.2.2 then c w - δ.2.2 + 2
        else c w
      let ψ : (S → Fin 3) → (S → Fin 3) := fun c w =>
        if w = e.1 then c w + δ.1
        else if w = e.2.1 then c w + δ.2.1 - 1
        else if w = e.2.2 then c w + δ.2.2 - 2
        else c w
      refine Finset.card_bij (fun c _ => φ c) ?_ ?_ ?_
      · intro c hc
        rcases (mem_filter.mp hc).2 with ⟨ha, hb, hc'⟩
        simp only [cell, mem_filter, mem_univ, true_and, φ,
          h01.symm, h02.symm, h12.symm, ↓reduceIte, ha, hb, hc', sub_self, zero_add]
      · intro c₁ _ c₂ _ heq
        funext w
        have hfw := congrFun heq w
        dsimp only [φ] at hfw
        split_ifs at hfw
        · exact sub_left_injective hfw
        · exact sub_left_injective (add_right_cancel hfw)
        · exact sub_left_injective (add_right_cancel hfw)
        · exact hfw
      · intro c hc
        rcases (mem_filter.mp hc).2 with ⟨ha, hb, hc'⟩
        refine ⟨ψ c, ?_, ?_⟩
        · simp only [cell, mem_filter, mem_univ, true_and, ψ,
            h01.symm, h02.symm, h12.symm, ↓reduceIte, ha, hb, hc', zero_add]
          exact ⟨by abel, by abel⟩
        · funext w
          simp only [φ, ψ]
          split_ifs <;> abel
    have hsum := Finset.card_biUnion hdisj
    rw [hbiU] at hsum
    have hcard27 : (Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3)).card = 27 := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    rw [Finset.sum_congr rfl fun δ _ => hcell_eq δ, Finset.sum_const, smul_eq_mul, hcard27] at hsum
    exact hsum.symm
  have hsum_rain : 27 * ∑ c : S → Fin 3, (rain c).card =
      (Finset.univ : Finset (S → Fin 3)).card * F.card := by
    have hswap : ∑ c : S → Fin 3, (rain c).card =
        ∑ e ∈ F, ((Finset.univ : Finset (S → Fin 3)).filter
          (fun c => c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)).card := by
      simp_rw [rain, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]
  have huniv_ne : (Finset.univ : Finset (S → Fin 3)).Nonempty := ⟨fun _ => 0, mem_univ _⟩
  obtain ⟨c₀, _, hc₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (S → Fin 3))
    (fun c => (rain c).card) huniv_ne
  have h27_ge : F.card ≤ 27 * (rain c₀).card := by
    have hle : ∑ c : S → Fin 3, (rain c).card ≤
        (Finset.univ : Finset (S → Fin 3)).card * (rain c₀).card := by
      calc ∑ c : S → Fin 3, (rain c).card
          ≤ ∑ _c : S → Fin 3, (rain c₀).card := Finset.sum_le_sum fun c hc => hc₀_max c hc
        _ = (Finset.univ : Finset (S → Fin 3)).card * (rain c₀).card := by
            rw [Finset.sum_const, smul_eq_mul]
    have hmul : (Finset.univ : Finset (S → Fin 3)).card * F.card ≤
        (Finset.univ : Finset (S → Fin 3)).card * (27 * (rain c₀).card) := by
      rw [← hsum_rain]
      have := Nat.mul_le_mul_left 27 hle
      linarith
    exact Nat.le_of_mul_le_mul_left hmul (Finset.card_pos.mpr huniv_ne)
  -- Step 2: Potential-function pruning on F₁ := rain c₀
  let F₁ : Finset (S × S × S) := rain c₀
  let Uof (V : Finset S) : Finset (S × S × S) :=
    F₁.filter (fun e => e.1 ∈ V ∧ e.2.1 ∈ V ∧ e.2.2 ∈ V)
  let score (V : Finset S) : ℝ :=
    ((Uof V).card : ℝ) - (η₁ / 54) * (S.card : ℝ) * (V.card : ℝ)
  have hall_ne : (Finset.univ : Finset (Finset S)).Nonempty := ⟨Finset.univ, mem_univ _⟩
  obtain ⟨V, _, hVmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset S)) score hall_ne
  let U := Uof V
  have hUF : U ⊆ F := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hU_col : ∀ e ∈ U, c₀ e.1 = 0 ∧ c₀ e.2.1 = 1 ∧ c₀ e.2.2 = 2 := fun e he =>
    (mem_filter.mp ((Finset.filter_subset _ _) he)).2
  have hU_card : (η₁ / 54) * (S.card : ℝ) ^ 2 ≤ (U.card : ℝ) := by
    have hcmp := hVmax Finset.univ (mem_univ _)
    dsimp only [score] at hcmp
    have hUuniv : Uof Finset.univ = F₁ := by
      ext e; simp [Uof]
    have hVuniv : (Finset.univ : Finset S).card = S.card := by simp
    rw [hUuniv, hVuniv] at hcmp
    have hF1_real : (F.card : ℝ) ≤ 27 * (F₁.card : ℝ) := by exact_mod_cast h27_ge
    have hV_nonneg : (0 : ℝ) ≤ (η₁ / 54) * (S.card : ℝ) * (V.card : ℝ) := by positivity
    have hS_sq : (η₁ / 54) * (S.card : ℝ) * (S.card : ℝ) = (η₁ / 54) * (S.card : ℝ) ^ 2 := by ring
    linarith [hF, hF1_real, hcmp, hV_nonneg, hS_sq]
  have hdeg_step : ∀ (x : S), x ∈ V →
      (η₁ / 54) * (S.card : ℝ) ≤
        ((U.filter (fun f => f.1 = x ∨ f.2.1 = x ∨ f.2.2 = x)).card : ℝ) := by
    intro x hxV
    have hcmp := hVmax (V.erase x) (mem_univ _)
    dsimp only [score] at hcmp
    have her_eq : Uof (V.erase x) = U.filter (fun f => ¬ (f.1 = x ∨ f.2.1 = x ∨ f.2.2 = x)) := by
      ext f
      simp only [U, Uof, mem_filter, mem_erase]
      tauto
    have hpart := Finset.card_filter_add_card_filter_not (s := U)
      (p := fun f => f.1 = x ∨ f.2.1 = x ∨ f.2.2 = x)
    rw [← her_eq] at hpart
    have hpartR : ((U.filter (fun f => f.1 = x ∨ f.2.1 = x ∨ f.2.2 = x)).card : ℝ) +
        ((Uof (V.erase x)).card : ℝ) = (U.card : ℝ) := by exact_mod_cast hpart
    have hVcardR : ((V.erase x).card : ℝ) + 1 = (V.card : ℝ) := by
      exact_mod_cast Finset.card_erase_add_one hxV
    have hmul : (η₁ / 54) * (S.card : ℝ) * ((V.erase x).card : ℝ) + (η₁ / 54) * (S.card : ℝ) =
        (η₁ / 54) * (S.card : ℝ) * (V.card : ℝ) := by
      rw [← hVcardR]; ring
    linarith [hcmp, hpartR, hmul]
  refine ⟨U, hUF, hU_card, ⟨c₀, hU_col⟩, ?_⟩
  intro e heU
  have heV := (mem_filter.mp heU).2
  have heC := hU_col e heU
  refine ⟨?_, ?_, ?_⟩
  · have hfeq : U.filter (fun f => f.1 = e.1 ∨ f.2.1 = e.1 ∨ f.2.2 = e.1) =
        U.filter (fun f => f.1 = e.1) := by
      ext f
      simp only [mem_filter]
      constructor
      · rintro ⟨hfU, h1 | h2 | h3⟩
        · exact ⟨hfU, h1⟩
        · exfalso; have h := hU_col f hfU; rw [h2] at h; rw [heC.1] at h; exact absurd h.2.1 (by decide)
        · exfalso; have h := hU_col f hfU; rw [h3] at h; rw [heC.1] at h; exact absurd h.2.2 (by decide)
      · rintro ⟨hfU, h1⟩; exact ⟨hfU, Or.inl h1⟩
    rw [← hfeq]
    exact hdeg_step e.1 heV.1
  · have hfeq : U.filter (fun f => f.1 = e.2.1 ∨ f.2.1 = e.2.1 ∨ f.2.2 = e.2.1) =
        U.filter (fun f => f.2.1 = e.2.1) := by
      ext f
      simp only [mem_filter]
      constructor
      · rintro ⟨hfU, h1 | h2 | h3⟩
        · exfalso; have h := hU_col f hfU; rw [h1] at h; rw [heC.2.1] at h; exact absurd h.1 (by decide)
        · exact ⟨hfU, h2⟩
        · exfalso; have h := hU_col f hfU; rw [h3] at h; rw [heC.2.1] at h; exact absurd h.2.2 (by decide)
      · rintro ⟨hfU, h2⟩; exact ⟨hfU, Or.inr (Or.inl h2)⟩
    rw [← hfeq]
    exact hdeg_step e.2.1 heV.2.1
  · have hfeq : U.filter (fun f => f.1 = e.2.2 ∨ f.2.1 = e.2.2 ∨ f.2.2 = e.2.2) =
        U.filter (fun f => f.2.2 = e.2.2) := by
      ext f
      simp only [mem_filter]
      constructor
      · rintro ⟨hfU, h1 | h2 | h3⟩
        · exfalso; have h := hU_col f hfU; rw [h1] at h; rw [heC.2.2] at h; exact absurd h.1 (by decide)
        · exfalso; have h := hU_col f hfU; rw [h2] at h; rw [heC.2.2] at h; exact absurd h.2.1 (by decide)
        · exact ⟨hfU, h3⟩
      · rintro ⟨hfU, h3⟩; exact ⟨hfU, Or.inr (Or.inr h3)⟩
    rw [← hfeq]
    exact hdeg_step e.2.2 heV.2.2

end OMA.Proof_Erdos101_Up88487_H1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R1_H2_R2.H1 :=
  OMA.Proof_Erdos101_Up88487_H1.solution_aux
