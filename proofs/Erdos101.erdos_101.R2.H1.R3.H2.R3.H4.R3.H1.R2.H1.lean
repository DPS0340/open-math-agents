import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R3_H1_R2

/-!
# Proof of Erdos101.erdos_101.R2.H1.R3.H2.R3.H4.R3.H1.R2.H1

Three-partite rainbow coloring and simultaneous three-coordinate minimum-degree core extraction:
1. Averaging over all `3 ^ |S|` colorings `c : S → Fin 3`: each pairwise-distinct triple
   `e = (a, b, d) ∈ F` satisfies `c a = 0 ∧ c b = 1 ∧ c d = 2` for exactly `1 / 27` of all
   colorings (proved by explicit bijection on `Fin 3 × Fin 3 × Fin 3`). Hence some coloring `c`
   retains `Fc := {e ∈ F | c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2}` with `|Fc| ≥ (η₁ / 27) |S|^2`.
2. Let `act U ⊆ S` be the set of active vertices occurring in any coordinate of some `e ∈ U`.
   Because `Fc` is properly 3-colored, removing all triples sharing a low-degree coordinate `v`
   in slot `j` eliminates `v` from `act U` completely (as `v` has color `j` and cannot appear in
   the other two slots). Taking a minimum-cardinality `U ⊆ Fc` satisfying
   `|Fc| - |U| ≤ (η₁ / 54) |S| (|S| - |act U|)` yields `|U| ≥ (η₁ / 54) |S|^2` and simultaneous
   minimum degree `≥ (η₁ / 54) |S|` in all three coordinates.
-/

namespace OMA.Proof_Erdos101_Up89235_H1

open EuclideanGeometry Finset
open scoped Classical BigOperators

theorem solution_aux :
    OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R3_H1_R2.H1 := by
  intro η₁ hη₁ S F hF hdist
  -- Step 1: Probabilistic 3-coloring gives Fc ⊆ F with 27 * Fc.card ≥ F.card
  let C : Finset (S → Fin 3) := Finset.univ
  let rain : (S → Fin 3) → S × S × S → Prop := fun c e =>
    c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2
  have hrain_count : ∀ e ∈ F, 27 * (C.filter (fun c => rain c e)).card = C.card := by
    intro e he
    rcases hdist e he with ⟨h12, h13, h23⟩
    let R3 : Finset (Fin 3 × Fin 3 × Fin 3) := Finset.univ
    have hbij : ((C.filter (fun c => rain c e)) ×ˢ R3).card = C.card := by
      refine Finset.card_bij
        (fun cr _ => fun x : S =>
          if x = e.1 then cr.2.1 else if x = e.2.1 then cr.2.2.1 else if x = e.2.2 then cr.2.2.2 else cr.1 x)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · rintro ⟨c₁, r₁0, r₁1, r₁2⟩ h₁ ⟨c₂, r₂0, r₂1, r₂2⟩ h₂ heq
        rcases Finset.mem_filter.mp (Finset.mem_product.mp h₁).1 with ⟨_, hc1_0, hc1_1, hc1_2⟩
        rcases Finset.mem_filter.mp (Finset.mem_product.mp h₂).1 with ⟨_, hc2_0, hc2_1, hc2_2⟩
        dsimp only at hc1_0 hc1_1 hc1_2 hc2_0 hc2_1 hc2_2 heq
        have hr0 : r₁0 = r₂0 := by
          have h := congrFun heq e.1
          simpa using h
        have hr1 : r₁1 = r₂1 := by
          have h := congrFun heq e.2.1
          simpa [h12.symm] using h
        have hr2 : r₁2 = r₂2 := by
          have h := congrFun heq e.2.2
          simpa [h13.symm, h23.symm] using h
        have hc : c₁ = c₂ := by
          funext x
          by_cases hx1 : x = e.1
          · rw [hx1, hc1_0, hc2_0]
          · by_cases hx2 : x = e.2.1
            · rw [hx2, hc1_1, hc2_1]
            · by_cases hx3 : x = e.2.2
              · rw [hx3, hc1_2, hc2_2]
              · have h := congrFun heq x
                simpa [hx1, hx2, hx3] using h
        simp only [hc, hr0, hr1, hr2]
      · intro g _
        let c : S → Fin 3 := fun x =>
          if x = e.1 then 0 else if x = e.2.1 then 1 else if x = e.2.2 then 2 else g x
        have hcrain : rain c e := by
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [c]; simp
          · dsimp only [c]; simp [h12.symm]
          · dsimp only [c]; simp [h13.symm, h23.symm]
        refine ⟨(c, (g e.1, g e.2.1, g e.2.2)),
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcrain⟩, Finset.mem_univ _⟩, ?_⟩
        funext x
        dsimp only [c]
        by_cases hx1 : x = e.1
        · subst hx1; simp
        · by_cases hx2 : x = e.2.1
          · subst hx2; simp [hx1]
          · by_cases hx3 : x = e.2.2
            · subst hx3; simp [hx1, hx2]
            · simp [hx1, hx2, hx3]
    have hR3 : R3.card = 27 := by decide
    rw [Finset.card_product, hR3, mul_comm] at hbij
    exact hbij
  have hC_ne : C.Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  have hsum_rain : 27 * ∑ c ∈ C, (F.filter (rain c)).card = F.card * C.card := by
    have hswap : ∑ c ∈ C, (F.filter (rain c)).card = ∑ e ∈ F, (C.filter (fun c => rain c e)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    calc ∑ e ∈ F, 27 * (C.filter (fun c => rain c e)).card
        = ∑ _e ∈ F, C.card := Finset.sum_congr rfl fun e he => hrain_count e he
      _ = F.card * C.card := by rw [Finset.sum_const, smul_eq_mul]
  have hex_c : ∃ c ∈ C, F.card ≤ 27 * (F.filter (rain c)).card := by
    by_contra hno
    push Not at hno
    have hlt : ∑ c ∈ C, 27 * (F.filter (rain c)).card < ∑ _c ∈ C, F.card :=
      Finset.sum_lt_sum_of_nonempty hC_ne hno
    rw [← Finset.mul_sum, hsum_rain, Finset.sum_const, smul_eq_mul, mul_comm C.card F.card] at hlt
    omega
  obtain ⟨c, _, hc_card⟩ := hex_c
  let Fc : Finset (S × S × S) := F.filter (rain c)
  have hFc_lb : (η₁ / 27) * (S.card : ℝ) ^ 2 ≤ (Fc.card : ℝ) := by
    have h1 : (F.card : ℝ) ≤ 27 * (Fc.card : ℝ) := by exact_mod_cast hc_card
    linarith
  -- Step 2: Minimum-degree core extraction via active-vertex potential
  let act (U : Finset (S × S × S)) : Finset S :=
    (Finset.univ : Finset S).filter (fun v => ∃ e ∈ U, e.1 = v ∨ e.2.1 = v ∨ e.2.2 = v)
  have hact_le : ∀ U : Finset (S × S × S), (act U).card ≤ S.card := by
    intro U
    calc (act U).card ≤ (Finset.univ : Finset S).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = Fintype.card S := Finset.card_univ
      _ = S.card := Fintype.card_coe S
  let GoodSub : Finset (Finset (S × S × S)) :=
    Fc.powerset.filter fun U =>
      (Fc.card : ℝ) - (U.card : ℝ) ≤
        (η₁ / 54) * (S.card : ℝ) * ((S.card : ℝ) - ((act U).card : ℝ))
  have hFc_good : Fc ∈ GoodSub := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl Fc), ?_⟩
    have hsub_nn : (0 : ℝ) ≤ (S.card : ℝ) - ((act Fc).card : ℝ) := by
      have : ((act Fc).card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hact_le Fc
      linarith
    have hmul_nn : (0 : ℝ) ≤ (η₁ / 54) * (S.card : ℝ) * ((S.card : ℝ) - ((act Fc).card : ℝ)) := by
      positivity
    linarith
  obtain ⟨U, hU_good, hU_min⟩ := Finset.exists_min_image GoodSub Finset.card ⟨Fc, hFc_good⟩
  rcases Finset.mem_filter.mp hU_good with ⟨hU_pow, hU_pot⟩
  have hU_sub_Fc : U ⊆ Fc := Finset.mem_powerset.mp hU_pow
  have hU_sub_F : U ⊆ F := hU_sub_Fc.trans (Finset.filter_subset _ _)
  have hU_rain : ∀ e ∈ U, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2 := fun e he =>
    (Finset.mem_filter.mp (hU_sub_Fc he)).2
  have hU_lb : (η₁ / 54) * (S.card : ℝ) ^ 2 ≤ (U.card : ℝ) := by
    have hact_nn : (0 : ℝ) ≤ ((act U).card : ℝ) := Nat.cast_nonneg _
    have hpot_ub : (η₁ / 54) * (S.card : ℝ) * ((S.card : ℝ) - ((act U).card : ℝ)) ≤
        (η₁ / 54) * (S.card : ℝ) ^ 2 := by
      have h1 : (S.card : ℝ) - ((act U).card : ℝ) ≤ (S.card : ℝ) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (η₁ / 54) * (S.card : ℝ))
      linarith
    linarith
  -- Helper: peeling a vertex v from U if it disappears from act U'
  have hpeel : ∀ (U' : Finset (S × S × S)) (v : S),
      U' ⊆ U → v ∈ act U → v ∉ act U' → U'.card < U.card →
      (η₁ / 54) * (S.card : ℝ) ≤ ((U.card : ℝ) - (U'.card : ℝ)) := by
    intro U' v hsub hv_in hv_out hlt_card
    by_contra hlt_drop
    push Not at hlt_drop
    have hact_sub : act U' ⊆ (act U).erase v := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwu, f, hfU', hf⟩
      refine Finset.mem_erase.mpr ⟨fun hEq => hv_out (hEq ▸ hw), ?_⟩
      exact Finset.mem_filter.mpr ⟨hwu, f, hsub hfU', hf⟩
    have hact_drop : (act U').card + 1 ≤ (act U).card := by
      have h1 := Finset.card_le_card hact_sub
      rw [Finset.card_erase_of_mem hv_in] at h1
      have hpos : 0 < (act U).card := Finset.card_pos.mpr ⟨v, hv_in⟩
      omega
    have hact_dropR : ((act U').card : ℝ) + 1 ≤ ((act U).card : ℝ) := by exact_mod_cast hact_drop
    have hU'_good : U' ∈ GoodSub := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hsub.trans hU_sub_Fc), ?_⟩
      have hstep : (η₁ / 54) * (S.card : ℝ) * ((S.card : ℝ) - ((act U).card : ℝ)) +
            (η₁ / 54) * (S.card : ℝ) ≤
          (η₁ / 54) * (S.card : ℝ) * ((S.card : ℝ) - ((act U').card : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left
          (show ((S.card : ℝ) - ((act U).card : ℝ)) + 1 ≤ (S.card : ℝ) - ((act U').card : ℝ) by linarith)
          (by positivity : (0 : ℝ) ≤ (η₁ / 54) * (S.card : ℝ))
        linarith
      linarith
    have hmin := hU_min U' hU'_good
    omega
  refine ⟨U, hU_sub_F, hU_lb, ⟨c, hU_rain⟩, ?_⟩
  intro e he
  rcases hU_rain e he with ⟨hc0, hc1, hc2⟩
  refine ⟨?_, ?_, ?_⟩
  · -- Slot 1 degree
    let U' := U.filter (fun f => f.1 ≠ e.1)
    have hpart : (U.filter (fun f => f.1 = e.1)).card + U'.card = U.card := by
      simpa only [Finset.card_eq_sum_ones, U'] using
        Finset.sum_filter_add_sum_filter_not U (fun f => f.1 = e.1) (fun _ => 1)
    have hdiff : ((U.filter (fun f => f.1 = e.1)).card : ℝ) = (U.card : ℝ) - (U'.card : ℝ) := by
      have hR : ((U.filter (fun f => f.1 = e.1)).card : ℝ) + (U'.card : ℝ) = (U.card : ℝ) := by
        exact_mod_cast hpart
      linarith
    have hlt : U'.card < U.card := by
      have hpos : 0 < (U.filter (fun f => f.1 = e.1)).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
      omega
    have hv_in : e.1 ∈ act U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, Or.inl rfl⟩
    have hv_out : e.1 ∉ act U' := by
      intro hmem
      rcases Finset.mem_filter.mp hmem with ⟨_, f, hfU', hf1 | hf2 | hf3⟩
      · exact (Finset.mem_filter.mp hfU').2 hf1
      · have hfc := (hU_rain f (Finset.mem_filter.mp hfU').1).2.1
        rw [hf2, hc0] at hfc; exact absurd hfc (by decide)
      · have hfc := (hU_rain f (Finset.mem_filter.mp hfU').1).2.2
        rw [hf3, hc0] at hfc; exact absurd hfc (by decide)
    rw [hdiff]
    exact hpeel U' e.1 (Finset.filter_subset _ _) hv_in hv_out hlt
  · -- Slot 2 degree
    let U' := U.filter (fun f => f.2.1 ≠ e.2.1)
    have hpart : (U.filter (fun f => f.2.1 = e.2.1)).card + U'.card = U.card := by
      simpa only [Finset.card_eq_sum_ones, U'] using
        Finset.sum_filter_add_sum_filter_not U (fun f => f.2.1 = e.2.1) (fun _ => 1)
    have hdiff : ((U.filter (fun f => f.2.1 = e.2.1)).card : ℝ) = (U.card : ℝ) - (U'.card : ℝ) := by
      have hR : ((U.filter (fun f => f.2.1 = e.2.1)).card : ℝ) + (U'.card : ℝ) = (U.card : ℝ) := by
        exact_mod_cast hpart
      linarith
    have hlt : U'.card < U.card := by
      have hpos : 0 < (U.filter (fun f => f.2.1 = e.2.1)).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
      omega
    have hv_in : e.2.1 ∈ act U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, Or.inr (Or.inl rfl)⟩
    have hv_out : e.2.1 ∉ act U' := by
      intro hmem
      rcases Finset.mem_filter.mp hmem with ⟨_, f, hfU', hf1 | hf2 | hf3⟩
      · have hfc := (hU_rain f (Finset.mem_filter.mp hfU').1).1
        rw [hf1, hc1] at hfc; exact absurd hfc (by decide)
      · exact (Finset.mem_filter.mp hfU').2 hf2
      · have hfc := (hU_rain f (Finset.mem_filter.mp hfU').1).2.2
        rw [hf3, hc1] at hfc; exact absurd hfc (by decide)
    rw [hdiff]
    exact hpeel U' e.2.1 (Finset.filter_subset _ _) hv_in hv_out hlt
  · -- Slot 3 degree
    let U' := U.filter (fun f => f.2.2 ≠ e.2.2)
    have hpart : (U.filter (fun f => f.2.2 = e.2.2)).card + U'.card = U.card := by
      simpa only [Finset.card_eq_sum_ones, U'] using
        Finset.sum_filter_add_sum_filter_not U (fun f => f.2.2 = e.2.2) (fun _ => 1)
    have hdiff : ((U.filter (fun f => f.2.2 = e.2.2)).card : ℝ) = (U.card : ℝ) - (U'.card : ℝ) := by
      have hR : ((U.filter (fun f => f.2.2 = e.2.2)).card : ℝ) + (U'.card : ℝ) = (U.card : ℝ) := by
        exact_mod_cast hpart
      linarith
    have hlt : U'.card < U.card := by
      have hpos : 0 < (U.filter (fun f => f.2.2 = e.2.2)).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
      omega
    have hv_in : e.2.2 ∈ act U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, Or.inr (Or.inr rfl)⟩
    have hv_out : e.2.2 ∉ act U' := by
      intro hmem
      rcases Finset.mem_filter.mp hmem with ⟨_, f, hfU', hf1 | hf2 | hf3⟩
      · have hfc := (hU_rain f (Finset.mem_filter.mp hfU').1).1
        rw [hf1, hc2] at hfc; exact absurd hfc (by decide)
      · have hfc := (hU_rain f (Finset.mem_filter.mp hfU').1).2.1
        rw [hf2, hc2] at hfc; exact absurd hfc (by decide)
      · exact (Finset.mem_filter.mp hfU').2 hf3
    rw [hdiff]
    exact hpeel U' e.2.2 (Finset.filter_subset _ _) hv_in hv_out hlt

end OMA.Proof_Erdos101_Up89235_H1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R3_H1_R2.H1 :=
  OMA.Proof_Erdos101_Up89235_H1.solution_aux
