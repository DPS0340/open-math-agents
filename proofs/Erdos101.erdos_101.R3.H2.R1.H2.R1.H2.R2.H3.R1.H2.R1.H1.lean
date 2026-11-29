import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2_H3_R1_H2_R1

/-!
# Proof of Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R2.H3.R1.H2.R1.H1

Key linear-algebra lemma (`coords_mem_subfield_of_two_lines`): if a point `p ∈ ℝ²` lies on two
distinct affine lines `line[ℝ, a, b] ≠ line[ℝ, c, d]` whose endpoints `a, b, c, d` all have
coordinates in a subfield `F : Subfield ℝ`, then Cramer's rule gives `∀ t, p t ∈ F`.

Applying this lemma twice:
1. For any subfield `F` containing the coordinates of all `b ∈ B` with `(χ b).1 ∈ {i, k}`, every
   `q ∈ U i ∪ U k` lies on two distinct witness lines with endpoints in `F²`, so `∀ t, q t ∈ F`.
2. Every transversal `L ∈ G` contains distinct points `q₁ ∈ U i` and `q₂ ∈ U k`
   (since `Disjoint (U i) (U k)`), so `L = line[ℝ, q₁, q₂]` has endpoints in `F²`.
3. Thus any `p ∈ V` on `L ∈ G` with some `p t ∉ F` cannot lie on any other `L' ∈ G`,
   making `L ↦ p` an injection from the filtered subfamily into `V`, giving `card ≤ V.card`.
-/

namespace OMA.Proof_Erdos101_Up100393_H1

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

private lemma affineSubspace_eq_of_direction_eq {s₁ s₂ : AffineSubspace ℝ ℝ²}
    {p : ℝ²} (hp1 : p ∈ s₁) (hp2 : p ∈ s₂) (hdir : s₁.direction = s₂.direction) :
    s₁ = s₂ := by
  ext q
  constructor
  · intro hq
    have hv : q -ᵥ p ∈ s₂.direction := hdir ▸ AffineSubspace.vsub_mem_direction hq hp1
    simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hv hp2
  · intro hq
    have hv : q -ᵥ p ∈ s₁.direction := hdir.symm ▸ AffineSubspace.vsub_mem_direction hq hp2
    simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hv hp1

private lemma line_eq_of_mem_mem_ne {L : AffineSubspace ℝ ℝ²} {V : Set ℝ²}
    (hL : L ∈ linesWithPointsFor 4 V) {x y : ℝ²} (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) :
    line[ℝ, x, y] = L := by
  have hsub : line[ℝ, x, y] ≤ L := affineSpan_le.mpr (Set.pair_subset hx hy)
  have hfin1 : Module.finrank ℝ line[ℝ, x, y].direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hne)]
  obtain ⟨p, _, q, _, hpq, hEq⟩ := hL.1
  have hfinL : Module.finrank ℝ L.direction = 1 := by
    rw [← hEq, direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hpq)]
  have hdir_le : line[ℝ, x, y].direction ≤ L.direction := AffineSubspace.direction_le hsub
  have hdir_eq : line[ℝ, x, y].direction = L.direction :=
    Submodule.eq_of_le_of_finrank_eq hdir_le (hfin1.trans hfinL.symm)
  exact affineSubspace_eq_of_direction_eq (left_mem_affineSpan_pair ℝ x y) hx hdir_eq

private lemma coords_mem_subfield_of_two_lines {F : Subfield ℝ} {a b c d p : ℝ²}
    (ha : ∀ t, a t ∈ F) (hb : ∀ t, b t ∈ F) (hc : ∀ t, c t ∈ F) (hd : ∀ t, d t ∈ F)
    (hp1 : p ∈ line[ℝ, a, b]) (hp2 : p ∈ line[ℝ, c, d])
    (hne : line[ℝ, a, b] ≠ line[ℝ, c, d]) :
    ∀ t : Fin 2, p t ∈ F := by
  obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp1
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp2
  have hp_ab0 : p 0 = a 0 + s * (b 0 - a 0) := by
    have := congrArg (fun x : ℝ² => x 0) hs.symm
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at this
    linarith
  have hp_ab1 : p 1 = a 1 + s * (b 1 - a 1) := by
    have := congrArg (fun x : ℝ² => x 1) hs.symm
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at this
    linarith
  have hp_cd0 : p 0 = c 0 + u * (d 0 - c 0) := by
    have := congrArg (fun x : ℝ² => x 0) hu.symm
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at this
    linarith
  have hp_cd1 : p 1 = c 1 + u * (d 1 - c 1) := by
    have := congrArg (fun x : ℝ² => x 1) hu.symm
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at this
    linarith
  by_cases hab : a = b
  · subst hab
    intro t; fin_cases t
    · change p 0 ∈ F
      have : p 0 = a 0 := by linarith
      rw [this]; exact ha 0
    · change p 1 ∈ F
      have : p 1 = a 1 := by linarith
      rw [this]; exact ha 1
  · by_cases hcd : c = d
    · subst hcd
      intro t; fin_cases t
      · change p 0 ∈ F
        have : p 0 = c 0 := by linarith
        rw [this]; exact hc 0
      · change p 1 ∈ F
        have : p 1 = c 1 := by linarith
        rw [this]; exact hc 1
    · let det : ℝ := (b 0 - a 0) * (d 1 - c 1) - (b 1 - a 1) * (d 0 - c 0)
      have hdet : det ≠ 0 := by
        intro hdet0
        have hcol : ∃ r : ℝ, d -ᵥ c = r • (b -ᵥ a) := by
          by_cases h0 : b 0 - a 0 ≠ 0
          · refine ⟨(d 0 - c 0) / (b 0 - a 0), ?_⟩
            ext j; fin_cases j
            · change (d -ᵥ c) 0 = ((((d 0 - c 0) / (b 0 - a 0)) • (b -ᵥ a)) : ℝ²) 0
              simp only [vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
              field_simp [h0]
            · change (d -ᵥ c) 1 = ((((d 0 - c 0) / (b 0 - a 0)) • (b -ᵥ a)) : ℝ²) 1
              simp only [vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
              have : (b 0 - a 0) * (d 1 - c 1) = (b 1 - a 1) * (d 0 - c 0) := by
                dsimp [det] at hdet0; linarith
              field_simp [h0]; linarith
          · push Not at h0
            have h1 : b 1 - a 1 ≠ 0 := by
              intro h10
              apply hab; ext j; fin_cases j
              · change a 0 = b 0; linarith
              · change a 1 = b 1; linarith
            refine ⟨(d 1 - c 1) / (b 1 - a 1), ?_⟩
            ext j; fin_cases j
            · change (d -ᵥ c) 0 = ((((d 1 - c 1) / (b 1 - a 1)) • (b -ᵥ a)) : ℝ²) 0
              simp only [vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
              have hd0 : d 0 - c 0 = 0 := by
                have : (b 1 - a 1) * (d 0 - c 0) = 0 := by
                  dsimp [det] at hdet0
                  linear_combination -hdet0 + (d 1 - c 1) * h0
                exact (mul_eq_zero.mp this).resolve_left h1
              rw [h0, hd0, mul_zero]
            · change (d -ᵥ c) 1 = ((((d 1 - c 1) / (b 1 - a 1)) • (b -ᵥ a)) : ℝ²) 1
              simp only [vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
              field_simp [h1]
        obtain ⟨r, hr⟩ := hcol
        have hr' : c -ᵥ d = r • (a -ᵥ b) := by
          rw [← neg_vsub_eq_vsub_rev d c, ← neg_vsub_eq_vsub_rev b a, hr, smul_neg]
        have hdir_le : line[ℝ, c, d].direction ≤ line[ℝ, a, b].direction := by
          rw [direction_affineSpan, vectorSpan_pair, direction_affineSpan, vectorSpan_pair,
            Submodule.span_singleton_le_iff_mem, hr']
          exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton _))
        have hfin1 : Module.finrank ℝ line[ℝ, c, d].direction = 1 := by
          rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hcd)]
        have hfin2 : Module.finrank ℝ line[ℝ, a, b].direction = 1 := by
          rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hab)]
        have hdir_eq : line[ℝ, c, d].direction = line[ℝ, a, b].direction :=
          Submodule.eq_of_le_of_finrank_eq hdir_le (hfin1.trans hfin2.symm)
        exact hne (affineSubspace_eq_of_direction_eq hp2 hp1 hdir_eq).symm
      have hs_eq : s = ((c 0 - a 0) * (d 1 - c 1) - (c 1 - a 1) * (d 0 - c 0)) / det := by
        have hmul : s * det = (c 0 - a 0) * (d 1 - c 1) - (c 1 - a 1) * (d 0 - c 0) := by
          dsimp [det]
          linear_combination (d 1 - c 1) * (hp_cd0 - hp_ab0) - (d 0 - c 0) * (hp_cd1 - hp_ab1)
        exact (eq_div_iff hdet).mpr hmul
      have hdetF : det ∈ F :=
        F.sub_mem (F.mul_mem (F.sub_mem (hb 0) (ha 0)) (F.sub_mem (hd 1) (hc 1)))
          (F.mul_mem (F.sub_mem (hb 1) (ha 1)) (F.sub_mem (hd 0) (hc 0)))
      have hnumF : (c 0 - a 0) * (d 1 - c 1) - (c 1 - a 1) * (d 0 - c 0) ∈ F :=
        F.sub_mem (F.mul_mem (F.sub_mem (hc 0) (ha 0)) (F.sub_mem (hd 1) (hc 1)))
          (F.mul_mem (F.sub_mem (hc 1) (ha 1)) (F.sub_mem (hd 0) (hc 0)))
      have hsF : s ∈ F := hs_eq ▸ F.div_mem hnumF hdetF
      intro t; fin_cases t
      · change p 0 ∈ F
        rw [hp_ab0]; exact F.add_mem (ha 0) (F.mul_mem hsF (F.sub_mem (hb 0) (ha 0)))
      · change p 1 ∈ F
        rw [hp_ab1]; exact F.add_mem (ha 1) (F.mul_mem hsF (F.sub_mem (hb 1) (ha 1)))

theorem solution_aux :
    OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2_H3_R1_H2_R1.H1 := by
  intro V B χ U hUdisj hUw G hG
  let bad : AffineSubspace ℝ ℝ² → Prop := fun L =>
    ∃ p ∈ V, p ∈ L ∧ ∃ (F : Subfield ℝ) (i k : Fin 4),
      i ≠ k ∧ (∀ b ∈ B, (χ b).1 = i ∨ (χ b).1 = k → ∀ t, b t ∈ F) ∧ ∃ t, p t ∉ F
  let Gbad := G.filter bad
  have hU_mem_F : ∀ (F : Subfield ℝ) (i k : Fin 4),
      (∀ b ∈ B, (χ b).1 = i ∨ (χ b).1 = k → ∀ t, b t ∈ F) →
      ∀ r : Fin 4, (r = i ∨ r = k) → ∀ q ∈ U r, ∀ t, q t ∈ F := by
    intro F i k hBF r hr q hq
    obtain ⟨w, hwB, hwne, hq1, hq2⟩ := hUw r q hq
    have hwF : ∀ j : Fin 4, ∀ t, w j t ∈ F := fun j =>
      hBF (w j) (hwB j).1 (by rcases hr with rfl | rfl <;> simp [(hwB j).2])
    exact coords_mem_subfield_of_two_lines (hwF 0) (hwF 1) (hwF 2) (hwF 3) hq1 hq2 hwne
  have huniq : ∀ L ∈ G, ∀ p ∈ V, p ∈ L →
      (∃ (F : Subfield ℝ) (i k : Fin 4), i ≠ k ∧
        (∀ b ∈ B, (χ b).1 = i ∨ (χ b).1 = k → ∀ t, b t ∈ F) ∧ ∃ t, p t ∉ F) →
      ∀ L' ∈ G, p ∈ L' → L' = L := by
    intro L hLG p _ hpL ⟨F, i, k, hik, hBF, t₀, hpt₀⟩ L' hL'G hpL'
    by_contra hne
    obtain ⟨hL4, hLU⟩ := hG L hLG
    obtain ⟨hL'4, hL'U⟩ := hG L' hL'G
    obtain ⟨a, haU, haL⟩ := hLU i
    obtain ⟨b, hbU, hbL⟩ := hLU k
    obtain ⟨c, hcU, hcL'⟩ := hL'U i
    obtain ⟨d, hdU, hdL'⟩ := hL'U k
    have hab : a ≠ b := fun h => Finset.disjoint_left.mp (hUdisj i k hik) haU (h ▸ hbU)
    have hcd : c ≠ d := fun h => Finset.disjoint_left.mp (hUdisj i k hik) hcU (h ▸ hdU)
    have hLab : line[ℝ, a, b] = L := line_eq_of_mem_mem_ne hL4 haL hbL hab
    have hLcd : line[ℝ, c, d] = L' := line_eq_of_mem_mem_ne hL'4 hcL' hdL' hcd
    have hpF := coords_mem_subfield_of_two_lines
      (hU_mem_F F i k hBF i (Or.inl rfl) a haU)
      (hU_mem_F F i k hBF k (Or.inr rfl) b hbU)
      (hU_mem_F F i k hBF i (Or.inl rfl) c hcU)
      (hU_mem_F F i k hBF k (Or.inr rfl) d hdU)
      (hLab.symm ▸ hpL) (hLcd.symm ▸ hpL') (by rw [hLab, hLcd]; exact Ne.symm hne)
    exact hpt₀ (hpF t₀)
  let wit : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
    if h : L ∈ Gbad then (mem_filter.mp h).2.choose else 0
  have hmaps : Set.MapsTo wit (Gbad : Set (AffineSubspace ℝ ℝ²)) (V : Set ℝ²) := by
    intro L hL
    have hLGb : L ∈ Gbad := hL
    dsimp only [wit]; rw [dif_pos hLGb]
    exact (mem_filter.mp hLGb).2.choose_spec.1
  have hinj : Set.InjOn wit (Gbad : Set (AffineSubspace ℝ ℝ²)) := by
    intro L₁ h1 L₂ h2 heq
    have h1' : L₁ ∈ Gbad := h1
    have h2' : L₂ ∈ Gbad := h2
    dsimp only [wit] at heq; rw [dif_pos h1', dif_pos h2'] at heq
    have hs1 := (mem_filter.mp h1').2.choose_spec
    have hs2 := (mem_filter.mp h2').2.choose_spec
    have hp_in_L2 : (mem_filter.mp h1').2.choose ∈ L₂ := heq ▸ hs2.2.1
    exact (huniq L₁ (mem_filter.mp h1').1 _ hs1.1 hs1.2.1 hs1.2.2 L₂ (mem_filter.mp h2').1 hp_in_L2).symm
  exact Finset.card_le_card_of_injOn wit hmaps hinj

end OMA.Proof_Erdos101_Up100393_H1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2_H3_R1_H2_R1.H1 :=
  OMA.Proof_Erdos101_Up100393_H1.solution_aux
