import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R3_H3_R1_H1_R1

/-!
# Proof of Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R3.H3.R1.H1.R1.H1

Form the bipartite edge set `E = {(x, y) ∈ Vhi ×ˢ V | x ≠ y ∧ line[ℝ, x, y] ∈ Ghi}`.
1. Each `L ∈ Ghi` contains a point `p ∈ Vhi` and at least `3` points of `V`, hence at least `2`
   distinct points `y ∈ V \ {p}` with `line[ℝ, p, y] = L`. Distinct lines yield disjoint edge
   sets, so `2 * Ghi.card ≤ E.card`, giving `4 * n ^ 2 ≤ 3 * s * E.card`.
2. By Cauchy-Schwarz over `y ∈ V`, `V.card * ∑ y ∈ V, deg(y) ^ 2 ≥ E.card ^ 2`, so for
   `n ≥ 10 * s ^ 2 + 10`, the cherry count `W = ∑ y ∈ V, deg(y) * (deg(y) - 1)` satisfies
   `15 * n ^ 3 ≤ 9 * s ^ 2 * W`.
3. Since `W = ∑ c ∈ Off(Vhi), |Y(c)|` and `4 * Off(Vhi).card ≤ (2 * Vhi.card) ^ 2 ≤ n ^ 2`,
   we get `6 * n * Off(Vhi).card < s ^ 2 * ∑ c ∈ Off(Vhi), |Y(c)|`, so pigeonhole yields
   distinct `x₁, x₂ ∈ Vhi` with `6 * n ≤ s ^ 2 * |Y(x₁, x₂)|`.
-/

namespace OMA.Proof_Erdos101_Up99195_H1

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

private lemma sq_sum_le_card_mul_sum_sq_nat {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ a ∈ s, f a) ^ 2 ≤ s.card * ∑ a ∈ s, (f a) ^ 2 := by
  have hR : ((∑ a ∈ s, f a : ℕ) : ℝ) ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, ((f a : ℝ)) ^ 2 := by
    have hnn : (0 : ℝ) ≤ ∑ a ∈ s, ∑ b ∈ s, ((f a : ℝ) - (f b : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ a ∈ s, ∑ b ∈ s, ((f a : ℝ) - (f b : ℝ)) ^ 2 =
        2 * ((s.card : ℝ) * ∑ a ∈ s, (f a : ℝ) ^ 2 - (∑ a ∈ s, (f a : ℝ)) ^ 2) := by
      have h1 : ∀ a ∈ s, ∑ b ∈ s, ((f a : ℝ) - (f b : ℝ)) ^ 2 =
          (s.card : ℝ) * (f a : ℝ) ^ 2 - 2 * (f a : ℝ) * (∑ b ∈ s, (f b : ℝ)) +
            ∑ b ∈ s, (f b : ℝ) ^ 2 := by
        intro a _
        have hsub : ∀ b ∈ s, ((f a : ℝ) - (f b : ℝ)) ^ 2 =
            (f a : ℝ) ^ 2 - 2 * (f a : ℝ) * (f b : ℝ) + (f b : ℝ) ^ 2 := fun b _ => by ring
        rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    push_cast
    linarith
  exact_mod_cast hR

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

private lemma line_eq_of_span_pair {L : AffineSubspace ℝ ℝ²} {p₁ p₂ x y : ℝ²}
    (hL : L = line[ℝ, p₁, p₂]) (hx : x ∈ L) (hy : y ∈ L) (hxy : x ≠ y) :
    line[ℝ, x, y] = L := by
  have hsub : line[ℝ, x, y] ≤ L := affineSpan_le.mpr (Set.pair_subset hx hy)
  have hfin1 : Module.finrank ℝ line[ℝ, x, y].direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hxy)]
  have hdir_le : line[ℝ, x, y].direction ≤ L.direction := AffineSubspace.direction_le hsub
  have hfinL_le : Module.finrank ℝ L.direction ≤ 1 := by
    rw [hL, direction_affineSpan, vectorSpan_pair]
    by_cases h12 : p₁ = p₂
    · subst h12
      rw [vsub_self, Submodule.span_zero_singleton, finrank_bot]
      exact Nat.zero_le 1
    · rw [finrank_span_singleton (vsub_ne_zero.mpr h12)]
  have hfinL_ge : 1 ≤ Module.finrank ℝ L.direction := by
    rw [← hfin1]
    exact Submodule.finrank_mono hdir_le
  have hdir_eq : line[ℝ, x, y].direction = L.direction :=
    Submodule.eq_of_le_of_finrank_eq hdir_le (by omega)
  exact affineSubspace_eq_of_direction_eq (left_mem_affineSpan_pair ℝ x y) hx hdir_eq

theorem solution_aux :
    OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R3_H3_R1_H1_R1.H1 := by
  intro s hs
  refine ⟨10 * s ^ 2 + 10, fun n hn V Vhi hVn hVhiV h2Vhi Ghi hGhi hLhit hL3 hLline => ?_⟩
  let E : Finset (ℝ² × ℝ²) := (Vhi ×ˢ V).filter (fun xy => xy.1 ≠ xy.2 ∧ line[ℝ, xy.1, xy.2] ∈ Ghi)
  -- Step 1: 2 * Ghi.card ≤ E.card
  have hE_ge : 2 * Ghi.card ≤ E.card := by
    have hpick : ∀ L ∈ Ghi, ∃ p ∈ Vhi, p ∈ L := hLhit
    let piv : AffineSubspace ℝ ℝ² → ℝ² := fun L => if h : L ∈ Ghi then (hpick L h).choose else 0
    let F : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L =>
      ((V.filter (fun y => y ∈ L)).erase (piv L)).image (fun y => (piv L, y))
    have hF_sub : Ghi.biUnion F ⊆ E := by
      intro xy hxy
      rcases mem_biUnion.mp hxy with ⟨L, hLG, hxyF⟩
      rcases mem_image.mp hxyF with ⟨y, hy, rfl⟩
      rcases mem_erase.mp hy with ⟨hypiv, hyVL⟩
      rcases mem_filter.mp hyVL with ⟨hyV, hyL⟩
      have hpiv_spec : piv L ∈ Vhi ∧ piv L ∈ L := by
        dsimp only [piv]; rw [dif_pos hLG]; exact (hpick L hLG).choose_spec
      obtain ⟨p₁, p₂, hLp⟩ := hLline L hLG
      have hline : line[ℝ, piv L, y] = L :=
        line_eq_of_span_pair hLp hpiv_spec.2 hyL (Ne.symm hypiv)
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hpiv_spec.1, hyV⟩, Ne.symm hypiv, ?_⟩
      rw [hline]; exact hLG
    have hF_disj : (Ghi : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint F := by
      intro L₁ h1 L₂ h2 hne
      have h1' : L₁ ∈ Ghi := h1
      have h2' : L₂ ∈ Ghi := h2
      rw [Function.onFun, Finset.disjoint_left]
      intro xy hxy1 hxy2
      rcases mem_image.mp hxy1 with ⟨y₁, hy1, rfl⟩
      rcases mem_image.mp hxy2 with ⟨y₂, hy2, heq⟩
      rcases mem_erase.mp hy1 with ⟨hy1ne, hy1VL⟩
      rcases mem_erase.mp hy2 with ⟨hy2ne, hy2VL⟩
      have hp1 : piv L₁ ∈ L₁ := by dsimp only [piv]; rw [dif_pos h1']; exact (hpick L₁ h1').choose_spec.2
      have hp2 : piv L₂ ∈ L₂ := by dsimp only [piv]; rw [dif_pos h2']; exact (hpick L₂ h2').choose_spec.2
      obtain ⟨a₁, b₁, hL1p⟩ := hLline L₁ h1'
      obtain ⟨a₂, b₂, hL2p⟩ := hLline L₂ h2'
      have e1 : line[ℝ, piv L₁, y₁] = L₁ :=
        line_eq_of_span_pair hL1p hp1 (mem_filter.mp hy1VL).2 (Ne.symm hy1ne)
      have e2 : line[ℝ, piv L₂, y₂] = L₂ :=
        line_eq_of_span_pair hL2p hp2 (mem_filter.mp hy2VL).2 (Ne.symm hy2ne)
      have heq_line : line[ℝ, piv L₁, y₁] = line[ℝ, piv L₂, y₂] := by
        rcases Prod.mk.inj heq with ⟨hA, hB⟩; rw [hA, hB]
      exact hne (e1.symm.trans (heq_line.trans e2))
    have hF_card : ∀ L ∈ Ghi, 2 ≤ (F L).card := by
      intro L hLG
      have hinj : Function.Injective (fun y : ℝ² => (piv L, y)) := fun _ _ h => (Prod.mk.inj h).2
      rw [Finset.card_image_of_injective _ hinj]
      have h3 := hL3 L hLG
      have hmem : piv L ∈ V.filter (fun y => y ∈ L) := by
        have hp : piv L ∈ Vhi ∧ piv L ∈ L := by
          dsimp only [piv]; rw [dif_pos hLG]; exact (hpick L hLG).choose_spec
        exact mem_filter.mpr ⟨hVhiV hp.1, hp.2⟩
      rw [Finset.card_erase_of_mem hmem]
      omega
    calc 2 * Ghi.card = ∑ _L ∈ Ghi, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ L ∈ Ghi, (F L).card := sum_le_sum hF_card
      _ = (Ghi.biUnion F).card := (Finset.card_biUnion hF_disj).symm
      _ ≤ E.card := card_le_card hF_sub
  -- Step 2: Double-count cherries over Off := {(x₁, x₂) ∈ Vhi ×ˢ Vhi | x₁ ≠ x₂}
  let deg (y : ℝ²) : ℕ := (Vhi.filter (fun x => (x, y) ∈ E)).card
  let Yof (c : ℝ² × ℝ²) : Finset ℝ² := V.filter (fun y => (c.1, y) ∈ E ∧ (c.2, y) ∈ E)
  let Off := (Vhi ×ˢ Vhi).filter (fun c => c.1 ≠ c.2)
  have hsum_deg : ∑ y ∈ V, deg y = E.card := by
    have hE_eq : E = V.biUnion (fun y => (Vhi.filter (fun x => (x, y) ∈ E)).image (fun x => (x, y))) := by
      ext ⟨x, y⟩
      simp only [mem_biUnion, mem_image, mem_filter]
      constructor
      · intro hxy
        rcases mem_product.mp (mem_filter.mp hxy).1 with ⟨hx, hy⟩
        exact ⟨y, hy, x, ⟨hx, hxy⟩, rfl⟩
      · rintro ⟨y', _, x', ⟨_, hx'⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact hx'
    have hdisj : (V : Set ℝ²).PairwiseDisjoint
        (fun y => (Vhi.filter (fun x => (x, y) ∈ E)).image (fun x => (x, y))) := by
      intro y₁ _ y₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro z h1 h2
      rcases mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases mem_image.mp h2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).2.symm
    rw [hE_eq, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun y _ => (Finset.card_image_of_injective _ fun (x₁ : ℝ²) (x₂ : ℝ²) h => (Prod.mk.inj h).1).symm
  have hcherries : ∑ c ∈ Off, (Yof c).card + E.card = ∑ y ∈ V, (deg y) ^ 2 := by
    have hnat : ∑ c ∈ Off, (Yof c).card = ∑ y ∈ V, (deg y * deg y - deg y) := by
      have h1 : ∑ c ∈ Off, (Yof c).card =
          ∑ c ∈ Off, ∑ y ∈ V, if (c.1, y) ∈ E ∧ (c.2, y) ∈ E then 1 else 0 := by
        refine sum_congr rfl fun c _ => ?_
        dsimp only [Yof]
        rw [Finset.card_filter]
      rw [h1, Finset.sum_comm]
      refine sum_congr rfl fun y _ => ?_
      let Ny : Finset ℝ² := Vhi.filter (fun x => (x, y) ∈ E)
      have hfilt : Off.filter (fun c => (c.1, y) ∈ E ∧ (c.2, y) ∈ E) =
          (Ny ×ˢ Ny).filter (fun c => c.1 ≠ c.2) := by
        ext ⟨a, b⟩; simp only [Off, Ny, mem_filter, mem_product]; tauto
      have hcard_off : ((Ny ×ˢ Ny).filter (fun c => c.1 ≠ c.2)).card + Ny.card = Ny.card * Ny.card := by
        have hdisj : Disjoint ((Ny ×ˢ Ny).filter (fun c => c.1 ≠ c.2)) (Ny.image (fun x : ℝ² => (x, x))) := by
          rw [Finset.disjoint_left]
          intro c h1 h2
          rcases mem_image.mp h2 with ⟨x, _, rfl⟩
          exact (mem_filter.mp h1).2 rfl
        have hunion : (Ny ×ˢ Ny).filter (fun c => c.1 ≠ c.2) ∪ Ny.image (fun x : ℝ² => (x, x)) = Ny ×ˢ Ny := by
          ext ⟨a, b⟩
          simp only [mem_union, mem_filter, mem_product, mem_image]
          constructor
          · rintro (⟨⟨ha, hb⟩, _⟩ | ⟨x, hx, heq⟩)
            · exact ⟨ha, hb⟩
            · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨hx, hx⟩
          · rintro ⟨ha, hb⟩
            by_cases hab : a = b
            · right; exact ⟨a, ha, by simp [hab]⟩
            · left; exact ⟨⟨ha, hb⟩, hab⟩
        have hdiag : (Ny.image (fun x : ℝ² => (x, x))).card = Ny.card :=
          Finset.card_image_of_injective _ fun (x₁ : ℝ²) (x₂ : ℝ²) h => (Prod.mk.inj h).1
        have hcu := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_product, hdiag] at hcu
        exact hcu.symm
      have hcf : (∑ c ∈ Off, if (c.1, y) ∈ E ∧ (c.2, y) ∈ E then 1 else 0) =
          (Off.filter (fun c => (c.1, y) ∈ E ∧ (c.2, y) ∈ E)).card :=
        (Finset.card_filter _ _).symm
      rw [hcf, hfilt]
      dsimp only [deg, Ny] at hcard_off ⊢
      omega
    rw [hnat, ← hsum_deg, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    have hle : deg y ≤ deg y * deg y := Nat.le_mul_self (deg y)
    rw [sq]; omega
  -- Step 3: Cauchy-Schwarz and pigeonhole
  have hcs := sq_sum_le_card_mul_sum_sq_nat V deg
  rw [hsum_deg] at hcs
  have h3sE : 4 * n ^ 2 ≤ 3 * s * E.card := by nlinarith
  have h9sq : 16 * n ^ 4 ≤ 9 * s ^ 2 * (n * ∑ y ∈ V, (deg y) ^ 2) := by
    have h1 : (4 * n ^ 2) ^ 2 ≤ (3 * s * E.card) ^ 2 := Nat.pow_le_pow_left h3sE 2
    have h2 : V.card * ∑ y ∈ V, (deg y) ^ 2 ≤ n * ∑ y ∈ V, (deg y) ^ 2 := Nat.mul_le_mul_right _ hVn
    nlinarith
  have hsum_sq_lb : 16 * n ^ 3 ≤ 9 * s ^ 2 * ∑ y ∈ V, (deg y) ^ 2 := by
    have hmul : n * (16 * n ^ 3) ≤ n * (9 * s ^ 2 * ∑ y ∈ V, (deg y) ^ 2) := by
      have e1 : n * (16 * n ^ 3) = 16 * n ^ 4 := by ring
      have e2 : n * (9 * s ^ 2 * ∑ y ∈ V, (deg y) ^ 2) = 9 * s ^ 2 * (n * ∑ y ∈ V, (deg y) ^ 2) := by ring
      omega
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hE_ub : E.card ≤ n ^ 2 := by
    have h1 : E.card ≤ (Vhi ×ˢ V).card := card_le_card (filter_subset _ _)
    rw [card_product] at h1
    have hVhi_le : Vhi.card ≤ n := by omega
    nlinarith
  have hW_lb : 15 * n ^ 3 ≤ 9 * s ^ 2 * ∑ c ∈ Off, (Yof c).card := by
    have hsub : 9 * s ^ 2 * E.card ≤ n ^ 3 := by
      have h1 : 9 * s ^ 2 * E.card ≤ 9 * s ^ 2 * n ^ 2 := Nat.mul_le_mul_left _ hE_ub
      have h2 : 9 * s ^ 2 * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right _ (by omega)
      have h3 : n * n ^ 2 = n ^ 3 := by ring
      omega
    have heq : 9 * s ^ 2 * ∑ c ∈ Off, (Yof c).card + 9 * s ^ 2 * E.card =
        9 * s ^ 2 * ∑ y ∈ V, (deg y) ^ 2 := by
      rw [← mul_add, hcherries]
    omega
  have hOff_ub : 4 * Off.card ≤ n ^ 2 := by
    have h1 : Off.card ≤ Vhi.card * Vhi.card := (card_le_card (filter_subset _ _)).trans_eq (card_product Vhi Vhi)
    nlinarith
  have hpig : ∃ c ∈ Off, 6 * n ≤ s ^ 2 * (Yof c).card := by
    by_contra hno
    push Not at hno
    have hsum_ub : s ^ 2 * ∑ c ∈ Off, (Yof c).card ≤ Off.card * (6 * n) := by
      rw [Finset.mul_sum]
      calc ∑ c ∈ Off, s ^ 2 * (Yof c).card
          ≤ ∑ _c ∈ Off, (6 * n) := sum_le_sum fun c hc => (hno c hc).le
        _ = Off.card * (6 * n) := by rw [sum_const, smul_eq_mul]
    have h4 : 4 * (9 * s ^ 2 * ∑ c ∈ Off, (Yof c).card) ≤ 54 * n ^ 3 := by
      calc 4 * (9 * s ^ 2 * ∑ c ∈ Off, (Yof c).card)
          = 36 * (s ^ 2 * ∑ c ∈ Off, (Yof c).card) := by ring
        _ ≤ 36 * (Off.card * (6 * n)) := Nat.mul_le_mul_left 36 hsum_ub
        _ = 54 * ((4 * Off.card) * n) := by ring
        _ ≤ 54 * (n ^ 2 * n) := Nat.mul_le_mul_left 54 (Nat.mul_le_mul_right n hOff_ub)
        _ = 54 * n ^ 3 := by ring
    have hn3_pos : 0 < n ^ 3 := pow_pos (by omega) 3
    omega
  obtain ⟨⟨x₁, x₂⟩, hcOff, hYcard⟩ := hpig
  rcases mem_filter.mp hcOff with ⟨hcprod, hxne⟩
  rcases mem_product.mp hcprod with ⟨hx1, hx2⟩
  refine ⟨x₁, hx1, x₂, hx2, hxne, Yof (x₁, x₂), filter_subset _ _, hYcard, ?_⟩
  intro y hy
  rcases mem_filter.mp hy with ⟨_, h1E, h2E⟩
  rcases mem_filter.mp h1E with ⟨_, h1ne, h1L⟩
  rcases mem_filter.mp h2E with ⟨_, h2ne, h2L⟩
  exact ⟨Ne.symm h1ne, Ne.symm h2ne, h1L, h2L⟩

end OMA.Proof_Erdos101_Up99195_H1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R3_H3_R1_H1_R1.H1 :=
  OMA.Proof_Erdos101_Up99195_H1.solution_aux
