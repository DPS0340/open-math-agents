import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1_H2_R3_H2_R2

/-!
# Proof of Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R1.H2.R3.H2.R2.H1

High-codegree anchor-pair extraction by Cauchy-Schwarz cherry double-counting:
1. Project `T₁` onto the bipartite graph `E := T₁.image (fun e => (e.1, e.2.1)) ⊆ W × W`.
   By `ExplicitDisjoint.inj₂`, `E.card = T₁.card ≥ (η / 54) * |W| ^ 2`.
2. Let `deg y := |{x ∈ W.attach | (x, y) ∈ E}|`. Then `∑ y, deg y = E.card` and
   `∑_{x₁ ≠ x₂} cn(x₁, x₂) = ∑ y, (deg y ^ 2 - deg y)`.
3. By Cauchy-Schwarz, `∑ y, deg y ^ 2 ≥ E.card ^ 2 / |W| ≥ (η ^ 2 / 2916) * |W| ^ 3`.
   Since `E.card ≤ |W| ^ 2`, for `|W| ≥ ⌈6000 / η ^ 2⌉ + 1` we have
   `∑_{x₁ ≠ x₂} cn(x₁, x₂) ≥ (η ^ 2 / 6000) * |W| ^ 3`.
4. Averaging over the at most `|W| ^ 2` ordered distinct pairs `(x₁, x₂)` yields
   `x₁ ≠ x₂` with `cn(x₁, x₂) ≥ (η ^ 2 / 6000) * |W|`.
-/

namespace OMA.Proof_Erdos101_Up103480_H1

open EuclideanGeometry Finset SimpleGraph.TripartiteFromTriangles
open scoped Classical BigOperators

private lemma sq_sum_le_card_mul_sum_sq_real {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  have h0 : (0 : ℝ) ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hexp : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * ((s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 - (∑ x ∈ s, f x) ^ 2) := by
    have h1 : ∀ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
        (s.card : ℝ) * (f x) ^ 2 - 2 * f x * ∑ y ∈ s, f y + ∑ y ∈ s, (f y) ^ 2 := by
      intro x _
      have hsq : ∀ y ∈ s, (f x - f y) ^ 2 = (f x) ^ 2 - 2 * f x * f y + (f y) ^ 2 :=
        fun y _ => by ring
      rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : ∑ x ∈ s, 2 * f x * ∑ y ∈ s, f y = 2 * (∑ x ∈ s, f x) ^ 2 := by
      have : ∀ x ∈ s, 2 * f x * ∑ y ∈ s, f y = (2 * ∑ y ∈ s, f y) * f x := fun x _ => by ring
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum]; ring
    rw [hmid]; ring
  linarith

theorem solution_aux :
    OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1_H2_R3_H2_R2.H1 := by
  intro η hη
  refine ⟨Nat.ceil (6000 / η ^ 2) + 1, ?_⟩
  intro W T₁ hN hdisj hT₁ _
  have hW_pos : 0 < W.card := by omega
  have hW_real_pos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr hW_pos
  have h6000 : (6000 : ℝ) ≤ η ^ 2 * (W.card : ℝ) := by
    have h1 : 6000 / η ^ 2 ≤ (Nat.ceil (6000 / η ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (6000 / η ^ 2) : ℝ) ≤ (W.card : ℝ) := by
      exact_mod_cast (show Nat.ceil (6000 / η ^ 2) ≤ W.card by omega)
    have h3 : 6000 / η ^ 2 ≤ (W.card : ℝ) := h1.trans h2
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ η ^ 2)
    rwa [mul_div_cancel₀ _ (by positivity)] at h4
  let A : Finset W := W.attach
  have hA_card : A.card = W.card := Finset.card_attach
  let E : Finset (W × W) := T₁.image (fun e => (e.1, e.2.1))
  have hE_card : E.card = T₁.card := by
    refine Finset.card_image_of_injOn ?_
    rintro ⟨a₁, b₁, c₁⟩ he₁ ⟨a₂, b₂, c₂⟩ he₂ heq
    rcases Prod.mk.inj heq with ⟨h1, h2⟩
    dsimp only at h1 h2
    subst h1; subst h2
    have h3 : c₁ = c₂ := hdisj.inj₂ he₁ he₂
    subst h3; rfl
  have hE_mem : ∀ x y : W, (x, y) ∈ E ↔ ∃ w : W, (x, y, w) ∈ T₁ := by
    intro x y
    simp only [E, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, b, c⟩, hmem, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨c, hmem⟩
    · rintro ⟨w, hmem⟩
      exact ⟨(x, y, w), hmem, rfl⟩
  have hE_sub : E ⊆ A ×ˢ A := by
    intro p _
    exact Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩
  have hE_ub : (E.card : ℝ) ≤ (W.card : ℝ) ^ 2 := by
    have h1 : E.card ≤ (A ×ˢ A).card := Finset.card_le_card hE_sub
    rw [Finset.card_product, hA_card, ← sq] at h1
    exact_mod_cast h1
  let deg (y : W) : ℕ := (A.filter (fun x => (x, y) ∈ E)).card
  let cn (c : W × W) : ℕ := (A.filter (fun y => (c.1, y) ∈ E ∧ (c.2, y) ∈ E)).card
  let Off : Finset (W × W) := (A ×ˢ A).filter (fun c => c.1 ≠ c.2)
  have hsum_deg : ∑ y ∈ A, deg y = E.card := by
    have hE_eq : E = A.biUnion (fun y => (A.filter (fun x => (x, y) ∈ E)).image (fun x : W => (x, y))) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      constructor
      · intro hxy
        exact ⟨y, Finset.mem_attach _ _, x, ⟨Finset.mem_attach _ _, hxy⟩, rfl⟩
      · rintro ⟨_, _, _, ⟨_, hx'⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact hx'
    have hdisj_bi : (A : Set W).PairwiseDisjoint
        (fun y => (A.filter (fun x => (x, y) ∈ E)).image (fun x : W => (x, y))) := by
      intro y₁ _ y₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro z h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).2.symm
    rw [hE_eq, Finset.card_biUnion hdisj_bi]
    refine Finset.sum_congr rfl fun y _ =>
      (Finset.card_image_of_injective _ fun (x₁ : W) (x₂ : W) h => (Prod.mk.inj h).1).symm
  have hcherries : ∑ c ∈ Off, (cn c : ℝ) = ∑ y ∈ A, ((deg y : ℝ) ^ 2 - (deg y : ℝ)) := by
    have hnat : ∑ c ∈ Off, cn c = ∑ y ∈ A, (deg y * deg y - deg y) := by
      have h1 : ∑ c ∈ Off, cn c = ∑ c ∈ Off, ∑ y ∈ A, if (c.1, y) ∈ E ∧ (c.2, y) ∈ E then 1 else 0 := by
        refine Finset.sum_congr rfl fun c _ => ?_
        dsimp only [cn]; rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun y _ => by split_ifs <;> rfl
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      let Ny : Finset W := A.filter (fun x => (x, y) ∈ E)
      have hfilt : Off.filter (fun c => (c.1, y) ∈ E ∧ (c.2, y) ∈ E) =
          (Ny ×ˢ Ny).filter (fun c => c.1 ≠ c.2) := by
        ext ⟨a, b⟩; simp only [Off, Ny, Finset.mem_filter, Finset.mem_product]; tauto
      have hcard_off : ((Ny ×ˢ Ny).filter (fun c => c.1 ≠ c.2)).card + Ny.card = Ny.card * Ny.card := by
        have hd : Disjoint ((Ny ×ˢ Ny).filter (fun c => c.1 ≠ c.2)) (Ny.image (fun x : W => (x, x))) := by
          rw [Finset.disjoint_left]
          intro c h1 h2
          rcases Finset.mem_image.mp h2 with ⟨x, _, rfl⟩
          exact (Finset.mem_filter.mp h1).2 rfl
        have hunion : (Ny ×ˢ Ny).filter (fun c => c.1 ≠ c.2) ∪ Ny.image (fun x : W => (x, x)) = Ny ×ˢ Ny := by
          ext ⟨a, b⟩
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
          constructor
          · rintro (⟨⟨ha, hb⟩, _⟩ | ⟨x, hx, heq⟩)
            · exact ⟨ha, hb⟩
            · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨hx, hx⟩
          · rintro ⟨ha, hb⟩
            by_cases hab : a = b
            · right; exact ⟨a, ha, by simp [hab]⟩
            · left; exact ⟨⟨ha, hb⟩, hab⟩
        have hdiag : (Ny.image (fun x : W => (x, x))).card = Ny.card :=
          Finset.card_image_of_injective _ fun (x₁ : W) (x₂ : W) h => (Prod.mk.inj h).1
        have hcu := Finset.card_union_of_disjoint hd
        rw [hunion, Finset.card_product, hdiag] at hcu
        exact hcu.symm
      have hcf : (∑ c ∈ Off, if (c.1, y) ∈ E ∧ (c.2, y) ∈ E then 1 else 0) =
          (Off.filter (fun c => (c.1, y) ∈ E ∧ (c.2, y) ∈ E)).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun c _ => by split_ifs <;> rfl
      rw [hcf, hfilt]
      dsimp only [deg, Ny] at hcard_off ⊢
      omega
    have hnatR : (∑ c ∈ Off, (cn c : ℝ)) = ∑ y ∈ A, ((deg y * deg y - deg y : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [hnatR]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hle : deg y ≤ deg y * deg y := Nat.le_mul_self (deg y)
    rw [Nat.cast_sub hle, Nat.cast_mul, sq]
  have hcs := sq_sum_le_card_mul_sum_sq_real A (fun y => (deg y : ℝ))
  have hsum_deg_real : ∑ y ∈ A, (deg y : ℝ) = (E.card : ℝ) := by exact_mod_cast hsum_deg
  rw [hsum_deg_real, hA_card] at hcs
  have hE_lb : (η / 54) * (W.card : ℝ) ^ 2 ≤ (E.card : ℝ) := by rw [hE_card]; exact hT₁
  have hsq_lb : (η ^ 2 / 2916) * (W.card : ℝ) ^ 3 ≤ ∑ y ∈ A, (deg y : ℝ) ^ 2 := by
    have hsq1 : ((η / 54) * (W.card : ℝ) ^ 2) ^ 2 ≤ (E.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hE_lb 2
    have hmul : (W.card : ℝ) * ((η ^ 2 / 2916) * (W.card : ℝ) ^ 3) ≤
        (W.card : ℝ) * ∑ y ∈ A, (deg y : ℝ) ^ 2 := by
      have heq : (W.card : ℝ) * ((η ^ 2 / 2916) * (W.card : ℝ) ^ 3) =
          ((η / 54) * (W.card : ℝ) ^ 2) ^ 2 := by ring
      linarith
    exact le_of_mul_le_mul_left hmul hW_real_pos
  have hsum_cn_lb : (η ^ 2 / 6000) * (W.card : ℝ) ^ 3 ≤ ∑ c ∈ Off, (cn c : ℝ) := by
    rw [hcherries, Finset.sum_sub_distrib, hsum_deg_real]
    have hgap : (W.card : ℝ) ^ 2 ≤ (η ^ 2 / 2916 - η ^ 2 / 6000) * (W.card : ℝ) ^ 3 := by
      have h1 : (1 : ℝ) ≤ (η ^ 2 / 2916 - η ^ 2 / 6000) * (W.card : ℝ) := by
        have : (η ^ 2 / 2916 - η ^ 2 / 6000) * (W.card : ℝ) =
            (3084 / 17496000 : ℝ) * (η ^ 2 * (W.card : ℝ)) := by ring
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (W.card : ℝ))
      linarith
    linarith
  have hOff_le : (Off.card : ℝ) ≤ (W.card : ℝ) ^ 2 := by
    have h1 : Off.card ≤ (A ×ˢ A).card := Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_product, hA_card, ← sq] at h1
    exact_mod_cast h1
  have hOff_ne : Off.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hsum_cn_lb
    have hpos : (0 : ℝ) < (η ^ 2 / 6000) * (W.card : ℝ) ^ 3 := by positivity
    linarith
  have hex : ∃ c ∈ Off, (η ^ 2 / 6000) * (W.card : ℝ) ≤ (cn c : ℝ) := by
    by_contra hno
    push Not at hno
    have hlt : ∑ c ∈ Off, (cn c : ℝ) < ∑ _c ∈ Off, ((η ^ 2 / 6000) * (W.card : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hOff_ne hno
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hub : (Off.card : ℝ) * ((η ^ 2 / 6000) * (W.card : ℝ)) ≤
        (W.card : ℝ) ^ 2 * ((η ^ 2 / 6000) * (W.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hOff_le (by positivity)
    have heq : (W.card : ℝ) ^ 2 * ((η ^ 2 / 6000) * (W.card : ℝ)) =
        (η ^ 2 / 6000) * (W.card : ℝ) ^ 3 := by ring
    linarith
  obtain ⟨⟨x₁, x₂⟩, hcOff, hcn⟩ := hex
  have hne : x₁ ≠ x₂ := (Finset.mem_filter.mp hcOff).2
  refine ⟨x₁, x₂, hne, ?_⟩
  have hfilt_eq : A.filter (fun y => (x₁, y) ∈ E ∧ (x₂, y) ∈ E) =
      W.attach.filter (fun y => (∃ w, (x₁, y, w) ∈ T₁) ∧ (∃ w, (x₂, y, w) ∈ T₁)) := by
    ext y
    simp only [A, Finset.mem_filter, hE_mem]
  simpa only [cn, hfilt_eq] using hcn

end OMA.Proof_Erdos101_Up103480_H1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1_H2_R3_H2_R2.H1 :=
  OMA.Proof_Erdos101_Up103480_H1.solution_aux
