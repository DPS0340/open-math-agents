import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1_H2_R3_H2_R2

/-!
# Proof of Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R1.H2.R3.H2.R2.H1

Project `T₁ ⊆ S × S × S` onto `E = {(e.1, e.2.1) | e ∈ T₁} ⊆ S.attach ×ˢ S.attach`.
By `ExplicitDisjoint T₁`, the third coordinate is uniquely determined by the first two, so
`E.card = T₁.card ≥ (ρ / 2) * n ^ 2`.
Double-counting cherries `((x₁, x₂), y)` with `x₁ ≠ x₂` and Cauchy-Schwarz over `y ∈ S.attach`
gives `∑_{c ∈ Off} cn(c) = ∑_y (deg(y)^2 - deg(y)) ≥ (ρ^2 / 4) * n^3 - n^2 ≥ (ρ^2 / 8) * n^3`
for `n ≥ ⌈8 / ρ^2⌉ + 2`. Since `Off` is nonempty and `Off.card ≤ n^2`, pigeonhole yields distinct
`x₁ ≠ x₂` with `cn(x₁, x₂) ≥ (ρ^2 / 8) * n`.
-/

namespace OMA.Proof_Erdos101_Up100775_H1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped Classical

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ a ∈ s, f a) ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, (f a) ^ 2 := by
  have hnn : (0 : ℝ) ≤ ∑ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 =
      2 * ((s.card : ℝ) * ∑ a ∈ s, (f a) ^ 2 - (∑ a ∈ s, f a) ^ 2) := by
    have h1 : ∀ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 =
        (s.card : ℝ) * (f a) ^ 2 - 2 * f a * (∑ b ∈ s, f b) + ∑ b ∈ s, (f b) ^ 2 := by
      intro a _
      have hsub : ∀ b ∈ s, (f a - f b) ^ 2 = (f a) ^ 2 - 2 * f a * f b + (f b) ^ 2 :=
        fun b _ => by ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

theorem solution_aux :
    OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1_H2_R3_H2_R2.H1 := by
  intro ρ hρ
  refine ⟨Nat.ceil (8 / ρ ^ 2) + 2, fun S T₁ hNS hED hTcard => ?_⟩
  let A : Finset S := S.attach
  have hAcard : A.card = S.card := Finset.card_attach
  have hS_ge2 : 2 ≤ S.card := le_trans (Nat.le_add_left 2 _) hNS
  have hn_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have h8_le : 8 ≤ ρ ^ 2 * (S.card : ℝ) := by
    have h1 : 8 / ρ ^ 2 ≤ (Nat.ceil (8 / ρ ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (8 / ρ ^ 2) : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast le_trans (Nat.le_add_right _ 2) hNS
    have h3 : 8 / ρ ^ 2 ≤ (S.card : ℝ) := h1.trans h2
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < ρ ^ 2)).mp h3
    linarith
  let E : Finset (S × S) := T₁.image (fun e => (e.1, e.2.1))
  have hE_inj : Set.InjOn (fun e : S × S × S => (e.1, e.2.1)) (T₁ : Set (S × S × S)) := by
    rintro ⟨a₁, b₁, c₁⟩ h1 ⟨a₂, b₂, c₂⟩ h2 heq
    have ha : a₁ = a₂ := (Prod.mk.inj heq).1
    have hb : b₁ = b₂ := (Prod.mk.inj heq).2
    subst ha; subst hb
    have hc : c₁ = c₂ := hED.inj₂ h1 h2
    subst hc; rfl
  have hE_card : E.card = T₁.card := Finset.card_image_of_injOn hE_inj
  have hE_sub : E ⊆ A ×ˢ A := by
    intro xy _
    exact mem_product.mpr ⟨Finset.mem_attach S xy.1, Finset.mem_attach S xy.2⟩
  have hE_iff : ∀ x y : S, (x, y) ∈ E ↔ ∃ w : S, (x, y, w) ∈ T₁ := by
    intro x y
    constructor
    · intro hxy
      rcases mem_image.mp hxy with ⟨⟨a, b, c⟩, hmem, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨c, hmem⟩
    · rintro ⟨w, hw⟩
      exact mem_image.mpr ⟨(x, y, w), hw, rfl⟩
  let deg (y : S) : ℕ := (A.filter (fun x => (x, y) ∈ E)).card
  let cn (c : S × S) : ℕ := (A.filter (fun y => (c.1, y) ∈ E ∧ (c.2, y) ∈ E)).card
  let Off : Finset (S × S) := (A ×ˢ A).filter (fun c => c.1 ≠ c.2)
  have hsum_deg : ∑ y ∈ A, deg y = E.card := by
    have hE_eq : E = A.biUnion (fun y => (A.filter (fun x => (x, y) ∈ E)).image (fun x : S => (x, y))) := by
      ext ⟨x, y⟩
      simp only [mem_biUnion, mem_image, mem_filter]
      constructor
      · intro hxy
        exact ⟨y, Finset.mem_attach S y, x, ⟨Finset.mem_attach S x, hxy⟩, rfl⟩
      · rintro ⟨_, _, _, ⟨_, hx'⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact hx'
    have hdisj : (A : Set S).PairwiseDisjoint
        (fun y => (A.filter (fun x => (x, y) ∈ E)).image (fun x : S => (x, y))) := by
      intro y₁ _ y₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro z h1 h2
      rcases mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases mem_image.mp h2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).2.symm
    rw [hE_eq, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun y _ =>
      (Finset.card_image_of_injective _ fun (x₁ : S) (x₂ : S) h => (Prod.mk.inj h).1).symm
  have hcherries : ∑ c ∈ Off, (cn c : ℝ) = ∑ y ∈ A, ((deg y : ℝ) ^ 2 - (deg y : ℝ)) := by
    have hnat : ∑ c ∈ Off, cn c = ∑ y ∈ A, (deg y * deg y - deg y) := by
      have h1 : ∑ c ∈ Off, cn c = ∑ c ∈ Off, ∑ y ∈ A, if (c.1, y) ∈ E ∧ (c.2, y) ∈ E then 1 else 0 := by
        refine Finset.sum_congr rfl fun c _ => ?_
        dsimp only [cn]; rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun y _ => by split_ifs <;> rfl
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      let Ny : Finset S := A.filter (fun x => (x, y) ∈ E)
      have hfilt : Off.filter (fun c => (c.1, y) ∈ E ∧ (c.2, y) ∈ E) =
          (Ny ×ˢ Ny).filter (fun c => c.1 ≠ c.2) := by
        ext ⟨a, b⟩; simp only [Off, Ny, mem_filter, mem_product]; tauto
      have hcard_off : ((Ny ×ˢ Ny).filter (fun c => c.1 ≠ c.2)).card + Ny.card = Ny.card * Ny.card := by
        have hdisj : Disjoint ((Ny ×ˢ Ny).filter (fun c => c.1 ≠ c.2)) (Ny.image (fun x : S => (x, x))) := by
          rw [Finset.disjoint_left]
          intro c h1 h2
          rcases mem_image.mp h2 with ⟨x, _, rfl⟩
          exact (mem_filter.mp h1).2 rfl
        have hunion : (Ny ×ˢ Ny).filter (fun c => c.1 ≠ c.2) ∪ Ny.image (fun x : S => (x, x)) = Ny ×ˢ Ny := by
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
        have hdiag : (Ny.image (fun x : S => (x, x))).card = Ny.card :=
          Finset.card_image_of_injective _ fun (x₁ : S) (x₂ : S) h => (Prod.mk.inj h).1
        have hu := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_product, hdiag] at hu
        exact hu.symm
      have hcf : (∑ c ∈ Off, if (c.1, y) ∈ E ∧ (c.2, y) ∈ E then 1 else 0) =
          (Off.filter (fun c => (c.1, y) ∈ E ∧ (c.2, y) ∈ E)).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun c _ => by split_ifs <;> rfl
      rw [hcf, hfilt]
      dsimp only [deg, Ny] at hcard_off ⊢
      omega
    have hR : ∑ c ∈ Off, (cn c : ℝ) = ∑ y ∈ A, (((deg y * deg y - deg y : ℕ) : ℝ)) := by
      exact_mod_cast hnat
    rw [hR]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hle : deg y ≤ deg y * deg y := Nat.le_mul_self (deg y)
    rw [Nat.cast_sub hle, Nat.cast_mul, sq]
  have hsum_deg_R : ∑ y ∈ A, (deg y : ℝ) = (E.card : ℝ) := by exact_mod_cast hsum_deg
  have hE_lb : (ρ / 2) * (S.card : ℝ) ^ 2 ≤ (E.card : ℝ) := by rw [hE_card]; exact hTcard
  have hE_ub : (E.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
    have hnat : E.card ≤ S.card * S.card := by
      calc E.card ≤ (A ×ˢ A).card := Finset.card_le_card hE_sub
        _ = S.card * S.card := by rw [card_product, hAcard]
    have hR : (E.card : ℝ) ≤ (S.card : ℝ) * (S.card : ℝ) := by exact_mod_cast hnat
    nlinarith
  have hcs := sq_sum_le_card_mul_sum_sq A (fun y => (deg y : ℝ))
  rw [hsum_deg_R, hAcard] at hcs
  have hsum_sq_lb : (ρ ^ 2 / 4) * (S.card : ℝ) ^ 3 ≤ ∑ y ∈ A, (deg y : ℝ) ^ 2 := by
    have h1 : ((ρ / 2) * (S.card : ℝ) ^ 2) ^ 2 ≤ (E.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hE_lb 2
    have h2 : (S.card : ℝ) * ((ρ ^ 2 / 4) * (S.card : ℝ) ^ 3) ≤
        (S.card : ℝ) * ∑ y ∈ A, (deg y : ℝ) ^ 2 := by
      have heq : (S.card : ℝ) * ((ρ ^ 2 / 4) * (S.card : ℝ) ^ 3) =
          ((ρ / 2) * (S.card : ℝ) ^ 2) ^ 2 := by ring
      linarith
    exact le_of_mul_le_mul_left h2 hn_pos
  have hcherries_lb : (ρ ^ 2 / 8) * (S.card : ℝ) ^ 3 ≤ ∑ c ∈ Off, (cn c : ℝ) := by
    rw [hcherries, Finset.sum_sub_distrib, hsum_deg_R]
    have hn2_le : (S.card : ℝ) ^ 2 ≤ (ρ ^ 2 / 8) * (S.card : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_right h8_le (by positivity : (0 : ℝ) ≤ (S.card : ℝ) ^ 2)
      linarith
    linarith
  have hOff_ne : Off.Nonempty := by
    have h1 : 1 < A.card := by omega
    obtain ⟨x₁, hx1, x₂, hx2, hne⟩ := Finset.one_lt_card.mp h1
    exact ⟨(x₁, x₂), mem_filter.mpr ⟨mem_product.mpr ⟨hx1, hx2⟩, hne⟩⟩
  have hOff_card : (Off.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
    have hnat : Off.card ≤ S.card * S.card := by
      calc Off.card ≤ (A ×ˢ A).card := Finset.card_le_card (filter_subset _ _)
        _ = S.card * S.card := by rw [card_product, hAcard]
    have hR : (Off.card : ℝ) ≤ (S.card : ℝ) * (S.card : ℝ) := by exact_mod_cast hnat
    nlinarith
  have hex : ∃ c ∈ Off, (ρ ^ 2 / 8) * (S.card : ℝ) ≤ (cn c : ℝ) := by
    by_contra hno
    push Not at hno
    have hlt : ∑ c ∈ Off, (cn c : ℝ) < ∑ _c ∈ Off, ((ρ ^ 2 / 8) * (S.card : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hOff_ne hno
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hub : (Off.card : ℝ) * ((ρ ^ 2 / 8) * (S.card : ℝ)) ≤ (ρ ^ 2 / 8) * (S.card : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_right hOff_card (by positivity : (0 : ℝ) ≤ (ρ ^ 2 / 8) * (S.card : ℝ))
      linarith
    linarith
  obtain ⟨⟨x₁, x₂⟩, hcOff, hcn⟩ := hex
  have hne : x₁ ≠ x₂ := (mem_filter.mp hcOff).2
  refine ⟨x₁, x₂, hne, ?_⟩
  have heq_f : S.attach.filter (fun y => (∃ w, (x₁, y, w) ∈ T₁) ∧ (∃ w, (x₂, y, w) ∈ T₁)) =
      A.filter (fun y => (x₁, y) ∈ E ∧ (x₂, y) ∈ E) := by
    ext y
    simp only [A, mem_filter, hE_iff]
  rw [heq_f]
  exact hcn

end OMA.Proof_Erdos101_Up100775_H1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1_H2_R3_H2_R2.H1 :=
  OMA.Proof_Erdos101_Up100775_H1.solution_aux
