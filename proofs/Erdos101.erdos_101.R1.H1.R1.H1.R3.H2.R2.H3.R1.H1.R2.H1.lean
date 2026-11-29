import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2_H3_R1_H1_R2
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R2.H3.R1.H1.R2.H1

Credit: @DPS0340
-/

namespace W73P_Erdos101_R1H1R1H1R3H2R2H3R1H1R2H1

open EuclideanGeometry
open scoped BigOperators Classical

private lemma affineSpan_pair_eq_of_mem {a b p q : ℝ²} (hab : a ≠ b) (hpq : p ≠ q)
    (hp : p ∈ affineSpan ℝ {a, b}) (hq : q ∈ affineSpan ℝ {a, b}) :
    affineSpan ℝ {p, q} = affineSpan ℝ {a, b} := by
  obtain ⟨t₁, ht₁⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  obtain ⟨t₂, ht₂⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
  have ht12 : t₁ ≠ t₂ := by rintro rfl; exact hpq (ht₁.symm.trans ht₂)
  have htne : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr ht12.symm
  apply SetLike.coe_injective
  ext u
  simp only [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨t₁ + s * (t₂ - t₁), ?_⟩
    rw [← ht₁, ← ht₂]
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · rintro ⟨t, rfl⟩
    refine ⟨(t - t₁) / (t₂ - t₁), ?_⟩
    rw [← ht₁, ← ht₂]
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hdiv : (t - t₁) / (t₂ - t₁) * (t₂ - t₁) = t - t₁ := div_mul_cancel₀ _ htne
    linear_combination (b i - a i) * hdiv

theorem sol : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2_H3_R1_H1_R2.H1 := by
  classical
  intro ρ hρ
  refine ⟨Nat.ceil (3 / ρ ^ 2) + Nat.ceil (1 / ρ ^ 4) + 10, fun W U1 U2 hW hU1W hU2W hdisj h3U1 A2 hA2 hA2ne hA2line => ?_⟩
  let n : ℕ := W.card
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h3ρ2 : 3 / ρ ^ 2 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (3 / ρ ^ 2) ≤ n by omega))
  have h1ρ4 : 1 / ρ ^ 4 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (1 / ρ ^ 4) ≤ n by omega))
  have h3_le : 3 ≤ ρ ^ 2 * (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left h3ρ2 (sq_nonneg ρ)
    rwa [mul_div_cancel₀ _ (sq_pos_of_pos hρ).ne'] at this
  have h1_le : 1 ≤ ρ ^ 4 * (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left h1ρ4 (pow_nonneg hρ.le 4)
    rwa [mul_div_cancel₀ _ (pow_pos hρ 4).ne'] at this
  let E : Finset (ℝ² × ℝ²) := (U1 ×ˢ U2).filter (fun e => line[ℝ, e.1, e.2] ∈ A2)
  have hA2_le_E : A2.card ≤ E.card := by
    have hsurj : A2 ⊆ E.image (fun e => line[ℝ, e.1, e.2]) := by
      intro L hLA2
      obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hA2ne L hLA2
      obtain ⟨hxU1, hxL⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyU2, hyL⟩ := Finset.mem_filter.mp hy
      obtain ⟨p₁, p₂, hLp⟩ := hA2line L hLA2
      have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hdisj hxU1 (h ▸ hyU2)
      have hp12 : p₁ ≠ p₂ := by
        rintro rfl
        have hx' : x = p₁ := by simpa [hLp] using hxL
        have hy' : y = p₁ := by simpa [hLp] using hyL
        exact hxy (hx'.trans hy'.symm)
      have hLeq : line[ℝ, x, y] = L := (affineSpan_pair_eq_of_mem hp12 hxy (hLp ▸ hxL) (hLp ▸ hyL)).trans hLp.symm
      exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxU1, hyU2⟩, hLeq ▸ hLA2⟩, hLeq⟩
    exact (Finset.card_le_card hsurj).trans Finset.card_image_le
  have hE_lb : ρ * (n : ℝ) ^ 2 ≤ (E.card : ℝ) := hA2.trans (by exact_mod_cast hA2_le_E)
  have hU1_le_n3 : (3 : ℝ) * (U1.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3U1
  have hU2_le_n : (U2.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast Finset.card_le_card hU2W
  have hU1_le_n : (U1.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast Finset.card_le_card hU1W
  let deg : ℝ² → ℕ := fun y => (E.filter (fun e => e.2 = y)).card
  have hsum_deg : ∑ y ∈ U2, deg y = E.card := by
    have hmaps : (E : Set (ℝ² × ℝ²)).MapsTo Prod.snd U2 := fun e he =>
      Finset.mem_coe.mpr (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2
    exact (Finset.card_eq_sum_card_fiberwise hmaps).symm
  let P2 : Finset (ℝ² × ℝ²) := U1.offDiag
  let cn : ℝ² → ℝ² → ℕ := fun x₁ x₂ => (U2.filter (fun y => (x₁, y) ∈ E ∧ (x₂, y) ∈ E)).card
  let S : ℕ := ∑ p ∈ P2, cn p.1 p.2
  have hS_eq : S = ∑ y ∈ U2, deg y * (deg y - 1) := by
    let Cherries := ((U1 ×ˢ U1) ×ˢ U2).filter (fun t => t.1.1 ≠ t.1.2 ∧ (t.1.1, t.2) ∈ E ∧ (t.1.2, t.2) ∈ E)
    have h1 : S = Cherries.card := by
      have hmaps : (Cherries : Set ((ℝ² × ℝ²) × ℝ²)).MapsTo Prod.fst P2 := fun t ht => by
        obtain ⟨htP, hne, _, _⟩ := Finset.mem_filter.mp ht
        obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp (Finset.mem_product.mp htP).1
        exact Finset.mem_coe.mpr (Finset.mem_offDiag.mpr ⟨hx1, hx2, hne⟩)
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨hx1, hx2, hpne⟩ := Finset.mem_offDiag.mp hp
      dsimp only [cn]
      refine Finset.card_bij (fun y _ => (p, y)) ?_ ?_ ?_
      · intro y hy
        obtain ⟨hyU2, h1, h2⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hx1, hx2⟩, hyU2⟩, hpne, h1, h2⟩, rfl⟩
      · intro y₁ _ y₂ _ h; exact congrArg Prod.snd h
      · intro t ht
        obtain ⟨htC, hteq⟩ := Finset.mem_filter.mp ht
        obtain ⟨htP, _, h1, h2⟩ := Finset.mem_filter.mp htC
        have hyU2 := (Finset.mem_product.mp htP).2
        rw [hteq] at h1 h2
        exact ⟨t.2, Finset.mem_filter.mpr ⟨hyU2, h1, h2⟩, Prod.ext hteq.symm rfl⟩
    have h2 : Cherries.card = ∑ y ∈ U2, deg y * (deg y - 1) := by
      have hmaps : (Cherries : Set ((ℝ² × ℝ²) × ℝ²)).MapsTo Prod.snd U2 := fun t ht =>
        Finset.mem_coe.mpr (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun y hyU2 => ?_
      let Fy := E.filter (fun e => e.2 = y)
      have hoff : Fy.offDiag.card = deg y * (deg y - 1) := by
        rw [Finset.offDiag_card]; dsimp only [deg, Fy]; rw [Nat.mul_sub, mul_one]
      rw [← hoff]
      refine Finset.card_bij (fun t _ => ((t.1.1, y), (t.1.2, y))) ?_ ?_ ?_
      · intro t ht
        obtain ⟨htC, hy_eq⟩ := Finset.mem_filter.mp ht
        obtain ⟨_, hne, h1, h2⟩ := Finset.mem_filter.mp htC
        refine Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨hy_eq ▸ h1, rfl⟩, Finset.mem_filter.mpr ⟨hy_eq ▸ h2, rfl⟩, ?_⟩
        intro heq; exact hne (congrArg Prod.fst heq)
      · intro t₁ ht₁ t₂ ht₂ heq
        have hy₁ : t₁.2 = y := (Finset.mem_filter.mp ht₁).2
        have hy₂ : t₂.2 = y := (Finset.mem_filter.mp ht₂).2
        have hx1 : t₁.1.1 = t₂.1.1 := congrArg (fun z => z.1.1) heq
        have hx2 : t₁.1.2 = t₂.1.2 := congrArg (fun z => z.2.1) heq
        exact Prod.ext (Prod.ext hx1 hx2) (hy₁.trans hy₂.symm)
      · intro q hq
        obtain ⟨hq1, hq2, hqne⟩ := Finset.mem_offDiag.mp hq
        obtain ⟨h1E, h1y⟩ := Finset.mem_filter.mp hq1
        obtain ⟨h2E, h2y⟩ := Finset.mem_filter.mp hq2
        have hx1U1 : q.1.1 ∈ U1 := (Finset.mem_product.mp (Finset.mem_filter.mp h1E).1).1
        have hx2U1 : q.2.1 ∈ U1 := (Finset.mem_product.mp (Finset.mem_filter.mp h2E).1).1
        have hxne : q.1.1 ≠ q.2.1 := fun h => hqne (Prod.ext h (h1y.trans h2y.symm))
        have h1E' : (q.1.1, y) ∈ E := (Prod.ext rfl h1y.symm : (q.1.1, y) = q.1) ▸ h1E
        have h2E' : (q.2.1, y) ∈ E := (Prod.ext rfl h2y.symm : (q.2.1, y) = q.2) ▸ h2E
        refine ⟨((q.1.1, q.2.1), y), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hx1U1, hx2U1⟩, hyU2⟩, hxne, h1E', h2E'⟩, rfl⟩, ?_⟩
        exact Prod.ext (Prod.ext rfl h1y.symm) (Prod.ext rfl h2y.symm)
    exact h1.trans h2
  let Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²) :=
    ((U1 ×ˢ (U1 ×ˢ (U2 ×ˢ U2)))).filter (fun q =>
      q.1 ≠ q.2.1 ∧ q.2.2.1 ≠ q.2.2.2 ∧
      (q.1, q.2.2.1) ∈ E ∧ (q.1, q.2.2.2) ∈ E ∧
      (q.2.1, q.2.2.1) ∈ E ∧ (q.2.1, q.2.2.2) ∈ E)
  have hQ_eq : Q.card = ∑ p ∈ P2, cn p.1 p.2 * (cn p.1 p.2 - 1) := by
    have hmaps : (Q : Set (ℝ² × ℝ² × ℝ² × ℝ²)).MapsTo (fun q => (q.1, q.2.1)) P2 := fun q hq => by
      obtain ⟨hqP, hxne, _⟩ := Finset.mem_filter.mp hq
      obtain ⟨hx1, hrest⟩ := Finset.mem_product.mp hqP
      obtain ⟨hx2, _⟩ := Finset.mem_product.mp hrest
      exact Finset.mem_coe.mpr (Finset.mem_offDiag.mpr ⟨hx1, hx2, hxne⟩)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hx1, hx2, hpne⟩ := Finset.mem_offDiag.mp hp
    let Ny := U2.filter (fun y => (p.1, y) ∈ E ∧ (p.2, y) ∈ E)
    have hoff : Ny.offDiag.card = cn p.1 p.2 * (cn p.1 p.2 - 1) := by
      rw [Finset.offDiag_card]; dsimp only [cn, Ny]; rw [Nat.mul_sub, mul_one]
    rw [← hoff]
    refine Finset.card_bij (fun q _ => (q.2.2.1, q.2.2.2)) ?_ ?_ ?_
    · intro q hq
      obtain ⟨hqQ, hqeq⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqP, _, hyne, h11, h12, h21, h22⟩ := Finset.mem_filter.mp hqQ
      obtain ⟨_, hrest⟩ := Finset.mem_product.mp hqP
      obtain ⟨_, hy12⟩ := Finset.mem_product.mp hrest
      obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp hy12
      have hp1 : q.1 = p.1 := by simpa using congrArg Prod.fst hqeq
      have hp2 : q.2.1 = p.2 := by simpa using congrArg Prod.snd hqeq
      exact Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨hy1, hp1 ▸ h11, hp2 ▸ h21⟩,
        Finset.mem_filter.mpr ⟨hy2, hp1 ▸ h12, hp2 ▸ h22⟩, hyne⟩
    · intro q₁ hq₁ q₂ hq₂ heq
      have hp₁ : (q₁.1, q₁.2.1) = p := (Finset.mem_filter.mp hq₁).2
      have hp₂ : (q₂.1, q₂.2.1) = p := (Finset.mem_filter.mp hq₂).2
      have hx1e : q₁.1 = q₂.1 := (by simpa using congrArg Prod.fst hp₁ : q₁.1 = p.1).trans (by simpa using congrArg Prod.fst hp₂ : q₂.1 = p.1).symm
      have hx2e : q₁.2.1 = q₂.2.1 := (by simpa using congrArg Prod.snd hp₁ : q₁.2.1 = p.2).trans (by simpa using congrArg Prod.snd hp₂ : q₂.2.1 = p.2).symm
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext hx1e (Prod.ext hx2e (Prod.ext heq.1 heq.2))
    · intro yy hyy
      obtain ⟨hy1, hy2, hyne⟩ := Finset.mem_offDiag.mp hyy
      obtain ⟨hy1U2, h11, h21⟩ := Finset.mem_filter.mp hy1
      obtain ⟨hy2U2, h12, h22⟩ := Finset.mem_filter.mp hy2
      exact ⟨(p.1, p.2, yy.1, yy.2),
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx1, Finset.mem_product.mpr ⟨hx2, Finset.mem_product.mpr ⟨hy1U2, hy2U2⟩⟩⟩,
          hpne, hyne, h11, h12, h21, h22⟩, rfl⟩, rfl⟩
  have hCS1 : (E.card : ℝ) ^ 2 ≤ (n : ℝ) * ∑ y ∈ U2, (deg y : ℝ) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq U2 (fun _ => (1 : ℝ)) (fun y => (deg y : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsumR : ∑ y ∈ U2, (deg y : ℝ) = (E.card : ℝ) := by exact_mod_cast hsum_deg
    rw [hsumR] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hU2_le_n (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hS_real : (∑ y ∈ U2, (deg y : ℝ) ^ 2) - (E.card : ℝ) = (S : ℝ) := by
    have hnat : ∀ y : ℝ², ((deg y * (deg y - 1) : ℕ) : ℝ) = (deg y : ℝ) ^ 2 - (deg y : ℝ) := by
      intro y; by_cases hy : deg y = 0
      · simp [hy]
      · rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hy)]; push_cast; ring
    conv_rhs => rw [hS_eq, Nat.cast_sum, Finset.sum_congr rfl (fun y _ => hnat y), Finset.sum_sub_distrib]
    have hsumR : ∑ y ∈ U2, (deg y : ℝ) = (E.card : ℝ) := by exact_mod_cast hsum_deg
    rw [hsumR]
  have hE_ub : (E.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 : E.card ≤ U1.card * U2.card := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_product _ _)
    have h2 : (E.card : ℝ) ≤ (U1.card : ℝ) * (U2.card : ℝ) := by exact_mod_cast h1
    nlinarith [Nat.cast_nonneg (α := ℝ) U1.card, Nat.cast_nonneg (α := ℝ) U2.card]
  have hS_lb : (2 / 3) * ρ ^ 2 * (n : ℝ) ^ 3 ≤ (S : ℝ) := by
    have hE2 : ρ ^ 2 * (n : ℝ) ^ 4 ≤ (E.card : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hE_lb 2
      linarith [show (ρ * (n : ℝ) ^ 2) ^ 2 = ρ ^ 2 * (n : ℝ) ^ 4 by ring]
    have hsum_sq : ρ ^ 2 * (n : ℝ) ^ 3 ≤ ∑ y ∈ U2, (deg y : ℝ) ^ 2 := by
      have : (n : ℝ) * (ρ ^ 2 * (n : ℝ) ^ 3) ≤ (n : ℝ) * ∑ y ∈ U2, (deg y : ℝ) ^ 2 := by
        linarith [show (n : ℝ) * (ρ ^ 2 * (n : ℝ) ^ 3) = ρ ^ 2 * (n : ℝ) ^ 4 by ring]
      exact le_of_mul_le_mul_left this hn_pos
    have hn2_le : (n : ℝ) ^ 2 ≤ (1 / 3) * ρ ^ 2 * (n : ℝ) ^ 3 := by nlinarith [sq_nonneg (n : ℝ)]
    linarith
  have hS_ub : (S : ℝ) ≤ (n : ℝ) ^ 3 := by
    have h1 : S ≤ P2.card * U2.card := by
      calc S = ∑ p ∈ P2, cn p.1 p.2 := rfl
        _ ≤ ∑ _p ∈ P2, U2.card := Finset.sum_le_sum fun _ _ => Finset.card_le_card (Finset.filter_subset _ _)
        _ = P2.card * U2.card := by simp
    have hP2 : P2.card ≤ U1.card * U1.card := by
      rw [Finset.offDiag_card]; exact Nat.sub_le _ _
    have h2 : (S : ℝ) ≤ ((U1.card : ℝ) * (U1.card : ℝ)) * (U2.card : ℝ) := by
      exact_mod_cast h1.trans (Nat.mul_le_mul_right _ hP2)
    have hU12 : (U1.card : ℝ) * (U1.card : ℝ) ≤ (n : ℝ) * (n : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) U1.card]
    have hmul3 : ((U1.card : ℝ) * (U1.card : ℝ)) * (U2.card : ℝ) ≤ ((n : ℝ) * (n : ℝ)) * (n : ℝ) :=
      mul_le_mul hU12 hU2_le_n (Nat.cast_nonneg _) (by positivity)
    linarith [show ((n : ℝ) * (n : ℝ)) * (n : ℝ) = (n : ℝ) ^ 3 by ring]
  have hCS2 : 9 * (S : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * ∑ p ∈ P2, (cn p.1 p.2 : ℝ) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq P2 (fun _ => (1 : ℝ)) (fun p => (cn p.1 p.2 : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hSR : ∑ p ∈ P2, (cn p.1 p.2 : ℝ) = (S : ℝ) := by exact_mod_cast (rfl : ∑ p ∈ P2, cn p.1 p.2 = S)
    rw [hSR] at hcs
    have hP2_le : 9 * (P2.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hP2 : P2.card ≤ U1.card * U1.card := by rw [Finset.offDiag_card]; exact Nat.sub_le _ _
      have hP2R : (P2.card : ℝ) ≤ (U1.card : ℝ) ^ 2 := by exact_mod_cast (by simpa [sq] using hP2 : P2.card ≤ U1.card ^ 2)
      nlinarith [sq_nonneg (U1.card : ℝ), Nat.cast_nonneg (α := ℝ) U1.card]
    have hmul := mul_le_mul_of_nonneg_left hcs (by norm_num : (0 : ℝ) ≤ 9)
    have hmul2 := mul_le_mul_of_nonneg_right hP2_le (Finset.sum_nonneg fun p (_ : p ∈ P2) => sq_nonneg (cn p.1 p.2 : ℝ))
    linarith [show 9 * ((P2.card : ℝ) * ∑ p ∈ P2, (cn p.1 p.2 : ℝ) ^ 2) = (9 * (P2.card : ℝ)) * ∑ p ∈ P2, (cn p.1 p.2 : ℝ) ^ 2 by ring]
  have hQ_real : (∑ p ∈ P2, (cn p.1 p.2 : ℝ) ^ 2) - (S : ℝ) = (Q.card : ℝ) := by
    have hnat : ∀ p : ℝ² × ℝ², ((cn p.1 p.2 * (cn p.1 p.2 - 1) : ℕ) : ℝ) = (cn p.1 p.2 : ℝ) ^ 2 - (cn p.1 p.2 : ℝ) := by
      intro p; by_cases hp : cn p.1 p.2 = 0
      · simp [hp]
      · rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hp)]; push_cast; ring
    conv_rhs => rw [hQ_eq, Nat.cast_sum, Finset.sum_congr rfl (fun p _ => hnat p), Finset.sum_sub_distrib]
    have hSR : ∑ p ∈ P2, (cn p.1 p.2 : ℝ) = (S : ℝ) := by exact_mod_cast (rfl : ∑ p ∈ P2, cn p.1 p.2 = S)
    rw [hSR]
  have hQ_lb : ρ ^ 4 * (n : ℝ) ^ 4 ≤ (Q.card : ℝ) := by
    have hS2 : (4 / 9) * ρ ^ 4 * (n : ℝ) ^ 6 ≤ (S : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hS_lb 2
      linarith [show ((2 / 3) * ρ ^ 2 * (n : ℝ) ^ 3) ^ 2 = (4 / 9) * ρ ^ 4 * (n : ℝ) ^ 6 by ring]
    have hcn_sq : 4 * ρ ^ 4 * (n : ℝ) ^ 4 ≤ ∑ p ∈ P2, (cn p.1 p.2 : ℝ) ^ 2 := by
      have : (n : ℝ) ^ 2 * (4 * ρ ^ 4 * (n : ℝ) ^ 4) ≤ (n : ℝ) ^ 2 * ∑ p ∈ P2, (cn p.1 p.2 : ℝ) ^ 2 := by
        linarith [show (n : ℝ) ^ 2 * (4 * ρ ^ 4 * (n : ℝ) ^ 4) = 9 * ((4 / 9) * ρ ^ 4 * (n : ℝ) ^ 6) by ring]
      exact le_of_mul_le_mul_left this (sq_pos_of_pos hn_pos)
    have hn3_le : (n : ℝ) ^ 3 ≤ ρ ^ 4 * (n : ℝ) ^ 4 := by
      have := mul_le_mul_of_nonneg_left h1_le (pow_nonneg hn_pos.le 3)
      linarith [show (n : ℝ) ^ 3 * (ρ ^ 4 * (n : ℝ)) = ρ ^ 4 * (n : ℝ) ^ 4 by ring]
    linarith
  refine ⟨Q, hQ_lb, fun q hq => ?_⟩
  obtain ⟨hqP, hxne, hyne, h11, h12, h21, h22⟩ := Finset.mem_filter.mp hq
  obtain ⟨hx1, hrest⟩ := Finset.mem_product.mp hqP
  obtain ⟨hx2, hy12⟩ := Finset.mem_product.mp hrest
  obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp hy12
  exact ⟨hx1, hx2, hxne, hy1, hy2, hyne, (Finset.mem_filter.mp h11).2, (Finset.mem_filter.mp h12).2,
    (Finset.mem_filter.mp h21).2, (Finset.mem_filter.mp h22).2⟩

end W73P_Erdos101_R1H1R1H1R3H2R2H3R1H1R2H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2_H3_R1_H1_R2.H1 :=
  W73P_Erdos101_R1H1R1H1R3H2R2H3R1H1R2H1.sol
