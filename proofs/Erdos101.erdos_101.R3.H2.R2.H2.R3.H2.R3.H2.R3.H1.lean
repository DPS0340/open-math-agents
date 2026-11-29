import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R3
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R3.H2.R3.H1

Credit: @DPS0340
-/

namespace W14P_R3H2R2H2R3H2R3H2R3H1

open EuclideanGeometry Finset
open scoped Classical

private lemma affineSpan_pair_eq_of_mem {a b p q : ℝ²} (hab : a ≠ b) (hpq : p ≠ q)
    (hp : p ∈ affineSpan ℝ {a, b}) (hq : q ∈ affineSpan ℝ {a, b}) :
    affineSpan ℝ {p, q} = affineSpan ℝ {a, b} := by
  obtain ⟨t₁, ht₁⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  obtain ⟨t₂, ht₂⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
  have ht12 : t₁ ≠ t₂ := by
    rintro rfl; exact hpq (ht₁.symm.trans ht₂)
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

private lemma axis_line_eq (k : Fin 2) {p q : ℝ²} (hpq : p ≠ q) (hk : p k = q k) :
    (affineSpan ℝ {p, q} : Set ℝ²) = {u : ℝ² | u k = p k} := by
  let j : Fin 2 := if k = 0 then 1 else 0
  have hne : q j - p j ≠ 0 := by
    intro h
    apply hpq; ext i
    fin_cases k <;> fin_cases i
    · exact hk
    · exact (sub_eq_zero.mp h).symm
    · exact (sub_eq_zero.mp h).symm
    · exact hk
  ext u
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp only [Set.mem_setOf_eq, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hk, sub_self, mul_zero, zero_add]
  · intro huk
    refine ⟨(u j - p j) / (q j - p j), ?_⟩
    ext i
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases k <;> fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue] at hk huk ⊢; rw [← hk]; ring_nf; exact huk.symm
    · simp only [j, Fin.zero_eta, Fin.isValue, ↓reduceIte] at hne ⊢
      change (u 1 - p 1) / (q 1 - p 1) * (q 1 - p 1) + p 1 = u 1
      rw [div_mul_cancel₀ _ hne]; ring
    · simp only [j, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte] at hne ⊢
      change (u 0 - p 0) / (q 0 - p 0) * (q 0 - p 0) + p 0 = u 0
      rw [div_mul_cancel₀ _ hne]; ring
    · simp only [Fin.mk_one, Fin.isValue] at hk huk ⊢; rw [← hk]; ring_nf; exact huk.symm

private lemma axis_lines_eq_of_mem (k : Fin 2) {S : Finset ℝ²}
    {L₁ L₂ : AffineSubspace ℝ ℝ²}
    (hL₁ : L₁ ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hL₂ : L₂ ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hax₁ : ∃ p ∈ S, ∃ q ∈ S, p ∈ L₁ ∧ q ∈ L₁ ∧ p ≠ q ∧ p k = q k)
    (hax₂ : ∃ p ∈ S, ∃ q ∈ S, p ∈ L₂ ∧ q ∈ L₂ ∧ p ≠ q ∧ p k = q k)
    {x : ℝ²} (hx₁ : x ∈ L₁) (hx₂ : x ∈ L₂) : L₁ = L₂ := by
  obtain ⟨⟨a₁, _, b₁, _, hab₁, rfl⟩, _⟩ := hL₁
  obtain ⟨⟨a₂, _, b₂, _, hab₂, rfl⟩, _⟩ := hL₂
  obtain ⟨p₁, _, q₁, _, hp₁, hq₁, hpq₁, hk₁⟩ := hax₁
  obtain ⟨p₂, _, q₂, _, hp₂, hq₂, hpq₂, hk₂⟩ := hax₂
  have h1 : (affineSpan ℝ {a₁, b₁} : Set ℝ²) = {u : ℝ² | u k = p₁ k} := by
    rw [← affineSpan_pair_eq_of_mem hab₁ hpq₁ hp₁ hq₁]; exact axis_line_eq k hpq₁ hk₁
  have h2 : (affineSpan ℝ {a₂, b₂} : Set ℝ²) = {u : ℝ² | u k = p₂ k} := by
    rw [← affineSpan_pair_eq_of_mem hab₂ hpq₂ hp₂ hq₂]; exact axis_line_eq k hpq₂ hk₂
  have hx1' : x k = p₁ k := by
    have : x ∈ (affineSpan ℝ {a₁, b₁} : Set ℝ²) := hx₁
    rw [h1] at this; exact this
  have hx2' : x k = p₂ k := by
    have : x ∈ (affineSpan ℝ {a₂, b₂} : Set ℝ²) := hx₂
    rw [h2] at this; exact this
  apply SetLike.coe_injective
  rw [h1, h2, ← hx1', hx2']

private lemma axis_card_bound (k : Fin 2) (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p k = q k)).card ≤ S.card := by
  let F := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p k = q k)
  have hdisj : (F : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint (fun L => S.filter (· ∈ L)) := by
    intro L₁ hL₁ L₂ hL₂ hne
    change Disjoint (S.filter (· ∈ L₁)) (S.filter (· ∈ L₂))
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hF₁ := Finset.mem_filter.mp hL₁
    have hF₂ := Finset.mem_filter.mp hL₂
    exact hne (axis_lines_eq_of_mem k (hA L₁ hF₁.1) (hA L₂ hF₂.1) hF₁.2 hF₂.2
      (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2)
  have hcard4 : ∀ L ∈ F, (S.filter (· ∈ L)).card = 4 := by
    intro L hL
    have h4 := (hA L (Finset.mem_filter.mp hL).1).2
    have hset : ((S.filter (· ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext x; simp [and_comm]
    have hnc := Set.ncard_coe_finset (S.filter (· ∈ L))
    rw [hset, h4] at hnc
    exact hnc.symm
  calc 4 * F.card = ∑ _L ∈ F, 4 := by simp [mul_comm]
    _ = ∑ L ∈ F, (S.filter (· ∈ L)).card := Finset.sum_congr rfl fun L hL => (hcard4 L hL).symm
    _ = (F.biUnion (fun L => S.filter (· ∈ L))).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)

private lemma axis_deg_le_one (k : Fin 2) (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (p : ℝ²) :
    (A.filter (fun l => p ∈ l ∧ ∃ a ∈ S, ∃ b ∈ S, a ∈ l ∧ b ∈ l ∧ a ≠ b ∧ a k = b k)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro L₁ h₁ L₂ h₂
  obtain ⟨hA₁, hp₁, hax₁⟩ := Finset.mem_filter.mp h₁
  obtain ⟨hA₂, hp₂, hax₂⟩ := Finset.mem_filter.mp h₂
  exact axis_lines_eq_of_mem k (hA L₁ hA₁) (hA L₂ hA₂) hax₁ hax₂ hp₁ hp₂

theorem sol : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R3.H1 := fun U L hL =>
  ⟨axis_card_bound 0 U L hL, axis_card_bound 1 U L hL,
   fun p _ => ⟨axis_deg_le_one 0 U L hL p, axis_deg_le_one 1 U L hL p⟩⟩

end W14P_R3H2R2H2R3H2R3H2R3H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R3.H1 :=
  W14P_R3H2R2H2R3H2R3H2R3H1.sol
