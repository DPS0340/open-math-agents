import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R2
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R3.H1.R2.H2

Credit: @DPS0340
-/

namespace W72P_Erdos142_variantslowerR2H1R1H2R2H1R2H2R3H1R2H2

open scoped BigOperators

private lemma gvn_cs_pair {α : Type*} (s : Finset α) (a b : α → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) := by
  have h0 : (0 : ℝ) ≤ ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 =
      2 * (∑ i ∈ s, a i ^ 2) * (∑ j ∈ s, b j ^ 2) - 2 * (∑ i ∈ s, a i * b i) ^ 2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_pow]
    have h1 : ∑ i ∈ s, ∑ j ∈ s, a i ^ 2 * b j ^ 2 = (∑ i ∈ s, a i ^ 2) * (∑ j ∈ s, b j ^ 2) := by
      calc ∑ i ∈ s, ∑ j ∈ s, a i ^ 2 * b j ^ 2
          = ∑ i ∈ s, a i ^ 2 * ∑ j ∈ s, b j ^ 2 := Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = (∑ i ∈ s, a i ^ 2) * (∑ j ∈ s, b j ^ 2) := (Finset.sum_mul _ _ _).symm
    have h3 : ∑ i ∈ s, ∑ j ∈ s, a j ^ 2 * b i ^ 2 = (∑ i ∈ s, a i ^ 2) * (∑ j ∈ s, b j ^ 2) := by
      rw [Finset.sum_comm]; exact h1
    have h2 : ∑ i ∈ s, ∑ j ∈ s, 2 * (a i * b j) * (a j * b i) = 2 * (∑ i ∈ s, a i * b i) ^ 2 := by
      calc ∑ i ∈ s, ∑ j ∈ s, 2 * (a i * b j) * (a j * b i)
          = ∑ i ∈ s, ∑ j ∈ s, (2 * (a i * b i)) * (a j * b j) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i ∈ s, (2 * (a i * b i)) * ∑ j ∈ s, a j * b j :=
            Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = (∑ i ∈ s, 2 * (a i * b i)) * ∑ j ∈ s, a j * b j := (Finset.sum_mul _ _ _).symm
        _ = (2 * ∑ i ∈ s, a i * b i) * ∑ j ∈ s, a j * b j := by rw [← Finset.mul_sum]
        _ = 2 * (∑ i ∈ s, a i * b i) ^ 2 := by ring
    rw [h1, h2, h3]; ring
  linarith

private lemma gvn_u3_trilinear (q : ℕ) [Fact q.Prime]
    (g₀ g₁ g₂ g₃ : ZMod q → ℝ) (c₁ c₂ c₃ : ZMod q)
    (hc₃ : c₃ ≠ 0) (hc₃₁ : c₃ - c₁ ≠ 0) (hc₃₂ : c₃ - c₂ ≠ 0)
    (hg₀ : ∀ x, |g₀ x| ≤ 1) (hg₁ : ∀ x, |g₁ x| ≤ 1) (hg₂ : ∀ x, |g₂ x| ≤ 1) :
    (∑ x : ZMod q, ∑ d : ZMod q, g₀ x * g₁ (x + c₁ * d) * g₂ (x + c₂ * d) * g₃ (x + c₃ * d)) ^ 8 ≤
      (q : ℝ) ^ 12 *
        ∑ x : ZMod q, ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
          g₃ x * g₃ (x + h₁) * g₃ (x + h₂) * g₃ (x + h₁ + h₂) *
          g₃ (x + h₃) * g₃ (x + h₁ + h₃) * g₃ (x + h₂ + h₃) * g₃ (x + h₁ + h₂ + h₃) := by
  haveI : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  let G₂ : ZMod q → ZMod q → ℝ := fun h₁ y => g₂ y * g₂ (y + c₂ * h₁)
  let G₃ : ZMod q → ZMod q → ℝ := fun h₁ y => g₃ y * g₃ (y + c₃ * h₁)
  let H₃ : ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ w => G₃ h₁ w * G₃ h₁ (w + (c₃ - c₁) * h₂)
  let I : ℝ := ∑ x : ZMod q, ∑ d : ZMod q, g₀ x * g₁ (x + c₁ * d) * g₂ (x + c₂ * d) * g₃ (x + c₃ * d)
  let S₁ : ℝ := ∑ x : ZMod q, (∑ d : ZMod q, g₁ (x + c₁ * d) * g₂ (x + c₂ * d) * g₃ (x + c₃ * d)) ^ 2
  let S₂ : ℝ := ∑ h₁ : ZMod q, ∑ y : ZMod q, (∑ d : ZMod q, G₂ h₁ (y + (c₂ - c₁) * d) * G₃ h₁ (y + (c₃ - c₁) * d)) ^ 2
  let S₃ : ℝ := ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ z : ZMod q, (∑ d : ZMod q, H₃ h₁ h₂ (z + (c₃ - c₂) * d)) ^ 2
  have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Step 1: I^2 ≤ q * S₁
  have hstep1 : I ^ 2 ≤ (q : ℝ) * S₁ := by
    have hI : I = ∑ x : ZMod q, g₀ x * (∑ d : ZMod q, g₁ (x + c₁ * d) * g₂ (x + c₂ * d) * g₃ (x + c₃ * d)) := by
      dsimp only [I]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hI]
    have hcs := gvn_cs_pair (Finset.univ : Finset (ZMod q)) g₀
      (fun x => ∑ d : ZMod q, g₁ (x + c₁ * d) * g₂ (x + c₂ * d) * g₃ (x + c₃ * d))
    have hsum0 : ∑ x : ZMod q, g₀ x ^ 2 ≤ (q : ℝ) := by
      calc ∑ x : ZMod q, g₀ x ^ 2 ≤ ∑ _x : ZMod q, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
            have hx := hg₀ x; rw [abs_le] at hx; nlinarith
        _ = (q : ℝ) := by simp [ZMod.card q]
    exact hcs.trans (mul_le_mul_of_nonneg_right hsum0 hS₁_nn)
  -- Rewrite S₁ for Step 2
  have hS₁_eq : S₁ = ∑ p : ZMod q × ZMod q,
      (g₁ p.2 * g₁ (p.2 + c₁ * p.1)) *
      (∑ d : ZMod q, G₂ p.1 (p.2 + (c₂ - c₁) * d) * G₃ p.1 (p.2 + (c₃ - c₁) * d)) := by
    dsimp only [S₁]
    rw [Fintype.sum_prod_type]
    have hexp : ∀ x : ZMod q, (∑ d : ZMod q, g₁ (x + c₁ * d) * g₂ (x + c₂ * d) * g₃ (x + c₃ * d)) ^ 2 =
        ∑ h₁ : ZMod q, ∑ d : ZMod q,
          (g₁ (x + c₁ * d) * g₁ (x + c₁ * (d + h₁))) *
          (G₂ h₁ (x + c₂ * d) * G₃ h₁ (x + c₃ * d)) := by
      intro x
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      have hre : ∀ d : ZMod q, ∑ d' : ZMod q,
          (g₁ (x + c₁ * d) * g₂ (x + c₂ * d) * g₃ (x + c₃ * d)) *
          (g₁ (x + c₁ * d') * g₂ (x + c₂ * d') * g₃ (x + c₃ * d')) =
          ∑ h₁ : ZMod q,
            (g₁ (x + c₁ * d) * g₁ (x + c₁ * (d + h₁))) *
            (G₂ h₁ (x + c₂ * d) * G₃ h₁ (x + c₃ * d)) := by
        intro d
        rw [← Fintype.sum_equiv (Equiv.addLeft d)
          (fun h₁ => (g₁ (x + c₁ * d) * g₂ (x + c₂ * d) * g₃ (x + c₃ * d)) *
            (g₁ (x + c₁ * (d + h₁)) * g₂ (x + c₂ * (d + h₁)) * g₃ (x + c₃ * (d + h₁))))
          (fun d' => (g₁ (x + c₁ * d) * g₂ (x + c₂ * d) * g₃ (x + c₃ * d)) *
            (g₁ (x + c₁ * d') * g₂ (x + c₂ * d') * g₃ (x + c₃ * d')))
          (fun _ => rfl)]
        refine Finset.sum_congr rfl fun h₁ _ => ?_
        dsimp only [G₂, G₃]
        have a2 : x + c₂ * (d + h₁) = x + c₂ * d + c₂ * h₁ := by ring
        have a3 : x + c₃ * (d + h₁) = x + c₃ * d + c₃ * h₁ := by ring
        rw [a2, a3]; ring
      simp_rw [hre]
      exact Finset.sum_comm
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.sum_comm]
    have hshift : ∀ d : ZMod q, ∑ x : ZMod q,
        (g₁ (x + c₁ * d) * g₁ (x + c₁ * (d + h₁))) * (G₂ h₁ (x + c₂ * d) * G₃ h₁ (x + c₃ * d)) =
        ∑ y : ZMod q,
          (g₁ y * g₁ (y + c₁ * h₁)) * (G₂ h₁ (y + (c₂ - c₁) * d) * G₃ h₁ (y + (c₃ - c₁) * d)) := by
      intro d
      rw [← Fintype.sum_equiv (Equiv.subRight (c₁ * d))
        (fun y => (g₁ (y - c₁ * d + c₁ * d) * g₁ (y - c₁ * d + c₁ * (d + h₁))) *
          (G₂ h₁ (y - c₁ * d + c₂ * d) * G₃ h₁ (y - c₁ * d + c₃ * d)))
        (fun x => (g₁ (x + c₁ * d) * g₁ (x + c₁ * (d + h₁))) * (G₂ h₁ (x + c₂ * d) * G₃ h₁ (x + c₃ * d)))
        (fun _ => rfl)]
      refine Finset.sum_congr rfl fun y _ => ?_
      have b1 : y - c₁ * d + c₁ * d = y := by ring
      have b2 : y - c₁ * d + c₁ * (d + h₁) = y + c₁ * h₁ := by ring
      have b3 : y - c₁ * d + c₂ * d = y + (c₂ - c₁) * d := by ring
      have b4 : y - c₁ * d + c₃ * d = y + (c₃ - c₁) * d := by ring
      rw [b1, b2, b3, b4]
    simp_rw [hshift]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
  -- Step 2: S₁^2 ≤ q^2 * S₂
  have hstep2 : S₁ ^ 2 ≤ (q : ℝ) ^ 2 * S₂ := by
    rw [hS₁_eq]
    have hcs := gvn_cs_pair (Finset.univ : Finset (ZMod q × ZMod q))
      (fun p => g₁ p.2 * g₁ (p.2 + c₁ * p.1))
      (fun p => ∑ d : ZMod q, G₂ p.1 (p.2 + (c₂ - c₁) * d) * G₃ p.1 (p.2 + (c₃ - c₁) * d))
    have hsum1 : ∑ p : ZMod q × ZMod q, (g₁ p.2 * g₁ (p.2 + c₁ * p.1)) ^ 2 ≤ (q : ℝ) ^ 2 := by
      calc ∑ p : ZMod q × ZMod q, (g₁ p.2 * g₁ (p.2 + c₁ * p.1)) ^ 2
          ≤ ∑ _p : ZMod q × ZMod q, (1 : ℝ) := Finset.sum_le_sum fun p _ => by
            have h12 : |g₁ p.2 * g₁ (p.2 + c₁ * p.1)| ≤ 1 := by
              rw [abs_mul]; exact mul_le_one₀ (hg₁ _) (abs_nonneg _) (hg₁ _)
            rw [abs_le] at h12; nlinarith
        _ = (q : ℝ) ^ 2 := by simp [Finset.card_univ, Fintype.card_prod, ZMod.card q, sq]
    simp_rw [Fintype.sum_prod_type] at hcs hsum1 ⊢
    exact hcs.trans (mul_le_mul_of_nonneg_right hsum1 hS₂_nn)
  -- Rewrite S₂ for Step 3
  have hS₂_eq : S₂ = ∑ p : (ZMod q × ZMod q) × ZMod q,
      (G₂ p.1.1 p.2 * G₂ p.1.1 (p.2 + (c₂ - c₁) * p.1.2)) *
      (∑ d : ZMod q, H₃ p.1.1 p.1.2 (p.2 + (c₃ - c₂) * d)) := by
    dsimp only [S₂]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    have hexp : ∀ y : ZMod q, (∑ d : ZMod q, G₂ h₁ (y + (c₂ - c₁) * d) * G₃ h₁ (y + (c₃ - c₁) * d)) ^ 2 =
        ∑ h₂ : ZMod q, ∑ d : ZMod q,
          (G₂ h₁ (y + (c₂ - c₁) * d) * G₂ h₁ (y + (c₂ - c₁) * (d + h₂))) *
          H₃ h₁ h₂ (y + (c₃ - c₁) * d) := by
      intro y
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      have hre : ∀ d : ZMod q, ∑ d' : ZMod q,
          (G₂ h₁ (y + (c₂ - c₁) * d) * G₃ h₁ (y + (c₃ - c₁) * d)) *
          (G₂ h₁ (y + (c₂ - c₁) * d') * G₃ h₁ (y + (c₃ - c₁) * d')) =
          ∑ h₂ : ZMod q,
            (G₂ h₁ (y + (c₂ - c₁) * d) * G₂ h₁ (y + (c₂ - c₁) * (d + h₂))) *
            H₃ h₁ h₂ (y + (c₃ - c₁) * d) := by
        intro d
        rw [← Fintype.sum_equiv (Equiv.addLeft d)
          (fun h₂ => (G₂ h₁ (y + (c₂ - c₁) * d) * G₃ h₁ (y + (c₃ - c₁) * d)) *
            (G₂ h₁ (y + (c₂ - c₁) * (d + h₂)) * G₃ h₁ (y + (c₃ - c₁) * (d + h₂))))
          (fun d' => (G₂ h₁ (y + (c₂ - c₁) * d) * G₃ h₁ (y + (c₃ - c₁) * d)) *
            (G₂ h₁ (y + (c₂ - c₁) * d') * G₃ h₁ (y + (c₃ - c₁) * d')))
          (fun _ => rfl)]
        refine Finset.sum_congr rfl fun h₂ _ => ?_
        dsimp only [H₃]
        have a3 : y + (c₃ - c₁) * (d + h₂) = y + (c₃ - c₁) * d + (c₃ - c₁) * h₂ := by ring
        rw [a3]; ring
      simp_rw [hre]
      exact Finset.sum_comm
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [Finset.sum_comm]
    have hshift : ∀ d : ZMod q, ∑ y : ZMod q,
        (G₂ h₁ (y + (c₂ - c₁) * d) * G₂ h₁ (y + (c₂ - c₁) * (d + h₂))) * H₃ h₁ h₂ (y + (c₃ - c₁) * d) =
        ∑ z : ZMod q,
          (G₂ h₁ z * G₂ h₁ (z + (c₂ - c₁) * h₂)) * H₃ h₁ h₂ (z + (c₃ - c₂) * d) := by
      intro d
      rw [← Fintype.sum_equiv (Equiv.subRight ((c₂ - c₁) * d))
        (fun z => (G₂ h₁ (z - (c₂ - c₁) * d + (c₂ - c₁) * d) * G₂ h₁ (z - (c₂ - c₁) * d + (c₂ - c₁) * (d + h₂))) *
          H₃ h₁ h₂ (z - (c₂ - c₁) * d + (c₃ - c₁) * d))
        (fun y => (G₂ h₁ (y + (c₂ - c₁) * d) * G₂ h₁ (y + (c₂ - c₁) * (d + h₂))) * H₃ h₁ h₂ (y + (c₃ - c₁) * d))
        (fun _ => rfl)]
      refine Finset.sum_congr rfl fun z _ => ?_
      have b1 : z - (c₂ - c₁) * d + (c₂ - c₁) * d = z := by ring
      have b2 : z - (c₂ - c₁) * d + (c₂ - c₁) * (d + h₂) = z + (c₂ - c₁) * h₂ := by ring
      have b3 : z - (c₂ - c₁) * d + (c₃ - c₁) * d = z + (c₃ - c₂) * d := by ring
      rw [b1, b2, b3]
    simp_rw [hshift]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
  -- Step 3: S₂^2 ≤ q^3 * S₃
  have hS₃_nn : 0 ≤ S₃ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hstep3 : S₂ ^ 2 ≤ (q : ℝ) ^ 3 * S₃ := by
    rw [hS₂_eq]
    have hcs := gvn_cs_pair (Finset.univ : Finset ((ZMod q × ZMod q) × ZMod q))
      (fun p => G₂ p.1.1 p.2 * G₂ p.1.1 (p.2 + (c₂ - c₁) * p.1.2))
      (fun p => ∑ d : ZMod q, H₃ p.1.1 p.1.2 (p.2 + (c₃ - c₂) * d))
    have hsum2 : ∑ p : (ZMod q × ZMod q) × ZMod q,
        (G₂ p.1.1 p.2 * G₂ p.1.1 (p.2 + (c₂ - c₁) * p.1.2)) ^ 2 ≤ (q : ℝ) ^ 3 := by
      calc ∑ p : (ZMod q × ZMod q) × ZMod q,
            (G₂ p.1.1 p.2 * G₂ p.1.1 (p.2 + (c₂ - c₁) * p.1.2)) ^ 2
          ≤ ∑ _p : (ZMod q × ZMod q) × ZMod q, (1 : ℝ) := Finset.sum_le_sum fun p _ => by
            have hG2 : ∀ h w, |G₂ h w| ≤ 1 := fun h w => by
              dsimp only [G₂]; rw [abs_mul]; exact mul_le_one₀ (hg₂ _) (abs_nonneg _) (hg₂ _)
            have h12 : |G₂ p.1.1 p.2 * G₂ p.1.1 (p.2 + (c₂ - c₁) * p.1.2)| ≤ 1 := by
              rw [abs_mul]; exact mul_le_one₀ (hG2 _ _) (abs_nonneg _) (hG2 _ _)
            rw [abs_le] at h12; nlinarith
        _ = (q : ℝ) ^ 3 := by simp [Finset.card_univ, Fintype.card_prod, ZMod.card q]; ring
    simp_rw [Fintype.sum_prod_type] at hcs hsum2 ⊢
    exact hcs.trans (mul_le_mul_of_nonneg_right hsum2 hS₃_nn)
  -- Identify S₃ = q * U3(g₃)
  have hS₃_eq : S₃ = (q : ℝ) *
      ∑ x : ZMod q, ∑ u₁ : ZMod q, ∑ u₂ : ZMod q, ∑ u₃ : ZMod q,
        g₃ x * g₃ (x + u₁) * g₃ (x + u₂) * g₃ (x + u₁ + u₂) *
        g₃ (x + u₃) * g₃ (x + u₁ + u₃) * g₃ (x + u₂ + u₃) * g₃ (x + u₁ + u₂ + u₃) := by
    dsimp only [S₃]
    have hinner : ∀ h₁ h₂ : ZMod q,
        ∑ z : ZMod q, (∑ d : ZMod q, H₃ h₁ h₂ (z + (c₃ - c₂) * d)) ^ 2 =
        (q : ℝ) * ∑ h₃ : ZMod q, ∑ w : ZMod q, H₃ h₁ h₂ w * H₃ h₁ h₂ (w + (c₃ - c₂) * h₃) := by
      intro h₁ h₂
      have hexp : ∀ z : ZMod q, (∑ d : ZMod q, H₃ h₁ h₂ (z + (c₃ - c₂) * d)) ^ 2 =
          ∑ d : ZMod q, ∑ h₃ : ZMod q,
            H₃ h₁ h₂ (z + (c₃ - c₂) * d) * H₃ h₁ h₂ (z + (c₃ - c₂) * d + (c₃ - c₂) * h₃) := by
        intro z
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        rw [← Fintype.sum_equiv (Equiv.addLeft d)
          (fun h₃ => H₃ h₁ h₂ (z + (c₃ - c₂) * d) * H₃ h₁ h₂ (z + (c₃ - c₂) * (d + h₃)))
          (fun d' => H₃ h₁ h₂ (z + (c₃ - c₂) * d) * H₃ h₁ h₂ (z + (c₃ - c₂) * d'))
          (fun _ => rfl)]
        refine Finset.sum_congr rfl fun h₃ _ => by congr 2; ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      have hshift : ∀ d : ZMod q,
          ∑ z : ZMod q, ∑ h₃ : ZMod q,
            H₃ h₁ h₂ (z + (c₃ - c₂) * d) * H₃ h₁ h₂ (z + (c₃ - c₂) * d + (c₃ - c₂) * h₃) =
          ∑ h₃ : ZMod q, ∑ w : ZMod q, H₃ h₁ h₂ w * H₃ h₁ h₂ (w + (c₃ - c₂) * h₃) := by
        intro d
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h₃ _ => ?_
        rw [← Fintype.sum_equiv (Equiv.subRight ((c₃ - c₂) * d))
          (fun w => H₃ h₁ h₂ (w - (c₃ - c₂) * d + (c₃ - c₂) * d) * H₃ h₁ h₂ (w - (c₃ - c₂) * d + (c₃ - c₂) * d + (c₃ - c₂) * h₃))
          (fun z => H₃ h₁ h₂ (z + (c₃ - c₂) * d) * H₃ h₁ h₂ (z + (c₃ - c₂) * d + (c₃ - c₂) * h₃))
          (fun _ => rfl)]
        refine Finset.sum_congr rfl fun w _ => by
          have bw : w - (c₃ - c₂) * d + (c₃ - c₂) * d = w := by ring
          rw [bw]
      simp_rw [hshift]
      simp [ZMod.card q]
    simp_rw [hinner, ← Finset.mul_sum]
    congr 1
    rw [Fintype.sum_equiv (Equiv.mulLeft₀ c₃ hc₃)
      (fun h₁ => ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ w : ZMod q, H₃ h₁ h₂ w * H₃ h₁ h₂ (w + (c₃ - c₂) * h₃))
      (fun u₁ => ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ w : ZMod q,
        (g₃ w * g₃ (w + u₁) * (g₃ (w + (c₃ - c₁) * h₂) * g₃ (w + (c₃ - c₁) * h₂ + u₁))) *
        (g₃ (w + (c₃ - c₂) * h₃) * g₃ (w + (c₃ - c₂) * h₃ + u₁) *
          (g₃ (w + (c₃ - c₂) * h₃ + (c₃ - c₁) * h₂) * g₃ (w + (c₃ - c₂) * h₃ + (c₃ - c₁) * h₂ + u₁))))
      (fun h₁ => by
        refine Finset.sum_congr rfl fun h₂ _ => Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun w _ => ?_
        simp only [H₃, G₃, Equiv.mulLeft₀_apply])]
    have hre1 : ∀ u₁ : ZMod q,
        ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ w : ZMod q,
          (g₃ w * g₃ (w + u₁) * (g₃ (w + (c₃ - c₁) * h₂) * g₃ (w + (c₃ - c₁) * h₂ + u₁))) *
          (g₃ (w + (c₃ - c₂) * h₃) * g₃ (w + (c₃ - c₂) * h₃ + u₁) *
            (g₃ (w + (c₃ - c₂) * h₃ + (c₃ - c₁) * h₂) * g₃ (w + (c₃ - c₂) * h₃ + (c₃ - c₁) * h₂ + u₁))) =
        ∑ u₂ : ZMod q, ∑ u₃ : ZMod q, ∑ w : ZMod q,
          g₃ w * g₃ (w + u₁) * g₃ (w + u₂) * g₃ (w + u₁ + u₂) *
          g₃ (w + u₃) * g₃ (w + u₁ + u₃) * g₃ (w + u₂ + u₃) * g₃ (w + u₁ + u₂ + u₃) := by
      intro u₁
      rw [Fintype.sum_equiv (Equiv.mulLeft₀ (c₃ - c₁) hc₃₁)
        (fun h₂ => ∑ h₃ : ZMod q, ∑ w : ZMod q,
          (g₃ w * g₃ (w + u₁) * (g₃ (w + (c₃ - c₁) * h₂) * g₃ (w + (c₃ - c₁) * h₂ + u₁))) *
          (g₃ (w + (c₃ - c₂) * h₃) * g₃ (w + (c₃ - c₂) * h₃ + u₁) *
            (g₃ (w + (c₃ - c₂) * h₃ + (c₃ - c₁) * h₂) * g₃ (w + (c₃ - c₂) * h₃ + (c₃ - c₁) * h₂ + u₁))))
        (fun u₂ => ∑ h₃ : ZMod q, ∑ w : ZMod q,
          (g₃ w * g₃ (w + u₁) * (g₃ (w + u₂) * g₃ (w + u₂ + u₁))) *
          (g₃ (w + (c₃ - c₂) * h₃) * g₃ (w + (c₃ - c₂) * h₃ + u₁) *
            (g₃ (w + (c₃ - c₂) * h₃ + u₂) * g₃ (w + (c₃ - c₂) * h₃ + u₂ + u₁))))
        (fun _ => rfl)]
      refine Finset.sum_congr rfl fun u₂ _ => ?_
      rw [Fintype.sum_equiv (Equiv.mulLeft₀ (c₃ - c₂) hc₃₂)
        (fun h₃ => ∑ w : ZMod q,
          (g₃ w * g₃ (w + u₁) * (g₃ (w + u₂) * g₃ (w + u₂ + u₁))) *
          (g₃ (w + (c₃ - c₂) * h₃) * g₃ (w + (c₃ - c₂) * h₃ + u₁) *
            (g₃ (w + (c₃ - c₂) * h₃ + u₂) * g₃ (w + (c₃ - c₂) * h₃ + u₂ + u₁))))
        (fun u₃ => ∑ w : ZMod q,
          (g₃ w * g₃ (w + u₁) * (g₃ (w + u₂) * g₃ (w + u₂ + u₁))) *
          (g₃ (w + u₃) * g₃ (w + u₃ + u₁) *
            (g₃ (w + u₃ + u₂) * g₃ (w + u₃ + u₂ + u₁))))
        (fun _ => rfl)]
      refine Finset.sum_congr rfl fun u₃ _ => Finset.sum_congr rfl fun w _ => ?_
      have k1 : w + u₂ + u₁ = w + u₁ + u₂ := by ring
      have k2 : w + u₃ + u₁ = w + u₁ + u₃ := by ring
      have k3 : w + u₃ + u₂ = w + u₂ + u₃ := by ring
      have k4 : w + u₃ + u₂ + u₁ = w + u₁ + u₂ + u₃ := by ring
      rw [k4, k3, k2, k1]; ring
    simp_rw [hre1]
    -- Move ∑ w to the outermost position
    symm
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u₁ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u₂ _ => ?_
    rw [Finset.sum_comm]
  -- Combine Steps 1, 2, 3
  have hI4 : I ^ 4 ≤ (q : ℝ) ^ 4 * S₂ := by
    have h1 := pow_le_pow_left₀ (sq_nonneg I) hstep1 2
    have h2 := mul_le_mul_of_nonneg_left hstep2 (sq_nonneg (q : ℝ))
    have hIeq : I ^ 4 = (I ^ 2) ^ 2 := by ring
    have hqeq : ((q : ℝ) * S₁) ^ 2 = (q : ℝ) ^ 2 * S₁ ^ 2 := by ring
    have hq4 : (q : ℝ) ^ 2 * ((q : ℝ) ^ 2 * S₂) = (q : ℝ) ^ 4 * S₂ := by ring
    linarith
  have hI8 : I ^ 8 ≤ (q : ℝ) ^ 11 * S₃ := by
    have h1 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ I ^ 4) hI4 2
    have h2 := mul_le_mul_of_nonneg_left hstep3 (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 8)
    have hIeq : I ^ 8 = (I ^ 4) ^ 2 := by ring
    have hqeq : ((q : ℝ) ^ 4 * S₂) ^ 2 = (q : ℝ) ^ 8 * S₂ ^ 2 := by ring
    have hq11 : (q : ℝ) ^ 8 * ((q : ℝ) ^ 3 * S₃) = (q : ℝ) ^ 11 * S₃ := by ring
    linarith
  rw [hS₃_eq] at hI8
  have hq12 : (q : ℝ) ^ 11 * ((q : ℝ) *
      ∑ x : ZMod q, ∑ u₁ : ZMod q, ∑ u₂ : ZMod q, ∑ u₃ : ZMod q,
        g₃ x * g₃ (x + u₁) * g₃ (x + u₂) * g₃ (x + u₁ + u₂) *
        g₃ (x + u₃) * g₃ (x + u₁ + u₃) * g₃ (x + u₂ + u₃) * g₃ (x + u₁ + u₂ + u₃)) =
      (q : ℝ) ^ 12 *
      ∑ x : ZMod q, ∑ u₁ : ZMod q, ∑ u₂ : ZMod q, ∑ u₃ : ZMod q,
        g₃ x * g₃ (x + u₁) * g₃ (x + u₂) * g₃ (x + u₁ + u₂) *
        g₃ (x + u₃) * g₃ (x + u₁ + u₃) * g₃ (x + u₂ + u₃) * g₃ (x + u₁ + u₂ + u₃) := by ring
  linarith

private lemma gvn_u3_4ap_core (q : ℕ) [Fact q.Prime] (hq5 : 5 ≤ q) (E : Finset (ZMod q))
    (hfree : ¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q) * d ∈ E)
    (hth : 2 ≤ ((E.card : ℝ) / (q : ℝ)) ^ 3 * (q : ℝ)) :
    let α : ℝ := (E.card : ℝ) / (q : ℝ)
    let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    (q : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 ≤
      ∑ x : ZMod q, ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
  classical
  haveI : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  dsimp only
  let α : ℝ := (E.card : ℝ) / (q : ℝ)
  let ind : ZMod q → ℝ := fun x => if x ∈ E then (1 : ℝ) else 0
  let f : ZMod q → ℝ := fun x => ind x - α
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hqpos.le
  have hα1 : α ≤ 1 := by
    rw [div_le_one hqpos]
    exact_mod_cast (Finset.card_le_univ E).trans_eq (ZMod.card q)
  have hind_le : ∀ x, |ind x| ≤ 1 := fun x => by dsimp only [ind]; split_ifs <;> norm_num
  have h1_le : ∀ _x : ZMod q, |(1 : ℝ)| ≤ 1 := fun _ => by norm_num
  have hsum_f : ∑ x : ZMod q, f x = 0 := by
    have hsum_ind : ∑ x : ZMod q, ind x = (E.card : ℝ) := by
      dsimp only [ind]
      rw [Finset.sum_boole]
      simp [Finset.filter_mem_eq_inter]
    dsimp only [f]
    rw [Finset.sum_sub_distrib, hsum_ind, Finset.sum_const, Finset.card_univ, ZMod.card q, nsmul_eq_mul]
    have : (q : ℝ) * α = (E.card : ℝ) := mul_div_cancel₀ _ hqpos.ne'
    linarith
  have hcount : ∑ x : ZMod q, ∑ d : ZMod q,
      ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d) = (E.card : ℝ) := by
    have hinner : ∀ x : ZMod q, ∑ d : ZMod q,
        ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d) = ind x := by
      intro x
      rw [Finset.sum_eq_single (0 : ZMod q)]
      · simp [ind]; split_ifs <;> ring
      · intro d _ hd0
        by_contra hne
        have h0 : x ∈ E := by by_contra h; exact hne (by simp [ind, h])
        have h1 : x + d ∈ E := by by_contra h; exact hne (by simp [ind, h])
        have h2 : x + 2 * d ∈ E := by by_contra h; exact hne (by simp [ind, h])
        have h3 : x + 3 * d ∈ E := by by_contra h; exact hne (by simp [ind, h])
        refine hfree ⟨x, d, hd0, fun i hi => ?_⟩
        interval_cases i
        · simpa using h0
        · simpa using h1
        · simpa using h2
        · simpa using h3
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    dsimp only [ind]
    rw [Finset.sum_boole]
    simp [Finset.filter_mem_eq_inter]
  let T₀ : ℝ := ∑ y : ZMod q, ∑ d : ZMod q,
    ind y * ind (y + (-1 : ZMod q) * d) * ind (y + (-2 : ZMod q) * d) * f (y + (-3 : ZMod q) * d)
  let T₁ : ℝ := ∑ y : ZMod q, ∑ d : ZMod q,
    ind y * ind (y + (-1 : ZMod q) * d) * (1 : ℝ) * f (y + (-2 : ZMod q) * d)
  let T₂ : ℝ := ∑ y : ZMod q, ∑ d : ZMod q,
    (1 : ℝ) * ind (y + (3 : ZMod q) * d) * (1 : ℝ) * f (y + (2 : ZMod q) * d)
  have htelesc : (E.card : ℝ) - α ^ 4 * (q : ℝ) ^ 2 = T₀ + α * T₁ + α ^ 2 * T₂ := by
    have hconst : α ^ 4 * (q : ℝ) ^ 2 = ∑ _x : ZMod q, ∑ _d : ZMod q, α ^ 4 := by
      simp [ZMod.card q]; ring
    have hT0 : T₀ = ∑ x : ZMod q, ∑ d : ZMod q, f x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d) := by
      dsimp only [T₀]
      rw [Finset.sum_comm]; symm; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Fintype.sum_equiv (Equiv.addRight (3 * d))
        (fun x => ind (x + 3 * d) * ind (x + 3 * d + (-1 : ZMod q) * d) *
          ind (x + 3 * d + (-2 : ZMod q) * d) * f (x + 3 * d + (-3 : ZMod q) * d))
        (fun y => ind y * ind (y + (-1 : ZMod q) * d) * ind (y + (-2 : ZMod q) * d) * f (y + (-3 : ZMod q) * d))
        (fun _ => rfl)]
      refine Finset.sum_congr rfl fun x _ => ?_
      have a1 : x + 3 * d + (-1 : ZMod q) * d = x + 2 * d := by ring
      have a2 : x + 3 * d + (-2 : ZMod q) * d = x + d := by ring
      have a3 : x + 3 * d + (-3 : ZMod q) * d = x := by ring
      rw [a1, a2, a3]; ring
    have hT1 : T₁ = ∑ x : ZMod q, ∑ d : ZMod q, f (x + d) * ind (x + 2 * d) * ind (x + 3 * d) := by
      dsimp only [T₁]
      rw [Finset.sum_comm]; symm; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Fintype.sum_equiv (Equiv.addRight (3 * d))
        (fun x => ind (x + 3 * d) * ind (x + 3 * d + (-1 : ZMod q) * d) * (1 : ℝ) * f (x + 3 * d + (-2 : ZMod q) * d))
        (fun y => ind y * ind (y + (-1 : ZMod q) * d) * (1 : ℝ) * f (y + (-2 : ZMod q) * d))
        (fun _ => rfl)]
      refine Finset.sum_congr rfl fun x _ => ?_
      have a1 : x + 3 * d + (-1 : ZMod q) * d = x + 2 * d := by ring
      have a2 : x + 3 * d + (-2 : ZMod q) * d = x + d := by ring
      rw [a1, a2]; ring
    have hT2 : T₂ = ∑ x : ZMod q, ∑ d : ZMod q, f (x + 2 * d) * ind (x + 3 * d) := by
      dsimp only [T₂]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => by ring
    have hT3 : ∑ x : ZMod q, ∑ d : ZMod q, f (x + 3 * d) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun d _ => ?_
      rw [Fintype.sum_equiv (Equiv.addRight (3 * d)) (fun x => f (x + 3 * d)) f (fun _ => rfl)]
      exact hsum_f
    rw [← hcount, hconst, hT0, hT1, hT2]
    have hcomb : (∑ x : ZMod q, ∑ d : ZMod q, ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d)) -
        (∑ _x : ZMod q, ∑ _d : ZMod q, α ^ 4) =
        (∑ x : ZMod q, ∑ d : ZMod q, f x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d)) +
        α * (∑ x : ZMod q, ∑ d : ZMod q, f (x + d) * ind (x + 2 * d) * ind (x + 3 * d)) +
        α ^ 2 * (∑ x : ZMod q, ∑ d : ZMod q, f (x + 2 * d) * ind (x + 3 * d)) +
        α ^ 3 * (∑ x : ZMod q, ∑ d : ZMod q, f (x + 3 * d)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
      dsimp only [f]; ring
    rw [hcomb, hT3]; ring
  have hzn : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → (k : ZMod q) ≠ 0 := by
    intro k hk1 hk3 h0
    have hd : q ∣ k := (ZMod.natCast_eq_zero_iff k q).mp h0
    have := Nat.le_of_dvd (by omega) hd
    omega
  have h1ne : (1 : ZMod q) ≠ 0 := by simpa using hzn 1 (by omega) (by omega)
  have h2ne : (2 : ZMod q) ≠ 0 := by simpa using hzn 2 (by omega) (by omega)
  have h3ne : (3 : ZMod q) ≠ 0 := by simpa using hzn 3 (by omega) (by omega)
  let U3f : ℝ := ∑ x : ZMod q, ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
    f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
    f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)
  have hB0 : T₀ ^ 8 ≤ (q : ℝ) ^ 12 * U3f :=
    gvn_u3_trilinear q ind ind ind f (-1) (-2) (-3)
      (neg_ne_zero.mpr h3ne)
      (by rw [show (-3 : ZMod q) - (-1) = -(2 : ZMod q) by ring]; exact neg_ne_zero.mpr h2ne)
      (by rw [show (-3 : ZMod q) - (-2) = -(1 : ZMod q) by ring]; exact neg_ne_zero.mpr h1ne)
      hind_le hind_le hind_le
  have hB1 : T₁ ^ 8 ≤ (q : ℝ) ^ 12 * U3f :=
    gvn_u3_trilinear q ind ind (fun _ => 1) f (-1) (-3) (-2)
      (neg_ne_zero.mpr h2ne)
      (by rw [show (-2 : ZMod q) - (-1) = -(1 : ZMod q) by ring]; exact neg_ne_zero.mpr h1ne)
      (by rw [show (-2 : ZMod q) - (-3) = (1 : ZMod q) by ring]; exact h1ne)
      hind_le hind_le h1_le
  have hB2 : T₂ ^ 8 ≤ (q : ℝ) ^ 12 * U3f :=
    gvn_u3_trilinear q (fun _ => 1) ind (fun _ => 1) f 3 1 2
      h2ne
      (by rw [show (2 : ZMod q) - 3 = -(1 : ZMod q) by ring]; exact neg_ne_zero.mpr h1ne)
      (by rw [show (2 : ZMod q) - 1 = (1 : ZMod q) by ring]; exact h1ne)
      h1_le hind_le h1_le
  have hEq_le : (E.card : ℝ) ≤ α ^ 4 * (q : ℝ) ^ 2 / 2 := by
    have hEeq : (E.card : ℝ) = α * (q : ℝ) := (div_mul_cancel₀ _ hqpos.ne').symm
    have hmul : 2 * (α * (q : ℝ)) ≤ (α ^ 3 * (q : ℝ)) * (α * (q : ℝ)) :=
      mul_le_mul_of_nonneg_right hth (mul_nonneg hα0 hqpos.le)
    linarith [show (α ^ 3 * (q : ℝ)) * (α * (q : ℝ)) = α ^ 4 * (q : ℝ) ^ 2 by ring]
  have hsum_abs : α ^ 4 * (q : ℝ) ^ 2 / 2 ≤ |T₀| + |T₁| + |T₂| := by
    have h1 : α ^ 4 * (q : ℝ) ^ 2 / 2 ≤ -(T₀ + α * T₁ + α ^ 2 * T₂) := by linarith
    have ha1 : -T₀ ≤ |T₀| := neg_le_abs T₀
    have ha2 : -(α * T₁) ≤ |T₁| := by
      have h := neg_le_abs T₁
      have h' : α * (-T₁) ≤ α * |T₁| := mul_le_mul_of_nonneg_left h hα0
      have h'' : α * |T₁| ≤ 1 * |T₁| := mul_le_mul_of_nonneg_right hα1 (abs_nonneg _)
      linarith
    have ha3 : -(α ^ 2 * T₂) ≤ |T₂| := by
      have h := neg_le_abs T₂
      have hα2 : α ^ 2 ≤ 1 := by nlinarith
      have h' : α ^ 2 * (-T₂) ≤ α ^ 2 * |T₂| := mul_le_mul_of_nonneg_left h (sq_nonneg α)
      have h'' : α ^ 2 * |T₂| ≤ 1 * |T₂| := mul_le_mul_of_nonneg_right hα2 (abs_nonneg _)
      linarith
    linarith
  have hM : (q : ℝ) ^ 2 * (α ^ 4 / 8) ≤ max |T₀| (max |T₁| |T₂|) := by
    have h0 := le_max_left |T₀| (max |T₁| |T₂|)
    have h1 := (le_max_left |T₁| |T₂|).trans (le_max_right |T₀| _)
    have h2 := (le_max_right |T₁| |T₂|).trans (le_max_right |T₀| _)
    have hnn : 0 ≤ α ^ 4 * (q : ℝ) ^ 2 := by positivity
    linarith
  have hM8 : (max |T₀| (max |T₁| |T₂|)) ^ 8 ≤ (q : ℝ) ^ 12 * U3f := by
    have habs8 : ∀ x : ℝ, |x| ^ 8 = x ^ 8 := fun x => by
      have : |x| ^ 8 = (|x| ^ 2) ^ 4 := by ring
      rw [this, sq_abs]; ring
    rcases le_total |T₀| (max |T₁| |T₂|) with h01 | h10
    · rw [max_eq_right h01]
      rcases le_total |T₁| |T₂| with h12 | h21
      · rw [max_eq_right h12, habs8]; exact hB2
      · rw [max_eq_left h21, habs8]; exact hB1
    · rw [max_eq_left h10, habs8]; exact hB0
  have hpow8 : ((q : ℝ) ^ 2 * (α ^ 4 / 8)) ^ 8 ≤ (q : ℝ) ^ 12 * U3f :=
    (pow_le_pow_left₀ (by positivity) hM 8).trans hM8
  have hmul : (q : ℝ) ^ 12 * ((q : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8) ≤ (q : ℝ) ^ 12 * U3f := by
    linarith [show ((q : ℝ) ^ 2 * (α ^ 4 / 8)) ^ 8 = (q : ℝ) ^ 12 * ((q : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8) by ring]
  exact le_of_mul_le_mul_left hmul (pow_pos hqpos 12)

private lemma gvn_u3_4ap_direct_core (q : ℕ) [Fact q.Prime] (hq5 : 5 ≤ q) (E : Finset (ZMod q))
    (hfree : ¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q) * d ∈ E) :
    let α : ℝ := (E.card : ℝ) / (q : ℝ)
    let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    ((E.card : ℝ) - α ^ 4 * (q : ℝ) ^ 2) ^ 8 ≤
      (3 : ℝ) ^ 8 * (q : ℝ) ^ 12 *
        ∑ x : ZMod q, ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
  classical
  haveI : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  dsimp only
  let α : ℝ := (E.card : ℝ) / (q : ℝ)
  let ind : ZMod q → ℝ := fun x => if x ∈ E then (1 : ℝ) else 0
  let f : ZMod q → ℝ := fun x => ind x - α
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hqpos.le
  have hα1 : α ≤ 1 := by
    rw [div_le_one hqpos]
    exact_mod_cast (Finset.card_le_univ E).trans_eq (ZMod.card q)
  have hind_le : ∀ x, |ind x| ≤ 1 := fun x => by dsimp only [ind]; split_ifs <;> norm_num
  have h1_le : ∀ _x : ZMod q, |(1 : ℝ)| ≤ 1 := fun _ => by norm_num
  have hsum_f : ∑ x : ZMod q, f x = 0 := by
    have hsum_ind : ∑ x : ZMod q, ind x = (E.card : ℝ) := by
      dsimp only [ind]
      rw [Finset.sum_boole]
      simp [Finset.filter_mem_eq_inter]
    dsimp only [f]
    rw [Finset.sum_sub_distrib, hsum_ind, Finset.sum_const, Finset.card_univ, ZMod.card q, nsmul_eq_mul]
    have : (q : ℝ) * α = (E.card : ℝ) := mul_div_cancel₀ _ hqpos.ne'
    linarith
  have hcount : ∑ x : ZMod q, ∑ d : ZMod q,
      ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d) = (E.card : ℝ) := by
    have hinner : ∀ x : ZMod q, ∑ d : ZMod q,
        ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d) = ind x := by
      intro x
      rw [Finset.sum_eq_single (0 : ZMod q)]
      · simp [ind]; split_ifs <;> ring
      · intro d _ hd0
        by_contra hne
        have h0 : x ∈ E := by by_contra h; exact hne (by simp [ind, h])
        have h1 : x + d ∈ E := by by_contra h; exact hne (by simp [ind, h])
        have h2 : x + 2 * d ∈ E := by by_contra h; exact hne (by simp [ind, h])
        have h3 : x + 3 * d ∈ E := by by_contra h; exact hne (by simp [ind, h])
        refine hfree ⟨x, d, hd0, fun i hi => ?_⟩
        interval_cases i
        · simpa using h0
        · simpa using h1
        · simpa using h2
        · simpa using h3
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    dsimp only [ind]
    rw [Finset.sum_boole]
    simp [Finset.filter_mem_eq_inter]
  let T₀ : ℝ := ∑ y : ZMod q, ∑ d : ZMod q,
    ind y * ind (y + (-1 : ZMod q) * d) * ind (y + (-2 : ZMod q) * d) * f (y + (-3 : ZMod q) * d)
  let T₁ : ℝ := ∑ y : ZMod q, ∑ d : ZMod q,
    ind y * ind (y + (-1 : ZMod q) * d) * (1 : ℝ) * f (y + (-2 : ZMod q) * d)
  let T₂ : ℝ := ∑ y : ZMod q, ∑ d : ZMod q,
    (1 : ℝ) * ind (y + (3 : ZMod q) * d) * (1 : ℝ) * f (y + (2 : ZMod q) * d)
  have htelesc : (E.card : ℝ) - α ^ 4 * (q : ℝ) ^ 2 = T₀ + α * T₁ + α ^ 2 * T₂ := by
    have hconst : α ^ 4 * (q : ℝ) ^ 2 = ∑ _x : ZMod q, ∑ _d : ZMod q, α ^ 4 := by
      simp [ZMod.card q]; ring
    have hT0 : T₀ = ∑ x : ZMod q, ∑ d : ZMod q, f x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d) := by
      dsimp only [T₀]
      rw [Finset.sum_comm]; symm; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Fintype.sum_equiv (Equiv.addRight (3 * d))
        (fun x => ind (x + 3 * d) * ind (x + 3 * d + (-1 : ZMod q) * d) *
          ind (x + 3 * d + (-2 : ZMod q) * d) * f (x + 3 * d + (-3 : ZMod q) * d))
        (fun y => ind y * ind (y + (-1 : ZMod q) * d) * ind (y + (-2 : ZMod q) * d) * f (y + (-3 : ZMod q) * d))
        (fun _ => rfl)]
      refine Finset.sum_congr rfl fun x _ => ?_
      have a1 : x + 3 * d + (-1 : ZMod q) * d = x + 2 * d := by ring
      have a2 : x + 3 * d + (-2 : ZMod q) * d = x + d := by ring
      have a3 : x + 3 * d + (-3 : ZMod q) * d = x := by ring
      rw [a1, a2, a3]; ring
    have hT1 : T₁ = ∑ x : ZMod q, ∑ d : ZMod q, f (x + d) * ind (x + 2 * d) * ind (x + 3 * d) := by
      dsimp only [T₁]
      rw [Finset.sum_comm]; symm; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Fintype.sum_equiv (Equiv.addRight (3 * d))
        (fun x => ind (x + 3 * d) * ind (x + 3 * d + (-1 : ZMod q) * d) * (1 : ℝ) * f (x + 3 * d + (-2 : ZMod q) * d))
        (fun y => ind y * ind (y + (-1 : ZMod q) * d) * (1 : ℝ) * f (y + (-2 : ZMod q) * d))
        (fun _ => rfl)]
      refine Finset.sum_congr rfl fun x _ => ?_
      have a1 : x + 3 * d + (-1 : ZMod q) * d = x + 2 * d := by ring
      have a2 : x + 3 * d + (-2 : ZMod q) * d = x + d := by ring
      rw [a1, a2]; ring
    have hT2 : T₂ = ∑ x : ZMod q, ∑ d : ZMod q, f (x + 2 * d) * ind (x + 3 * d) := by
      dsimp only [T₂]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => by ring
    have hT3 : ∑ x : ZMod q, ∑ d : ZMod q, f (x + 3 * d) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun d _ => ?_
      rw [Fintype.sum_equiv (Equiv.addRight (3 * d)) (fun x => f (x + 3 * d)) f (fun _ => rfl)]
      exact hsum_f
    rw [← hcount, hconst, hT0, hT1, hT2]
    have hcomb : (∑ x : ZMod q, ∑ d : ZMod q, ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d)) -
        (∑ _x : ZMod q, ∑ _d : ZMod q, α ^ 4) =
        (∑ x : ZMod q, ∑ d : ZMod q, f x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d)) +
        α * (∑ x : ZMod q, ∑ d : ZMod q, f (x + d) * ind (x + 2 * d) * ind (x + 3 * d)) +
        α ^ 2 * (∑ x : ZMod q, ∑ d : ZMod q, f (x + 2 * d) * ind (x + 3 * d)) +
        α ^ 3 * (∑ x : ZMod q, ∑ d : ZMod q, f (x + 3 * d)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
      dsimp only [f]; ring
    rw [hcomb, hT3]; ring
  have hzn : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → (k : ZMod q) ≠ 0 := by
    intro k hk1 hk3 h0
    have hd : q ∣ k := (ZMod.natCast_eq_zero_iff k q).mp h0
    have := Nat.le_of_dvd (by omega) hd
    omega
  have h1ne : (1 : ZMod q) ≠ 0 := by simpa using hzn 1 (by omega) (by omega)
  have h2ne : (2 : ZMod q) ≠ 0 := by simpa using hzn 2 (by omega) (by omega)
  have h3ne : (3 : ZMod q) ≠ 0 := by simpa using hzn 3 (by omega) (by omega)
  let U3f : ℝ := ∑ x : ZMod q, ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
    f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
    f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)
  have hB0 : T₀ ^ 8 ≤ (q : ℝ) ^ 12 * U3f :=
    gvn_u3_trilinear q ind ind ind f (-1) (-2) (-3)
      (neg_ne_zero.mpr h3ne)
      (by rw [show (-3 : ZMod q) - (-1) = -(2 : ZMod q) by ring]; exact neg_ne_zero.mpr h2ne)
      (by rw [show (-3 : ZMod q) - (-2) = -(1 : ZMod q) by ring]; exact neg_ne_zero.mpr h1ne)
      hind_le hind_le hind_le
  have hB1 : T₁ ^ 8 ≤ (q : ℝ) ^ 12 * U3f :=
    gvn_u3_trilinear q ind ind (fun _ => 1) f (-1) (-3) (-2)
      (neg_ne_zero.mpr h2ne)
      (by rw [show (-2 : ZMod q) - (-1) = -(1 : ZMod q) by ring]; exact neg_ne_zero.mpr h1ne)
      (by rw [show (-2 : ZMod q) - (-3) = (1 : ZMod q) by ring]; exact h1ne)
      hind_le hind_le h1_le
  have hB2 : T₂ ^ 8 ≤ (q : ℝ) ^ 12 * U3f :=
    gvn_u3_trilinear q (fun _ => 1) ind (fun _ => 1) f 3 1 2
      h2ne
      (by rw [show (2 : ZMod q) - 3 = -(1 : ZMod q) by ring]; exact neg_ne_zero.mpr h1ne)
      (by rw [show (2 : ZMod q) - 1 = (1 : ZMod q) by ring]; exact h1ne)
      h1_le hind_le h1_le
  have habs_le : |(E.card : ℝ) - α ^ 4 * (q : ℝ) ^ 2| ≤ 3 * max |T₀| (max |T₁| |T₂|) := by
    rw [htelesc]
    have htri : |T₀ + α * T₁ + α ^ 2 * T₂| ≤ |T₀| + |α * T₁| + |α ^ 2 * T₂| := by
      linarith [abs_add_le (T₀ + α * T₁) (α ^ 2 * T₂), abs_add_le T₀ (α * T₁)]
    have ha1 : |α * T₁| ≤ |T₁| := by
      rw [abs_mul, abs_of_nonneg hα0]
      exact (mul_le_mul_of_nonneg_right hα1 (abs_nonneg _)).trans_eq (one_mul _)
    have ha2 : |α ^ 2 * T₂| ≤ |T₂| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg α)]
      have hα2 : α ^ 2 ≤ 1 := by nlinarith
      exact (mul_le_mul_of_nonneg_right hα2 (abs_nonneg _)).trans_eq (one_mul _)
    have h0 := le_max_left |T₀| (max |T₁| |T₂|)
    have h1 := (le_max_left |T₁| |T₂|).trans (le_max_right |T₀| _)
    have h2 := (le_max_right |T₁| |T₂|).trans (le_max_right |T₀| _)
    linarith
  have hM8 : (max |T₀| (max |T₁| |T₂|)) ^ 8 ≤ (q : ℝ) ^ 12 * U3f := by
    have habs8 : ∀ x : ℝ, |x| ^ 8 = x ^ 8 := fun x => by
      have : |x| ^ 8 = (|x| ^ 2) ^ 4 := by ring
      rw [this, sq_abs]; ring
    rcases le_total |T₀| (max |T₁| |T₂|) with h01 | h10
    · rw [max_eq_right h01]
      rcases le_total |T₁| |T₂| with h12 | h21
      · rw [max_eq_right h12, habs8]; exact hB2
      · rw [max_eq_left h21, habs8]; exact hB1
    · rw [max_eq_left h10, habs8]; exact hB0
  have hpow : ((E.card : ℝ) - α ^ 4 * (q : ℝ) ^ 2) ^ 8 ≤ (3 * max |T₀| (max |T₁| |T₂|)) ^ 8 := by
    have hlhs : ((E.card : ℝ) - α ^ 4 * (q : ℝ) ^ 2) ^ 8 = |(E.card : ℝ) - α ^ 4 * (q : ℝ) ^ 2| ^ 8 := by
      have : |(E.card : ℝ) - α ^ 4 * (q : ℝ) ^ 2| ^ 8 = (|(E.card : ℝ) - α ^ 4 * (q : ℝ) ^ 2| ^ 2) ^ 4 := by ring
      rw [this, sq_abs]; ring
    rw [hlhs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs_le 8
  calc ((E.card : ℝ) - α ^ 4 * (q : ℝ) ^ 2) ^ 8
      ≤ (3 * max |T₀| (max |T₁| |T₂|)) ^ 8 := hpow
    _ = (3 : ℝ) ^ 8 * (max |T₀| (max |T₁| |T₂|)) ^ 8 := by ring
    _ ≤ (3 : ℝ) ^ 8 * ((q : ℝ) ^ 12 * U3f) := mul_le_mul_of_nonneg_left hM8 (by positivity)
    _ = (3 : ℝ) ^ 8 * (q : ℝ) ^ 12 * U3f := by ring

private noncomputable def eChar (q : ℕ) (z : ZMod q) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((z.val : ℕ) : ℂ) / (q : ℂ))

private lemma eChar_zero (q : ℕ) [NeZero q] : eChar q 0 = 1 := by
  simp [eChar]

private lemma eChar_add (q : ℕ) [NeZero q] (a b : ZMod q) :
    eChar q (a + b) = eChar q a * eChar q b := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  let k : ℕ := (a.val + b.val) / q
  have hnat : (a + b).val + q * k = a.val + b.val := by
    rw [ZMod.val_add]
    exact Nat.mod_add_div (a.val + b.val) q
  have hC : (((a + b).val : ℕ) : ℂ) + (q : ℂ) * (k : ℂ) = ((a.val : ℕ) : ℂ) + ((b.val : ℕ) : ℂ) := by
    exact_mod_cast hnat
  have harg : 2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (q : ℂ) +
      2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (q : ℂ) =
      2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (q : ℂ) +
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    calc 2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (q : ℂ) +
          2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (q : ℂ)
        = (2 * Real.pi * Complex.I) * (((a.val : ℕ) : ℂ) + ((b.val : ℕ) : ℂ)) / (q : ℂ) := by ring
      _ = (2 * Real.pi * Complex.I) * ((((a + b).val : ℕ) : ℂ) + (q : ℂ) * (k : ℂ)) / (q : ℂ) := by rw [← hC]
      _ = 2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (q : ℂ) +
          (k : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hq]
  dsimp only [eChar]
  rw [← Complex.exp_add, harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

private lemma norm_eChar (q : ℕ) (a : ZMod q) : ‖eChar q a‖ = 1 := by
  dsimp only [eChar]
  have harg : 2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (q : ℂ) =
      (((2 * Real.pi * ((a.val : ℕ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma conj_eChar (q : ℕ) [NeZero q] (a : ZMod q) :
    starRingEnd ℂ (eChar q a) = eChar q (-a) := by
  have h1 : eChar q a * eChar q (-a) = 1 := by rw [← eChar_add, add_neg_cancel, eChar_zero]
  have h2 : eChar q a * starRingEnd ℂ (eChar q a) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_eChar]; norm_num
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) (h2.trans h1.symm)

private lemma sum_eChar_mul (q : ℕ) [NeZero q] (c : ZMod q) :
    ∑ x : ZMod q, eChar q (x * c) = if c = 0 then (q : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc; simp [eChar_zero, ZMod.card q]
  · rw [if_neg hc]
    have hne1 : eChar q c ≠ 1 := by
      intro h1
      rw [eChar, Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : ((c.val : ℕ) : ℂ) / (q : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ h2piI
        calc (2 * Real.pi * Complex.I) * (((c.val : ℕ) : ℂ) / (q : ℂ))
            = 2 * Real.pi * Complex.I * ((c.val : ℕ) : ℂ) / (q : ℂ) := by ring
          _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
          _ = (2 * Real.pi * Complex.I) * (n : ℂ) := mul_comm _ _
      have hdiv' : ((((c.val : ℕ) : ℝ) / (q : ℝ) : ℝ) : ℂ) = ((n : ℝ) : ℂ) := by
        push_cast; exact hdiv
      have hre : ((c.val : ℕ) : ℝ) / (q : ℝ) = (n : ℝ) := Complex.ofReal_injective hdiv'
      have hc_pos : 0 < c.val := Nat.pos_of_ne_zero fun h0 => hc ((ZMod.val_eq_zero c).mp h0)
      have hc_lt : c.val < q := c.val_lt
      have h0n : (0 : ℝ) < (n : ℝ) := by rw [← hre]; positivity
      have hn1 : (n : ℝ) < 1 := by rw [← hre, div_lt_one hqpos]; exact_mod_cast hc_lt
      have h0nZ : (0 : ℤ) < n := by exact_mod_cast h0n
      have hn1Z : n < (1 : ℤ) := by exact_mod_cast hn1
      omega
    have hshift : eChar q c * ∑ x : ZMod q, eChar q (x * c) = ∑ x : ZMod q, eChar q (x * c) := by
      rw [Finset.mul_sum]
      calc ∑ x : ZMod q, eChar q c * eChar q (x * c)
          = ∑ x : ZMod q, eChar q ((x + 1) * c) := Finset.sum_congr rfl fun x _ => by
              rw [← eChar_add]; congr 1; ring
        _ = ∑ x : ZMod q, eChar q (x * c) :=
              Fintype.sum_equiv (Equiv.addRight (1 : ZMod q)) _ _ fun _ => rfl
    have hsub : (eChar q c - 1) * ∑ x : ZMod q, eChar q (x * c) = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne1)

private noncomputable def fSum (q : ℕ) [NeZero q] (g : ZMod q → ℝ) (r : ZMod q) : ℂ :=
  ∑ x : ZMod q, ((g x : ℝ) : ℂ) * eChar q (x * r)

private lemma norm_sq_fSum_cast (q : ℕ) [NeZero q] (g : ZMod q → ℝ) (r : ZMod q) :
    ((‖fSum q g r‖ : ℂ) ^ 2) =
      ∑ x : ZMod q, ∑ y : ZMod q, ((g x * g y : ℝ) : ℂ) * eChar q ((x - y) * r) := by
  have h1 : ((‖fSum q g r‖ : ℂ) ^ 2) = fSum q g r * starRingEnd ℂ (fSum q g r) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [h1, fSum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul, Complex.conj_ofReal, conj_eChar]
  have he : eChar q (x * r) * eChar q (-(y * r)) = eChar q ((x - y) * r) := by
    rw [← eChar_add]; congr 1; ring
  push_cast; linear_combination ((g x : ℂ) * (g y : ℂ)) * he

private lemma norm_fSum_le (q : ℕ) [NeZero q] (g : ZMod q → ℝ) (hg : ∀ x, |g x| ≤ 1) (r : ZMod q) :
    ‖fSum q g r‖ ≤ (q : ℝ) := by
  dsimp only [fSum]
  calc ‖∑ x : ZMod q, ((g x : ℝ) : ℂ) * eChar q (x * r)‖
      ≤ ∑ x : ZMod q, ‖((g x : ℝ) : ℂ) * eChar q (x * r)‖ := norm_sum_le _ _
    _ ≤ ∑ _x : ZMod q, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_eChar, mul_one]; exact hg x
    _ = (q : ℝ) := by simp [ZMod.card q]

private lemma parseval_l2 (q : ℕ) [NeZero q] (g : ZMod q → ℝ) :
    ∑ r : ZMod q, ‖fSum q g r‖ ^ 2 = (q : ℝ) * ∑ x : ZMod q, (g x) ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [norm_sq_fSum_cast]
  rw [Finset.sum_comm]
  calc ∑ x : ZMod q, ∑ r : ZMod q, ∑ y : ZMod q, ((g x * g y : ℝ) : ℂ) * eChar q ((x - y) * r)
      = ∑ x : ZMod q, ∑ y : ZMod q, ((g x * g y : ℝ) : ℂ) * ∑ r : ZMod q, eChar q (r * (x - y)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by rw [mul_comm (x - y) r]
    _ = ∑ x : ZMod q, ∑ y : ZMod q, if y = x then (q : ℂ) * ((g x : ℂ) ^ 2) else 0 := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [sum_eChar_mul]
        by_cases hxy : y = x
        · subst hxy; simp [sq]; ring
        · have hsub : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
          simp [hxy, hsub]
    _ = (q : ℂ) * ∑ x : ZMod q, (g x : ℂ) ^ 2 := by
        simp [Finset.mul_sum]

private lemma u2_parseval (q : ℕ) [NeZero q] (g : ZMod q → ℝ) :
    (q : ℝ) * (∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ x : ZMod q,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂)) =
      ∑ r : ZMod q, ‖fSum q g r‖ ^ 4 := by
  apply Complex.ofReal_injective
  push_cast
  symm
  have h4 : ∀ r : ZMod q, ((‖fSum q g r‖ : ℂ) ^ 4) =
      ((‖fSum q g r‖ : ℂ) ^ 2) * ((‖fSum q g r‖ : ℂ) ^ 2) := fun r => by ring
  simp_rw [h4, norm_sq_fSum_cast]
  have hstep1 : ∑ r : ZMod q,
      (∑ x : ZMod q, ∑ y : ZMod q, ((g x * g y : ℝ) : ℂ) * eChar q ((x - y) * r)) *
      (∑ z : ZMod q, ∑ w : ZMod q, ((g z * g w : ℝ) : ℂ) * eChar q ((z - w) * r)) =
      ∑ x : ZMod q, ∑ y : ZMod q, ∑ z : ZMod q, ∑ w : ZMod q,
        ((g x * g y * g z * g w : ℝ) : ℂ) * ∑ r : ZMod q, eChar q (r * (x - y + z - w)) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ => ?_
    refine Finset.sum_congr rfl fun r _ => ?_
    have he : eChar q ((x - y) * r) * eChar q ((z - w) * r) = eChar q (r * (x - y + z - w)) := by
      rw [← eChar_add]; congr 1; ring
    push_cast; linear_combination ((g x : ℂ) * (g y : ℂ) * (g z : ℂ) * (g w : ℂ)) * he
  rw [hstep1]
  have hstep2 : ∑ x : ZMod q, ∑ y : ZMod q, ∑ z : ZMod q, ∑ w : ZMod q,
      ((g x * g y * g z * g w : ℝ) : ℂ) * ∑ r : ZMod q, eChar q (r * (x - y + z - w)) =
      (q : ℂ) * ∑ x : ZMod q, ∑ y : ZMod q, ∑ z : ZMod q,
        ((g x * g y * g z * g (x - y + z) : ℝ) : ℂ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
    have hinner : ∑ w : ZMod q, ((g x * g y * g z * g w : ℝ) : ℂ) *
        ∑ r : ZMod q, eChar q (r * (x - y + z - w)) =
        ∑ w : ZMod q, if w = x - y + z then (q : ℂ) * ((g x * g y * g z * g (x - y + z) : ℝ) : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [sum_eChar_mul]
      by_cases hw : w = x - y + z
      · subst hw; simp [sub_self]; ring
      · have hne : x - y + z - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
        simp [hw, hne]
    rw [hinner]; simp
  rw [hstep2]
  congr 1
  have hre : ∑ x : ZMod q, ∑ y : ZMod q, ∑ z : ZMod q, ((g x * g y * g z * g (x - y + z) : ℝ) : ℂ) =
      ∑ x : ZMod q, ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ((g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Fintype.sum_equiv (Equiv.addLeft x) (fun h₁ => ∑ z : ZMod q, ((g x * g (x + h₁) * g z * g (x - (x + h₁) + z) : ℝ) : ℂ))
        (fun y => ∑ z : ZMod q, ((g x * g y * g z * g (x - y + z) : ℝ) : ℂ)) (fun _ => rfl)]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [← Fintype.sum_equiv (Equiv.addLeft (x + h₁))
        (fun h₂ => ((g x * g (x + h₁) * g (x + h₁ + h₂) * g (x - (x + h₁) + (x + h₁ + h₂)) : ℝ) : ℂ))
        (fun z => ((g x * g (x + h₁) * g z * g (x - (x + h₁) + z) : ℝ) : ℂ)) (fun _ => rfl)]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    have harg : x - (x + h₁) + (x + h₁ + h₂) = x + h₂ := by ring
    rw [harg]; push_cast; ring
  rw [hre]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h₂ _ => Finset.sum_congr rfl fun x _ => by push_cast; ring

private lemma u2_max_spectrum (q : ℕ) [NeZero q] (g : ZMod q → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∃ r₀ : ZMod q,
      ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ x : ZMod q,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) ≤ (q : ℝ) * ‖fSum q g r₀‖ ^ 2 := by
  have hne : (Finset.univ : Finset (ZMod q)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨r₀, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun r : ZMod q => ‖fSum q g r‖ ^ 2) hne
  refine ⟨r₀, ?_⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hl4 := u2_parseval q g
  have hl2 := parseval_l2 q g
  have hsum_g2 : ∑ x : ZMod q, (g x) ^ 2 ≤ (q : ℝ) := by
    calc ∑ x : ZMod q, (g x) ^ 2 ≤ ∑ _x : ZMod q, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
          have hx := hg x; rw [abs_le] at hx; nlinarith
      _ = (q : ℝ) := by simp [ZMod.card q]
  have h4le : ∑ r : ZMod q, ‖fSum q g r‖ ^ 4 ≤ ‖fSum q g r₀‖ ^ 2 * ∑ r : ZMod q, ‖fSum q g r‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have hle := hmax r (Finset.mem_univ r)
    have hnn : 0 ≤ ‖fSum q g r‖ ^ 2 := sq_nonneg _
    nlinarith [show ‖fSum q g r‖ ^ 4 = (‖fSum q g r‖ ^ 2) * (‖fSum q g r‖ ^ 2) by ring]
  have hmul : (q : ℝ) * (∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ x : ZMod q,
      g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂)) ≤ (q : ℝ) * ((q : ℝ) * ‖fSum q g r₀‖ ^ 2) := by
    rw [hl4]
    have h1 : ‖fSum q g r₀‖ ^ 2 * ((q : ℝ) * ∑ x : ZMod q, (g x) ^ 2) ≤ ‖fSum q g r₀‖ ^ 2 * ((q : ℝ) * (q : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_g2 hqpos.le) (sq_nonneg _)
    rw [hl2] at h4le
    linarith
  exact le_of_mul_le_mul_left hmul hqpos

private lemma cs_pair_finset {α : Type*} (s : Finset α) (a b : α → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) := by
  have h0 : (0 : ℝ) ≤ ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 =
      2 * (∑ i ∈ s, a i ^ 2) * (∑ j ∈ s, b j ^ 2) - 2 * (∑ i ∈ s, a i * b i) ^ 2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_pow]
    have h1 : ∑ i ∈ s, ∑ j ∈ s, a i ^ 2 * b j ^ 2 = (∑ i ∈ s, a i ^ 2) * (∑ j ∈ s, b j ^ 2) := by
      calc ∑ i ∈ s, ∑ j ∈ s, a i ^ 2 * b j ^ 2
          = ∑ i ∈ s, a i ^ 2 * ∑ j ∈ s, b j ^ 2 := Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = (∑ i ∈ s, a i ^ 2) * (∑ j ∈ s, b j ^ 2) := (Finset.sum_mul _ _ _).symm
    have h3 : ∑ i ∈ s, ∑ j ∈ s, a j ^ 2 * b i ^ 2 = (∑ i ∈ s, a i ^ 2) * (∑ j ∈ s, b j ^ 2) := by
      rw [Finset.sum_comm]
      exact h1
    have h2 : ∑ i ∈ s, ∑ j ∈ s, 2 * (a i * b j) * (a j * b i) = 2 * (∑ i ∈ s, a i * b i) ^ 2 := by
      calc ∑ i ∈ s, ∑ j ∈ s, 2 * (a i * b j) * (a j * b i)
          = ∑ i ∈ s, ∑ j ∈ s, (2 * (a i * b i)) * (a j * b j) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i ∈ s, (2 * (a i * b i)) * ∑ j ∈ s, a j * b j :=
            Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = (∑ i ∈ s, 2 * (a i * b i)) * ∑ j ∈ s, a j * b j := (Finset.sum_mul _ _ _).symm
        _ = (2 * ∑ i ∈ s, a i * b i) * ∑ j ∈ s, a j * b j := by rw [← Finset.mul_sum]
        _ = 2 * (∑ i ∈ s, a i * b i) ^ 2 := by ring
    rw [h1, h2, h3]; ring
  linarith

private lemma cs_ones_finset {α : Type*} (s : Finset α) (a : α → ℝ) :
    (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, a i ^ 2 := by
  have h := cs_pair_finset s (fun _ => (1 : ℝ)) a
  simpa using h

private lemma gowers_u3_energy_core (q : ℕ) [NeZero q] (f : ZMod q → ℝ) (ξ : ZMod q → ZMod q)
    (hf : ∀ x, |f x| ≤ 1) :
    (∑ h : ZMod q, ‖fSum q (fun x => f x * f (x + h)) (ξ h)‖ ^ 2) ^ 4 ≤
      (q : ℝ) ^ 9 *
        ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
          (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
            ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) := by
  classical
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  let S : ℝ := ∑ h : ZMod q, ‖fSum q (fun x => f x * f (x + h)) (ξ h)‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let innerC : ZMod q → ZMod q → ℂ := fun d z =>
    ∑ x : ZMod q, ((f x * f (x + d) : ℝ) : ℂ) * eChar q (-(d * ξ (z - x)))
  have hS_cast : (S : ℂ) =
      ∑ d : ZMod q, ∑ z : ZMod q, ((f z * f (z + d) : ℝ) : ℂ) * innerC d z := by
    dsimp only [S, innerC]
    push_cast
    simp_rw [norm_sq_fSum_cast]
    have h1 : ∀ h : ZMod q, ∑ x : ZMod q, ∑ y : ZMod q,
        ((f x * f (x + h) * (f y * f (y + h)) : ℝ) : ℂ) * eChar q ((x - y) * ξ h) =
        ∑ d : ZMod q, ∑ x : ZMod q,
          ((f x * f (x + h) * (f (x + d) * f (x + d + h)) : ℝ) : ℂ) * eChar q (-(d * ξ h)) := by
      intro h
      have hre : ∀ x : ZMod q, ∑ y : ZMod q,
          ((f x * f (x + h) * (f y * f (y + h)) : ℝ) : ℂ) * eChar q ((x - y) * ξ h) =
          ∑ d : ZMod q,
            ((f x * f (x + h) * (f (x + d) * f (x + d + h)) : ℝ) : ℂ) * eChar q (-(d * ξ h)) := by
        intro x
        rw [← Fintype.sum_equiv (Equiv.addLeft x)
          (fun d => ((f x * f (x + h) * (f (x + d) * f (x + d + h)) : ℝ) : ℂ) * eChar q ((x - (x + d)) * ξ h))
          (fun y => ((f x * f (x + h) * (f y * f (y + h)) : ℝ) : ℂ) * eChar q ((x - y) * ξ h))
          (fun _ => rfl)]
        refine Finset.sum_congr rfl fun d _ => by congr 2; ring
      simp_rw [hre]; rw [Finset.sum_comm]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    have h2 : ∀ x : ZMod q, ∑ h : ZMod q,
        ((f x * f (x + h) * (f (x + d) * f (x + d + h)) : ℝ) : ℂ) * eChar q (-(d * ξ h)) =
        ∑ z : ZMod q,
          ((f z * f (z + d) : ℝ) : ℂ) * (((f x * f (x + d) : ℝ) : ℂ) * eChar q (-(d * ξ (z - x)))) := by
      intro x
      rw [← Fintype.sum_equiv (Equiv.subRight x)
        (fun z => ((f x * f (x + (z - x)) * (f (x + d) * f (x + d + (z - x))) : ℝ) : ℂ) * eChar q (-(d * ξ (z - x))))
        (fun h => ((f x * f (x + h) * (f (x + d) * f (x + d + h)) : ℝ) : ℂ) * eChar q (-(d * ξ h)))
        (fun _ => rfl)]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hz1 : x + (z - x) = z := by ring
      have hz2 : x + d + (z - x) = z + d := by ring
      rw [hz1, hz2]; push_cast; ring
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => by
      push_cast; rw [Finset.mul_sum]
  let T : ℝ := ∑ d : ZMod q, ∑ z : ZMod q, ‖innerC d z‖ ^ 2
  have hS_le : S ≤ ∑ p : ZMod q × ZMod q, ‖innerC p.1 p.2‖ := by
    have hnorm : S = ‖(S : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS_nn]
    rw [hnorm, hS_cast, Fintype.sum_prod_type]
    calc ‖∑ d : ZMod q, ∑ z : ZMod q, ((f z * f (z + d) : ℝ) : ℂ) * innerC d z‖
        ≤ ∑ d : ZMod q, ‖∑ z : ZMod q, ((f z * f (z + d) : ℝ) : ℂ) * innerC d z‖ := norm_sum_le _ _
      _ ≤ ∑ d : ZMod q, ∑ z : ZMod q, ‖((f z * f (z + d) : ℝ) : ℂ) * innerC d z‖ :=
          Finset.sum_le_sum fun d _ => norm_sum_le _ _
      _ ≤ ∑ d : ZMod q, ∑ z : ZMod q, ‖innerC d z‖ :=
          Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun z _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hf2 : |f z * f (z + d)| ≤ 1 := by
              rw [abs_mul]; exact mul_le_one₀ (hf z) (abs_nonneg _) (hf (z + d))
            nlinarith [norm_nonneg (innerC d z)]
  have hCS1 : S ^ 2 ≤ (q : ℝ) ^ 2 * T := by
    have hsq := pow_le_pow_left₀ hS_nn hS_le 2
    have hcs := cs_ones_finset (Finset.univ : Finset (ZMod q × ZMod q)) (fun p => ‖innerC p.1 p.2‖)
    have hcard : ((Finset.univ : Finset (ZMod q × ZMod q)).card : ℝ) = (q : ℝ) ^ 2 := by
      simp [Finset.card_univ, Fintype.card_prod, ZMod.card q, sq]
    rw [hcard] at hcs
    simp_rw [Fintype.sum_prod_type] at hsq hcs
    exact hsq.trans hcs
  have hT_eq : T = ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
      ‖fSum q (fun w => f w * f (w + (h₁ - h₂))) (ξ h₁ - ξ h₂)‖ ^ 2 := by
    apply Complex.ofReal_injective
    dsimp only [T]
    push_cast
    have hinner_sq : ∀ d z : ZMod q, ((‖innerC d z‖ : ℂ) ^ 2) =
        ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
          ((f (z - h₁) * f (z - h₁ + d) * (f (z - h₂) * f (z - h₂ + d)) : ℝ) : ℂ) *
          eChar q (d * (ξ h₂ - ξ h₁)) := by
      intro d z
      have hmc : ((‖innerC d z‖ : ℂ) ^ 2) = innerC d z * starRingEnd ℂ (innerC d z) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hmc]
      dsimp only [innerC]
      rw [map_sum, Finset.sum_mul]
      rw [← Fintype.sum_equiv (Equiv.subLeft z)
        (fun h₁ => ((f (z - h₁) * f (z - h₁ + d) : ℝ) : ℂ) * eChar q (-(d * ξ (z - (z - h₁)))) *
          ∑ x' : ZMod q, starRingEnd ℂ (((f x' * f (x' + d) : ℝ) : ℂ) * eChar q (-(d * ξ (z - x')))))
        (fun x => ((f x * f (x + d) : ℝ) : ℂ) * eChar q (-(d * ξ (z - x))) *
          ∑ x' : ZMod q, starRingEnd ℂ (((f x' * f (x' + d) : ℝ) : ℂ) * eChar q (-(d * ξ (z - x')))))
        (fun _ => rfl)]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.mul_sum]
      rw [← Fintype.sum_equiv (Equiv.subLeft z)
        (fun h₂ => ((f (z - h₁) * f (z - h₁ + d) : ℝ) : ℂ) * eChar q (-(d * ξ (z - (z - h₁)))) *
          starRingEnd ℂ (((f (z - h₂) * f (z - h₂ + d) : ℝ) : ℂ) * eChar q (-(d * ξ (z - (z - h₂))))))
        (fun x' => ((f (z - h₁) * f (z - h₁ + d) : ℝ) : ℂ) * eChar q (-(d * ξ (z - (z - h₁)))) *
          starRingEnd ℂ (((f x' * f (x' + d) : ℝ) : ℂ) * eChar q (-(d * ξ (z - x')))))
        (fun _ => rfl)]
      refine Finset.sum_congr rfl fun h₂ _ => ?_
      rw [map_mul, Complex.conj_ofReal, conj_eChar, sub_sub_cancel, sub_sub_cancel]
      have he : eChar q (-(d * ξ h₁)) * eChar q (-( -(d * ξ h₂))) = eChar q (d * (ξ h₂ - ξ h₁)) := by
        rw [← eChar_add]; congr 1; ring
      push_cast
      linear_combination ((f (z - h₁) : ℂ) * (f (z - h₁ + d) : ℂ) * (f (z - h₂) : ℂ) * (f (z - h₂ + d) : ℂ)) * he
    simp_rw [hinner_sq]
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext z; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext d; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [norm_sq_fSum_cast, Finset.sum_comm]
    rw [← Fintype.sum_equiv (Equiv.addRight h₁)
      (fun w => ∑ d : ZMod q, ((f (w + h₁ - h₁) * f (w + h₁ - h₁ + d) * (f (w + h₁ - h₂) * f (w + h₁ - h₂ + d)) : ℝ) : ℂ) * eChar q (d * (ξ h₂ - ξ h₁)))
      (fun z => ∑ d : ZMod q, ((f (z - h₁) * f (z - h₁ + d) * (f (z - h₂) * f (z - h₂ + d)) : ℝ) : ℂ) * eChar q (d * (ξ h₂ - ξ h₁)))
      (fun _ => rfl)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Fintype.sum_equiv (Equiv.subRight w)
      (fun u => ((f (w + h₁ - h₁) * f (w + h₁ - h₁ + (u - w)) * (f (w + h₁ - h₂) * f (w + h₁ - h₂ + (u - w))) : ℝ) : ℂ) * eChar q ((u - w) * (ξ h₂ - ξ h₁)))
      (fun d => ((f (w + h₁ - h₁) * f (w + h₁ - h₁ + d) * (f (w + h₁ - h₂) * f (w + h₁ - h₂ + d)) : ℝ) : ℂ) * eChar q (d * (ξ h₂ - ξ h₁)))
      (fun _ => rfl)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have ha1 : w + h₁ - h₁ = w := by ring
    have ha2 : w + h₁ - h₁ + (u - w) = u := by ring
    have ha3 : w + h₁ - h₂ = w + (h₁ - h₂) := by ring
    have ha4 : w + h₁ - h₂ + (u - w) = u + (h₁ - h₂) := by ring
    have ha5 : (u - w) * (ξ h₂ - ξ h₁) = (w - u) * (ξ h₁ - ξ h₂) := by ring
    rw [ha2, ha1, ha4, ha3, ha5]; push_cast; ring
  let N : ZMod q → ZMod q → ℕ := fun t r =>
    ((Finset.univ : Finset (ZMod q × ZMod q)).filter (fun p => p.1 - p.2 = t ∧ ξ p.1 - ξ p.2 = r)).card
  have hT_group : T = ∑ p : ZMod q × ZMod q, (N p.1 p.2 : ℝ) * ‖fSum q (fun w => f w * f (w + p.1)) p.2‖ ^ 2 := by
    rw [hT_eq, Fintype.sum_prod_type]
    calc ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ‖fSum q (fun w => f w * f (w + (h₁ - h₂))) (ξ h₁ - ξ h₂)‖ ^ 2
        = ∑ p : ZMod q × ZMod q, ∑ t : ZMod q, ∑ r : ZMod q,
            if p.1 - p.2 = t ∧ ξ p.1 - ξ p.2 = r then ‖fSum q (fun w => f w * f (w + t)) r‖ ^ 2 else 0 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
          rw [Finset.sum_eq_single (h₁ - h₂)]
          · rw [Finset.sum_eq_single (ξ h₁ - ξ h₂)]
            · simp
            · intro r _ hr; simp [hr.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro t _ ht
            exact Finset.sum_eq_zero fun r _ => if_neg fun h => ht h.1.symm
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = ∑ t : ZMod q, ∑ r : ZMod q, (N t r : ℝ) * ‖fSum q (fun w => f w * f (w + t)) r‖ ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hN_sq_nat : ∑ p : ZMod q × ZMod q, (N p.1 p.2) ^ 2 =
      ((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧ ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ t r : ZMod q, (N t r) ^ 2 =
        ((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
          (fun x => x.1 - x.2.2.1 = t ∧ x.2.2.2 - x.2.1 = t ∧
            ξ x.1 - ξ x.2.2.1 = r ∧ ξ x.2.2.2 - ξ x.2.1 = r)).card := by
      intro t r
      rw [sq, ← Finset.card_product]
      refine Finset.card_bij (fun a _ => (a.1.1, a.2.2, a.1.2, a.2.1)) ?_ ?_ ?_
      · intro a ha
        simp only [N, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact ⟨ha.1.1, ha.2.1, ha.1.2, ha.2.2⟩
      · intro a _ b _ h
        simp only [Prod.mk.injEq] at h
        ext <;> simp [h]
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        refine ⟨((x.1, x.2.2.1), (x.2.2.2, x.2.1)), ?_, rfl⟩
        simp only [N, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨hx.1, hx.2.2.1⟩, ⟨hx.2.1, hx.2.2.2⟩⟩
    simp_rw [h1, Finset.card_filter]
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext t; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hsimp : (∑ r : ZMod q, ∑ t : ZMod q,
        if x.1 - x.2.2.1 = t ∧ x.2.2.2 - x.2.1 = t ∧ ξ x.1 - ξ x.2.2.1 = r ∧ ξ x.2.2.2 - ξ x.2.1 = r then 1 else 0) =
        if x.1 + x.2.1 = x.2.2.1 + x.2.2.2 ∧ ξ x.1 + ξ x.2.1 = ξ x.2.2.1 + ξ x.2.2.2 then 1 else 0 := by
      by_cases hcond : x.1 + x.2.1 = x.2.2.1 + x.2.2.2 ∧ ξ x.1 + ξ x.2.1 = ξ x.2.2.1 + ξ x.2.2.2
      · rw [if_pos hcond]
        have ht : x.2.2.2 - x.2.1 = x.1 - x.2.2.1 := by linear_combination -hcond.1
        have hr : ξ x.2.2.2 - ξ x.2.1 = ξ x.1 - ξ x.2.2.1 := by linear_combination -hcond.2
        rw [Finset.sum_eq_single (ξ x.1 - ξ x.2.2.1)]
        · rw [Finset.sum_eq_single (x.1 - x.2.2.1)]
          · simp [ht, hr]
          · intro t _ hne; exact if_neg fun hc => hne hc.1.symm
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro r _ hne
          exact Finset.sum_eq_zero fun t _ => if_neg fun hc => hne hc.2.2.1.symm
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hcond]
        refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun t _ => if_neg fun hc => hcond ?_
        exact ⟨by linear_combination hc.1 - hc.2.1, by linear_combination hc.2.2.1 - hc.2.2.2⟩
    exact hsimp
  have hN_sq : ∑ p : ZMod q × ZMod q, (N p.1 p.2 : ℝ) ^ 2 =
      ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧ ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) := by
    exact_mod_cast hN_sq_nat
  have hl4_ub : ∑ p : ZMod q × ZMod q, (‖fSum q (fun w => f w * f (w + p.1)) p.2‖ ^ 2) ^ 2 ≤ (q : ℝ) ^ 5 := by
    rw [Fintype.sum_prod_type]
    calc ∑ t : ZMod q, ∑ r : ZMod q, (‖fSum q (fun w => f w * f (w + t)) r‖ ^ 2) ^ 2
        ≤ ∑ t : ZMod q, (q : ℝ) ^ 4 := Finset.sum_le_sum fun t _ => by
          have hgt : ∀ w, |f w * f (w + t)| ≤ 1 := fun w => by
            rw [abs_mul]; exact mul_le_one₀ (hf w) (abs_nonneg _) (hf (w + t))
          have h1 : ∑ r : ZMod q, (‖fSum q (fun w => f w * f (w + t)) r‖ ^ 2) ^ 2 ≤
              (q : ℝ) ^ 2 * ∑ r : ZMod q, ‖fSum q (fun w => f w * f (w + t)) r‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun r _ => ?_
            have hle := pow_le_pow_left₀ (norm_nonneg _) (norm_fSum_le q _ hgt r) 2
            nlinarith [sq_nonneg ‖fSum q (fun w => f w * f (w + t)) r‖]
          have h2 : ∑ r : ZMod q, ‖fSum q (fun w => f w * f (w + t)) r‖ ^ 2 ≤ (q : ℝ) ^ 2 := by
            rw [parseval_l2]
            have h3 : ∑ w : ZMod q, (f w * f (w + t)) ^ 2 ≤ (q : ℝ) := by
              calc ∑ w : ZMod q, (f w * f (w + t)) ^ 2 ≤ ∑ _w : ZMod q, (1 : ℝ) :=
                    Finset.sum_le_sum fun w _ => by have hw := hgt w; rw [abs_le] at hw; nlinarith
                _ = (q : ℝ) := by simp [ZMod.card q]
            nlinarith
          nlinarith [sq_nonneg (q : ℝ)]
      _ = (q : ℝ) ^ 5 := by simp [ZMod.card q]; ring
  have hCS2 : T ^ 2 ≤
      ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧ ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) *
      (q : ℝ) ^ 5 := by
    have hcs := cs_pair_finset (Finset.univ : Finset (ZMod q × ZMod q))
      (fun p => (N p.1 p.2 : ℝ)) (fun p => ‖fSum q (fun w => f w * f (w + p.1)) p.2‖ ^ 2)
    rw [← hT_group, hN_sq] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left hl4_ub (Nat.cast_nonneg _))
  have hT_nn : 0 ≤ T := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS4 : S ^ 4 ≤ (q : ℝ) ^ 4 * T ^ 2 := by
    have h := pow_le_pow_left₀ (sq_nonneg S) hCS1 2
    nlinarith [show S ^ 4 = (S ^ 2) ^ 2 by ring, show ((q : ℝ) ^ 2 * T) ^ 2 = (q : ℝ) ^ 4 * T ^ 2 by ring]
  have hmul : (q : ℝ) ^ 4 * T ^ 2 ≤ (q : ℝ) ^ 9 *
      ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧ ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) := by
    have := mul_le_mul_of_nonneg_left hCS2 (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 4)
    linarith [show (q : ℝ) ^ 4 *
      (((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧ ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) *
      (q : ℝ) ^ 5) = (q : ℝ) ^ 9 *
      ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧ ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) by ring]
  exact hS4.trans hmul

private lemma gowers_u4_energy_core (q : ℕ) [NeZero q] (f : ZMod q → ℝ) (ξ : ZMod q → ZMod q → ZMod q)
    (hf : ∀ x, |f x| ≤ 1) :
    (∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
      ‖fSum q (fun x => f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) (ξ h₁ h₂)‖ ^ 2) ^ 4 ≤
      (q : ℝ) ^ 12 *
        ∑ h₁ : ZMod q,
          ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
            (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
              ξ h₁ r.1 + ξ h₁ r.2.1 = ξ h₁ r.2.2.1 + ξ h₁ r.2.2.2)).card : ℕ) : ℝ) := by
  let S : ZMod q → ℝ := fun h₁ =>
    ∑ h₂ : ZMod q, ‖fSum q (fun x => f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) (ξ h₁ h₂)‖ ^ 2
  have hS_nn : ∀ h₁, 0 ≤ S h₁ := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hcs1 := cs_ones_finset (Finset.univ : Finset (ZMod q)) S
  have hcs2 := cs_ones_finset (Finset.univ : Finset (ZMod q)) (fun h₁ => (S h₁) ^ 2)
  have hcard : ((Finset.univ : Finset (ZMod q)).card : ℝ) = (q : ℝ) := by simp [ZMod.card q]
  rw [hcard] at hcs1 hcs2
  have hpow4 : (∑ h₁ : ZMod q, S h₁) ^ 4 ≤ (q : ℝ) ^ 3 * ∑ h₁ : ZMod q, (S h₁) ^ 4 := by
    have h1 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    have h2 : ((q : ℝ) * ∑ h₁ : ZMod q, (S h₁) ^ 2) ^ 2 = (q : ℝ) ^ 2 * (∑ h₁ : ZMod q, (S h₁) ^ 2) ^ 2 := by ring
    have h3 : ∑ h₁ : ZMod q, ((S h₁) ^ 2) ^ 2 = ∑ h₁ : ZMod q, (S h₁) ^ 4 :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [h3] at hcs2
    have h4 := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg (q : ℝ))
    nlinarith [show (∑ h₁ : ZMod q, S h₁) ^ 4 = ((∑ h₁ : ZMod q, S h₁) ^ 2) ^ 2 by ring]
  have hfib : ∀ h₁ : ZMod q, (S h₁) ^ 4 ≤ (q : ℝ) ^ 9 *
      ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          ξ h₁ r.1 + ξ h₁ r.2.1 = ξ h₁ r.2.2.1 + ξ h₁ r.2.2.2)).card : ℕ) : ℝ) := by
    intro h₁
    let g : ZMod q → ℝ := fun x => f x * f (x + h₁)
    have hg : ∀ x, |g x| ≤ 1 := fun x => by
      dsimp only [g]; rw [abs_mul]; exact mul_le_one₀ (hf x) (abs_nonneg _) (hf (x + h₁))
    have hcore := gowers_u3_energy_core q g (ξ h₁) hg
    have heq : S h₁ = ∑ h₂ : ZMod q, ‖fSum q (fun x => g x * g (x + h₂)) (ξ h₁ h₂)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun h₂ _ => ?_
      congr 2
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [g]
      have harg : x + h₂ + h₁ = x + h₁ + h₂ := by ring
      rw [harg]; push_cast; ring
    rw [heq]; exact hcore
  let E4 : ℝ := ∑ h₁ : ZMod q,
    ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
      (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
        ξ h₁ r.1 + ξ h₁ r.2.1 = ξ h₁ r.2.2.1 + ξ h₁ r.2.2.2)).card : ℕ) : ℝ)
  have hsum_fib : ∑ h₁ : ZMod q, (S h₁) ^ 4 ≤ (q : ℝ) ^ 9 * E4 := by
    dsimp only [E4]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun h₁ _ => hfib h₁
  have hmul := mul_le_mul_of_nonneg_left hsum_fib (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 3)
  have h12 : (q : ℝ) ^ 3 * ((q : ℝ) ^ 9 * E4) = (q : ℝ) ^ 12 * E4 := by ring
  exact hpow4.trans (hmul.trans h12.le)
private lemma u3_parseval_aux : ∀ (q : ℕ) [NeZero q] (f : ZMod q → ℝ), (∀ x, |f x| ≤ 1) → ∃ ξ : ZMod q → ZMod q, (∑ x : ZMod q, ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) * f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) ≤ (q : ℝ) * ∑ h : ZMod q, ‖fSum q (fun x => f x * f (x + h)) (ξ h)‖ ^ 2 := by
  intro q hq f hf
  have hex : ∀ h₁ : ZMod q, ∃ r₀ : ZMod q,
      ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ x : ZMod q,
        (f x * f (x + h₁)) * (f (x + h₂) * f (x + h₂ + h₁)) *
        (f (x + h₃) * f (x + h₃ + h₁)) * (f (x + h₂ + h₃) * f (x + h₂ + h₃ + h₁)) ≤
      (q : ℝ) * ‖fSum q (fun x => f x * f (x + h₁)) r₀‖ ^ 2 := fun h₁ =>
    u2_max_spectrum q (fun x => f x * f (x + h₁)) fun x => by
      rw [abs_mul]; exact mul_le_one₀ (hf x) (abs_nonneg _) (hf (x + h₁))
  choose ξ hξ using hex
  refine ⟨ξ, ?_⟩
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_le_sum fun h₁ _ => ?_
  calc ∑ x : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, _
      = ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ x : ZMod q,
          (f x * f (x + h₁)) * (f (x + h₂) * f (x + h₂ + h₁)) *
          (f (x + h₃) * f (x + h₃ + h₁)) * (f (x + h₂ + h₃) * f (x + h₂ + h₃ + h₁)) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₂ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun x _ => ?_
        have a1 : x + h₂ + h₁ = x + h₁ + h₂ := by ring
        have a2 : x + h₃ + h₁ = x + h₁ + h₃ := by ring
        have a3 : x + h₂ + h₃ + h₁ = x + h₁ + h₂ + h₃ := by ring
        rw [a1, a2, a3]; ring
    _ ≤ _ := hξ h₁

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R2.H2 := by
  classical
  intro q hq hq5 E hfree
  dsimp only
  haveI : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  let α : ℝ := (E.card : ℝ) / (q : ℝ)
  let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
  have hf : ∀ x : ZMod q, |f x| ≤ 1 := fun x => by
    dsimp only [f, α]
    have hα0 : 0 ≤ (E.card : ℝ) / (q : ℝ) := div_nonneg (Nat.cast_nonneg _) hqpos.le
    have hα1 : (E.card : ℝ) / (q : ℝ) ≤ 1 := by
      rw [div_le_one hqpos]
      exact_mod_cast (Finset.card_le_univ E).trans_eq (ZMod.card q)
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hdir := gvn_u3_4ap_direct_core q hq5 E hfree
  dsimp only at hdir
  obtain ⟨ξ, hξ⟩ := u3_parseval_aux q f hf
  refine ⟨ξ, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hξ (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ 8 * (q : ℝ) ^ 12)
  have hcomb := hdir.trans hmul
  exact hcomb.trans_eq (by dsimp only [fSum, eChar]; ring)

end W72P_Erdos142_variantslowerR2H1R1H2R2H1R2H2R3H1R2H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R2.H2 :=
  W72P_Erdos142_variantslowerR2H1R1H2R2H1R2H2R3H1R2H2.sol
