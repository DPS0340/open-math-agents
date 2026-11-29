import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R3.H2.R2.H1.R1.H2.R1.H1

Credit: @DPS0340
-/

namespace W70P_Erdos142_variantslowerR1H2R3H1R2H1R3H2R2H1R1H2R1H1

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

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R1_H2_R1.H1 := by
  classical
  intro p hp E hfree
  dsimp only
  intro hth
  have hpprime : p.Prime := Fact.out
  haveI : NeZero p := ⟨hpprime.ne_zero⟩
  have hp5 : 5 ≤ p := by
    by_contra hlt
    have hple4 : p ≤ 4 := by omega
    have hp2 : 2 ≤ p := hpprime.two_le
    have h4 : ¬ Nat.Prime 4 := by decide
    have hne4 : p ≠ 4 := fun h => h4 (h ▸ hpprime)
    have hEne_univ : E ≠ Finset.univ := by
      intro huniv
      refine hfree ⟨0, 1, one_ne_zero, fun i _ => ?_⟩
      rw [huniv]; exact Finset.mem_univ _
    have hElt : E.card < p := (Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hEne_univ)).trans_eq (ZMod.card p)
    have hα0 : 0 ≤ (E.card : ℝ) / (p : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hp_or : p = 2 ∨ p = 3 := by omega
    rcases hp_or with h2 | h3
    · have hpr : (p : ℝ) = 2 := by exact_mod_cast h2
      have hE1 : (E.card : ℝ) ≤ 1 := by exact_mod_cast (show E.card ≤ 1 by omega)
      have hαle : (E.card : ℝ) / (p : ℝ) ≤ 1 / 2 := by rw [hpr]; linarith
      have hpow3 : ((E.card : ℝ) / (p : ℝ)) ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ hα0 hαle 3
      rw [hpr] at hth hpow3
      linarith [show (1 / 2 : ℝ) ^ 3 * 2 = 1 / 4 by norm_num]
    · have hpr : (p : ℝ) = 3 := by exact_mod_cast h3
      have hE2 : (E.card : ℝ) ≤ 2 := by exact_mod_cast (show E.card ≤ 2 by omega)
      have hαle : (E.card : ℝ) / (p : ℝ) ≤ 2 / 3 := by rw [hpr]; linarith
      have hpow3 : ((E.card : ℝ) / (p : ℝ)) ^ 3 ≤ (2 / 3) ^ 3 := pow_le_pow_left₀ hα0 hαle 3
      rw [hpr] at hth hpow3
      linarith [show (2 / 3 : ℝ) ^ 3 * 3 = 8 / 9 by norm_num]
  have hcore := gvn_u3_4ap_core p hp5 E hfree hth
  dsimp only at hcore
  let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - (E.card : ℝ) / (p : ℝ)
  have hre : ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) =
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ x : ZMod p,
        (f x * f (x + h₁) * (f (x + h₂) * f (x + h₂ + h₁))) *
        (f (x + h₃) * f (x + h₃ + h₁) * (f (x + h₃ + h₂) * f (x + h₃ + h₂ + h₁))) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun x _ => ?_
    have k1 : x + h₂ + h₁ = x + h₁ + h₂ := by ring
    have k2 : x + h₃ + h₁ = x + h₁ + h₃ := by ring
    have k3 : x + h₃ + h₂ = x + h₂ + h₃ := by ring
    have k4 : x + h₃ + h₂ + h₁ = x + h₁ + h₂ + h₃ := by ring
    rw [k4, k3, k2, k1]; ring
  exact hcore.trans_eq hre

end W70P_Erdos142_variantslowerR1H2R3H1R2H1R3H2R2H1R1H2R1H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R1_H2_R1.H1 :=
  W70P_Erdos142_variantslowerR1H2R3H1R2H1R3H2R2H1R1H2R1H1.sol
