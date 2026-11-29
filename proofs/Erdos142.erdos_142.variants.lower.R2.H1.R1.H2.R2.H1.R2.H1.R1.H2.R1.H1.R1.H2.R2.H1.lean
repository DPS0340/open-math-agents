import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R2
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H1.R1.H2.R1.H1.R1.H2.R2.H1

Credit: @DPS0340
-/

namespace W58P_Erdos142_variantslowerR2H1R1H2R2H1R2H1R1H2R1H1R1H2R2H1

open scoped BigOperators

private lemma behrend_pow_ineq (r : ℕ) : 2 * 3 ^ r * (r + 1) ^ 2 ≤ 7 * 5 ^ r := by
  induction r with
  | zero => norm_num
  | succ m ih =>
    by_cases hm : m < 3
    · interval_cases m <;> norm_num
    · have h1 : 3 * (m + 2) ^ 2 ≤ 5 * (m + 1) ^ 2 := by nlinarith
      calc 2 * 3 ^ (m + 1) * (m + 1 + 1) ^ 2
          = (2 * 3 ^ m) * (3 * (m + 2) ^ 2) := by ring
        _ ≤ (2 * 3 ^ m) * (5 * (m + 1) ^ 2) := Nat.mul_le_mul_left _ h1
        _ = 5 * (2 * 3 ^ m * (m + 1) ^ 2) := by ring
        _ ≤ 5 * (7 * 5 ^ m) := Nat.mul_le_mul_left 5 ih
        _ = 7 * 5 ^ (m + 1) := by ring

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R2.H1 := by
  classical
  intro N r W hW hWne h5r
  have hmaps : (W : Set (Fin r → ℕ)).MapsTo
      (fun x => (Finset.univ.filter fun i : Fin r => x i = 1).card) (Finset.range (r + 1)) := by
    intro x _
    have hle : (Finset.univ.filter fun i : Fin r => x i = 1).card ≤ (Finset.univ : Finset (Fin r)).card :=
      Finset.card_filter_le _ _
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp only; omega))
  have hsum : W.card = ∑ j ∈ Finset.range (r + 1),
      (W.filter (fun x => (Finset.univ.filter fun i : Fin r => x i = 1).card = j)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hne : (Finset.range (r + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  let cnt : ℕ → ℕ := fun j =>
    (W.filter (fun x => (Finset.univ.filter fun i : Fin r => x i = 1).card = j)).card
  obtain ⟨k, _, hkmax⟩ := Finset.exists_max_image (Finset.range (r + 1)) cnt hne
  let V := W.filter (fun x => (Finset.univ.filter fun i : Fin r => x i = 1).card = k)
  have hWle : W.card ≤ (r + 1) * V.card := by
    rw [hsum]
    calc ∑ j ∈ Finset.range (r + 1),
          (W.filter (fun x => (Finset.univ.filter fun i : Fin r => x i = 1).card = j)).card
        ≤ ∑ _j ∈ Finset.range (r + 1), V.card := Finset.sum_le_sum fun j hj => hkmax j hj
      _ = (r + 1) * V.card := by simp
  have hWpos : 0 < W.card := Finset.card_pos.mpr hWne
  have hVpos : 0 < V.card := by
    by_contra h0
    have hV0 : V.card = 0 := by omega
    rw [hV0, mul_zero] at hWle
    omega
  have hW3 : W.card ≤ 3 ^ r := (Finset.card_le_card hW).trans_eq Behrend.card_box
  have hineq : 2 * 3 ^ r * (r + 1) ^ 2 ≤ 7 * 5 ^ r := behrend_pow_ineq r
  refine ⟨k, Finset.card_pos.mp hVpos, ?_⟩
  have hmul : 2 * W.card ^ 3 ≤ 2 * (7 * N * V.card ^ 2) := by
    calc 2 * W.card ^ 3 = 2 * W.card * W.card ^ 2 := by ring
      _ ≤ 2 * 3 ^ r * ((r + 1) * V.card) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hW3) (Nat.pow_le_pow_left hWle 2)
      _ = (2 * 3 ^ r * (r + 1) ^ 2) * V.card ^ 2 := by ring
      _ ≤ (7 * 5 ^ r) * V.card ^ 2 := Nat.mul_le_mul_right _ hineq
      _ ≤ (7 * (2 * N)) * V.card ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 7 h5r)
      _ = 2 * (7 * N * V.card ^ 2) := by ring
  dsimp only [V] at hmul ⊢
  omega

end W58P_Erdos142_variantslowerR2H1R1H2R2H1R2H1R1H2R1H1R1H2R2H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R2.H1 :=
  W58P_Erdos142_variantslowerR2H1R1H2R2H1R2H1R1H2R1H1R1H2R2H1.sol
