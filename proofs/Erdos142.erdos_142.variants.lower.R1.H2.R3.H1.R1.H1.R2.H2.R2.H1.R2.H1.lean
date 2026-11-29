import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2_H1_R2
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R2.H1.R2.H1

Credit: @DPS0340
-/

namespace W64P_Erdos142_variantslowerR1H2R3H1R1H1R2H2R2H1R2H1

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2_H1_R2.H1 := by
  classical
  intro k N A hk hN hA hnoAP
  obtain ⟨p, hp, h2N, hp4N⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have hp4N' : p ≤ 4 * N := by omega
  have : NeZero p := ⟨hp.ne_zero⟩
  let E : Finset (ZMod p) := A.image (fun x : ℕ => (x : ZMod p))
  have hval_A : ∀ x ∈ A, ((x : ZMod p)).val = x := by
    intro x hx
    have hxN : x < N := Finset.mem_range.mp (hA hx)
    exact ZMod.val_natCast_of_lt (by omega)
  have hcard : E.card = A.card := by
    refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
    have := congrArg ZMod.val hxy
    rwa [hval_A x hx, hval_A y hy] at this
  refine ⟨p, hp, h2N, hp4N', hcard, ?_⟩
  rintro ⟨a, d, hd0, hAP⟩
  let x : ℕ → ℕ := fun i => (a + (i : ZMod p) * d).val
  have hxA : ∀ i < k, x i ∈ A := by
    intro i hi
    obtain ⟨u, huA, huEq⟩ := Finset.mem_image.mp (hAP ⟨i, hi⟩)
    have hvu : x i = u := by
      dsimp only [x]
      rw [← huEq, hval_A u huA]
    rwa [hvu]
  have hxlt : ∀ i < k, x i < N := fun i hi => Finset.mem_range.mp (hA (hxA i hi))
  have hx_cast : ∀ i < k, (x i : ZMod p) = a + (i : ZMod p) * d := fun _ _ => ZMod.natCast_zmod_val _
  have hmid : ∀ i, i + 2 < k → x i + x (i + 2) = 2 * x (i + 1) := by
    intro i hi
    have h1 : ((x i + x (i + 2) : ℕ) : ZMod p) = ((2 * x (i + 1) : ℕ) : ZMod p) := by
      push_cast
      rw [hx_cast i (by omega), hx_cast (i + 1) (by omega), hx_cast (i + 2) (by omega)]
      push_cast
      ring
    have h2 := congrArg ZMod.val h1
    have hlt1 : x i + x (i + 2) < p := by have := hxlt i (by omega); have := hxlt (i + 2) hi; omega
    have hlt2 : 2 * x (i + 1) < p := by have := hxlt (i + 1) (by omega); omega
    rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at h2
  have hx01 : x 0 ≠ x 1 := by
    intro h
    have h0 := hx_cast 0 (by omega)
    have h1 := hx_cast 1 (by omega)
    rw [h] at h0
    have hd_eq : a + (0 : ℕ) * d = a + (1 : ℕ) * d := h0.symm.trans h1
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at hd_eq
    have : d = 0 := by linear_combination -hd_eq
    exact hd0 this
  rcases Nat.lt_or_gt_of_ne hx01 with hlt | hgt
  · let δ := x 1 - x 0
    have hlin : ∀ i < k, x i = x 0 + i * δ := by
      intro i
      induction i using Nat.strong_induction_on with
      | h i ih =>
        intro hi
        match i with
        | 0 => simp
        | 1 => omega
        | j + 2 =>
          have hm := hmid j hi
          have hj := ih j (by omega) (by omega)
          have hj1 := ih (j + 1) (by omega) (by omega)
          have : (j + 2) * δ = (j + 1) * δ + δ := by ring
          have : (j + 1) * δ = j * δ + δ := by ring
          omega
    exact hnoAP ⟨x 0, δ, by omega, fun i => hlin i.val i.isLt ▸ hxA i.val i.isLt⟩
  · let δ := x 0 - x 1
    have hlin : ∀ i < k, x i + i * δ = x 0 := by
      intro i
      induction i using Nat.strong_induction_on with
      | h i ih =>
        intro hi
        match i with
        | 0 => simp
        | 1 => omega
        | j + 2 =>
          have hm := hmid j hi
          have hj := ih j (by omega) (by omega)
          have hj1 := ih (j + 1) (by omega) (by omega)
          have : (j + 2) * δ = (j + 1) * δ + δ := by ring
          have : (j + 1) * δ = j * δ + δ := by ring
          omega
    refine hnoAP ⟨x (k - 1), δ, by omega, fun i => ?_⟩
    have h1 := hlin (k - 1) (by omega)
    have h2 := hlin (k - 1 - i.val) (by omega)
    have hmul : (k - 1) * δ = (k - 1 - i.val) * δ + i.val * δ := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have heq : x (k - 1) + i.val * δ = x (k - 1 - i.val) := by omega
    rw [heq]
    exact hxA (k - 1 - i.val) (by omega)

end W64P_Erdos142_variantslowerR1H2R3H1R1H1R2H2R2H1R2H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2_H1_R2.H1 :=
  W64P_Erdos142_variantslowerR1H2R3H1R1H1R2H2R2H1R2H1.sol
