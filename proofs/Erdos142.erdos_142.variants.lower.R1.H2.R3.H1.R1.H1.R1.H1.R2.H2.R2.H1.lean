import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H2_R2
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R1.H1.R2.H2.R2.H1

Credit: @DPS0340
-/

namespace W52P_Erdos142_variantslowerR1H2R3H1R1H1R1H1R2H2R2H1

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H2_R2.H1 := by
  classical
  intro M hM S hS hnoAP
  obtain ⟨p, hp, h2M, hp4M⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * M) (by omega)
  have hp4M' : p ≤ 4 * M := by omega
  have : NeZero p := ⟨hp.ne_zero⟩
  let E : Finset (ZMod p) := S.image (fun x : ℕ => (x : ZMod p))
  have hval_S : ∀ x ∈ S, ((x : ZMod p)).val = x := by
    intro x hx
    have hxM : x ≤ M := (Finset.mem_Icc.mp (hS hx)).2
    exact ZMod.val_natCast_of_lt (by omega)
  have hcard : E.card = S.card := by
    refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
    have := congrArg ZMod.val hxy
    rwa [hval_S x hx, hval_S y hy] at this
  refine ⟨p, hp, h2M, hp4M', hcard, ?_⟩
  rintro ⟨a, d, hd0, hAP⟩
  let x : ℕ → ℕ := fun i => (a + (i : ZMod p) * d).val
  have hxS : ∀ i < 5, x i ∈ S := by
    intro i hi
    obtain ⟨u, huS, huEq⟩ := Finset.mem_image.mp (hAP i hi)
    have hvu : x i = u := by
      dsimp only [x]
      rw [← huEq, hval_S u huS]
    rwa [hvu]
  have hxle : ∀ i < 5, x i ≤ M := fun i hi => (Finset.mem_Icc.mp (hS (hxS i hi))).2
  have hx_cast : ∀ i < 5, (x i : ZMod p) = a + (i : ZMod p) * d := fun _ _ => ZMod.natCast_zmod_val _
  have hmid : ∀ i, i + 2 < 5 → x i + x (i + 2) = 2 * x (i + 1) := by
    intro i hi
    have h1 : ((x i + x (i + 2) : ℕ) : ZMod p) = ((2 * x (i + 1) : ℕ) : ZMod p) := by
      push_cast
      rw [hx_cast i (by omega), hx_cast (i + 1) (by omega), hx_cast (i + 2) (by omega)]
      push_cast
      ring
    have h2 := congrArg ZMod.val h1
    have hlt1 : x i + x (i + 2) < p := by have := hxle i (by omega); have := hxle (i + 2) hi; omega
    have hlt2 : 2 * x (i + 1) < p := by have := hxle (i + 1) (by omega); omega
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
    have hlin : ∀ i < 5, x i = x 0 + i * δ := by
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
    exact hnoAP ⟨x 0, δ, by omega, fun i hi => hlin i hi ▸ hxS i hi⟩
  · let δ := x 0 - x 1
    have hlin : ∀ i < 5, x i + i * δ = x 0 := by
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
    refine hnoAP ⟨x (5 - 1), δ, by omega, fun i hi => ?_⟩
    have h1 := hlin (5 - 1) (by omega)
    have h2 := hlin (5 - 1 - i) (by omega)
    have hmul : (5 - 1) * δ = (5 - 1 - i) * δ + i * δ := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have heq : x (5 - 1) + i * δ = x (5 - 1 - i) := by omega
    rw [heq]
    exact hxS (5 - 1 - i) (by omega)

end W52P_Erdos142_variantslowerR1H2R3H1R1H1R1H1R2H2R2H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H2_R2.H1 :=
  W52P_Erdos142_variantslowerR1H2R3H1R1H1R1H1R2H2R2H1.sol
