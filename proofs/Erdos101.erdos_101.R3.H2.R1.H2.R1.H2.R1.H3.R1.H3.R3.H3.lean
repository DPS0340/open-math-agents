import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R3
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R1.H3.R1.H3.R3.H3

Credit: @DPS0340
-/

namespace W54P_Erdos101_R3H2R1H2R1H2R1H3R1H3R3H3

open EuclideanGeometry
open scoped BigOperators Classical

private lemma cs_finset {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ y ∈ s, f y) ^ 2 ≤ (s.card : ℝ) * ∑ y ∈ s, f y ^ 2 := by
  have h0 : (0 : ℝ) ≤ ∑ y ∈ s, ∑ z ∈ s, (f y - f z) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ y ∈ s, ∑ z ∈ s, (f y - f z) ^ 2 =
      2 * (s.card : ℝ) * (∑ y ∈ s, f y ^ 2) - 2 * (∑ y ∈ s, f y) ^ 2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ y ∈ s, ∑ z ∈ s, 2 * f y * f z = 2 * (∑ y ∈ s, f y) ^ 2 := by
      calc ∑ y ∈ s, ∑ z ∈ s, 2 * f y * f z
          = ∑ y ∈ s, (2 * f y) * ∑ z ∈ s, f z := Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
        _ = (∑ y ∈ s, 2 * f y) * ∑ z ∈ s, f z := (Finset.sum_mul _ _ _).symm
        _ = (2 * ∑ y ∈ s, f y) * ∑ z ∈ s, f z := by rw [← Finset.mul_sum]
        _ = 2 * (∑ y ∈ s, f y) ^ 2 := by ring
    rw [h2]
    simp_rw [← Finset.mul_sum]
    ring
  linarith

theorem sol : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R3.H3 := by
  classical
  intro η hη
  refine ⟨η ^ 2 / 4, by positivity, Nat.ceil (2 / η ^ 2) + 1, ?_⟩
  intro n X Y E hN hX hY hE hEcard
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_r : (X.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hX
  have hY_r : (Y.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hY
  have hn_ge : 2 / η ^ 2 ≤ (n : ℝ) := by
    have h1 : 2 / η ^ 2 ≤ (Nat.ceil (2 / η ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 / η ^ 2) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
    linarith
  have h2_le : (2 : ℝ) ≤ η ^ 2 * (n : ℝ) := by
    have := (div_le_iff₀ (sq_pos_of_pos hη)).mp hn_ge
    linarith
  have hn2_le : (n : ℝ) ^ 2 ≤ (η ^ 2 / 2) * (n : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_right h2_le (sq_nonneg (n : ℝ))
    linarith
  let d : ℝ² → ℕ := fun t => (X.filter (fun x => (x, t) ∈ E)).card
  have hsum_deg_nat : ∑ t ∈ Y, d t = E.card := by
    simp_rw [d, Finset.card_filter]
    rw [Finset.sum_comm]
    rw [← Finset.sum_product (f := fun e : ℝ² × ℝ² => if e ∈ E then 1 else 0)]
    have hfilt : (X ×ˢ Y).filter (fun e => e ∈ E) = E := by
      ext e; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hE h
    rw [← Finset.card_filter, hfilt]
  have hsum_deg : ∑ t ∈ Y, (d t : ℝ) = (E.card : ℝ) := by exact_mod_cast hsum_deg_nat
  have hE_le : (E.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hle : E.card ≤ (X ×ˢ Y).card := Finset.card_le_card hE
    rw [Finset.card_product] at hle
    have hle_r : (E.card : ℝ) ≤ (X.card : ℝ) * (Y.card : ℝ) := by exact_mod_cast hle
    nlinarith [Nat.cast_nonneg (α := ℝ) X.card, Nat.cast_nonneg (α := ℝ) Y.card]
  have hcs : (η ^ 2) * (n : ℝ) ^ 3 ≤ ∑ t ∈ Y, (d t : ℝ) ^ 2 := by
    have h1 := cs_finset Y (fun t => (d t : ℝ))
    rw [hsum_deg] at h1
    have h2 : (η * (n : ℝ) ^ 2) ^ 2 ≤ (E.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hEcard 2
    have h3 : (Y.card : ℝ) * ∑ t ∈ Y, (d t : ℝ) ^ 2 ≤ (n : ℝ) * ∑ t ∈ Y, (d t : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hY_r (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h4 : (n : ℝ) * (η ^ 2 * (n : ℝ) ^ 3) ≤ (n : ℝ) * ∑ t ∈ Y, (d t : ℝ) ^ 2 := by
      linarith [show (n : ℝ) * (η ^ 2 * (n : ℝ) ^ 3) = (η * (n : ℝ) ^ 2) ^ 2 by ring]
    exact le_of_mul_le_mul_left h4 hn_pos
  let P : Finset (ℝ² × ℝ²) := (X ×ˢ X).filter (fun c => c.1 ≠ c.2)
  let w : ℝ² × ℝ² → ℕ := fun c => (Y.filter (fun t => (c.1, t) ∈ E ∧ (c.2, t) ∈ E)).card
  have hS_nat : ∑ c ∈ P, w c = ∑ t ∈ Y, (d t * d t - d t) := by
    simp_rw [w, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.card_filter]
    have hset : P.filter (fun c => (c.1, t) ∈ E ∧ (c.2, t) ∈ E) = (X.filter (fun x => (x, t) ∈ E)).offDiag := by
      ext c
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
      tauto
    rw [hset, Finset.offDiag_card]
  have hS_eq : ∑ c ∈ P, (w c : ℝ) = (∑ t ∈ Y, (d t : ℝ) ^ 2) - (E.card : ℝ) := by
    have h1 : ∑ c ∈ P, (w c : ℝ) = ∑ t ∈ Y, ((d t * d t - d t : ℕ) : ℝ) := by exact_mod_cast hS_nat
    rw [h1, ← hsum_deg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul, sq]
  have hS_lb : (η ^ 2 / 2) * (n : ℝ) ^ 3 ≤ ∑ c ∈ P, (w c : ℝ) := by linarith
  let Good := P.filter (fun c => (η ^ 2 / 4) * (n : ℝ) ≤ (w c : ℝ))
  let Bad := P.filter (fun c => ¬ (η ^ 2 / 4) * (n : ℝ) ≤ (w c : ℝ))
  have hsplit : ∑ c ∈ P, (w c : ℝ) = (∑ c ∈ Good, (w c : ℝ)) + ∑ c ∈ Bad, (w c : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not P _ _).symm
  have hGood_ub : ∑ c ∈ Good, (w c : ℝ) ≤ (Good.card : ℝ) * (n : ℝ) := by
    calc ∑ c ∈ Good, (w c : ℝ) ≤ ∑ _c ∈ Good, (n : ℝ) := by
          refine Finset.sum_le_sum fun c _ => ?_
          have hle : w c ≤ Y.card := Finset.card_filter_le _ _
          exact (Nat.cast_le.mpr hle).trans hY_r
      _ = (Good.card : ℝ) * (n : ℝ) := by simp
  have hBad_ub : ∑ c ∈ Bad, (w c : ℝ) ≤ (η ^ 2 / 4) * (n : ℝ) ^ 3 := by
    have h1 : ∑ c ∈ Bad, (w c : ℝ) ≤ ∑ _c ∈ Bad, ((η ^ 2 / 4) * (n : ℝ)) :=
      Finset.sum_le_sum fun c hc => le_of_lt (not_le.mp (Finset.mem_filter.mp hc).2)
    have hBad_card : (Bad.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hle : Bad.card ≤ (X ×ˢ X).card :=
        Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
      rw [Finset.card_product] at hle
      have hle_r : (Bad.card : ℝ) ≤ (X.card : ℝ) * (X.card : ℝ) := by exact_mod_cast hle
      nlinarith [Nat.cast_nonneg (α := ℝ) X.card]
    simp only [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (Bad.card : ℝ) * ((η ^ 2 / 4) * (n : ℝ)) ≤ (n : ℝ) ^ 2 * ((η ^ 2 / 4) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hBad_card (by positivity)
    linarith
  have hGood_eq : Good = (X ×ˢ X).filter (fun c => c.1 ≠ c.2 ∧ (η ^ 2 / 4) * (n : ℝ) ≤ (w c : ℝ)) := by
    ext c; simp only [Good, P, Finset.mem_filter, and_assoc]
  have hmul : (n : ℝ) * ((η ^ 2 / 4) * (n : ℝ) ^ 2) ≤ (n : ℝ) * (Good.card : ℝ) := by linarith
  have hres := le_of_mul_le_mul_left hmul hn_pos
  rwa [hGood_eq] at hres

end W54P_Erdos101_R3H2R1H2R1H2R1H3R1H3R3H3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R3.H3 :=
  W54P_Erdos101_R3H2R1H2R1H2R1H3R1H3R3H3.sol
