import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3_H3_R1

/-!
Proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R3.H3.R1.H1`:
If `S.card ≤ K` and every `q ∈ S` exceeds `M = max 128 (4000 * (K + 1) * (K + 3))`, then
each factor `(q + 1) / (q - 2 - S.card)` is at most `1 + 1 / (2000 * (K + 1))`, so the
product is at most `(1 + 1 / (2000 * (K + 1))) ^ S.card ≤ 1 + 1 / 1000 ≤ 2101 / 2097`,
contradicting the negation of Kobayashi–Wall admissibility.
-/

namespace OMA.Proof_Erdos1052_Up81245_H1

open Finset

private lemma one_add_pow_le_one_add_two_mul :
    ∀ (n : ℕ) (x : ℚ), 0 ≤ x → (n : ℚ) * x ≤ 1 / 2 →
      (1 + x) ^ n ≤ 1 + 2 * (n : ℚ) * x := by
  intro n
  induction n with
  | zero =>
    intro x _ _
    simp
  | succ n ih =>
    intro x hx hnx
    have hnx' : (n : ℚ) * x ≤ 1 / 2 := by
      have : (n : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.le_succ n
      nlinarith
    have hih := ih x hx hnx'
    rw [pow_succ]
    have hmul : (1 + x) ^ n * (1 + x) ≤ (1 + 2 * (n : ℚ) * x) * (1 + x) :=
      mul_le_mul_of_nonneg_right hih (by linarith)
    have hquad : 2 * (n : ℚ) * x * x ≤ x := by
      have : 2 * (n : ℚ) * x ≤ 1 := by linarith
      nlinarith
    push_cast
    linarith

theorem solution_aux :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3_H3_R1.H1 := by
  intro K
  refine ⟨max 128 (4000 * (K + 1) * (K + 3)), fun S _ hcard hnot => ?_⟩
  by_contra hall
  push_neg at hall
  have hM128 : 128 ≤ max 128 (4000 * (K + 1) * (K + 3)) := le_max_left _ _
  have hMbig : 4000 * (K + 1) * (K + 3) ≤ max 128 (4000 * (K + 1) * (K + 3)) := le_max_right _ _
  apply hnot
  refine ⟨?_, ?_⟩
  · intro q hq
    have hqM := hall q hq
    have hK3 : K + 3 ≤ 4000 * (K + 1) * (K + 3) :=
      Nat.le_mul_of_pos_left (K + 3) (Nat.mul_pos (by decide) (Nat.succ_pos K))
    have h128_lt : 128 < q := lt_of_le_of_lt hM128 hqM
    have hK3_lt : K + 3 < q := lt_of_le_of_lt (le_trans hK3 hMbig) hqM
    exact ⟨le_of_lt h128_lt, by clear * - hcard hK3_lt; omega⟩
  · let x : ℚ := 1 / (2000 * ((K : ℚ) + 1))
    have hx_nn : 0 ≤ x := by dsimp only [x]; positivity
    have hK3_le : K + 3 ≤ 4000 * (K + 1) * (K + 3) :=
      Nat.le_mul_of_pos_left (K + 3) (Nat.mul_pos (by decide) (Nat.succ_pos K))
    have hterm : ∀ q ∈ S,
        ((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ)) ≤ 1 + x := by
      intro q hq
      have hqM : 4000 * (K + 1) * (K + 3) < q := lt_of_le_of_lt hMbig (hall q hq)
      have hS_lt_q : 2 + S.card < q := by
        have h1 : K + 3 < q := lt_of_le_of_lt hK3_le hqM
        clear * - hcard h1; omega
      have hden_pos : (0 : ℚ) < (q : ℚ) - 2 - (S.card : ℚ) := by
        have h1 : ((2 + S.card : ℕ) : ℚ) < (q : ℚ) := Nat.cast_lt.mpr hS_lt_q
        push_cast at h1; linarith
      rw [div_le_iff₀ hden_pos]
      have hK1_pos : (0 : ℚ) < 2000 * ((K : ℚ) + 1) := by positivity
      have h1x : 1 + x = (2000 * ((K : ℚ) + 1) + 1) / (2000 * ((K : ℚ) + 1)) := by
        dsimp only [x]; field_simp [hK1_pos.ne']
      rw [h1x, div_mul_eq_mul_div, le_div_iff₀ hK1_pos]
      have hnat_ineq : (q + 1) * (2000 * (K + 1)) ≤ (2000 * (K + 1) + 1) * (q - (2 + S.card)) := by
        have h3 : 2000 * (K + 1) * (S.card + 3) + (S.card + 2) ≤ 4000 * (K + 1) * (K + 3) := by
          have ha : S.card + 3 ≤ K + 3 := by clear * - hcard; omega
          have hb : 2000 * (K + 1) * (S.card + 3) ≤ 2000 * (K + 1) * (K + 3) :=
            Nat.mul_le_mul_left _ ha
          have hc : S.card + 2 ≤ 2000 * (K + 1) * (K + 3) :=
            le_trans (by clear * - hcard; omega : S.card + 2 ≤ K + 3)
              (Nat.le_mul_of_pos_left (K + 3) (Nat.mul_pos (by decide) (Nat.succ_pos K)))
          have hsum := Nat.add_le_add hb hc
          have h4k : 2000 * (K + 1) * (K + 3) + 2000 * (K + 1) * (K + 3) =
              4000 * (K + 1) * (K + 3) := by
            rw [← Nat.add_mul, ← Nat.add_mul, show (2000 : ℕ) + 2000 = 4000 by norm_num]
          rw [h4k] at hsum
          exact hsum
        have hq_sub : q - (2 + S.card) + (2 + S.card) = q := Nat.sub_add_cancel (le_of_lt hS_lt_q)
        set d := q - (2 + S.card)
        have hq_eq : q = d + (2 + S.card) := hq_sub.symm
        have hd_ge : 2000 * (K + 1) * (S.card + 3) ≤ d := by
          have hle : 2000 * (K + 1) * (S.card + 3) + (2 + S.card) ≤ d + (2 + S.card) := by
            rw [← hq_eq]
            have h3' : 2000 * (K + 1) * (S.card + 3) + (2 + S.card) ≤ 4000 * (K + 1) * (K + 3) := by
              rw [add_comm 2 S.card]; exact h3
            exact le_trans h3' (le_of_lt hqM)
          exact Nat.le_of_add_le_add_right hle
        rw [hq_eq]
        calc (d + (2 + S.card) + 1) * (2000 * (K + 1))
            = d * (2000 * (K + 1)) + 2000 * (K + 1) * (S.card + 3) := by ring
          _ ≤ d * (2000 * (K + 1)) + d := Nat.add_le_add_left hd_ge _
          _ = (2000 * (K + 1) + 1) * d := by ring
      have hq_sub_cast : ((q - (2 + S.card) : ℕ) : ℚ) = (q : ℚ) - 2 - (S.card : ℚ) := by
        rw [Nat.cast_sub (le_of_lt hS_lt_q)]
        push_cast; ring
      have h2000 : ((2000 : ℕ) : ℚ) = (2000 : ℚ) := Nat.cast_ofNat
      have hcast : ((q : ℚ) + 1) * ((2000 : ℚ) * ((K : ℚ) + 1)) ≤
          ((2000 : ℚ) * ((K : ℚ) + 1) + 1) * ((q : ℚ) - 2 - (S.card : ℚ)) := by
        have h := Nat.cast_le (α := ℚ).mpr hnat_ineq
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, h2000, hq_sub_cast] at h
        exact h
      exact hcast
    have hprod_le : ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ (1 + x) ^ S.card := by
      calc ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ)))
          ≤ ∏ _q ∈ S, (1 + x) := by
            apply Finset.prod_le_prod
            · intro q hq
              have hqM : 4000 * (K + 1) * (K + 3) < q := lt_of_le_of_lt hMbig (hall q hq)
              have hS_lt_q : 2 + S.card < q := by
                have h1 : K + 3 < q := lt_of_le_of_lt hK3_le hqM
                clear * - hcard h1; omega
              have hden_nn : (0 : ℚ) ≤ (q : ℚ) - 2 - (S.card : ℚ) := by
                have h1 : ((2 + S.card : ℕ) : ℚ) < (q : ℚ) := Nat.cast_lt.mpr hS_lt_q
                push_cast at h1; linarith
              exact div_nonneg (by positivity) hden_nn
            · exact hterm
        _ = (1 + x) ^ S.card := by rw [Finset.prod_const]
    have hSx : (S.card : ℚ) * x ≤ 1 / 2000 := by
      have hSQ : (S.card : ℚ) ≤ (K : ℚ) := Nat.cast_le.mpr hcard
      have hK1_pos : (0 : ℚ) < 2000 * ((K : ℚ) + 1) := by positivity
      dsimp only [x]
      rw [mul_one_div, div_le_div_iff₀ hK1_pos (by norm_num)]
      linarith
    have hpow := one_add_pow_le_one_add_two_mul S.card x hx_nn (by linarith)
    linarith

end OMA.Proof_Erdos1052_Up81245_H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3_H3_R1.H1 :=
  OMA.Proof_Erdos1052_Up81245_H1.solution_aux
