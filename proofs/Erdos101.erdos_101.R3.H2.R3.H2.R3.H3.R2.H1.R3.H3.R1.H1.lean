import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R1

/-!
# Proof of Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R2.H1.R3.H3.R1.H1

Double counting the incidence pairs `(u, a) ∈ A × B'` with `a ∈ W u`:
`4 * A.card = ∑ u ∈ A, (W u).card = ∑ a ∈ B', (A.filter (fun u => a ∈ W u)).card ≤ B'.card * d_max`.
Multiplying by `c`, squaring, using `12 * n ≤ c * A.card` and `B'.card ^ 2 ≤ C * n`, and
cancelling `n > 0` yields `2304 * n ≤ c ^ 2 * C * d_max ^ 2`.
-/

namespace OMA.Proof_Erdos101_Up97003_H1

open EuclideanGeometry Finset
open scoped BigOperators Classical

theorem solution_aux :
    OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R1.H1 := by
  intro A B' W c C n hn hW hB2 hA
  have hA_pos : 0 < A.card := by
    by_contra h0
    have hAe : A.card = 0 := by omega
    rw [hAe, mul_zero] at hA
    omega
  have hB_ne : B'.Nonempty := by
    obtain ⟨u, hu⟩ := card_pos.mp hA_pos
    obtain ⟨hsub, hcard4⟩ := hW u hu
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (W u).card)
    exact ⟨a, hsub ha⟩
  let deg (a : ℝ²) : ℕ := (A.filter (fun u => a ∈ W u)).card
  obtain ⟨a, haB, hmax⟩ := exists_max_image B' deg hB_ne
  refine ⟨a, haB, ?_⟩
  have hdouble : 4 * A.card = ∑ b ∈ B', deg b := by
    have hlhs : 4 * A.card = ∑ u ∈ A, (W u).card := by
      calc 4 * A.card = ∑ _u ∈ A, 4 := by simp [mul_comm]
        _ = ∑ u ∈ A, (W u).card := sum_congr rfl fun u hu => (hW u hu).2.symm
    rw [hlhs]
    have hinner : ∀ u ∈ A, (W u).card = ∑ b ∈ B', if b ∈ W u then 1 else 0 := by
      intro u hu
      rw [sum_boole, Nat.cast_id]
      congr 1
      ext b
      simp only [mem_filter]
      exact ⟨fun hb => ⟨(hW u hu).1 hb, hb⟩, fun h => h.2⟩
    rw [sum_congr rfl hinner, sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_boole, Nat.cast_id]
  have hsum_le : 4 * A.card ≤ B'.card * deg a := by
    rw [hdouble]
    calc ∑ b ∈ B', deg b ≤ ∑ _b ∈ B', deg a := sum_le_sum fun b hb => hmax b hb
      _ = B'.card * deg a := by simp
  have h48 : 48 * n ≤ c * B'.card * deg a := by
    calc 48 * n = 4 * (12 * n) := by ring
      _ ≤ 4 * (c * A.card) := Nat.mul_le_mul_left 4 hA
      _ = c * (4 * A.card) := by ring
      _ ≤ c * (B'.card * deg a) := Nat.mul_le_mul_left c hsum_le
      _ = c * B'.card * deg a := by ring
  have hsq : (48 * n) ^ 2 ≤ (c * B'.card * deg a) ^ 2 := Nat.pow_le_pow_left h48 2
  have hstep : 2304 * n * n ≤ c ^ 2 * C * deg a ^ 2 * n := by
    calc 2304 * n * n = (48 * n) ^ 2 := by ring
      _ ≤ (c * B'.card * deg a) ^ 2 := hsq
      _ = c ^ 2 * deg a ^ 2 * B'.card ^ 2 := by ring
      _ ≤ c ^ 2 * deg a ^ 2 * (C * n) := Nat.mul_le_mul_left _ hB2
      _ = c ^ 2 * C * deg a ^ 2 * n := by ring
  exact Nat.le_of_mul_le_mul_right hstep hn

end OMA.Proof_Erdos101_Up97003_H1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R1.H1 :=
  OMA.Proof_Erdos101_Up97003_H1.solution_aux
