import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2_H2_R2

/-!
# Proof of Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R2.H1.R2.H2.R2.H1

Upper-window prefix truncation: define `A := A₀.filter (fun t => X ≤ 2 * K * (t + 1))`.
Every discarded element `t ∈ A₀ \ A` satisfies `2 * K * (t + 1) < X`, hence `t < X / (2 * K)`,
so `2 * K * (A₀ \ A).card ≤ X`. Together with `X ≤ K * A₀.card` this yields `X ≤ 2 * K * A.card`.
For every `t ∈ A`, `2 * K * p ^ 2 ≤ M * X ≤ M * (2 * K * (t + 1))` implies `p ^ 2 ≤ M * (t + 1)`,
and `2 ≤ M` gives `M * (t + 1) ≤ 2 * (M * (t + 1) - 1)`.
-/

namespace OMA.Proof_Erdos396_Up93473_H1

open Finset

theorem solution_aux :
    OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2_H2_R2.H1 := by
  intro K M X hK hM A₀ _ hA₀
  let A : Finset ℕ := A₀.filter (fun t => X ≤ 2 * K * (t + 1))
  let B : Finset ℕ := A₀.filter (fun t => ¬ X ≤ 2 * K * (t + 1))
  have hB_sub : B ⊆ Finset.range (X / (2 * K)) := by
    intro t ht
    have hlt : 2 * K * (t + 1) < X := Nat.lt_of_not_ge (Finset.mem_filter.mp ht).2
    have hdiv := Nat.div_add_mod X (2 * K)
    have hmod := Nat.mod_lt X (show 0 < 2 * K by omega)
    refine Finset.mem_range.mpr ?_
    by_contra hge
    have h1 : 2 * K * (X / (2 * K) + 1) ≤ 2 * K * (t + 1) :=
      Nat.mul_le_mul_left (2 * K) (by omega)
    rw [Nat.mul_add, mul_one] at h1
    omega
  have hB_card : 2 * K * B.card ≤ X := by
    have h1 : B.card ≤ X / (2 * K) := (Finset.card_le_card hB_sub).trans (by rw [Finset.card_range])
    exact (Nat.mul_le_mul_left (2 * K) h1).trans (Nat.mul_div_le X (2 * K))
  have hpart : A.card + B.card = A₀.card := by
    simpa only [Finset.card_eq_sum_ones, A, B] using
      Finset.sum_filter_add_sum_filter_not A₀ (fun t => X ≤ 2 * K * (t + 1)) (fun _ => 1)
  have hA_card : X ≤ 2 * K * A.card := by
    have hsum : 2 * K * A.card + 2 * K * B.card = 2 * K * A₀.card := by
      rw [← Nat.mul_add, hpart]
    have h2X : 2 * X ≤ 2 * K * A₀.card := by
      calc 2 * X ≤ 2 * (K * A₀.card) := Nat.mul_le_mul_left 2 hA₀
        _ = 2 * K * A₀.card := by ring
    omega
  refine ⟨A, Finset.filter_subset _ _, hA_card, ?_⟩
  intro t ht p hp
  have htX : X ≤ 2 * K * (t + 1) := (Finset.mem_filter.mp ht).2
  have hmul : 2 * K * p ^ 2 ≤ 2 * K * (M * (t + 1)) := by
    calc 2 * K * p ^ 2 ≤ M * X := hp
      _ ≤ M * (2 * K * (t + 1)) := Nat.mul_le_mul_left M htX
      _ = 2 * K * (M * (t + 1)) := by ring
  have hp_le : p ^ 2 ≤ M * (t + 1) := Nat.le_of_mul_le_mul_left hmul (by omega)
  have hMt : 2 ≤ M * (t + 1) := hM.trans (Nat.le_mul_of_pos_right M (Nat.succ_pos t))
  omega

end OMA.Proof_Erdos396_Up93473_H1

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2_H2_R2.H1 :=
  OMA.Proof_Erdos396_Up93473_H1.solution_aux
