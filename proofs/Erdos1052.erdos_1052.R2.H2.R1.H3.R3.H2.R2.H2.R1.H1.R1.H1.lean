import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H2_R1_H1_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H2.R2.H2.R1.H1.R1.H1

Credit: @DPS0340
-/

namespace W78P_Erdos1052_R2H2R1H3R3H2R2H2R1H1R1H1

open scoped BigOperators

theorem sol : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H2_R1_H1_R1.H1 := by
  intro c
  repeat intro
  refine ⟨0, ?_⟩
  intro a S
  dsimp only
  repeat intro
  exfalso
  have hS4 : 4 ≤ S.card := by assumption
  have hSp : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c := by assumption
  have heq : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) * (∏ q ∈ S, (1 + q)) =
      (2 * (2 ^ a * c)) * ∏ q ∈ S, q := by assumption
  have h2bu : 2 * (2 ^ a * c) ≤ ∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q) := by assumption
  set u := ∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)
  have hu_pos : 0 < u := Finset.prod_pos fun _ _ => by positivity
  obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hprod_lt : ∏ q ∈ S, q < ∏ q ∈ S, (1 + q) := by
    rw [← Finset.mul_prod_erase S _ hq₀, ← Finset.mul_prod_erase S (fun q => 1 + q) hq₀]
    have hrest_pos : 0 < ∏ q ∈ S.erase q₀, q :=
      Finset.prod_pos fun q hq => (hSp q (Finset.mem_of_mem_erase hq)).1.pos
    have hrest_le : ∏ q ∈ S.erase q₀, q ≤ ∏ q ∈ S.erase q₀, (1 + q) :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => by omega)
    calc q₀ * ∏ q ∈ S.erase q₀, q < (1 + q₀) * ∏ q ∈ S.erase q₀, q :=
          Nat.mul_lt_mul_of_pos_right (by omega) hrest_pos
      _ ≤ (1 + q₀) * ∏ q ∈ S.erase q₀, (1 + q) := Nat.mul_le_mul_left _ hrest_le
  have h1 : (2 * (2 ^ a * c)) * ∏ q ∈ S, q ≤ u * ∏ q ∈ S, q := Nat.mul_le_mul_right _ h2bu
  have h2 : u * ∏ q ∈ S, q < u * ∏ q ∈ S, (1 + q) := Nat.mul_lt_mul_of_pos_left hprod_lt hu_pos
  omega

end W78P_Erdos1052_R2H2R1H3R3H2R2H2R1H1R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H2_R1_H1_R1.H1 :=
  W78P_Erdos1052_R2H2R1H3R3H2R2H2R1H1R1H1.sol
