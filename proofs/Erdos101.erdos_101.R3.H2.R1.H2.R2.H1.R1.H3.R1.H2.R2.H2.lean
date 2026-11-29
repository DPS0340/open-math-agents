import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1_H3_R1_H2_R2

/-!
# Proof of Erdos101.erdos_101.R3.H2.R1.H2.R2.H1.R1.H3.R1.H2.R2.H2

By induction on `r`:
- For `r = 0`, `finrank W ≤ 0` forces `W = ⊥` so `count 0 W = 0`.
- For `r + 1`, if `W ≠ ⊥`, pick nonzero `v ∈ W`.
  * At most `b` indices `i` have `v ∈ K i`, each contributing `count r (W ⊓ K i) ≤ |ι| ^ r`.
  * Every other index `i` satisfies `W ⊓ K i < W`, so `finrank (W ⊓ K i) ≤ r` and the induction
    hypothesis gives `|ι| * count r (W ⊓ K i) ≤ r * b * |ι| ^ r`.
  Summing over `i` yields `|ι| * count (r + 1) W ≤ (r + 1) * b * |ι| ^ (r + 1)`.
-/

namespace OMA.Proof_Erdos101_Up106094_H2

open Finset
open scoped Classical BigOperators

theorem solution_aux :
    OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1_H3_R1_H2_R2.H2 := by
  intro ι E _ _ _ _ K count hbase hstep b hb hcap r
  have hcount_bot : ∀ s : ℕ, count s ⊥ = 0 := by
    intro s
    induction s with
    | zero => rw [hbase, if_pos rfl]
    | succ s ih =>
      rw [hstep]
      exact Finset.sum_eq_zero fun i _ => by rw [bot_inf_eq]; exact ih
  have hcount_le : ∀ (s : ℕ) (U : Submodule ℝ E), count s U ≤ (Fintype.card ι) ^ s := by
    intro s
    induction s with
    | zero =>
      intro U
      rw [hbase, pow_zero]
      split_ifs <;> omega
    | succ s ih =>
      intro U
      rw [hstep, pow_succ']
      calc ∑ i : ι, count s (U ⊓ K i)
          ≤ ∑ _i : ι, (Fintype.card ι) ^ s := Finset.sum_le_sum fun i _ => ih (U ⊓ K i)
        _ = Fintype.card ι * (Fintype.card ι) ^ s := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  induction r with
  | zero =>
    intro W hdim
    have hW0 : Module.finrank ℝ W = 0 := Nat.eq_zero_of_le_zero hdim
    have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp hW0
    rw [hWbot, hcount_bot 0]
    simp
  | succ r ih =>
    intro W hdim
    by_cases hWbot : W = ⊥
    · rw [hWbot, hcount_bot (r + 1)]
      simp only [Nat.cast_zero, mul_zero]
      positivity
    · obtain ⟨v, hvW, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWbot
      have hsplit :
          (Fintype.card ι : ℝ) * (count (r + 1) W : ℝ) =
            (∑ i ∈ univ.filter (fun i => v ∈ K i), (Fintype.card ι : ℝ) * (count r (W ⊓ K i) : ℝ)) +
            (∑ i ∈ univ.filter (fun i => ¬ v ∈ K i), (Fintype.card ι : ℝ) * (count r (W ⊓ K i) : ℝ)) := by
        rw [hstep, Nat.cast_sum, Finset.mul_sum]
        exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => v ∈ K i)
          (fun i => (Fintype.card ι : ℝ) * (count r (W ⊓ K i) : ℝ))).symm
      have hcard_in : ((univ.filter (fun i => v ∈ K i)).card : ℝ) ≤ b := by
        convert hcap v hvne using 2
      have hpart1 :
          ∑ i ∈ univ.filter (fun i => v ∈ K i), (Fintype.card ι : ℝ) * (count r (W ⊓ K i) : ℝ) ≤
            b * (Fintype.card ι : ℝ) ^ (r + 1) := by
        have hterm : ∀ i ∈ univ.filter (fun i => v ∈ K i),
            (Fintype.card ι : ℝ) * (count r (W ⊓ K i) : ℝ) ≤ (Fintype.card ι : ℝ) ^ (r + 1) := by
          intro i _
          have hle : (count r (W ⊓ K i) : ℝ) ≤ (Fintype.card ι : ℝ) ^ r := by
            exact_mod_cast hcount_le r (W ⊓ K i)
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
        calc ∑ i ∈ univ.filter (fun i => v ∈ K i), (Fintype.card ι : ℝ) * (count r (W ⊓ K i) : ℝ)
            ≤ ∑ _i ∈ univ.filter (fun i => v ∈ K i), (Fintype.card ι : ℝ) ^ (r + 1) :=
              Finset.sum_le_sum hterm
          _ = ((univ.filter (fun i => v ∈ K i)).card : ℝ) * (Fintype.card ι : ℝ) ^ (r + 1) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ b * (Fintype.card ι : ℝ) ^ (r + 1) :=
              mul_le_mul_of_nonneg_right hcard_in (by positivity)
      have hpart2 :
          ∑ i ∈ univ.filter (fun i => ¬ v ∈ K i), (Fintype.card ι : ℝ) * (count r (W ⊓ K i) : ℝ) ≤
            (r : ℝ) * b * (Fintype.card ι : ℝ) ^ (r + 1) := by
        have hterm : ∀ i ∈ univ.filter (fun i => ¬ v ∈ K i),
            (Fintype.card ι : ℝ) * (count r (W ⊓ K i) : ℝ) ≤
              (r : ℝ) * b * (Fintype.card ι : ℝ) ^ r := by
          intro i hi
          have hvnot : v ∉ K i := (Finset.mem_filter.mp hi).2
          have hlt : W ⊓ K i < W := by
            refine lt_of_le_of_ne inf_le_left ?_
            intro heq
            have hvinf : v ∈ W ⊓ K i := heq.symm ▸ hvW
            exact hvnot hvinf.2
          have hlt_dim : Module.finrank ℝ ↥(W ⊓ K i) < Module.finrank ℝ ↥W :=
            Submodule.finrank_lt_finrank_of_lt hlt
          exact ih (W ⊓ K i) (by omega)
        have hcard_out : ((univ.filter (fun i => ¬ v ∈ K i)).card : ℝ) ≤ (Fintype.card ι : ℝ) := by
          exact_mod_cast (Finset.card_filter_le Finset.univ (fun i => ¬ v ∈ K i)).trans
            (by rw [Finset.card_univ])
        calc ∑ i ∈ univ.filter (fun i => ¬ v ∈ K i), (Fintype.card ι : ℝ) * (count r (W ⊓ K i) : ℝ)
            ≤ ∑ _i ∈ univ.filter (fun i => ¬ v ∈ K i), ((r : ℝ) * b * (Fintype.card ι : ℝ) ^ r) :=
              Finset.sum_le_sum hterm
          _ = ((univ.filter (fun i => ¬ v ∈ K i)).card : ℝ) *
                ((r : ℝ) * b * (Fintype.card ι : ℝ) ^ r) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Fintype.card ι : ℝ) * ((r : ℝ) * b * (Fintype.card ι : ℝ) ^ r) :=
              mul_le_mul_of_nonneg_right hcard_out (by positivity)
          _ = (r : ℝ) * b * (Fintype.card ι : ℝ) ^ (r + 1) := by
              rw [pow_succ']; ring
      rw [hsplit]
      calc (∑ i ∈ univ.filter (fun i => v ∈ K i), (Fintype.card ι : ℝ) * (count r (W ⊓ K i) : ℝ)) +
            (∑ i ∈ univ.filter (fun i => ¬ v ∈ K i), (Fintype.card ι : ℝ) * (count r (W ⊓ K i) : ℝ))
          ≤ b * (Fintype.card ι : ℝ) ^ (r + 1) + (r : ℝ) * b * (Fintype.card ι : ℝ) ^ (r + 1) :=
            add_le_add hpart1 hpart2
        _ = ((r + 1 : ℕ) : ℝ) * b * (Fintype.card ι : ℝ) ^ (r + 1) := by
            push_cast; ring

end OMA.Proof_Erdos101_Up106094_H2

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1_H3_R1_H2_R2.H2 :=
  OMA.Proof_Erdos101_Up106094_H2.solution_aux
