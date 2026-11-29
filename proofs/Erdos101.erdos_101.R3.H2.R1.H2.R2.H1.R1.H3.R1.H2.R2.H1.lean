import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1_H3_R1_H2_R2

/-!
# Proof of Erdos101.erdos_101.R3.H2.R1.H2.R2.H1.R1.H3.R1.H2.R2.H1

Construct Lagrange-type degree-`(t + 2)` polynomials `g i k` separating all `4 * t` marked
points `(point i k)` by multiplying the `t - 1` other line equations by 3 univariate factors
in `X 0`. This proves surjectivity of the evaluation map from `restrictTotalDegree (Fin 2) ℝ d`
onto `Fin t × Fin 4 → ℝ`, and rank-nullity gives `finrank W + 4 * t = finrank P`.
-/

namespace OMA.Proof_Erdos101_Up106094_H1

open MvPolynomial Finset
open scoped Classical BigOperators

theorem solution_aux :
    OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1_H3_R1_H2_R2.H1 := by
  intro t d htd point lineEq hdeg hon hoff hinj W hW
  let P := restrictTotalDegree (Fin 2) ℝ d
  let ev : P →ₗ[ℝ] (Fin t × Fin 4 → ℝ) :=
    { toFun := fun F p => eval (point p.1 p.2) F.val
      map_add' := fun F G => by
        ext p
        change eval (point p.1 p.2) (F.val + G.val) =
          eval (point p.1 p.2) F.val + eval (point p.1 p.2) G.val
        exact map_add _ _ _
      map_smul' := fun r F => by
        ext p
        change eval (point p.1 p.2) (r • F.val) = r * eval (point p.1 p.2) F.val
        rw [MvPolynomial.smul_eq_C_mul, map_mul, eval_C] }
  have hW_eq : W = LinearMap.ker ev := by
    ext F
    rw [hW F, LinearMap.mem_ker]
    constructor
    · intro h
      ext ⟨i, k⟩
      exact h i k
    · intro h i k
      exact congr_fun h (i, k)
  have hsurj : Function.Surjective ev := by
    intro y
    by_cases ht0 : t = 0
    · refine ⟨0, ?_⟩
      ext ⟨i, _⟩
      exact False.elim (by have := i.isLt; omega)
    · let g (i : Fin t) (k : Fin 4) : MvPolynomial (Fin 2) ℝ :=
        (∏ j ∈ univ.erase i, lineEq j) *
        (∏ m ∈ univ.erase k, (X (0 : Fin 2) - C (point i m 0)))
      have hg_deg : ∀ i k, (g i k).totalDegree ≤ d := by
        intro i k
        have h1 : (∏ j ∈ univ.erase i, lineEq j).totalDegree ≤ t - 1 := by
          calc (∏ j ∈ univ.erase i, lineEq j).totalDegree
              ≤ ∑ j ∈ univ.erase i, (lineEq j).totalDegree := totalDegree_finset_prod _ _
            _ ≤ ∑ _j ∈ univ.erase i, 1 := Finset.sum_le_sum fun j _ => hdeg j
            _ = (univ.erase i).card := by simp
            _ = t - 1 := by
                rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
        have hlin : ∀ m : Fin 4, (X (0 : Fin 2) - C (point i m 0)).totalDegree ≤ 1 := by
          intro m
          have hsub := totalDegree_sub (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) (C (point i m 0))
          rw [totalDegree_X, totalDegree_C] at hsub
          omega
        have h2 : (∏ m ∈ univ.erase k, (X (0 : Fin 2) - C (point i m 0) : MvPolynomial (Fin 2) ℝ)).totalDegree ≤ 3 := by
          calc (∏ m ∈ univ.erase k, (X (0 : Fin 2) - C (point i m 0) : MvPolynomial (Fin 2) ℝ)).totalDegree
              ≤ ∑ m ∈ univ.erase k, (X (0 : Fin 2) - C (point i m 0) : MvPolynomial (Fin 2) ℝ).totalDegree :=
                  totalDegree_finsetProd (univ.erase k) (fun m => (X (0 : Fin 2) - C (point i m 0) : MvPolynomial (Fin 2) ℝ))
            _ ≤ ∑ _m ∈ univ.erase k, 1 := Finset.sum_le_sum fun m _ => hlin m
            _ = (univ.erase k).card := by simp
            _ = 3 := by
                rw [card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin]
        have hmul := totalDegree_mul (∏ j ∈ univ.erase i, lineEq j)
          (∏ m ∈ univ.erase k, (X (0 : Fin 2) - C (point i m 0)))
        dsimp only [g]
        omega
      have hg_mem : ∀ i k, g i k ∈ P := fun i k =>
        (mem_restrictTotalDegree _ _ _).mpr (hg_deg i k)
      have hg_diag : ∀ i k, eval (point i k) (g i k) ≠ 0 := by
        intro i k
        dsimp only [g]
        rw [map_mul, map_prod, map_prod]
        refine mul_ne_zero ?_ ?_
        · rw [Finset.prod_ne_zero_iff]
          intro j hj
          have hne : i ≠ j := (mem_erase.mp hj).1.symm
          exact hoff i j hne k
        · rw [Finset.prod_ne_zero_iff]
          intro m hm
          have hne : m ≠ k := (mem_erase.mp hm).1
          rw [map_sub, eval_X, eval_C]
          intro hzero
          exact hne (hinj i (sub_eq_zero.mp hzero).symm)
      have hg_off : ∀ i k i' k', (i, k) ≠ (i', k') → eval (point i' k') (g i k) = 0 := by
        intro i k i' k' hne
        dsimp only [g]
        rw [map_mul, map_prod, map_prod]
        by_cases hi : i' = i
        · subst hi
          have hk : k' ≠ k := fun h => hne (by rw [h])
          have hzero : ∏ m ∈ univ.erase k, eval (point i' k') (X (0 : Fin 2) - C (point i' m 0)) = 0 := by
            refine Finset.prod_eq_zero (mem_erase.mpr ⟨hk, mem_univ k'⟩) ?_
            rw [map_sub, eval_X, eval_C, sub_self]
          rw [hzero, mul_zero]
        · have hzero : ∏ j ∈ univ.erase i, eval (point i' k') (lineEq j) = 0 := by
            refine Finset.prod_eq_zero (mem_erase.mpr ⟨hi, mem_univ i'⟩) ?_
            exact hon i' k'
          rw [hzero, zero_mul]
      let F : P := ∑ p : Fin t × Fin 4,
        (y p / eval (point p.1 p.2) (g p.1 p.2)) • (⟨g p.1 p.2, hg_mem p.1 p.2⟩ : P)
      refine ⟨F, ?_⟩
      ext q
      have hevF : ev F q =
          ∑ p : Fin t × Fin 4,
            (y p / eval (point p.1 p.2) (g p.1 p.2)) * eval (point q.1 q.2) (g p.1 p.2) := by
        dsimp only [F]
        rw [map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
        rfl
      rw [hevF, Finset.sum_eq_single q]
      · exact div_mul_cancel₀ (y q) (hg_diag q.1 q.2)
      · intro p _ hpq
        rw [hg_off p.1 p.2 q.1 q.2 hpq, mul_zero]
      · intro hq
        exact False.elim (hq (mem_univ q))
  have hrange : LinearMap.range ev = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker ev
  rw [hrange, finrank_top, ← hW_eq] at hrn
  have hcod : Module.finrank ℝ (Fin t × Fin 4 → ℝ) = 4 * t := by
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  rw [hcod] at hrn
  rw [add_comm] at hrn
  exact hrn

end OMA.Proof_Erdos101_Up106094_H1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1_H3_R1_H2_R2.H1 :=
  OMA.Proof_Erdos101_Up106094_H1.solution_aux
