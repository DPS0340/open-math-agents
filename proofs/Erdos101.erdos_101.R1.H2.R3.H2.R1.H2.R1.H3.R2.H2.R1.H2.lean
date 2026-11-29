import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1_H3_R2_H2_R1
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R1.H2.R3.H2.R1.H2.R1.H3.R2.H2.R1.H2

Credit: @DPS0340
-/

namespace W79P_Erdos101_R1H2R3H2R1H2R1H3R2H2R1H2

open EuclideanGeometry MvPolynomial
open scoped Classical

theorem sol : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1_H3_R2_H2_R1.H2 := by
  intro f hirr hdeg p hp
  let a : ℝ := MvPolynomial.coeff (Finsupp.single 0 1) f
  let b : ℝ := MvPolynomial.coeff (Finsupp.single 1 1) f
  let c : ℝ := MvPolynomial.coeff 0 f
  have hlin : ∀ q : ℝ², MvPolynomial.eval (fun i => q i) f = a * q 0 + b * q 1 + c := by
    intro q
    rw [MvPolynomial.eval_eq']
    have hsub : f.support ⊆ ({0, Finsupp.single 0 1, Finsupp.single 1 1} : Finset (Fin 2 →₀ ℕ)) := by
      intro d hd
      have hd_le : d 0 + d 1 ≤ 1 := by
        have h1 := MvPolynomial.le_totalDegree hd
        have hsum : d.sum (fun _ e => e) = d 0 + d 1 := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have h0 : d 0 = 0 ∨ d 0 = 1 := by omega
      rcases h0 with h0 | h0
      · have h1 : d 1 = 0 ∨ d 1 = 1 := by omega
        rcases h1 with h1 | h1
        · left; ext i; fin_cases i <;> simpa
        · right; right; ext i; fin_cases i <;> simp [h0, h1]
      · have h1 : d 1 = 0 := by omega
        right; left; ext i; fin_cases i <;> simp [h0, h1]
    rw [Finset.sum_subset hsub (fun d _ hnd => by rw [MvPolynomial.notMem_support_iff.mp hnd, zero_mul])]
    have hne01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h => by
      have := congrArg (fun g : Fin 2 →₀ ℕ => g 0) h; simp at this
    have hne02 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h => by
      have := congrArg (fun g : Fin 2 →₀ ℕ => g 1) h; simp at this
    have hne12 : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h => by
      have := congrArg (fun g : Fin 2 →₀ ℕ => g 0) h; simp at this
    rw [Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_insert (by simp [hne12]), Finset.sum_singleton]
    have hp0 : (∏ i : Fin 2, q i ^ (0 : Fin 2 →₀ ℕ) i) = 1 := by simp
    have hp1 : (∏ i : Fin 2, q i ^ (Finsupp.single (0 : Fin 2) 1) i) = q 0 := by
      rw [Fin.prod_univ_two]; simp
    have hp2 : (∏ i : Fin 2, q i ^ (Finsupp.single (1 : Fin 2) 1) i) = q 1 := by
      rw [Fin.prod_univ_two]; simp
    simp only [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), hp0, hp1, hp2]
    dsimp only [a, b, c]; ring
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h0
    push Not at h0
    have hfeq : f = MvPolynomial.C c := by
      ext d
      by_cases hd0 : d = 0
      · subst hd0; simp [c]
      · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hd0)]
        by_contra hne
        have hd_supp : d ∈ f.support := MvPolynomial.mem_support_iff.mpr hne
        have hd_le : d 0 + d 1 ≤ 1 := by
          have h1 := MvPolynomial.le_totalDegree hd_supp
          have hsum : d.sum (fun _ e => e) = d 0 + d 1 := by
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
          omega
        have hcases : d = Finsupp.single 0 1 ∨ d = Finsupp.single 1 1 := by
          have h0' : d 0 = 0 ∨ d 0 = 1 := by omega
          rcases h0' with h0' | h0'
          · have h1' : d 1 = 1 := by
              by_contra h1ne; apply hd0; ext i; fin_cases i
              · simpa using h0'
              · have hd1 : d 1 = 0 := by omega
                simpa using hd1
            right; ext i; fin_cases i <;> simp [h0', h1']
          · have h1' : d 1 = 0 := by omega
            left; ext i; fin_cases i <;> simp [h0', h1']
        rcases hcases with rfl | rfl
        · exact hne h0.1
        · exact hne h0.2
    rw [hfeq] at hirr
    by_cases hc0 : c = 0
    · rw [hc0] at hirr; exact hirr.ne_zero (by simp)
    · exact hirr.not_isUnit (IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.mpr hc0))
  let v : ℝ² := !₂[-b, a]
  refine ⟨p, p + v, ?_, left_mem_affineSpan_pair ℝ p (p + v), ?_⟩
  · intro heq
    have h0 := congrArg (fun x : ℝ² => x 0) heq
    have h1 := congrArg (fun x : ℝ² => x 1) heq
    simp only [v, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1
    rcases hab with ha | hb
    · exact ha (by linarith)
    · exact hb (by linarith)
  · intro q hq
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
    rw [AffineMap.lineMap_apply_module, hlin]
    have hp0 := hlin p
    rw [hp] at hp0
    simp only [v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    linarith

end W79P_Erdos101_R1H2R3H2R1H2R1H3R2H2R1H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1_H3_R2_H2_R1.H2 :=
  W79P_Erdos101_R1H2R3H2R1H2R1H3R2H2R1H2.sol
