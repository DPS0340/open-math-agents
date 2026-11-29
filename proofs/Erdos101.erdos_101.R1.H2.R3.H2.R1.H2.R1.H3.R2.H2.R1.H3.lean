import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1_H3_R2_H2_R1
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R1.H2.R3.H2.R1.H2.R1.H3.R2.H2.R1.H3

Credit: @DPS0340
-/

namespace W80P_Erdos101_R1H2R3H2R1H2R1H3R2H2R1H3

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

theorem sol : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1_H3_R2_H2_R1.H3 := by
  intro f hdeg x y hxy p1 p2 p3 p4 hp1 hp2 hp3 hp4 h12 h13 h14 h23 h24 h34 hf1 hf2 hf3 hf4 q hq
  let L : Fin 2 → Polynomial ℝ := fun i => Polynomial.C (x i) + Polynomial.C (y i - x i) * Polynomial.X
  let P : Polynomial ℝ := MvPolynomial.aeval L f
  have hP_eval_gen : ∀ g : MvPolynomial (Fin 2) ℝ, ∀ t : ℝ,
      (MvPolynomial.aeval L g).eval t = MvPolynomial.eval (fun i => AffineMap.lineMap x y t i) g := by
    intro g t
    induction g using MvPolynomial.induction_on with
    | C r => simp
    | add g₁ g₂ ih₁ ih₂ => simp [map_add, Polynomial.eval_add, ih₁, ih₂]
    | mul_X g i ih =>
      simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, Polynomial.eval_mul, ih]
      congr 1
      simp only [L, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
  have hP_eval : ∀ t : ℝ, P.eval t = MvPolynomial.eval (fun i => AffineMap.lineMap x y t i) f :=
    hP_eval_gen f
  have hP_deg : P.natDegree ≤ 3 := by
    dsimp only [P]
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun m hm => ?_)
    dsimp only [Function.comp_apply]
    have hLdeg : ∀ i : Fin 2, (L i).natDegree ≤ 1 := fun i => by
      dsimp only [L]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_mul_le).trans (by simp)))
    have hprod_deg : (∏ i : Fin 2, L i ^ m i).natDegree ≤ m 0 + m 1 := by
      rw [Fin.prod_univ_two]
      exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add
        ((Polynomial.natDegree_pow_le).trans (by have := hLdeg 0; nlinarith))
        ((Polynomial.natDegree_pow_le).trans (by have := hLdeg 1; nlinarith)))
    have hm_le : m 0 + m 1 ≤ 3 := by
      have h1 := MvPolynomial.le_totalDegree hm
      have hsum : m.sum (fun _ e => e) = m 0 + m 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      omega
    calc (algebraMap ℝ (Polynomial ℝ) (MvPolynomial.coeff m f) * ∏ i : Fin 2, L i ^ m i).natDegree
        ≤ (Polynomial.C (MvPolynomial.coeff m f)).natDegree + (∏ i : Fin 2, L i ^ m i).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + (m 0 + m 1) := Nat.add_le_add (by simp) hprod_deg
      _ ≤ 3 := by omega
  obtain ⟨t1, ht1⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp1
  obtain ⟨t2, ht2⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp2
  obtain ⟨t3, ht3⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp3
  obtain ⟨t4, ht4⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp4
  obtain ⟨tq, htq⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
  have hr1 : P.eval t1 = 0 := by rw [hP_eval, ht1]; exact hf1
  have hr2 : P.eval t2 = 0 := by rw [hP_eval, ht2]; exact hf2
  have hr3 : P.eval t3 = 0 := by rw [hP_eval, ht3]; exact hf3
  have hr4 : P.eval t4 = 0 := by rw [hP_eval, ht4]; exact hf4
  have ht12 : t1 ≠ t2 := fun h => h12 (ht1.symm.trans (h ▸ ht2))
  have ht13 : t1 ≠ t3 := fun h => h13 (ht1.symm.trans (h ▸ ht3))
  have ht14 : t1 ≠ t4 := fun h => h14 (ht1.symm.trans (h ▸ ht4))
  have ht23 : t2 ≠ t3 := fun h => h23 (ht2.symm.trans (h ▸ ht3))
  have ht24 : t2 ≠ t4 := fun h => h24 (ht2.symm.trans (h ▸ ht4))
  have ht34 : t3 ≠ t4 := fun h => h34 (ht3.symm.trans (h ▸ ht4))
  have hP0 : P = 0 := by
    by_contra hne
    have hcard_le : P.roots.toFinset.card ≤ 3 :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hP_deg)
    have hsub : ({t1, t2, t3, t4} : Finset ℝ) ⊆ P.roots.toFinset := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
      rcases ht with rfl | rfl | rfl | rfl <;> assumption
    have h4 : ({t1, t2, t3, t4} : Finset ℝ).card = 4 := by
      simp [ht12, ht13, ht14, ht23, ht24, ht34]
    have := Finset.card_le_card hsub
    omega
  have := hP_eval tq
  rw [hP0, Polynomial.eval_zero, htq] at this
  exact this.symm

end W80P_Erdos101_R1H2R3H2R1H2R1H3R2H2R1H3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1_H3_R2_H2_R1.H3 :=
  W80P_Erdos101_R1H2R3H2R1H2R1H3R2H2R1H3.sol
