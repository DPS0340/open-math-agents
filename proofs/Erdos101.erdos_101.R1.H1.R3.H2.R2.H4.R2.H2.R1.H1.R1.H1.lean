import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R1_H1_R1

/-!
# Proof of Erdos101.erdos_101.R1.H1.R3.H2.R2.H4.R2.H2.R1.H1.R1.H1

Take `B := ∏ ab ∈ pts.toFinset.offDiag, ((ab.2 0 - ab.1 0) * (X 1 - C (ab.1 1)) - (ab.2 1 - ab.1 1) * (X 0 - C (ab.1 0)))`.
Each factor for `a ≠ b` is a nonzero degree-`≤ 1` bivariate polynomial vanishing on all `p`
collinear with `a, b`, and there are at most `m * m` off-diagonal pairs.
-/

namespace OMA.Proof_Erdos101_Up97766_H1

open EuclideanGeometry MvPolynomial Finset
open scoped Classical BigOperators

private noncomputable def linePoly (a b : ℝ²) : MvPolynomial (Fin 2) ℝ :=
  C (b 0 - a 0) * (X 1 - C (a 1)) - C (b 1 - a 1) * (X 0 - C (a 0))

private lemma eval_linePoly (a b : ℝ²) (q : Fin 2 → ℝ) :
    eval q (linePoly a b) = (b 0 - a 0) * (q 1 - a 1) - (b 1 - a 1) * (q 0 - a 0) := by
  simp [linePoly]

private lemma linePoly_ne_zero {a b : ℝ²} (hab : a ≠ b) : linePoly a b ≠ 0 := by
  intro h0
  by_cases h0eq : b 0 = a 0
  · have h1ne : b 1 ≠ a 1 := by
      intro h1eq
      apply hab
      ext i; fin_cases i
      · exact h0eq.symm
      · exact h1eq.symm
    have hev := congrArg (eval ![a 0 + 1, a 1]) h0
    rw [eval_linePoly, map_zero] at hev
    simp [h0eq] at hev
    exact h1ne (sub_eq_zero.mp hev).symm
  · have hev := congrArg (eval ![a 0, a 1 + 1]) h0
    rw [eval_linePoly, map_zero] at hev
    simp at hev
    exact h0eq (sub_eq_zero.mp hev)

private lemma totalDegree_linePoly_le (a b : ℝ²) : (linePoly a b).totalDegree ≤ 1 := by
  dsimp only [linePoly]
  have h1 : (X (1 : Fin 2) - C (a 1) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]
    · rw [totalDegree_C]; exact Nat.zero_le 1
  have h0 : (X (0 : Fin 2) - C (a 0) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]
    · rw [totalDegree_C]; exact Nat.zero_le 1
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]; exact h1
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]; exact h0

private lemma eval_linePoly_eq_zero_of_collinear {a b p : ℝ²}
    (hcol : Collinear ℝ ({a, b, p} : Set ℝ²)) :
    eval (fun i => p i) (linePoly a b) = 0 := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p₀, v, hv⟩ := hcol
  obtain ⟨ta, hta⟩ := hv a (by simp)
  obtain ⟨tb, htb⟩ := hv b (by simp)
  obtain ⟨tp, htp⟩ := hv p (by simp)
  have hba0 : b 0 - a 0 = (tb - ta) * v 0 := by
    have h1 := congrArg (fun x : ℝ² => x 0) hta
    have h2 := congrArg (fun x : ℝ² => x 0) htb
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2
    linarith
  have hba1 : b 1 - a 1 = (tb - ta) * v 1 := by
    have h1 := congrArg (fun x : ℝ² => x 1) hta
    have h2 := congrArg (fun x : ℝ² => x 1) htb
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2
    linarith
  have hpa0 : p 0 - a 0 = (tp - ta) * v 0 := by
    have h1 := congrArg (fun x : ℝ² => x 0) hta
    have h2 := congrArg (fun x : ℝ² => x 0) htp
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2
    linarith
  have hpa1 : p 1 - a 1 = (tp - ta) * v 1 := by
    have h1 := congrArg (fun x : ℝ² => x 1) hta
    have h2 := congrArg (fun x : ℝ² => x 1) htp
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2
    linarith
  rw [eval_linePoly, hba0, hba1, hpa0, hpa1]
  ring

theorem solution_aux :
    OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R1_H1_R1.H1 := by
  intro m pts hlen
  let S : Finset ℝ² := pts.toFinset
  let Pairs : Finset (ℝ² × ℝ²) := S.offDiag
  let B : MvPolynomial (Fin 2) ℝ := ∏ ab ∈ Pairs, linePoly ab.1 ab.2
  have hB_ne : B ≠ 0 := by
    dsimp only [B]
    exact Finset.prod_ne_zero_iff.mpr fun ab hab => linePoly_ne_zero (Finset.mem_offDiag.mp hab).2.2
  have hB_deg : B.totalDegree ≤ m * m := by
    have hS_le : S.card ≤ m := (List.toFinset_card_le pts).trans hlen
    have hPairs_le : Pairs.card ≤ m * m := by
      have hsub : Pairs ⊆ S ×ˢ S := fun x hx =>
        Finset.mem_product.mpr ⟨(Finset.mem_offDiag.mp hx).1, (Finset.mem_offDiag.mp hx).2.1⟩
      calc Pairs.card ≤ (S ×ˢ S).card := Finset.card_le_card hsub
        _ = S.card * S.card := Finset.card_product S S
        _ ≤ m * m := Nat.mul_le_mul hS_le hS_le
    calc B.totalDegree
        ≤ ∑ ab ∈ Pairs, (linePoly ab.1 ab.2).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ _ab ∈ Pairs, 1 := Finset.sum_le_sum fun ab _ => totalDegree_linePoly_le ab.1 ab.2
      _ = Pairs.card := by simp
      _ ≤ m * m := hPairs_le
  refine ⟨B, hB_ne, hB_deg, ?_⟩
  intro a ha b hb hab p hBp hcol
  apply hBp
  dsimp only [B]
  rw [map_prod]
  refine Finset.prod_eq_zero (i := (a, b)) ?_ (eval_linePoly_eq_zero_of_collinear hcol)
  exact Finset.mem_offDiag.mpr ⟨List.mem_toFinset.mpr ha, List.mem_toFinset.mpr hb, hab⟩

end OMA.Proof_Erdos101_Up97766_H1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R1_H1_R1.H1 :=
  OMA.Proof_Erdos101_Up97766_H1.solution_aux
