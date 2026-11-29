import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R1_H2_R2

/-!
# Proof of Erdos101.erdos_101.R1.H1.R3.H2.R3.H4.R1.H2.R2.H1

Any finite subset `S ⊆ ℝ²` determines at most `|S|^2` forbidden projection slopes
`(q 0 - p 0) / (p 1 - q 1)`. Picking `t : ℝ` outside this finite set yields an
injective linear projection `p ↦ p 0 + t * p 1` on `S`.
-/

namespace OMA.Proof_Erdos101_Up91791_H1

open EuclideanGeometry Finset

theorem solution_aux :
    OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R1_H2_R2.H1 := by
  intro S
  classical
  let Bad : Finset ℝ := (S ×ˢ S).image (fun pq => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1))
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset Bad
  refine ⟨t, fun p hp q hq heq => ?_⟩
  by_cases h1 : p 1 = q 1
  · have h0 : p 0 = q 0 := by rw [h1] at heq; linarith
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · exfalso
    apply ht
    refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
    have hne : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
    rw [div_eq_iff hne]
    linarith

end OMA.Proof_Erdos101_Up91791_H1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R1_H2_R2.H1 :=
  OMA.Proof_Erdos101_Up91791_H1.solution_aux
