import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R1_H1_R1

/-!
# Proof of Erdos101.erdos_101.R1.H1.R3.H2.R2.H4.R2.H2.R1.H1.R1.H2

Structural induction on `l : List ℝ²`:
- Base `l = []`: non-collinearity of `{q, r, s}` gives pairwise distinctness (`card = 3`) and
  `NonTrilinear {q, r, s}`.
- Step `l = p :: v`: `p ∉ v` (by `Nodup`) and `p ∉ {q, r, s}` give `card = v.length + 3 + 1`,
  and the collinearity-avoidance hypothesis at `u = []` gives `¬ Collinear {a, b, p}` for all
  distinct `a, b ∈ v.toFinset ∪ {q, r, s}`, preserving `NonTrilinear` by `Set.Triplewise.insert_of_not_mem`.
-/

namespace OMA.Proof_Erdos101_Up97766_H2

open EuclideanGeometry Finset
open scoped Classical

private lemma ne_of_not_collinear_12 {a b c : ℝ²}
    (h : ¬ Collinear ℝ ({a, b, c} : Set ℝ²)) : a ≠ b := by
  intro heq; subst heq; apply h
  have : ({a, a, c} : Set ℝ²) = {a, c} := by ext x; simp
  rw [this]; exact collinear_pair ℝ a c

private lemma ne_of_not_collinear_13 {a b c : ℝ²}
    (h : ¬ Collinear ℝ ({a, b, c} : Set ℝ²)) : a ≠ c := by
  intro heq; subst heq; apply h
  have : ({a, b, a} : Set ℝ²) = {a, b} := by ext x; simp; tauto
  rw [this]; exact collinear_pair ℝ a b

private lemma ne_of_not_collinear_23 {a b c : ℝ²}
    (h : ¬ Collinear ℝ ({a, b, c} : Set ℝ²)) : b ≠ c := by
  intro heq; subst heq; apply h
  have : ({a, b, b} : Set ℝ²) = {a, b} := by ext x; simp
  rw [this]; exact collinear_pair ℝ a b

theorem solution_aux :
    OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R1_H1_R1.H2 := by
  intro q r s l hqrs
  induction l with
  | nil =>
    intro _ _ _
    have hqr : q ≠ r := ne_of_not_collinear_12 hqrs
    have hqs : q ≠ s := ne_of_not_collinear_13 hqrs
    have hrs : r ≠ s := ne_of_not_collinear_23 hqrs
    simp only [List.toFinset_nil, Finset.empty_union, List.length_nil, zero_add]
    refine ⟨?_, ?_⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      all_goals simp [hqr, hqs, hrs]
    · intro x hx y hy z hz hxy hyz hxz hcol
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
      rcases hx with rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hxy
        | exact absurd rfl hyz
        | exact absurd rfl hxz
        | exact hqrs (hcol.subset fun u hu => by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢; tauto)
  | cons p v ih =>
    intro hnodup havoid hcol
    rcases List.nodup_cons.mp hnodup with ⟨hp_not_v, hv_nodup⟩
    have hp_ne : p ≠ q ∧ p ≠ r ∧ p ≠ s := havoid p (List.mem_cons_self ..)
    have hv_avoid : ∀ x ∈ v, x ≠ q ∧ x ≠ r ∧ x ≠ s := fun x hx =>
      havoid x (List.mem_cons_of_mem p hx)
    have hv_col : ∀ u p' v', v = u ++ p' :: v' →
        ∀ a ∈ v' ++ [q, r, s], ∀ b ∈ v' ++ [q, r, s], a ≠ b →
          ¬ Collinear ℝ ({a, b, p'} : Set ℝ²) := fun u p' v' heq =>
      hcol (p :: u) p' v' (by simp [heq])
    obtain ⟨hv_card, hv_nt⟩ := ih hv_nodup hv_avoid hv_col
    let S : Finset ℝ² := v.toFinset ∪ ({q, r, s} : Finset ℝ²)
    have hp_not_S : p ∉ S := by
      simp only [S, Finset.mem_union, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
      rintro (hpv | rfl | rfl | rfl)
      · exact hp_not_v hpv
      · exact hp_ne.1 rfl
      · exact hp_ne.2.1 rfl
      · exact hp_ne.2.2 rfl
    have hunion : (p :: v).toFinset ∪ ({q, r, s} : Finset ℝ²) = insert p S := by
      ext x
      simp only [S, Finset.mem_union, List.toFinset_cons, Finset.mem_insert]
      tauto
    rw [hunion]
    refine ⟨?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hp_not_S, hv_card, List.length_cons]
      try omega
    · rw [Finset.coe_insert]
      refine Set.Triplewise.insert_of_not_mem (by simpa using hp_not_S) hv_nt ?_
      intro a ha b hb hab
      have ha_list : a ∈ v ++ [q, r, s] := by
        simp only [Finset.mem_coe, S, Finset.mem_union, List.mem_toFinset,
          Finset.mem_insert, Finset.mem_singleton] at ha
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        exact ha
      have hb_list : b ∈ v ++ [q, r, s] := by
        simp only [Finset.mem_coe, S, Finset.mem_union, List.mem_toFinset,
          Finset.mem_insert, Finset.mem_singleton] at hb
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        exact hb
      have hnc : ¬ Collinear ℝ ({a, b, p} : Set ℝ²) := hcol [] p v rfl a ha_list b hb_list hab
      refine ⟨fun hc => hnc (hc.subset fun u hu => by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢; tauto),
        fun hc => hnc (hc.subset fun u hu => by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢; tauto),
        fun hc => hnc (hc.subset fun u hu => by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢; tauto)⟩

end OMA.Proof_Erdos101_Up97766_H2

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R1_H1_R1.H2 :=
  OMA.Proof_Erdos101_Up97766_H2.solution_aux
