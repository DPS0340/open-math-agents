import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R3_H3_R1

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R2.H1.R3.H3.R1.H1

Decompose the additive energy quadruples by the common sum pair
`f(a, b) = (a + b, ξ a + ξ b) ∈ ZMod q × ZMod q`. The quadruple count equals
`∑ s, (fiber s).card ^ 2`, while `∑ s, (fiber s).card = q ^ 2`, so by averaging
some fiber `s` has cardinality at least `B`.
-/

namespace OMA.Proof_Erdos142_Up103073_H1

open Finset
open scoped Classical BigOperators

theorem solution_aux :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R3_H3_R1.H1 := by
  intro q hq ξ B hQ
  let f : ZMod q × ZMod q → ZMod q × ZMod q := fun p => (p.1 + p.2, ξ p.1 + ξ p.2)
  let fiber (s : ZMod q × ZMod q) : Finset (ZMod q × ZMod q) :=
    Finset.univ.filter (fun p => f p = s)
  have hsum : ∑ s : ZMod q × ZMod q, (fiber s).card = q ^ 2 := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := f) (s := (Finset.univ : Finset (ZMod q × ZMod q)))
      (t := (Finset.univ : Finset (ZMod q × ZMod q))) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card, ← sq] at h
    simpa [fiber] using h.symm
  have hQ_eq : ((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
      (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
        ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card =
      ∑ s : ZMod q × ZMod q, (fiber s).card ^ 2 := by
    let Q4 : Finset ((ZMod q × ZMod q) × (ZMod q × ZMod q)) :=
      Finset.univ.filter (fun p => f p.1 = f p.2)
    have hbij : ((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card = Q4.card := by
      refine Finset.card_bij (fun r _ => ((r.1, r.2.1), (r.2.2.1, r.2.2.2))) ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        simp only [Q4, Finset.mem_filter, Finset.mem_univ, true_and, f, Prod.mk.injEq]
        exact hr
      · rintro ⟨a, b, c, d⟩ _ ⟨a', b', c', d'⟩ _ h
        cases h; rfl
      · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hp
        simp only [Q4, Finset.mem_filter, Finset.mem_univ, true_and, f, Prod.mk.injEq] at hp
        exact ⟨(a, b, c, d), by simp [hp], rfl⟩
    rw [hbij]
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun p : (ZMod q × ZMod q) × (ZMod q × ZMod q) => f p.1)
      (s := Q4) (t := (Finset.univ : Finset (ZMod q × ZMod q))) (fun _ _ => Finset.mem_univ _)
    rw [hfib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have heq : Q4.filter (fun p => f p.1 = s) = fiber s ×ˢ fiber s := by
      ext ⟨p1, p2⟩
      simp only [Q4, fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1.symm.trans h2⟩, fun ⟨h1, h2⟩ => ⟨h1.trans h2.symm, h1⟩⟩
    rw [heq, Finset.card_product, sq]
  by_contra! hlt
  have hlt' : ∀ s : ZMod q × ZMod q, ((fiber s).card : ℝ) < B := by
    intro s
    simpa [fiber, f, Prod.ext_iff] using hlt s
  have hne : ∃ s₀ : ZMod q × ZMod q, 0 < (fiber s₀).card := by
    by_contra! h0
    have hz : ∑ s : ZMod q × ZMod q, (fiber s).card = 0 :=
      Finset.sum_eq_zero fun s _ => Nat.eq_zero_of_le_zero (h0 s)
    rw [hsum] at hz
    exact hq.out.ne_zero (sq_eq_zero_iff.mp hz)
  obtain ⟨s₀, hs₀⟩ := hne
  have hstrict : ∑ s : ZMod q × ZMod q, ((fiber s).card : ℝ) ^ 2 <
      ∑ s : ZMod q × ZMod q, B * ((fiber s).card : ℝ) := by
    refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s₀, Finset.mem_univ _, ?_⟩
    · have : (0 : ℝ) ≤ ((fiber s).card : ℝ) := Nat.cast_nonneg _
      nlinarith [hlt' s]
    · have : (0 : ℝ) < ((fiber s₀).card : ℝ) := Nat.cast_pos.mpr hs₀
      nlinarith [hlt' s₀]
  have hsum_R : ∑ s : ZMod q × ZMod q, B * ((fiber s).card : ℝ) = B * (q : ℝ) ^ 2 := by
    rw [← Finset.mul_sum]
    have hs : (∑ s : ZMod q × ZMod q, ((fiber s).card : ℝ)) = (q : ℝ) ^ 2 := by
      exact_mod_cast hsum
    rw [hs]
  have hQ_R : ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
      (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
        ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) =
      ∑ s : ZMod q × ZMod q, ((fiber s).card : ℝ) ^ 2 := by
    exact_mod_cast hQ_eq
  linarith

end OMA.Proof_Erdos142_Up103073_H1

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R3_H3_R1.H1 :=
  OMA.Proof_Erdos142_Up103073_H1.solution_aux
