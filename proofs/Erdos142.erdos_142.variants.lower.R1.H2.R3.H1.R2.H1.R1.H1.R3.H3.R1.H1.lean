import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R3_H3_R1
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H1.R3.H3.R1.H1

Credit: @DPS0340
-/

namespace W81P_Erdos142_variantslowerR1H2R3H1R2H1R1H1R3H3R1H1

open scoped BigOperators

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R3_H3_R1.H1 := by
  classical
  intro q hq ξ B hE
  have hp : q.Prime := hq.out
  haveI : NeZero q := ⟨hp.ne_zero⟩
  let N : ZMod q × ZMod q → ℕ := fun s =>
    ((Finset.univ : Finset (ZMod q × ZMod q)).filter (fun p => p.1 + p.2 = s.1 ∧ ξ p.1 + ξ p.2 = s.2)).card
  have hsumN : ∑ s : ZMod q × ZMod q, N s = q ^ 2 := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := fun p : ZMod q × ZMod q => (p.1 + p.2, ξ p.1 + ξ p.2))
      (s := (Finset.univ : Finset (ZMod q × ZMod q)))
      (t := (Finset.univ : Finset (ZMod q × ZMod q)))
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    have hcard : (Finset.univ : Finset (ZMod q × ZMod q)).card = q ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod, ZMod.card, sq]
    rw [hcard] at h
    rw [h]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only [N]
    congr 1; ext p; simp [Prod.ext_iff]
  have hsumN2 : ∑ s : ZMod q × ZMod q, N s * N s =
      ((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧ ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card := by
    let E4 := (Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
      (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧ ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)
    have h := Finset.card_eq_sum_card_fiberwise
      (f := fun r : ZMod q × ZMod q × ZMod q × ZMod q => (r.1 + r.2.1, ξ r.1 + ξ r.2.1))
      (s := E4) (t := (Finset.univ : Finset (ZMod q × ZMod q)))
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    rw [h]
    refine Finset.sum_congr rfl fun s _ => ?_
    let Fs := (Finset.univ : Finset (ZMod q × ZMod q)).filter (fun p => p.1 + p.2 = s.1 ∧ ξ p.1 + ξ p.2 = s.2)
    change Fs.card * Fs.card = (E4.filter (fun r => (r.1 + r.2.1, ξ r.1 + ξ r.2.1) = s)).card
    rw [← Finset.card_product]
    refine Finset.card_bij (fun p _ => (p.1.1, p.1.2, p.2.1, p.2.2)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · exact h1.1.trans h2.1.symm
      · exact h1.2.trans h2.2.symm
      · exact Prod.ext h1.1 h1.2
    · intro p₁ _ p₂ _ heq
      rcases p₁ with ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩
      rcases p₂ with ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, rfl⟩
      rfl
    · intro r hr
      obtain ⟨hrE, hrs⟩ := Finset.mem_filter.mp hr
      have hrcond := (Finset.mem_filter.mp hrE).2
      have hs1 : r.1 + r.2.1 = s.1 := congrArg Prod.fst hrs
      have hs2 : ξ r.1 + ξ r.2.1 = s.2 := congrArg Prod.snd hrs
      refine ⟨((r.1, r.2.1), (r.2.2.1, r.2.2.2)), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1, hs2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrcond.1.symm.trans hs1, hrcond.2.symm.trans hs2⟩
  obtain ⟨s₀, _, hs₀max⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod q × ZMod q)) N
    ⟨(0, 0), Finset.mem_univ _⟩
  have hleN : ∑ s : ZMod q × ZMod q, N s * N s ≤ q ^ 2 * N s₀ := by
    calc ∑ s : ZMod q × ZMod q, N s * N s
        ≤ ∑ s : ZMod q × ZMod q, N s * N s₀ := Finset.sum_le_sum fun s hs => Nat.mul_le_mul_left _ (hs₀max s hs)
      _ = (∑ s : ZMod q × ZMod q, N s) * N s₀ := (Finset.sum_mul _ _ _).symm
      _ = q ^ 2 * N s₀ := by rw [hsumN]
  rw [hsumN2] at hleN
  have hleR : ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
      (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧ ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) ≤
      (q : ℝ) ^ 2 * (N s₀ : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).mpr hleN
    simpa [Nat.cast_mul, Nat.cast_pow] using this
  have hq2pos : (0 : ℝ) < (q : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hp.pos) 2
  refine ⟨s₀, ?_⟩
  have hmul : B * (q : ℝ) ^ 2 ≤ (N s₀ : ℝ) * (q : ℝ) ^ 2 := by linarith
  exact le_of_mul_le_mul_right hmul hq2pos

end W81P_Erdos142_variantslowerR1H2R3H1R2H1R1H1R3H3R1H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R3_H3_R1.H1 :=
  W81P_Erdos142_variantslowerR1H2R3H1R2H1R1H1R3H3R1H1.sol
