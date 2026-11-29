import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R2.H2.R3.H1

Credit: @DPS0340
-/

namespace W14P_R2H1R1H1R1H1R2H2R3H1

open EuclideanGeometry
open scoped Classical

private lemma peel_bipartite (S : Finset ℝ²) (ρ₀ : ℝ) (hρ₀ : 0 < ρ₀) (T₀ : Finset (S × S × S)) :
    ∀ k : ℕ, ∀ (A C : Finset S) (T : Finset (S × S × S)),
      A.card + C.card = k →
      T ⊆ T₀ →
      (∀ e ∈ T, e.1 ∈ A ∧ e.2.2 ∈ C) →
      (T₀.card : ℝ) - (T.card : ℝ) ≤
        (ρ₀ / 8) * (S.card : ℝ) * (((S.card - A.card : ℕ) : ℝ) + ((S.card - C.card : ℕ) : ℝ)) →
      ∃ T₁ ⊆ T₀,
        (T₀.card : ℝ) - (T₁.card : ℝ) ≤ (ρ₀ / 4) * (S.card : ℝ) ^ 2 ∧
        (∀ e ∈ T₁, (ρ₀ / 8) * (S.card : ℝ) ≤ ((T₁.filter (fun e' => e'.1 = e.1)).card : ℝ) ∧
          (ρ₀ / 8) * (S.card : ℝ) ≤ ((T₁.filter (fun e' => e'.2.2 = e.2.2)).card : ℝ)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A C T hk hTT₀ hAC hinv
    have hA_le : A.card ≤ S.card := by
      simpa [Fintype.card_coe] using Finset.card_le_univ A
    have hC_le : C.card ≤ S.card := by
      simpa [Fintype.card_coe] using Finset.card_le_univ C
    by_cases hgood : ∀ e ∈ T,
        (ρ₀ / 8) * (S.card : ℝ) ≤ ((T.filter (fun e' => e'.1 = e.1)).card : ℝ) ∧
        (ρ₀ / 8) * (S.card : ℝ) ≤ ((T.filter (fun e' => e'.2.2 = e.2.2)).card : ℝ)
    · refine ⟨T, hTT₀, ?_, hgood⟩
      have h1 : ((S.card - A.card : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Nat.sub_le S.card A.card
      have h2 : ((S.card - C.card : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Nat.sub_le S.card C.card
      have hcoef : 0 ≤ (ρ₀ / 8) * (S.card : ℝ) := by positivity
      calc (T₀.card : ℝ) - (T.card : ℝ)
          ≤ (ρ₀ / 8) * (S.card : ℝ) * (((S.card - A.card : ℕ) : ℝ) + ((S.card - C.card : ℕ) : ℝ)) := hinv
        _ ≤ (ρ₀ / 8) * (S.card : ℝ) * ((S.card : ℝ) + (S.card : ℝ)) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) hcoef
        _ = (ρ₀ / 4) * (S.card : ℝ) ^ 2 := by ring
    · push_neg at hgood
      obtain ⟨e₀, he₀T, hbad⟩ := hgood
      by_cases hbad1 : ((T.filter (fun e' => e'.1 = e₀.1)).card : ℝ) < (ρ₀ / 8) * (S.card : ℝ)
      · let A' := A.erase e₀.1
        let T' := T.filter (fun e' => e'.1 ≠ e₀.1)
        have hvA : e₀.1 ∈ A := (hAC e₀ he₀T).1
        have hA'_card : A'.card = A.card - 1 := Finset.card_erase_of_mem hvA
        have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨e₀.1, hvA⟩
        have hk' : A'.card + C.card < k := by omega
        have hsplit : T'.card + (T.filter (fun e' => e'.1 = e₀.1)).card = T.card := by
          have hd : Disjoint T' (T.filter (fun e' => e'.1 = e₀.1)) := by
            rw [Finset.disjoint_left]; intro e h1 h2
            exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          have hu : T' ∪ T.filter (fun e' => e'.1 = e₀.1) = T := by
            ext e; simp only [T', Finset.mem_union, Finset.mem_filter]; tauto
          rw [← Finset.card_union_of_disjoint hd, hu]
        have hdiffA : ((S.card - A'.card : ℕ) : ℝ) = ((S.card - A.card : ℕ) : ℝ) + 1 := by
          have : S.card - A'.card = (S.card - A.card) + 1 := by omega
          rw [this]; push_cast; ring
        have hinv' : (T₀.card : ℝ) - (T'.card : ℝ) ≤
            (ρ₀ / 8) * (S.card : ℝ) * (((S.card - A'.card : ℕ) : ℝ) + ((S.card - C.card : ℕ) : ℝ)) := by
          have hTcast : (T.card : ℝ) = (T'.card : ℝ) + ((T.filter (fun e' => e'.1 = e₀.1)).card : ℝ) := by
            exact_mod_cast hsplit.symm
          rw [hdiffA]; linarith
        exact ih (A'.card + C.card) hk' A' C T' rfl ((Finset.filter_subset _ _).trans hTT₀)
          (fun e he => by
            obtain ⟨heT, hne⟩ := Finset.mem_filter.mp he
            exact ⟨Finset.mem_erase.mpr ⟨hne, (hAC e heT).1⟩, (hAC e heT).2⟩) hinv'
      · push_neg at hbad1
        have hbad2 : ((T.filter (fun e' => e'.2.2 = e₀.2.2)).card : ℝ) < (ρ₀ / 8) * (S.card : ℝ) := hbad hbad1
        let C' := C.erase e₀.2.2
        let T' := T.filter (fun e' => e'.2.2 ≠ e₀.2.2)
        have hwC : e₀.2.2 ∈ C := (hAC e₀ he₀T).2
        have hC'_card : C'.card = C.card - 1 := Finset.card_erase_of_mem hwC
        have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr ⟨e₀.2.2, hwC⟩
        have hk' : A.card + C'.card < k := by omega
        have hsplit : T'.card + (T.filter (fun e' => e'.2.2 = e₀.2.2)).card = T.card := by
          have hd : Disjoint T' (T.filter (fun e' => e'.2.2 = e₀.2.2)) := by
            rw [Finset.disjoint_left]; intro e h1 h2
            exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          have hu : T' ∪ T.filter (fun e' => e'.2.2 = e₀.2.2) = T := by
            ext e; simp only [T', Finset.mem_union, Finset.mem_filter]; tauto
          rw [← Finset.card_union_of_disjoint hd, hu]
        have hdiffC : ((S.card - C'.card : ℕ) : ℝ) = ((S.card - C.card : ℕ) : ℝ) + 1 := by
          have : S.card - C'.card = (S.card - C.card) + 1 := by omega
          rw [this]; push_cast; ring
        have hinv' : (T₀.card : ℝ) - (T'.card : ℝ) ≤
            (ρ₀ / 8) * (S.card : ℝ) * (((S.card - A.card : ℕ) : ℝ) + ((S.card - C'.card : ℕ) : ℝ)) := by
          have hTcast : (T.card : ℝ) = (T'.card : ℝ) + ((T.filter (fun e' => e'.2.2 = e₀.2.2)).card : ℝ) := by
            exact_mod_cast hsplit.symm
          rw [hdiffC]; linarith
        exact ih (A.card + C'.card) hk' A C' T' rfl ((Finset.filter_subset _ _).trans hTT₀)
          (fun e he => by
            obtain ⟨heT, hne⟩ := Finset.mem_filter.mp he
            exact ⟨(hAC e heT).1, Finset.mem_erase.mpr ⟨hne, (hAC e heT).2⟩⟩) hinv'

theorem sol : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3.H1 := by
  intro S T₀ a ρ₀ hρ₀ hcard
  let Tp := T₀.filter (fun e => 0 < (a e : ℝ))
  let Tn := T₀.filter (fun e => (a e : ℝ) < 0)
  have hunion : T₀ ⊆ Tp ∪ Tn := by
    intro e he
    rw [Finset.mem_union]
    rcases lt_or_gt_of_ne (a e).ne_zero with hlt | hgt
    · right; exact Finset.mem_filter.mpr ⟨he, hlt⟩
    · left; exact Finset.mem_filter.mpr ⟨he, hgt⟩
  have hsum : (T₀.card : ℝ) ≤ (Tp.card : ℝ) + (Tn.card : ℝ) := by
    have hle : T₀.card ≤ Tp.card + Tn.card :=
      (Finset.card_le_card hunion).trans (Finset.card_union_le Tp Tn)
    exact_mod_cast hle
  have hpick : ∃ Ts ⊆ T₀, (ρ₀ / 2) * (S.card : ℝ) ^ 2 ≤ (Ts.card : ℝ) ∧
      ((∀ e ∈ Ts, 0 < (a e : ℝ)) ∨ (∀ e ∈ Ts, (a e : ℝ) < 0)) := by
    by_cases hpn : (Tn.card : ℝ) ≤ (Tp.card : ℝ)
    · exact ⟨Tp, Finset.filter_subset _ _, by linarith, Or.inl fun e he => (Finset.mem_filter.mp he).2⟩
    · exact ⟨Tn, Finset.filter_subset _ _, by linarith, Or.inr fun e he => (Finset.mem_filter.mp he).2⟩
  obtain ⟨Ts, hTs_sub, hTs_card, hTs_sign⟩ := hpick
  have hinv0 : (Ts.card : ℝ) - (Ts.card : ℝ) ≤
      (ρ₀ / 8) * (S.card : ℝ) * (((S.card - (Finset.univ : Finset S).card : ℕ) : ℝ) +
        ((S.card - (Finset.univ : Finset S).card : ℕ) : ℝ)) := by
    simp [Fintype.card_coe]
  obtain ⟨T₁, hT₁_sub, hloss, hdeg⟩ :=
    peel_bipartite S ρ₀ hρ₀ Ts ((Finset.univ : Finset S).card + (Finset.univ : Finset S).card)
      Finset.univ Finset.univ Ts rfl (Finset.Subset.refl Ts)
      (fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩) hinv0
  refine ⟨T₁, hT₁_sub.trans hTs_sub, by linarith, ?_, hdeg⟩
  rcases hTs_sign with hpos | hneg
  · exact Or.inl fun e he => hpos e (hT₁_sub he)
  · exact Or.inr fun e he => hneg e (hT₁_sub he)

end W14P_R2H1R1H1R1H1R2H2R3H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3.H1 :=
  W14P_R2H1R1H1R1H1R2H2R3H1.sol
