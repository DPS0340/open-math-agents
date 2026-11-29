import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R2
import Mathlib

/-!
Proof of `Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R2.H2.R2.H1`:
Every one of the 12 overlap pairs `(d, s)` in `{(2,1),(2,2),(2,4),(3,1),(3,2),(3,3),(4,1),(4,2),(4,4),(6,2),(6,3),(6,4)}`
forces a 4-term arithmetic progression inside `{x, x+s, x+2s, x+d, x+d+s, x+d+2s}`,
contradicting `(A : Set ℕ).IsAPOfLengthFree 4`.
-/

namespace OMA.Proof_Erdos142_Up83714_H1

open Finset
open scoped Classical

private lemma not_four_ap {A : Finset ℕ} (hfree : (A : Set ℕ).IsAPOfLengthFree 4)
    {a r : ℕ} (hr : 0 < r)
    (h0 : a ∈ A) (h1 : a + r ∈ A) (h2 : a + 2 * r ∈ A) (h3 : a + 3 * r ∈ A) : False := by
  let F : Finset ℕ := {a, a + r, a + 2 * r, a + 3 * r}
  have hF_sub : (F : Set ℕ) ⊆ (A : Set ℕ) := by
    intro y hy
    simp only [Finset.mem_coe, F, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> assumption
  have hF_card : F.card = 4 := by
    dsimp only [F]
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
  have hAP : (F : Set ℕ).IsAPOfLength 4 := by
    refine ⟨a, r, ?_, ?_⟩
    · rw [show ENat.card (F : Set ℕ) = (F : Set ℕ).encard from rfl,
        Set.encard_coe_eq_coe_finsetCard, hF_card]; rfl
    · ext y
      simp only [Finset.mem_coe, F, Finset.mem_insert, Finset.mem_singleton,
        Set.mem_ofPred_eq, smul_eq_mul]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, by decide, by omega⟩
        · exact ⟨1, by decide, by omega⟩
        · exact ⟨2, by decide, by omega⟩
        · exact ⟨3, by decide, by omega⟩
      · rintro ⟨i, hi, rfl⟩
        have hi4 : i < 4 := by exact_mod_cast hi
        interval_cases i <;> simp [Nat.mul_comm]
  have hle := hfree (F : Set ℕ) hF_sub hAP
  norm_num at hle

theorem solution_aux :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R2.H1 := by
  intro A hfree d s hds
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx ⟨hs1, hs2, hd0, hds1, hds2⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hds
  rcases hds with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- (2, 1): x, x+1, x+2, x+3
    exact not_four_ap hfree (a := x) (r := 1) (by decide) hx hs1 hs2 (by convert hds1 using 1; try omega)
  · -- (2, 2): x, x+2, x+4, x+6
    exact not_four_ap hfree (a := x) (r := 2) (by decide) hx hs1 hs2 (by convert hds2 using 1; try omega)
  · -- (2, 4): x, x+2, x+4, x+6
    exact not_four_ap hfree (a := x) (r := 2) (by decide) hx hd0 (by convert hs1 using 1; try omega) (by convert hds1 using 1; try omega)
  · -- (3, 1): x, x+1, x+2, x+3
    exact not_four_ap hfree (a := x) (r := 1) (by decide) hx hs1 hs2 (by convert hd0 using 1; try omega)
  · -- (3, 2): x+2, x+3, x+4, x+5
    exact not_four_ap hfree (a := x + 2) (r := 1) (by decide) hs1 (by convert hd0 using 1; try omega) (by convert hs2 using 1; try omega) (by convert hds1 using 1; try omega)
  · -- (3, 3): x, x+3, x+6, x+9
    exact not_four_ap hfree (a := x) (r := 3) (by decide) hx hs1 hs2 (by convert hds2 using 1; try omega)
  · -- (4, 1): x, x+2, x+4, x+6
    exact not_four_ap hfree (a := x) (r := 2) (by decide) hx (by convert hs2 using 1; try omega) (by convert hd0 using 1; try omega) (by convert hds2 using 1; try omega)
  · -- (4, 2): x, x+2, x+4, x+6
    exact not_four_ap hfree (a := x) (r := 2) (by decide) hx hs1 hs2 (by convert hds1 using 1; try omega)
  · -- (4, 4): x, x+4, x+8, x+12
    exact not_four_ap hfree (a := x) (r := 4) (by decide) hx hs1 hs2 (by convert hds2 using 1; try omega)
  · -- (6, 2): x, x+2, x+4, x+6
    exact not_four_ap hfree (a := x) (r := 2) (by decide) hx hs1 hs2 (by convert hd0 using 1; try omega)
  · -- (6, 3): x, x+3, x+6, x+9
    exact not_four_ap hfree (a := x) (r := 3) (by decide) hx hs1 hs2 (by convert hds1 using 1; try omega)
  · -- (6, 4): x+4, x+6, x+8, x+10
    exact not_four_ap hfree (a := x + 4) (r := 2) (by decide) hs1 (by convert hd0 using 1; try omega) (by convert hs2 using 1; try omega) (by convert hds1 using 1; try omega)

end OMA.Proof_Erdos142_Up83714_H1

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R2.H1 :=
  OMA.Proof_Erdos142_Up83714_H1.solution_aux
