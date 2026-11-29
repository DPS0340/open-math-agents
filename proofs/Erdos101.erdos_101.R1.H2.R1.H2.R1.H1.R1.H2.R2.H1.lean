import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1_H2_R2
import Mathlib

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1_H2_R2.H1 := by
  intro S T hinj
  have hproj_inj : (T : Set (S × S × S)).InjOn (fun t => (t.1, t.2.1)) := by
    intro a ha b hb hab
    dsimp only at hab
    obtain ⟨h1, h2⟩ := Prod.mk.inj hab
    exact hinj ha hb (by simp only [h1, h2])
  have hle : T.card ≤ (Finset.univ : Finset (S × S)).card := by
    exact Finset.card_le_card_of_injOn (fun t => (t.1, t.2.1)) (fun _ _ => Finset.mem_univ _) hproj_inj
  simpa [sq, Fintype.card_coe] using hle
