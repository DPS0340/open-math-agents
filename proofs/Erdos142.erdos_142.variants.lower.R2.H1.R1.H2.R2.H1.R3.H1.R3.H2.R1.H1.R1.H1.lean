import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1_H1_R1
import Mathlib

namespace OMA.Batch23_R3

private theorem card_le_maxCard {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ Set.IsAPOfLengthFree.maxCard k N := by
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, _, rfl⟩
    exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 N)
  · exact ⟨S, hS, hfree, rfl⟩

private theorem exists_maxCard_finset (k M : ℕ) (hk : 1 ≤ k) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 M ∧ (A : Set ℕ).IsAPOfLengthFree k ∧
      A.card = Set.IsAPOfLengthFree.maxCard k M := by
  let T : Set ℕ := {x | ∃ S : Finset ℕ, ∃ (_ : S ⊆ Finset.Icc 1 M) (_ : (S : Set ℕ).IsAPOfLengthFree k), S.card = x}
  have hne : T.Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, Finset.card_empty⟩
    intro t ht hap
    obtain ⟨a, d, hc, hteq⟩ := hap
    have h0k : ((0 : ℕ) : ℕ∞) < (k : ℕ∞) := Nat.cast_lt.mpr (by omega)
    have hmem : a ∈ t := by rw [hteq]; exact ⟨0, h0k, by simp⟩
    have := ht hmem
    simp at this
  have hbdd : BddAbove T := by
    refine ⟨M, ?_⟩
    rintro _ ⟨U, hU, _, rfl⟩
    exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 M)
  obtain ⟨A, hA1, hA2, hA3⟩ := Nat.sSup_mem hne hbdd
  exact ⟨A, hA1, hA2, hA3⟩

end OMA.Batch23_R3

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1_H1_R1.H1 := by
  intro M
  change 2 * Set.IsAPOfLengthFree.maxCard 3 M ≤ Set.IsAPOfLengthFree.maxCard 3 (3 * M)
  obtain ⟨A, hAM, hAfree, hAcard⟩ := OMA.Batch23_R3.exists_maxCard_finset 3 M (by norm_num)
  let A2 := A.image (fun x => x + 2 * M)
  let B := A ∪ A2
  have hBM : B ⊆ Finset.Icc 1 (3 * M) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxA | hx2
    · have h1 := Finset.mem_Icc.mp (hAM hxA)
      exact Finset.mem_Icc.mpr ⟨h1.1, by omega⟩
    · obtain ⟨y, hyA, rfl⟩ := Finset.mem_image.mp hx2
      have h1 := Finset.mem_Icc.mp (hAM hyA)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hdisj : Disjoint A A2 := by
    rw [Finset.disjoint_left]
    intro x hxA hx2
    have h1 := Finset.mem_Icc.mp (hAM hxA)
    obtain ⟨y, hyA, hyx⟩ := Finset.mem_image.mp hx2
    have h2 := Finset.mem_Icc.mp (hAM hyA)
    omega
  have hBcard : B.card = 2 * A.card := by
    rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective A (fun _ _ h => by omega)]
    omega
  have hBfree : (B : Set ℕ).IsAPOfLengthFree 3 := by
    intro t ht hap
    obtain ⟨a, d, hc, hteq⟩ := hap
    have hmem : ∀ i : ℕ, i < 3 → a + i * d ∈ t := fun i hi => by
      rw [hteq]
      exact ⟨i, Nat.cast_lt.mpr hi, by simp [smul_eq_mul]⟩
    have hd_pos : 0 < d := by
      by_contra hd0
      have hdz : d = 0 := by omega
      have hsub : t ⊆ {a} := by
        intro x hx
        rw [hteq] at hx
        obtain ⟨i, _, rfl⟩ := hx
        simp [hdz]
      have hle : t.encard ≤ ({a} : Set ℕ).encard := Set.encard_le_encard hsub
      rw [← ENat.card_coe_set_eq, hc, Set.encard_singleton] at hle
      norm_num at hle
    have hx0 : a ∈ B := Finset.mem_coe.mp (ht (by simpa using hmem 0 (by omega)))
    have hx1 : a + d ∈ B := Finset.mem_coe.mp (ht (by simpa using hmem 1 (by omega)))
    have hx2 : a + 2 * d ∈ B := Finset.mem_coe.mp (ht (by simpa using hmem 2 (by omega)))
    have hbounds : ∀ x ∈ B, (x ∈ A ∧ 1 ≤ x ∧ x ≤ M) ∨ (x ∈ A2 ∧ 2 * M + 1 ≤ x ∧ x ≤ 3 * M) := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxA | hx2'
      · have h1 := Finset.mem_Icc.mp (hAM hxA); exact Or.inl ⟨hxA, h1.1, h1.2⟩
      · obtain ⟨y, hyA, rfl⟩ := Finset.mem_image.mp hx2'
        have h1 := Finset.mem_Icc.mp (hAM hyA)
        exact Or.inr ⟨Finset.mem_image.mpr ⟨y, hyA, rfl⟩, by omega, by omega⟩
    rcases hbounds a hx0 with ⟨h0A, h0l, h0u⟩ | ⟨h0A2, h0l, h0u⟩ <;>
    rcases hbounds (a + 2 * d) hx2 with ⟨h2A, h2l, h2u⟩ | ⟨h2A2, h2l, h2u⟩
    · have h1A : a + d ∈ A := by
        rcases hbounds (a + d) hx1 with ⟨h, _, _⟩ | ⟨_, hl, _⟩
        · exact h
        · omega
      have htA : t ⊆ (A : Set ℕ) := by
        intro x hx
        rw [hteq] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        have hi' : i < 3 := Nat.cast_lt.mp hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simpa
      exact hAfree t htA ⟨a, d, hc, hteq⟩
    · rcases hbounds (a + d) hx1 with ⟨_, _, hu⟩ | ⟨_, hl, _⟩ <;> omega
    · omega
    · have h1A2 : a + d ∈ A2 := by
        rcases hbounds (a + d) hx1 with ⟨_, _, hu⟩ | ⟨h, _, _⟩
        · omega
        · exact h
      obtain ⟨y0, hy0, hy0eq⟩ := Finset.mem_image.mp h0A2
      obtain ⟨y1, hy1, hy1eq⟩ := Finset.mem_image.mp h1A2
      obtain ⟨y2, hy2, hy2eq⟩ := Finset.mem_image.mp h2A2
      let t' : Set ℕ := {x | ∃ (n : ℕ), ∃ (_ : (n : ℕ∞) < (3 : ℕ∞)), y0 + n • d = x}
      have ht'A : t' ⊆ (A : Set ℕ) := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := hx
        have hi' : i < 3 := Nat.cast_lt.mp hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · simpa using hy0
        · have : y0 + d = y1 := by omega
          simpa [this] using hy1
        · have : y0 + 2 * d = y2 := by omega
          simpa [smul_eq_mul, this] using hy2
      have hcard' : ENat.card t' = 3 := by
        have hinj : Function.Injective (fun x : ℕ => x + 2 * M) := fun _ _ h => by
          dsimp only at h; omega
        have himg : (fun x : ℕ => x + 2 * M) '' t' = t := by
          rw [hteq]
          ext x
          constructor
          · rintro ⟨u, ⟨i, hi, rfl⟩, rfl⟩
            exact ⟨i, hi, by simp [smul_eq_mul]; omega⟩
          · rintro ⟨i, hi, rfl⟩
            exact ⟨y0 + i • d, ⟨i, hi, rfl⟩, by simp [smul_eq_mul]; omega⟩
        rw [ENat.card_coe_set_eq] at hc ⊢
        rw [← himg, hinj.encard_image] at hc
        exact hc
      exact hAfree t' ht'A ⟨y0, d, hcard', rfl⟩
  calc 2 * Set.IsAPOfLengthFree.maxCard 3 M = 2 * A.card := by rw [hAcard]
    _ = B.card := hBcard.symm
    _ ≤ Set.IsAPOfLengthFree.maxCard 3 (3 * M) := OMA.Batch23_R3.card_le_maxCard hBM hBfree
