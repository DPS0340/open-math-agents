import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R3
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R1.H2.R3.H1

Credit: @DPS0340
-/

namespace W55P_Erdos142_variantslowerR2H1R1H2R2H1R3H1R1H2R3H1

private lemma free3_of_noAP {S : Finset ℕ}
    (hnoAP : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 3, a + i * d ∈ S) :
    (S : Set ℕ).IsAPOfLengthFree 3 := by
  intro t htsub ⟨a, d, htcard, hteq⟩
  by_cases hd0 : d = 0
  · exfalso
    have ht1 : t = {a} := by
      rw [hteq]
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, hd0, smul_zero, add_zero]
      exact ⟨fun ⟨_, _, hx⟩ => hx.symm, fun hx => ⟨0, by norm_num, hx.symm⟩⟩
    rw [ht1, ENat.card_eq_coe_fintype_card] at htcard
    simp at htcard
  · exfalso
    apply hnoAP
    refine ⟨a, d, Nat.pos_of_ne_zero hd0, fun i hi => ?_⟩
    have hmem : a + i • d ∈ t := by
      rw [hteq]
      exact ⟨i, by exact_mod_cast hi, rfl⟩
    simpa [smul_eq_mul] using htsub hmem

private lemma noAP3_of_free {S : Finset ℕ}
    (hfree : (S : Set ℕ).IsAPOfLengthFree 3) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 3, a + i * d ∈ S := by
  rintro ⟨a, d, hdpos, hmem⟩
  let t : Set ℕ := {a + i • d | (i : ℕ) (_ : i < (3 : ℕ∞))}
  have htsub : t ⊆ (S : Set ℕ) := by
    rintro _ ⟨i, hi, rfl⟩
    have hi' : i < 3 := by exact_mod_cast hi
    simpa [smul_eq_mul] using hmem i hi'
  have htcard : ENat.card t = (3 : ℕ∞) := by
    let φ : Fin 3 → t := fun i => ⟨a + i.1 • d, ⟨i.1, by exact_mod_cast i.2, rfl⟩⟩
    have hinj : Function.Injective φ := by
      intro i j hij
      have heq : a + i.1 * d = a + j.1 * d := by
        have := congrArg Subtype.val hij
        simpa [φ, smul_eq_mul] using this
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hdpos (Nat.add_left_cancel heq))
    have hsurj : Function.Surjective φ := by
      rintro ⟨y, ⟨i, hi, rfl⟩⟩
      exact ⟨⟨i, by exact_mod_cast hi⟩, rfl⟩
    rw [← ENat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩), ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    norm_cast
  have hle1 := hfree t htsub ⟨a, d, htcard, rfl⟩
  norm_num at hle1

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R3.H1 := by
  classical
  intro n m b c t hb hn tag separates B covers free
  let enc := Fintype.equivFinOfCardEq (α := Fin c × Fin t) (by simp : Fintype.card (Fin c × Fin t) = c * t)
  let cell (z : Fin c × Fin t) := (Finset.Icc 1 n).filter (fun x =>
    tag ((x - 1) % b) = z.1 ∧ (x - 1) / b + 1 ∈ B z.2)
  refine ⟨fun j => cell (enc.symm j), ?_, ?_⟩
  · intro x hx
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hx
    have sm : (x - 1) / b < m := (Nat.div_lt_iff_lt_mul hb).mpr (by rw [Nat.mul_comm]; omega)
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp (covers (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 _, sm⟩ :
      (x - 1) / b + 1 ∈ Finset.Icc 1 m))
    let z : Fin c × Fin t := ⟨tag ((x - 1) % b), i⟩
    exact Finset.mem_biUnion.mpr ⟨enc z, Finset.mem_univ _, by
      simpa only [Equiv.symm_apply_apply] using (Finset.mem_filter.mpr ⟨hx, rfl, hxi⟩ : x ∈ cell z)⟩
  · intro j
    let z := enc.symm j
    refine ⟨Finset.filter_subset _ _, ?_⟩
    apply free3_of_noAP
    rintro ⟨a, d, hd, hm⟩
    have mem (i : ℕ) (hi : i < 3) := Finset.mem_filter.mp (show a + i * d ∈ cell z from hm i hi)
    have amin : 1 ≤ a := by simpa using (Finset.mem_Icc.mp (mem 0 (by decide)).1).1
    have split (i : ℕ) : a + i * d - 1 = (a - 1) + i * d := by omega
    have tags (i : ℕ) (hi : i < 3) : tag (((a - 1) + i * d) % b) = z.1 := split i ▸ (mem i hi).2.1
    have ta : tag ((a - 1) % b) = z.1 := by simpa using tags 0 (by decide)
    have tb : tag (((a - 1) + d) % b) = z.1 := by simpa using tags 1 (by decide)
    obtain ⟨u, hu⟩ := separates (a - 1) d (ta.trans tb.symm) (tb.trans (tags 2 (by decide)).symm)
    have upos : 0 < u := by by_contra! h; simp [Nat.le_zero.mp h] at hu; omega
    apply noAP3_of_free (free z.2)
    refine ⟨(a - 1) / b + 1, u, upos, ?_⟩
    intro i hi
    have hm' := (mem i hi).2.2
    rw [split, hu, show i * (b * u) = b * (i * u) by ac_rfl, Nat.add_mul_div_left _ _ hb] at hm'
    change (a - 1) / b + 1 + i * u ∈ B z.2
    rw [Nat.add_right_comm]
    exact hm'

end W55P_Erdos142_variantslowerR2H1R1H2R2H1R3H1R1H2R3H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R3.H1 :=
  W55P_Erdos142_variantslowerR2H1R1H2R2H1R3H1R1H2R3H1.sol
