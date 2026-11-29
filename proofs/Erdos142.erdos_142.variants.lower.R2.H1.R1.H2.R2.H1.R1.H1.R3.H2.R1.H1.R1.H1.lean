import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R3_H2_R1_H1_R1
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R1.H1.R3.H2.R1.H1.R1.H1

Credit: @DPS0340
-/

namespace W77P_Erdos142_variantslowerR2H1R1H2R2H1R1H1R3H2R1H1R1H1

open scoped BigOperators

private lemma bertrand_embed_icc (N : ℕ) (hN : 2 ≤ N) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N)
    (hfree : (A : Set ℕ).IsAPOfLengthFree 4) :
    ∃ p : ℕ, p.Prime ∧ 2 * N < p ∧ p ≤ 4 * N ∧
      (A.image (fun x : ℕ => (x : ZMod p))).card = A.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 →
        a + (i : ZMod p) * d ∈ A.image (fun x : ℕ => (x : ZMod p)) := by
  classical
  have hnoAP : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < 4 → a + i * d ∈ A := by
    rintro ⟨a, d, hdpos, hmem⟩
    let t : Set ℕ := {a + i • d | (i : ℕ) (_ : i < (4 : ℕ∞))}
    have htsub : t ⊆ (A : Set ℕ) := by
      rintro _ ⟨i, hi, rfl⟩
      have hi' : i < 4 := by exact_mod_cast hi
      simpa [smul_eq_mul] using hmem i hi'
    have htcard : ENat.card t = (4 : ℕ∞) := by
      let φ : Fin 4 → t := fun i => ⟨a + i.1 • d, ⟨i.1, by exact_mod_cast i.2, rfl⟩⟩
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
  obtain ⟨p, hp, h2N, hp4N⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have hp4N' : p ≤ 4 * N := by omega
  have : NeZero p := ⟨hp.ne_zero⟩
  let E : Finset (ZMod p) := A.image (fun x : ℕ => (x : ZMod p))
  have hval_A : ∀ x ∈ A, ((x : ZMod p)).val = x := by
    intro x hx
    have hxN : x ≤ N := (Finset.mem_Icc.mp (hA hx)).2
    exact ZMod.val_natCast_of_lt (by omega)
  have hcard : E.card = A.card := by
    refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
    have := congrArg ZMod.val hxy
    rwa [hval_A x hx, hval_A y hy] at this
  refine ⟨p, hp, h2N, hp4N', hcard, ?_⟩
  rintro ⟨a, d, hd0, hAP⟩
  let x : ℕ → ℕ := fun i => (a + (i : ZMod p) * d).val
  have hxA : ∀ i < 4, x i ∈ A := by
    intro i hi
    obtain ⟨u, huA, huEq⟩ := Finset.mem_image.mp (hAP i hi)
    have hvu : x i = u := by
      dsimp only [x]
      rw [← huEq, hval_A u huA]
    rwa [hvu]
  have hxle : ∀ i < 4, x i ≤ N := fun i hi => (Finset.mem_Icc.mp (hA (hxA i hi))).2
  have hx_cast : ∀ i < 4, (x i : ZMod p) = a + (i : ZMod p) * d := fun _ _ => ZMod.natCast_zmod_val _
  have hmid : ∀ i, i + 2 < 4 → x i + x (i + 2) = 2 * x (i + 1) := by
    intro i hi
    have h1 : ((x i + x (i + 2) : ℕ) : ZMod p) = ((2 * x (i + 1) : ℕ) : ZMod p) := by
      push_cast
      rw [hx_cast i (by omega), hx_cast (i + 1) (by omega), hx_cast (i + 2) (by omega)]
      push_cast
      ring
    have h2 := congrArg ZMod.val h1
    have hlt1 : x i + x (i + 2) < p := by have := hxle i (by omega); have := hxle (i + 2) hi; omega
    have hlt2 : 2 * x (i + 1) < p := by have := hxle (i + 1) (by omega); omega
    rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at h2
  have hx01 : x 0 ≠ x 1 := by
    intro h
    have h0 := hx_cast 0 (by omega)
    have h1 := hx_cast 1 (by omega)
    rw [h] at h0
    have hd_eq : a + (0 : ℕ) * d = a + (1 : ℕ) * d := h0.symm.trans h1
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at hd_eq
    have : d = 0 := by linear_combination -hd_eq
    exact hd0 this
  rcases Nat.lt_or_gt_of_ne hx01 with hlt | hgt
  · let δ := x 1 - x 0
    have hlin : ∀ i < 4, x i = x 0 + i * δ := by
      intro i
      induction i using Nat.strong_induction_on with
      | h i ih =>
        intro hi
        match i with
        | 0 => simp
        | 1 => omega
        | j + 2 =>
          have hm := hmid j hi
          have hj := ih j (by omega) (by omega)
          have hj1 := ih (j + 1) (by omega) (by omega)
          have : (j + 2) * δ = (j + 1) * δ + δ := by ring
          have : (j + 1) * δ = j * δ + δ := by ring
          omega
    exact hnoAP ⟨x 0, δ, by omega, fun i hi => hlin i hi ▸ hxA i hi⟩
  · let δ := x 0 - x 1
    have hlin : ∀ i < 4, x i + i * δ = x 0 := by
      intro i
      induction i using Nat.strong_induction_on with
      | h i ih =>
        intro hi
        match i with
        | 0 => simp
        | 1 => omega
        | j + 2 =>
          have hm := hmid j hi
          have hj := ih j (by omega) (by omega)
          have hj1 := ih (j + 1) (by omega) (by omega)
          have : (j + 2) * δ = (j + 1) * δ + δ := by ring
          have : (j + 1) * δ = j * δ + δ := by ring
          omega
    refine hnoAP ⟨x (4 - 1), δ, by omega, fun i hi => ?_⟩
    have h1 := hlin (4 - 1) (by omega)
    have h2 := hlin (4 - 1 - i) (by omega)
    have hmul : (4 - 1) * δ = (4 - 1 - i) * δ + i * δ := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have heq : x (4 - 1) + i * δ = x (4 - 1 - i) := by omega
    rw [heq]
    exact hxA (4 - 1 - i) (by omega)

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R3_H2_R1_H1_R1.H1 := by
  classical
  intro N hN S hS hfree
  refine ⟨?_, bertrand_embed_icc N hN S hS hfree⟩
  have hnoAP : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < 4 → a + i * d ∈ S := by
    rintro ⟨a, d, hdpos, hmem⟩
    let t : Set ℕ := {a + i • d | (i : ℕ) (_ : i < (4 : ℕ∞))}
    have htsub : t ⊆ (S : Set ℕ) := by
      rintro _ ⟨i, hi, rfl⟩
      have hi' : i < 4 := by exact_mod_cast hi
      simpa [smul_eq_mul] using hmem i hi'
    have htcard : ENat.card t = (4 : ℕ∞) := by
      let φ : Fin 4 → t := fun i => ⟨a + i.1 • d, ⟨i.1, by exact_mod_cast i.2, rfl⟩⟩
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
  let B := (N + 3) / 4
  have hmaps : (S : Set ℕ).MapsTo (fun x => (x - 1) / 4) (Finset.range B) := by
    intro x hx
    have hxI := Finset.mem_Icc.mp (hS hx)
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp only [B]; omega))
  have hcard_eq : S.card = ∑ m ∈ Finset.range B, (S.filter (fun x => (x - 1) / 4 = m)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hblock : ∀ m ∈ Finset.range B, (S.filter (fun x => (x - 1) / 4 = m)).card ≤ 3 := by
    intro m _
    let F := S.filter (fun x => (x - 1) / 4 = m)
    let I := Finset.Icc (4 * m + 1) (4 * m + 4)
    have hFI : F ⊆ I := by
      intro x hx
      have hxS := (Finset.mem_filter.mp hx).1
      have hxm := (Finset.mem_filter.mp hx).2
      have hxI := Finset.mem_Icc.mp (hS hxS)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hne : F ≠ I := by
      intro heq
      apply hnoAP
      refine ⟨4 * m + 1, 1, by omega, fun i hi => ?_⟩
      have hmem : 4 * m + 1 + i * 1 ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [← heq] at hmem
      exact (Finset.mem_filter.mp hmem).1
    have hlt : F.card < I.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hFI, hne⟩)
    have hIcard : I.card = 4 := by dsimp only [I]; rw [Nat.card_Icc]; omega
    dsimp only [F] at hlt
    omega
  have hsum_le : S.card ≤ 3 * B := by
    rw [hcard_eq]
    calc ∑ m ∈ Finset.range B, (S.filter (fun x => (x - 1) / 4 = m)).card
        ≤ ∑ _m ∈ Finset.range B, 3 := Finset.sum_le_sum hblock
      _ = 3 * B := by simp [mul_comm]
  dsimp only [B] at hsum_le
  omega

end W77P_Erdos142_variantslowerR2H1R1H2R2H1R1H1R3H2R1H1R1H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R3_H2_R1_H1_R1.H1 :=
  W77P_Erdos142_variantslowerR2H1R1H2R2H1R1H1R3H2R1H1R1H1.sol
