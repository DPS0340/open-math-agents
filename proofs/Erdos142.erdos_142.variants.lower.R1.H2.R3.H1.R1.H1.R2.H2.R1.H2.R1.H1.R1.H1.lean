import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R1.H2.R1.H1.R1.H1

Credit: @DPS0340
-/

namespace W56P_Erdos142_variantslowerR1H2R3H1R1H1R2H2R1H2R1H1R1H1

private lemma bertrand_embed_icc (N : ℕ) (hN : 2 ≤ N) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N)
    (hfree : (A : Set ℕ).IsAPOfLengthFree 5) :
    ∃ p : ℕ, p.Prime ∧ 3 * N < p ∧ p ≤ 6 * N ∧
      (A.image (fun x : ℕ => (x : ZMod p))).card = A.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 5 →
        a + (i : ZMod p) * d ∈ A.image (fun x : ℕ => (x : ZMod p)) := by
  classical
  have hnoAP : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < 5 → a + i * d ∈ A := by
    rintro ⟨a, d, hdpos, hmem⟩
    let t : Set ℕ := {a + i • d | (i : ℕ) (_ : i < (5 : ℕ∞))}
    have htsub : t ⊆ (A : Set ℕ) := by
      rintro _ ⟨i, hi, rfl⟩
      have hi' : i < 5 := by exact_mod_cast hi
      simpa [smul_eq_mul] using hmem i hi'
    have htcard : ENat.card t = (5 : ℕ∞) := by
      let φ : Fin 5 → t := fun i => ⟨a + i.1 • d, ⟨i.1, by exact_mod_cast i.2, rfl⟩⟩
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
  obtain ⟨p, hp, h2N, hp4N⟩ := Nat.exists_prime_lt_and_le_two_mul (3 * N) (by omega)
  have hp4N' : p ≤ 6 * N := by omega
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
  have hxA : ∀ i < 5, x i ∈ A := by
    intro i hi
    obtain ⟨u, huA, huEq⟩ := Finset.mem_image.mp (hAP i hi)
    have hvu : x i = u := by
      dsimp only [x]
      rw [← huEq, hval_A u huA]
    rwa [hvu]
  have hxle : ∀ i < 5, x i ≤ N := fun i hi => (Finset.mem_Icc.mp (hA (hxA i hi))).2
  have hx_cast : ∀ i < 5, (x i : ZMod p) = a + (i : ZMod p) * d := fun _ _ => ZMod.natCast_zmod_val _
  have hmid : ∀ i, i + 2 < 5 → x i + x (i + 2) = 2 * x (i + 1) := by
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
    have hlin : ∀ i < 5, x i = x 0 + i * δ := by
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
    have hlin : ∀ i < 5, x i + i * δ = x 0 := by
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
    refine hnoAP ⟨x (5 - 1), δ, by omega, fun i hi => ?_⟩
    have h1 := hlin (5 - 1) (by omega)
    have h2 := hlin (5 - 1 - i) (by omega)
    have hmul : (5 - 1) * δ = (5 - 1 - i) * δ + i * δ := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have heq : x (5 - 1) + i * δ = x (5 - 1 - i) := by omega
    rw [heq]
    exact hxA (5 - 1 - i) (by omega)


private lemma r_subadd (m n : ℕ) : Erdos142.r 5 (m + n) ≤ Erdos142.r 5 m + Erdos142.r 5 n := by
  classical
  let M : ℕ → Set ℕ := fun L =>
    {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 L) (_ : (S : Set ℕ).IsAPOfLengthFree 5)}
  have hMne : ∀ L, (M L).Nonempty := fun L => by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
    intro t ht hap
    have hte : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    subst hte
    exact absurd hap (Set.not_isAPOfLength_empty (by norm_num))
  have hMbdd : ∀ L, BddAbove (M L) := fun L => by
    refine ⟨L, ?_⟩
    rintro c ⟨S, hS, _, rfl⟩
    exact (Finset.card_le_card hS).trans (by simp)
  obtain ⟨A, hAsub, hAfree, hAcard⟩ := Nat.sSup_mem (hMne (m + n)) (hMbdd (m + n))
  let A₁ : Finset ℕ := A.filter (fun x => x ≤ m)
  let A₂ : Finset ℕ := A.filter (fun x => m < x)
  let B₂ : Finset ℕ := A₂.image (fun x => x - m)
  have hsplit : A.card = A₁.card + A₂.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun x => x ≤ m) A)
    have hsdiff : A \ A₁ = A₂ := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_filter, A₁, A₂]
      constructor
      · rintro ⟨hx, hnot⟩; exact ⟨hx, by by_contra hle; exact hnot ⟨hx, by omega⟩⟩
      · rintro ⟨hx, hgt⟩; exact ⟨hx, fun h => by omega⟩
    rw [hsdiff] at h1; dsimp only [A₁] at h1 ⊢; omega
  have hB₂card : B₂.card = A₂.card := by
    refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
    have hx' : m < x := (Finset.mem_filter.mp hx).2
    have hy' : m < y := (Finset.mem_filter.mp hy).2
    omega
  have hA₁sub : A₁ ⊆ Finset.Icc 1 m := fun x hx =>
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hAsub (Finset.mem_filter.mp hx).1)).1, (Finset.mem_filter.mp hx).2⟩
  have hA₁free : (A₁ : Set ℕ).IsAPOfLengthFree 5 := fun t ht hap =>
    hAfree t (ht.trans (Finset.coe_subset.mpr (Finset.filter_subset _ A))) hap
  have hB₂sub : B₂ ⊆ Finset.Icc 1 n := by
    intro y hy
    obtain ⟨x, hx₂, rfl⟩ := Finset.mem_image.mp hy
    have hxI := Finset.mem_Icc.mp (hAsub (Finset.mem_filter.mp hx₂).1)
    have hxm : m < x := (Finset.mem_filter.mp hx₂).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hB₂free : (B₂ : Set ℕ).IsAPOfLengthFree 5 := by
    intro t ht ⟨a, d, hcard, hteq⟩
    let t' : Set ℕ := (· + m) '' t
    have ht'sub : t' ⊆ (A : Set ℕ) := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx₂, hxy⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (ht hy))
      have hxm : m < x := (Finset.mem_filter.mp hx₂).2
      have hxeq : x - m + m = x := by omega
      dsimp only
      rw [← hxy, hxeq]
      exact Finset.mem_coe.mpr (Finset.mem_filter.mp hx₂).1
    have ht'card : ENat.card t' = (5 : ℕ∞) := by
      have hinj : Function.Injective (fun y : ℕ => y + m) := fun x y h => by dsimp only at h; omega
      rw [← hcard]
      exact ENat.card_congr (Equiv.Set.image (fun y : ℕ => y + m) t hinj).symm
    have ht'eq : t' = {(a + m) + i • d | (i : ℕ) (_ : i < (5 : ℕ∞))} := by
      ext z; simp only [t', Set.mem_image, hteq, Set.mem_setOf_eq]
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, by simp [smul_eq_mul]; ring⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨a + i • d, ⟨i, hi, rfl⟩, by simp [smul_eq_mul]; ring⟩
    exact hAfree t' ht'sub ⟨a + m, d, ht'card, ht'eq⟩
  have hle1 : A₁.card ≤ Erdos142.r 5 m := le_csSup (hMbdd m) ⟨A₁, hA₁sub, hA₁free, rfl⟩
  have hle2 : B₂.card ≤ Erdos142.r 5 n := le_csSup (hMbdd n) ⟨B₂, hB₂sub, hB₂free, rfl⟩
  have hAeq : Erdos142.r 5 (m + n) = A.card := hAcard.symm
  omega

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1.H1 := by
  refine ⟨r_subadd, fun N hN => ?_⟩
  let M : Set ℕ := {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree 5)}
  have hMne : M.Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
    intro t ht hap
    have hte : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    subst hte
    exact absurd hap (Set.not_isAPOfLength_empty (by norm_num))
  have hMbdd : BddAbove M := by
    refine ⟨N, ?_⟩
    rintro c ⟨S, hS, _, rfl⟩
    exact (Finset.card_le_card hS).trans (by simp)
  obtain ⟨A, hAsub, hAfree, hAcard⟩ := Nat.sSup_mem hMne hMbdd
  obtain ⟨p, hp, hmult, h2mult, hcard, hno⟩ := bertrand_embed_icc N hN A hAsub hAfree
  exact ⟨p, hp, hmult, h2mult, A.image (fun x : ℕ => (x : ZMod p)), hcard.trans hAcard, hno⟩

end W56P_Erdos142_variantslowerR1H2R3H1R1H1R2H2R1H2R1H1R1H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1.H1 :=
  W56P_Erdos142_variantslowerR1H2R3H1R1H1R2H2R1H2R1H1R1H1.sol
