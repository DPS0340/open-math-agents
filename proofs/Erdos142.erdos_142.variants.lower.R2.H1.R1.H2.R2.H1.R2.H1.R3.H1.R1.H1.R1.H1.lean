import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3_H1_R1_H1_R1
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H1.R3.H1.R1.H1.R1.H1

Credit: @DPS0340
-/

namespace W81P_Erdos142_variantslowerR2H1R1H2R2H1R2H1R3H1R1H1R1H1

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


private lemma cs_nat_sq {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) ^ 2 ≤ s.card * ∑ x ∈ s, f x ^ 2 := by
  have h0 : (0 : ℝ) ≤ ∑ x ∈ s, ∑ y ∈ s, ((f x : ℝ) - (f y : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ x ∈ s, ∑ y ∈ s, ((f x : ℝ) - (f y : ℝ)) ^ 2 =
      2 * (s.card : ℝ) * (∑ x ∈ s, (f x : ℝ) ^ 2) - 2 * (∑ x ∈ s, (f x : ℝ)) ^ 2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ x ∈ s, ∑ y ∈ s, 2 * (f x : ℝ) * (f y : ℝ) = 2 * (∑ x ∈ s, (f x : ℝ)) ^ 2 := by
      calc ∑ x ∈ s, ∑ y ∈ s, 2 * (f x : ℝ) * (f y : ℝ)
          = ∑ x ∈ s, (2 * (f x : ℝ)) * ∑ y ∈ s, (f y : ℝ) := Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
        _ = (∑ x ∈ s, 2 * (f x : ℝ)) * ∑ y ∈ s, (f y : ℝ) := (Finset.sum_mul _ _ _).symm
        _ = (2 * ∑ x ∈ s, (f x : ℝ)) * ∑ y ∈ s, (f y : ℝ) := by rw [← Finset.mul_sum]
        _ = 2 * (∑ x ∈ s, (f x : ℝ)) ^ 2 := by ring
    rw [h2]; simp_rw [← Finset.mul_sum]; ring
  have hr : ((∑ x ∈ s, f x : ℕ) : ℝ) ^ 2 ≤ ((s.card * ∑ x ∈ s, f x ^ 2 : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast hr

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3_H1_R1_H1_R1.H1 := by
  classical
  intro N hN A hA hfree
  refine ⟨?_, bertrand_embed_icc N hN A hA hfree⟩
  let S : Finset ℕ := (A ×ˢ A).image (fun p => p.1 + p.2)
  let r : ℕ → ℕ := fun s => ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card
  have hsum1 : ∑ s ∈ S, r s = A.card ^ 2 := by
    have hdisj : Set.PairwiseDisjoint (S : Set ℕ) (fun s => (A ×ˢ A).filter (fun p => p.1 + p.2 = s)) := by
      intro s₁ _ s₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro p h₁ h₂; exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    have hbi : S.biUnion (fun s => (A ×ˢ A).filter (fun p => p.1 + p.2 = s)) = A ×ˢ A := by
      ext p; simp only [Finset.mem_biUnion, Finset.mem_filter, S, Finset.mem_image]
      constructor
      · rintro ⟨_, _, hp, _⟩; exact hp
      · intro hp; exact ⟨p.1 + p.2, ⟨p, hp, rfl⟩, hp, rfl⟩
    rw [← Finset.card_biUnion hdisj, hbi, Finset.card_product, sq]
  have hsum2 : ∑ s ∈ S, r s ^ 2 =
      (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card := by
    let F : ℕ → Finset ((ℕ × ℕ) × (ℕ × ℕ)) := fun s =>
      ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)) ×ˢ ((A ×ˢ A).filter (fun p => p.1 + p.2 = s))
    have hFcard : ∀ s ∈ S, r s ^ 2 = (F s).card := fun s _ => by
      dsimp only [r, F]; rw [Finset.card_product, sq]
    have hdisj : Set.PairwiseDisjoint (S : Set ℕ) F := by
      intro s₁ _ s₂ _ hne
      dsimp only [Function.onFun, F]; rw [Finset.disjoint_left]
      intro q h₁ h₂
      have e₁ := (Finset.mem_filter.mp (Finset.mem_product.mp h₁).1).2
      have e₂ := (Finset.mem_filter.mp (Finset.mem_product.mp h₂).1).2
      exact hne (e₁.symm.trans e₂)
    have hbi : S.biUnion F = ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2) := by
      ext q
      simp only [Finset.mem_biUnion, F, Finset.mem_product, Finset.mem_filter, S, Finset.mem_image]
      constructor
      · rintro ⟨s, _, ⟨hq1, he1⟩, ⟨hq2, he2⟩⟩
        exact ⟨⟨hq1, hq2⟩, he1.trans he2.symm⟩
      · rintro ⟨⟨hq1, hq2⟩, heq⟩
        exact ⟨q.1.1 + q.1.2, ⟨q.1, hq1, rfl⟩, ⟨hq1, rfl⟩, ⟨hq2, heq.symm⟩⟩
    calc ∑ s ∈ S, r s ^ 2 = ∑ s ∈ S, (F s).card := Finset.sum_congr rfl hFcard
      _ = (S.biUnion F).card := (Finset.card_biUnion hdisj).symm
      _ = _ := by rw [hbi]
  have hcs := cs_nat_sq S r
  rw [hsum1, hsum2] at hcs
  have h4 : (A.card ^ 2) ^ 2 = A.card ^ 4 := by ring
  dsimp only [S] at hcs
  rw [h4] at hcs
  exact hcs

end W81P_Erdos142_variantslowerR2H1R1H2R2H1R2H1R3H1R1H1R1H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3_H1_R1_H1_R1.H1 :=
  W81P_Erdos142_variantslowerR2H1R1H2R2H1R2H1R3H1R1H1R1H1.sol
