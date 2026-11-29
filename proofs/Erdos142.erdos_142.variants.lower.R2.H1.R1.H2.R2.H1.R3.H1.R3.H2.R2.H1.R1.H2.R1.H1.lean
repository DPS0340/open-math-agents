import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R1_H2_R1
import Mathlib

/-!
Proof of `Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R3.H2.R2.H1.R1.H2.R1.H1`:
1. Iteratively delete any non-`Rooted t` element `x ∈ A` with blocker `F` (`|F| ≤ t`). Each
   deleted `x` creates at most `3 * t` new nontrivial 3-APs inside the deleted set `D = A \ U`,
   yielding `|AP(D)| ≤ 3 * t * |D|`.
2. Any `S ⊆ range N` satisfies `|S| ≤ |AP(S)| + rothNumberNat N` (removing the first element of
   each 3-AP leaves a `ThreeAPFree` subset of `range N`).
3. Averaging over all `q`-colorings `c : D → Fin q` with `q = Nat.sqrt (6 * t) + 1` gives
   `q^2 * |D| ≤ |AP(D)| + q^3 * R ≤ 3 * t * |D| + q^3 * R`, hence `|D| ≤ 2 * q * R` and
   `|D|^2 ≤ 4 * q^2 * R^2 ≤ 32 * R^2 * (1 + 3 * t)`.
-/

namespace OMA.Proof_Erdos142_Up85715_H1

open Finset
open scoped BigOperators Classical

private def APSet (N : ℕ) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)

private lemma card_le_ap_add_roth {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range N) :
    S.card ≤ (APSet N S).card + rothNumberNat N := by
  let E : Finset ℕ := (APSet N S).image Prod.fst
  let T : Finset ℕ := S \ E
  have hT_sub : T ⊆ Finset.range N := Finset.sdiff_subset.trans hS
  have hT_free : ThreeAPFree (T : Set ℕ) := by
    intro x hx y hy z hz hsum
    change x ∈ T at hx
    change y ∈ T at hy
    change z ∈ T at hz
    by_contra hxz
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
    have hyS : y ∈ S := (Finset.mem_sdiff.mp hy).1
    have hzS : z ∈ S := (Finset.mem_sdiff.mp hz).1
    have hxN : x < N := Finset.mem_range.mp (hS hxS)
    have hzN : z < N := Finset.mem_range.mp (hS hzS)
    rcases lt_or_gt_of_ne hxz with hlt | hgt
    · have hd_pos : 0 < y - x := by omega
      have hd_le : y - x ≤ N := by omega
      have hap : (x, y - x) ∈ APSet N S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxS, Finset.mem_Icc.mpr ⟨by omega, hd_le⟩⟩, ?_, ?_⟩
        · convert hyS using 1; omega
        · convert hzS using 1; omega
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_image.mpr ⟨(x, y - x), hap, rfl⟩)
    · have hd_pos : 0 < y - z := by omega
      have hd_le : y - z ≤ N := by omega
      have hap : (z, y - z) ∈ APSet N S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hzS, Finset.mem_Icc.mpr ⟨by omega, hd_le⟩⟩, ?_, ?_⟩
        · convert hyS using 1; omega
        · convert hxS using 1; omega
      exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_image.mpr ⟨(z, y - z), hap, rfl⟩)
  have hT_le : T.card ≤ rothNumberNat N :=
    hT_free.le_rothNumberNat T (n := N) (fun x hx => Finset.mem_range.mp (hT_sub hx)) rfl
  have hS_cov : S ⊆ T ∪ E := by
    intro x hx
    by_cases hE : x ∈ E
    · exact Finset.mem_union_right _ hE
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hE⟩)
  have h1 := Finset.card_le_card hS_cov
  have h2 := Finset.card_union_le T E
  have h3 : E.card ≤ (APSet N S).card := Finset.card_image_le
  omega

private lemma coloring_ap_bound {N R t : ℕ} {D : Finset ℕ}
    (hD : D ⊆ Finset.range N) (hR : rothNumberNat N ≤ R)
    (hAP : (APSet N D).card ≤ 3 * t * D.card) :
    D.card ≤ Nat.sqrt (32 * R ^ 2 * (1 + 3 * t)) := by
  let q : ℕ := Nat.sqrt (6 * t) + 1
  have hq_pos : 0 < q := Nat.succ_pos _
  haveI : NeZero q := ⟨hq_pos.ne'⟩
  have hq_sq_gt : 6 * t < q ^ 2 := by
    dsimp only [q]
    rw [sq]
    exact Nat.lt_succ_sqrt (6 * t)
  have hq_sq_le : q ^ 2 ≤ 8 * (1 + 3 * t) := by
    have hs : Nat.sqrt (6 * t) * Nat.sqrt (6 * t) ≤ 6 * t := Nat.sqrt_le (6 * t)
    dsimp only [q]
    nlinarith
  let Sof : (D → Fin q) → Fin q → Finset ℕ :=
    fun c j => D.filter (fun x => ∃ h : x ∈ D, c ⟨x, h⟩ = j)
  -- For each coloring c and color j, |Sof c j| ≤ |APSet N (Sof c j)| + R
  have hstep : ∀ (c : D → Fin q) (j : Fin q),
      (Sof c j).card ≤ (APSet N (Sof c j)).card + R := fun c j =>
    (card_le_ap_add_roth ((Finset.filter_subset _ _).trans hD)).trans (Nat.add_le_add_left hR _)
  -- Sum over all c and j:
  have hsum_ineq :
      ∑ c : D → Fin q, ∑ j : Fin q, (Sof c j).card ≤
        (∑ c : D → Fin q, ∑ j : Fin q, (APSet N (Sof c j)).card) +
          (Finset.univ : Finset (D → Fin q)).card * q * R := by
    have h1 := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hstep c j
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at h1
    simpa [mul_assoc, mul_comm, mul_left_comm] using h1
  -- LHS sum: for each c, ∑ j, (Sof c j).card = D.card
  have hLHS : ∑ c : D → Fin q, ∑ j : Fin q, (Sof c j).card =
      (Finset.univ : Finset (D → Fin q)).card * D.card := by
    have heach : ∀ c : D → Fin q, ∑ j : Fin q, (Sof c j).card = D.card := by
      intro c
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := c) (s := (Finset.univ : Finset D)) (t := (Finset.univ : Finset (Fin q)))
        (fun _ _ => Finset.mem_univ _)
      have hcardD : (Finset.univ : Finset D).card = D.card := by simp
      rw [hcardD] at hfib
      rw [hfib]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).1⟩) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxD, _, hcj⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcj⟩
      · intro x₁ _ x₂ _ heq
        exact congrArg Subtype.val heq
      · intro y hy
        have hcj : c y = j := (Finset.mem_filter.mp hy).2
        exact ⟨y.1, Finset.mem_filter.mpr ⟨y.2, y.2, hcj⟩, rfl⟩
    simp_rw [heach]
    rw [Finset.sum_const, smul_eq_mul]
  -- RHS AP sum: q^2 * ∑ c, ∑ j, |APSet N (Sof c j)| = |APSet N D| * |D → Fin q|
  have hRHS_ap :
      q ^ 2 * ∑ c : D → Fin q, ∑ j : Fin q, (APSet N (Sof c j)).card =
        (APSet N D).card * (Finset.univ : Finset (D → Fin q)).card := by
    have hinner : ∀ c : D → Fin q,
        ∑ j : Fin q, (APSet N (Sof c j)).card =
          ((APSet N D).filter (fun p =>
            ∃ (h0 : p.1 ∈ D) (h1 : p.1 + p.2 ∈ D) (h2 : p.1 + 2 * p.2 ∈ D),
              c ⟨p.1, h0⟩ = c ⟨p.1 + p.2, h1⟩ ∧ c ⟨p.1, h0⟩ = c ⟨p.1 + 2 * p.2, h2⟩)).card := by
      intro c
      have hsub_ap : ∀ j : Fin q, APSet N (Sof c j) =
          (APSet N D).filter (fun p =>
            ∃ (h0 : p.1 ∈ D) (h1 : p.1 + p.2 ∈ D) (h2 : p.1 + 2 * p.2 ∈ D),
              c ⟨p.1, h0⟩ = j ∧ c ⟨p.1 + p.2, h1⟩ = j ∧ c ⟨p.1 + 2 * p.2, h2⟩ = j) := by
        intro j
        ext ⟨a, d⟩
        simp only [APSet, Sof, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨⟨⟨haD, _, hca⟩, hdI⟩, ⟨⟨ha1D, _, hca1⟩, ⟨ha2D, _, hca2⟩⟩⟩
          exact ⟨⟨⟨haD, hdI⟩, ha1D, ha2D⟩, haD, ha1D, ha2D, hca, hca1, hca2⟩
        · rintro ⟨⟨⟨haD, hdI⟩, ha1D, ha2D⟩, _, _, _, hca, hca1, hca2⟩
          exact ⟨⟨⟨haD, haD, hca⟩, hdI⟩, ⟨ha1D, ha1D, hca1⟩, ⟨ha2D, ha2D, hca2⟩⟩
      simp_rw [hsub_ap]
      let T_all := (APSet N D).filter (fun p =>
        ∃ (h0 : p.1 ∈ D) (h1 : p.1 + p.2 ∈ D) (h2 : p.1 + 2 * p.2 ∈ D),
          c ⟨p.1, h0⟩ = c ⟨p.1 + p.2, h1⟩ ∧ c ⟨p.1, h0⟩ = c ⟨p.1 + 2 * p.2, h2⟩)
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := fun p : ℕ × ℕ => if h : p.1 ∈ D then c ⟨p.1, h⟩ else 0)
        (s := T_all) (t := (Finset.univ : Finset (Fin q))) (fun _ _ => Finset.mem_univ _)
      rw [hfib]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      ext p
      simp only [T_all, Finset.mem_filter]
      constructor
      · rintro ⟨hpAP, h0, h1, h2, hc0, hc1, hc2⟩
        refine ⟨⟨hpAP, h0, h1, h2, by rw [hc0, hc1], by rw [hc0, hc2]⟩, ?_⟩
        simp [dif_pos h0, hc0]
      · rintro ⟨⟨hpAP, h0, h1, h2, heq1, heq2⟩, hcj⟩
        simp only [dif_pos h0] at hcj
        exact ⟨hpAP, h0, h1, h2, hcj, by rw [← heq1, hcj], by rw [← heq2, hcj]⟩
    simp_rw [hinner]
    have hswap :
        ∑ c : D → Fin q,
            ((APSet N D).filter (fun p =>
              ∃ (h0 : p.1 ∈ D) (h1 : p.1 + p.2 ∈ D) (h2 : p.1 + 2 * p.2 ∈ D),
                c ⟨p.1, h0⟩ = c ⟨p.1 + p.2, h1⟩ ∧ c ⟨p.1, h0⟩ = c ⟨p.1 + 2 * p.2, h2⟩)).card =
          ∑ p ∈ APSet N D,
            ((Finset.univ : Finset (D → Fin q)).filter (fun c =>
              ∃ (h0 : p.1 ∈ D) (h1 : p.1 + p.2 ∈ D) (h2 : p.1 + 2 * p.2 ∈ D),
                c ⟨p.1, h0⟩ = c ⟨p.1 + p.2, h1⟩ ∧ c ⟨p.1, h0⟩ = c ⟨p.1 + 2 * p.2, h2⟩)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    have hfiber : ∀ p ∈ APSet N D,
        q ^ 2 * ((Finset.univ : Finset (D → Fin q)).filter (fun c =>
          ∃ (h0 : p.1 ∈ D) (h1 : p.1 + p.2 ∈ D) (h2 : p.1 + 2 * p.2 ∈ D),
            c ⟨p.1, h0⟩ = c ⟨p.1 + p.2, h1⟩ ∧ c ⟨p.1, h0⟩ = c ⟨p.1 + 2 * p.2, h2⟩)).card =
          (Finset.univ : Finset (D → Fin q)).card := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, h1D, h2D⟩
      rcases Finset.mem_product.mp hprod with ⟨h0D, hdI⟩
      have hd_pos : 1 ≤ p.2 := (Finset.mem_Icc.mp hdI).1
      let x0 : D := ⟨p.1, h0D⟩
      let x1 : D := ⟨p.1 + p.2, h1D⟩
      let x2 : D := ⟨p.1 + 2 * p.2, h2D⟩
      have h01 : x0 ≠ x1 := fun h => by have := congrArg Subtype.val h; dsimp [x0, x1] at this; omega
      have h02 : x0 ≠ x2 := fun h => by have := congrArg Subtype.val h; dsimp [x0, x2] at this; omega
      have h12 : x1 ≠ x2 := fun h => by have := congrArg Subtype.val h; dsimp [x1, x2] at this; omega
      let cell : Fin q × Fin q → Finset (D → Fin q) := fun δ =>
        (Finset.univ : Finset (D → Fin q)).filter (fun c => c x1 - c x0 = δ.1 ∧ c x2 - c x0 = δ.2)
      have hcell0 : cell (0, 0) =
          (Finset.univ : Finset (D → Fin q)).filter (fun c =>
            ∃ (h0 : p.1 ∈ D) (h1 : p.1 + p.2 ∈ D) (h2 : p.1 + 2 * p.2 ∈ D),
              c ⟨p.1, h0⟩ = c ⟨p.1 + p.2, h1⟩ ∧ c ⟨p.1, h0⟩ = c ⟨p.1 + 2 * p.2, h2⟩) := by
        ext c
        simp only [cell, Finset.mem_filter, Finset.mem_univ, true_and, x0, x1, x2, sub_eq_zero]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h0D, h1D, h2D, h1.symm, h2.symm⟩
        · rintro ⟨_, _, _, h1, h2⟩; exact ⟨h1.symm, h2.symm⟩
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin q × Fin q))) cell := by
        intro δ₁ _ δ₂ _ hne
        change Disjoint (cell δ₁) (cell δ₂)
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        rcases (Finset.mem_filter.mp hc1).2 with ⟨a1, b1⟩
        rcases (Finset.mem_filter.mp hc2).2 with ⟨a2, b2⟩
        apply hne
        ext
        · rw [← a1, a2]
        · rw [← b1, b2]
      have hbiU : (Finset.univ : Finset (Fin q × Fin q)).biUnion cell = Finset.univ := by
        ext c
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, cell, Finset.mem_filter, iff_true]
        exact ⟨(c x1 - c x0, c x2 - c x0), rfl, rfl⟩
      have hcell_eq : ∀ δ : Fin q × Fin q, (cell δ).card = (cell (0, 0)).card := by
        intro δ
        let φ : (D → Fin q) → (D → Fin q) := fun c w =>
          if w = x1 then c w - δ.1 else if w = x2 then c w - δ.2 else c w
        let ψ : (D → Fin q) → (D → Fin q) := fun c w =>
          if w = x1 then c w + δ.1 else if w = x2 then c w + δ.2 else c w
        refine Finset.card_bij (fun c _ => φ c) ?_ ?_ ?_
        · intro c hc
          rcases (Finset.mem_filter.mp hc).2 with ⟨h1, h2⟩
          simp only [cell, Finset.mem_filter, Finset.mem_univ, true_and, φ,
            h01, h02, h12, h12.symm, ↓reduceIte]
          constructor
          · rw [sub_right_comm, h1, sub_self]
          · rw [sub_right_comm, h2, sub_self]
        · intro c₁ _ c₂ _ heq
          funext w
          have hfw := congrFun heq w
          dsimp only [φ] at hfw
          split_ifs at hfw
          · exact sub_left_injective hfw
          · exact sub_left_injective hfw
          · exact hfw
        · intro c hc
          rcases (Finset.mem_filter.mp hc).2 with ⟨h1, h2⟩
          refine ⟨ψ c, ?_, ?_⟩
          · simp only [cell, Finset.mem_filter, Finset.mem_univ, true_and, ψ,
              h01, h02, h12, h12.symm, ↓reduceIte]
            constructor
            · rw [add_sub_right_comm, h1, zero_add]
            · rw [add_sub_right_comm, h2, zero_add]
          · funext w
            simp only [φ, ψ]
            split_ifs <;> simp
      have hsum := Finset.card_biUnion hdisj
      rw [hbiU] at hsum
      have hcard_prod : (Finset.univ : Finset (Fin q × Fin q)).card = q ^ 2 := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
      rw [Finset.sum_congr rfl fun δ _ => hcell_eq δ, Finset.sum_const, smul_eq_mul,
          hcard_prod, hcell0] at hsum
      exact hsum.symm
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  -- Combine: q^2 * |D| * |F| ≤ |AP(D)| * |F| + q^3 * R * |F|
  set F := (Finset.univ : Finset (D → Fin q)).card
  have hF_pos : 0 < F := Finset.card_pos.mpr ⟨fun _ => 0, Finset.mem_univ _⟩
  have hcomb : q ^ 2 * D.card * F ≤ ((APSet N D).card + q ^ 3 * R) * F := by
    have hmul := Nat.mul_le_mul_left (q ^ 2) hsum_ineq
    rw [hLHS, Nat.mul_add, hRHS_ap] at hmul
    have h1 : q ^ 2 * (F * D.card) = q ^ 2 * D.card * F := by ring
    have h2 : (APSet N D).card * F + q ^ 2 * (F * q * R) = ((APSet N D).card + q ^ 3 * R) * F := by ring
    omega
  have hcancel : q ^ 2 * D.card ≤ (APSet N D).card + q ^ 3 * R :=
    Nat.le_of_mul_le_mul_right hcomb hF_pos
  have hlin : (q ^ 2 - 3 * t) * D.card ≤ q ^ 3 * R := by
    have hsub : (q ^ 2 - 3 * t) * D.card + 3 * t * D.card = q ^ 2 * D.card := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    omega
  have hD_le_2qR : D.card ≤ 2 * q * R := by
    have hhalf : q ^ 2 ≤ 2 * (q ^ 2 - 3 * t) := by omega
    have h1 : q ^ 2 * D.card ≤ 2 * q ^ 3 * R := by
      calc
        q ^ 2 * D.card ≤ 2 * (q ^ 2 - 3 * t) * D.card := Nat.mul_le_mul_right _ hhalf
        _ = 2 * ((q ^ 2 - 3 * t) * D.card) := by ring
        _ ≤ 2 * (q ^ 3 * R) := Nat.mul_le_mul_left 2 hlin
        _ = 2 * q ^ 3 * R := by ring
    have h2 : q ^ 2 * D.card ≤ q ^ 2 * (2 * q * R) := by
      calc q ^ 2 * D.card ≤ 2 * q ^ 3 * R := h1
        _ = q ^ 2 * (2 * q * R) := by ring
    exact Nat.le_of_mul_le_mul_left h2 (pow_pos hq_pos 2)
  have hsq : D.card * D.card ≤ 32 * R ^ 2 * (1 + 3 * t) := by
    calc
      D.card * D.card ≤ (2 * q * R) * (2 * q * R) := Nat.mul_le_mul hD_le_2qR hD_le_2qR
      _ = 4 * R ^ 2 * q ^ 2 := by ring
      _ ≤ 4 * R ^ 2 * (8 * (1 + 3 * t)) := Nat.mul_le_mul_left _ hq_sq_le
      _ = 32 * R ^ 2 * (1 + 3 * t) := by ring
  exact Nat.le_sqrt.mpr hsq

theorem solution_aux :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R1_H2_R1.H1 := by
  intro N R A hA hR _hR2 t
  let Rooted : Finset ℕ → Prop := fun U =>
    ∀ x ∈ U, ∀ F : Finset ℕ, x ∉ F → F.card ≤ t →
      ∃ a d : ℕ, 0 < d ∧ a ∈ U \ F ∧ a + d ∈ U \ F ∧ a + 2 * d ∈ U \ F ∧
        (a = x ∨ a + d = x ∨ a + 2 * d = x)
  -- Strong induction on A.card: extract U ⊆ A with Rooted U and |APSet N (A \ U)| ≤ 3 * t * |A \ U|
  have hextract : ∀ (k : ℕ) (B : Finset ℕ), B.card ≤ k → B ⊆ Finset.range N →
      ∃ U ⊆ B, Rooted U ∧ (APSet N (B \ U)).card ≤ 3 * t * (B \ U).card := by
    intro k
    induction k with
    | zero =>
      intro B hB _
      have hBe : B = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hBe
      refine ⟨∅, Finset.Subset.refl _, ?_, ?_⟩
      · intro x hx; exact absurd hx (Finset.notMem_empty x)
      · simp [APSet]
    | succ k ih =>
      intro B hB hBN
      by_cases hroot : Rooted B
      · refine ⟨B, Finset.Subset.refl _, hroot, ?_⟩
        simp [APSet]
      · simp only [Rooted, not_forall, not_exists] at hroot
        rcases hroot with ⟨x, hxB, F, hxF, hFcard, hnoAP⟩
        let B' := B.erase x
        have hB'_card : B'.card ≤ k := by
          dsimp only [B']
          have := Finset.card_erase_add_one hxB; omega
        obtain ⟨U, hUB', hUroot, hUap⟩ := ih B' hB'_card ((Finset.erase_subset x B).trans hBN)
        have hUB : U ⊆ B := hUB'.trans (Finset.erase_subset x B)
        have hxU : x ∉ U := fun h => (Finset.mem_erase.mp (hUB' h)).1 rfl
        have hdiff_eq : B \ U = insert x (B' \ U) := by
          ext y
          simp only [B', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          by_cases hyx : y = x
          · subst hyx; simp [hxB, hxU]
          · simp [hyx]
        have hx_not_d : x ∉ B' \ U := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
        have hdiff_card : (B \ U).card = (B' \ U).card + 1 := by
          rw [hdiff_eq, Finset.card_insert_of_notMem hx_not_d]
        -- Bound |APSet N (B \ U) \ APSet N (B' \ U)| ≤ 3 * t
        let newPairs (y : ℕ) : Finset (ℕ × ℕ) :=
          if x < y then {(x, y - x), (2 * x - y, y - x), (x, (y - x) / 2)}
          else {(y, x - y), (2 * y - x, x - y), (y, (x - y) / 2)}
        have hcov : APSet N (B \ U) ⊆ APSet N (B' \ U) ∪ F.biUnion newPairs := by
          intro ⟨a, d⟩ had
          rcases Finset.mem_filter.mp had with ⟨hprod, ha1, ha2⟩
          rcases Finset.mem_product.mp hprod with ⟨ha0, hdI⟩
          have hd_pos : 0 < d := (Finset.mem_Icc.mp hdI).1
          by_cases hhit : a = x ∨ a + d = x ∨ a + 2 * d = x
          · -- Since hnoAP says {a, a+d, a+2d} cannot all be in B \ F, one of them is in F!
            have ha0B : a ∈ B := (Finset.mem_sdiff.mp ha0).1
            have ha1B : a + d ∈ B := (Finset.mem_sdiff.mp ha1).1
            have ha2B : a + 2 * d ∈ B := (Finset.mem_sdiff.mp ha2).1
            have hexF : a ∈ F ∨ a + d ∈ F ∨ a + 2 * d ∈ F := by
              by_contra hnone
              push Not at hnone
              exact hnoAP a d ⟨hd_pos, Finset.mem_sdiff.mpr ⟨ha0B, hnone.1⟩,
                Finset.mem_sdiff.mpr ⟨ha1B, hnone.2.1⟩, Finset.mem_sdiff.mpr ⟨ha2B, hnone.2.2⟩, hhit⟩
            refine Finset.mem_union_right _ ?_
            rcases hhit with rfl | hhit2 | hhit3
            · -- a = x, so a ∉ F, hence a+d ∈ F or a+2d ∈ F
              rcases hexF with hbad | hy | hy
              · exact absurd hbad hxF
              · refine Finset.mem_biUnion.mpr ⟨a + d, hy, ?_⟩
                simp only [newPairs, if_pos (show a < a + d by omega), Finset.mem_insert,
                  Finset.mem_singleton, Prod.mk.injEq]
                exact Or.inl ⟨trivial, by omega⟩
              · refine Finset.mem_biUnion.mpr ⟨a + 2 * d, hy, ?_⟩
                simp only [newPairs, if_pos (show a < a + 2 * d by omega), Finset.mem_insert,
                  Finset.mem_singleton, Prod.mk.injEq]
                exact Or.inr (Or.inr ⟨trivial, by omega⟩)
            · -- a + d = x
              rcases hexF with hy | hbad | hy
              · refine Finset.mem_biUnion.mpr ⟨a, hy, ?_⟩
                simp only [newPairs, if_neg (show ¬ x < a by omega), Finset.mem_insert,
                  Finset.mem_singleton, Prod.mk.injEq]
                exact Or.inl ⟨trivial, by omega⟩
              · exact absurd (hhit2 ▸ hbad) hxF
              · refine Finset.mem_biUnion.mpr ⟨a + 2 * d, hy, ?_⟩
                simp only [newPairs, if_pos (show x < a + 2 * d by omega), Finset.mem_insert,
                  Finset.mem_singleton, Prod.mk.injEq]
                exact Or.inr (Or.inl ⟨by omega, by omega⟩)
            · -- a + 2 * d = x
              rcases hexF with hy | hy | hbad
              · refine Finset.mem_biUnion.mpr ⟨a, hy, ?_⟩
                simp only [newPairs, if_neg (show ¬ x < a by omega), Finset.mem_insert,
                  Finset.mem_singleton, Prod.mk.injEq]
                exact Or.inr (Or.inr ⟨trivial, by omega⟩)
              · refine Finset.mem_biUnion.mpr ⟨a + d, hy, ?_⟩
                simp only [newPairs, if_neg (show ¬ x < a + d by omega), Finset.mem_insert,
                  Finset.mem_singleton, Prod.mk.injEq]
                exact Or.inr (Or.inl ⟨by omega, by omega⟩)
              · exact absurd (hhit3 ▸ hbad) hxF
          · push Not at hhit
            rw [hdiff_eq] at ha0 ha1 ha2
            have h0' : a ∈ B' \ U := (Finset.mem_insert.mp ha0).resolve_left hhit.1
            have h1' : a + d ∈ B' \ U := (Finset.mem_insert.mp ha1).resolve_left hhit.2.1
            have h2' : a + 2 * d ∈ B' \ U := (Finset.mem_insert.mp ha2).resolve_left hhit.2.2
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h0', hdI⟩, h1', h2'⟩)
        have hnew_le : (F.biUnion newPairs).card ≤ 3 * t := by
          calc
            (F.biUnion newPairs).card ≤ ∑ y ∈ F, (newPairs y).card := Finset.card_biUnion_le
            _ ≤ ∑ _y ∈ F, 3 := Finset.sum_le_sum fun y _ => by
                dsimp only [newPairs]
                split_ifs <;>
                  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
                    ((Finset.card_insert_le _ _).trans (by simp)) 1)
            _ = 3 * F.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ 3 * t := Nat.mul_le_mul_left 3 hFcard
        have hap_le : (APSet N (B \ U)).card ≤ 3 * t * (B \ U).card := by
          have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
          rw [hdiff_card, Nat.mul_add_one]
          omega
        exact ⟨U, hUB, hUroot, hap_le⟩
  obtain ⟨U, hUA, hUroot, hUap⟩ := hextract A.card A (le_refl _) hA
  have hD_le := coloring_ap_bound (Finset.sdiff_subset.trans hA) hR hUap
  have hcard_eq : (A \ U).card + U.card = A.card := Finset.card_sdiff_add_card_eq_card hUA
  refine ⟨U, hUA, ?_, hUroot⟩
  omega

end OMA.Proof_Erdos142_Up85715_H1

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R1_H2_R1.H1 :=
  OMA.Proof_Erdos142_Up85715_H1.solution_aux
