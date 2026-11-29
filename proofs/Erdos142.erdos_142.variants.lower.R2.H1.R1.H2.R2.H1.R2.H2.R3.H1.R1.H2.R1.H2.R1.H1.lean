import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
Proof of `Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R3.H1.R1.H2.R1.H2.R1.H1`:
Affine pullback of a thickened Behrend template modulo a large prime `P ≥ 100 * (N + 1) * q`:
let `L = P / (8 * q)` and `W = ⋃_{b ∈ B} [2*L*b, 2*L*b + L) ⊆ ZMod P`.
Because `2 * (2*L*q + L) < P` and `B` is 3-AP-free, every 3-AP in `W` lies inside a single block
`[2*L*b, 2*L*b + L)`, so `W` has at most `|B| * L^2 = |W| * L` nontrivial 3-APs.
Averaging `D_{u,s} = {x ∈ Icc 1 N | u*x + s ∈ W}` over `(u, s) ∈ (ZMod P)ˣ × ZMod P`,
cubic Jensen gives `∑ LHS(D_{u,s}) < ∑ RHS(D_{u,s})` (using `2048 < 8192`), yielding a
nonempty `D_{u,s}` satisfying the desired cubic energy bound.
-/

namespace OMA.Proof_Erdos142_Up83878_H1

open Finset
open scoped BigOperators Classical

private lemma cube_sum_le_card_sq_mul_sum_cube {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, f i) ^ 3 ≤ s.card ^ 2 * ∑ i ∈ s, (f i) ^ 3 := by
  have h3 : 3 * (∑ i ∈ s, f i) ^ 3 ≤ 3 * (s.card ^ 2 * ∑ i ∈ s, (f i) ^ 3) := by
    have hcube_expand : (∑ i ∈ s, f i) ^ 3 =
        ∑ i ∈ s, ∑ j ∈ s, ∑ l ∈ s, f i * f j * f l := by
      rw [pow_three, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    have hamgm : ∀ a b c : ℕ, 3 * (a * b * c) ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
      intro a b c
      zify
      have h1 : (0 : ℤ) ≤ ((a : ℤ) + b + c) * (((a : ℤ) - b) ^ 2 + ((b : ℤ) - c) ^ 2 + ((c : ℤ) - a) ^ 2) := by
        positivity
      nlinarith
    have hsum_rhs : ∑ i ∈ s, ∑ j ∈ s, ∑ l ∈ s, (f i ^ 3 + f j ^ 3 + f l ^ 3) =
        3 * (s.card ^ 2 * ∑ i ∈ s, (f i) ^ 3) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]
      ring
    rw [hcube_expand, Finset.mul_sum, ← hsum_rhs]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => hamgm (f i) (f j) (f l)
  omega

private lemma final_mult_lt {a b w K N q L P : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hN : 0 < N) (hq : 0 < q) (hL : 0 < L) (hPm1 : 0 < P - 1)
    (hw : w = b * L) (hP : P ≤ 16 * q * L) (hK : 8192 * a * q ^ 2 < K * N * b ^ 2) :
    4 * N * ((P - 1) * P) ^ 2 * (2 * a ^ 4 * ((P - 1) * N * w)) <
      K * a ^ 3 * ((P - 1) * N * w) ^ 3 := by
  have hw_pos : 0 < w := by rw [hw]; exact Nat.mul_pos hb hL
  have hP2_le : P ^ 2 ≤ 256 * q ^ 2 * L ^ 2 := by
    have h1 := Nat.pow_le_pow_left hP 2
    have h2 : (16 * q * L) ^ 2 = 256 * q ^ 2 * L ^ 2 := by ring
    omega
  have hmid : 8 * a * P ^ 2 < K * N * w ^ 2 := by
    rw [hw, mul_pow]
    have hq2 : 0 < q ^ 2 := Nat.pos_of_ne_zero (pow_ne_zero 2 hq.ne')
    have hL2 : 0 < L ^ 2 := Nat.pos_of_ne_zero (pow_ne_zero 2 hL.ne')
    have h1 : 2048 * a * q ^ 2 < 8192 * a * q ^ 2 := by
      have hpos : 0 < a * q ^ 2 := Nat.mul_pos ha hq2
      nlinarith
    calc 8 * a * P ^ 2
        ≤ 8 * a * (256 * q ^ 2 * L ^ 2) := Nat.mul_le_mul_left _ hP2_le
      _ = (2048 * a * q ^ 2) * L ^ 2 := by ring
      _ < (8192 * a * q ^ 2) * L ^ 2 := Nat.mul_lt_mul_of_pos_right h1 hL2
      _ < (K * N * b ^ 2) * L ^ 2 := Nat.mul_lt_mul_of_pos_right hK hL2
      _ = K * N * (b ^ 2 * L ^ 2) := by ring
  have hfac_pos : 0 < a ^ 3 * (P - 1) ^ 3 * N ^ 2 * w :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos ha) (Nat.pow_pos hPm1)) (Nat.pow_pos hN)) hw_pos
  calc 4 * N * ((P - 1) * P) ^ 2 * (2 * a ^ 4 * ((P - 1) * N * w))
      = (a ^ 3 * (P - 1) ^ 3 * N ^ 2 * w) * (8 * a * P ^ 2) := by ring
    _ < (a ^ 3 * (P - 1) ^ 3 * N ^ 2 * w) * (K * N * w ^ 2) :=
        Nat.mul_lt_mul_of_pos_left hmid hfac_pos
    _ = K * a ^ 3 * ((P - 1) * N * w) ^ 3 := by ring

theorem solution_aux :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro N q K A B hN hAne hA hq hBne hB hBfree hQsum hKbound
  obtain ⟨P, hP_ge, hP_pr⟩ := Nat.exists_infinite_primes (100 * (N + 1) * q)
  haveI : Fact P.Prime := ⟨hP_pr⟩
  have hP_pos : 0 < P := hP_pr.pos
  have hN_lt_P : N < P := by nlinarith
  let L : ℕ := P / (8 * q)
  have hL_ge12 : 12 ≤ L := by
    dsimp only [L]
    have h1 : 8 * q * 12 ≤ P := by nlinarith
    have h2 := Nat.div_le_div_right (c := 8 * q) h1
    rwa [Nat.mul_div_cancel_left 12 (by omega)] at h2
  have hL_pos : 0 < L := by omega
  have h8qL_le : 8 * q * L ≤ P := Nat.mul_div_le P (8 * q)
  have hP_le_16qL : P ≤ 16 * q * L := by
    have h1 : 8 * q * L + P % (8 * q) = P := Nat.div_add_mod P (8 * q)
    have h2 := Nat.mod_lt P (by omega : 0 < 8 * q)
    nlinarith
  have hwrap : 2 * (2 * L * q + L) < P := by nlinarith
  -- Construct thickened template W_nat ⊆ range P and W ⊆ ZMod P
  let W_nat : Finset ℕ := (B ×ˢ range L).image (fun p => 2 * L * p.1 + p.2)
  have hW_inj : Set.InjOn (fun p : ℕ × ℕ => 2 * L * p.1 + p.2) (B ×ˢ range L : Finset (ℕ × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    have hj₁ : p₁.2 < L := Finset.mem_range.mp (Finset.mem_product.mp hp₁).2
    have hj₂ : p₂.2 < L := Finset.mem_range.mp (Finset.mem_product.mp hp₂).2
    have hb_eq : p₁.1 = p₂.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 * L * (p₁.1 + 1) ≤ 2 * L * p₂.1 := Nat.mul_le_mul_left _ (by omega)
        nlinarith
      · have : 2 * L * (p₂.1 + 1) ≤ 2 * L * p₁.1 := Nat.mul_le_mul_left _ (by omega)
        nlinarith
    exact Prod.ext hb_eq (by nlinarith)
  have hW_nat_card : W_nat.card = B.card * L := by
    dsimp only [W_nat]
    rw [Finset.card_image_of_injOn hW_inj, Finset.card_product, Finset.card_range]
  have hW_nat_lt : ∀ w ∈ W_nat, 2 * w < P := by
    intro w hw
    obtain ⟨⟨b, j⟩, hbj, rfl⟩ := Finset.mem_image.mp hw
    have hb_le : b ≤ q := (Finset.mem_Icc.mp (hB (Finset.mem_product.mp hbj).1)).2
    have hj_lt : j < L := Finset.mem_range.mp (Finset.mem_product.mp hbj).2
    have hmul : 2 * L * b ≤ 2 * L * q := Nat.mul_le_mul_left _ hb_le
    nlinarith
  let W : Finset (ZMod P) := W_nat.image (fun w : ℕ => (w : ZMod P))
  have hW_cast_inj : Set.InjOn (fun w : ℕ => (w : ZMod P)) W_nat := by
    intro w₁ hw₁ w₂ hw₂ heq
    dsimp only at heq
    have h1 : w₁ < P := by have := hW_nat_lt w₁ hw₁; omega
    have h2 : w₂ < P := by have := hW_nat_lt w₂ hw₂; omega
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
    exact hv
  have hW_card : W.card = B.card * L := by
    dsimp only [W]
    rw [Finset.card_image_of_injOn hW_cast_inj, hW_nat_card]
  -- Count nontrivial 3-APs (y, r) ∈ ZMod P × (ZMod P)ˣ with y, y+r, y+2r ∈ W
  let U : Finset (ZMod P) := Finset.univ.filter (fun u : ZMod P => u ≠ 0)
  have hU_card : U.card = P - 1 := by
    have h0 : (0 : ZMod P) ∈ (Finset.univ : Finset (ZMod P)) := Finset.mem_univ 0
    have heq : U = (Finset.univ : Finset (ZMod P)).erase 0 := by
      ext x; simp [U]
    rw [heq, Finset.card_erase_of_mem h0, Finset.card_univ, ZMod.card]
  let APW : Finset (ZMod P × ZMod P) :=
    (Finset.univ ×ˢ U).filter (fun yr => yr.1 ∈ W ∧ yr.1 + yr.2 ∈ W ∧ yr.1 + 2 * yr.2 ∈ W)
  have hAPW_le : APW.card ≤ B.card * L ^ 2 := by
    -- Map each (y, r) ∈ APW injectively into B ×ˢ range L ×ˢ range L via (b, j0, j1)
    let f_inv (w : ZMod P) : ℕ × ℕ := (w.val / (2 * L), w.val % (2 * L))
    have hW_val : ∀ w ∈ W, w.val ∈ W_nat ∧ 2 * w.val < P ∧
        w.val / (2 * L) ∈ B ∧ w.val % (2 * L) < L := by
      intro w hw
      obtain ⟨wn, hwn, rfl⟩ := Finset.mem_image.mp hw
      have h2lt := hW_nat_lt wn hwn
      have hval : ((wn : ZMod P)).val = wn := ZMod.val_natCast_of_lt (by omega)
      rw [hval]
      obtain ⟨⟨b, j⟩, hbj, rfl⟩ := Finset.mem_image.mp hwn
      have hbB : b ∈ B := (Finset.mem_product.mp hbj).1
      have hjL : j < L := Finset.mem_range.mp (Finset.mem_product.mp hbj).2
      have hdiv : (2 * L * b + j) / (2 * L) = b := by
        rw [Nat.mul_add_div (by omega : 0 < 2 * L), Nat.div_eq_of_lt (by omega), add_zero]
      have hmod : (2 * L * b + j) % (2 * L) = j := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      exact ⟨hwn, h2lt, by dsimp only; rw [hdiv]; exact hbB, by dsimp only; rw [hmod]; exact hjL⟩
    have hcard_le : APW.card ≤ (B ×ˢ (range L ×ˢ range L)).card := by
      refine Finset.card_le_card_of_injOn
        (fun yr : ZMod P × ZMod P => (yr.1.val / (2 * L), (yr.1.val % (2 * L), (yr.1 + yr.2).val % (2 * L))))
        ?_ ?_
      · intro yr hyr
        rcases Finset.mem_filter.mp hyr with ⟨_, hy0, hy1, _⟩
        have h0 := hW_val yr.1 hy0
        have h1 := hW_val (yr.1 + yr.2) hy1
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨h0.2.2.1,
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr h0.2.2.2, Finset.mem_range.mpr h1.2.2.2⟩⟩)
      · intro yr₁ hyr₁ yr₂ hyr₂ heq
        dsimp only at heq
        obtain ⟨hb_eq, hrest⟩ := Prod.mk.inj heq
        obtain ⟨hj0_eq, hj1_eq⟩ := Prod.mk.inj hrest
        -- Show for any (y, r) ∈ APW that (y + r).val / (2 * L) = y.val / (2 * L)!
        have hsame_b : ∀ yr ∈ APW, (yr.1 + yr.2).val / (2 * L) = yr.1.val / (2 * L) := by
          intro yr hyr
          rcases Finset.mem_filter.mp hyr with ⟨_, hy0, hy1, hy2⟩
          have h0 := hW_val yr.1 hy0
          have h1 := hW_val (yr.1 + yr.2) hy1
          have h2 := hW_val (yr.1 + 2 * yr.2) hy2
          -- In ZMod P: yr.1 + (yr.1 + 2*yr.2) = 2*(yr.1 + yr.2)
          have hmod_eq : (yr.1.val + (yr.1 + 2 * yr.2).val : ZMod P) = (2 * (yr.1 + yr.2).val : ZMod P) := by
            push_cast
            simp only [ZMod.natCast_zmod_val]
            ring
          have hval_eq : yr.1.val + (yr.1 + 2 * yr.2).val = 2 * (yr.1 + yr.2).val := by
            have hltL : yr.1.val + (yr.1 + 2 * yr.2).val < P := by omega
            have hltR : 2 * (yr.1 + yr.2).val < P := h1.2.1
            have hmod' : ((yr.1.val + (yr.1 + 2 * yr.2).val : ℕ) : ZMod P) =
                ((2 * (yr.1 + yr.2).val : ℕ) : ZMod P) := by
              simpa [Nat.cast_add, Nat.cast_mul] using hmod_eq
            have hv := congrArg ZMod.val hmod'
            rw [ZMod.val_natCast_of_lt hltL, ZMod.val_natCast_of_lt hltR] at hv
            exact hv
          set b0 := yr.1.val / (2 * L)
          set b1 := (yr.1 + yr.2).val / (2 * L)
          set b2 := (yr.1 + 2 * yr.2).val / (2 * L)
          set j0 := yr.1.val % (2 * L)
          set j1 := (yr.1 + yr.2).val % (2 * L)
          set j2 := (yr.1 + 2 * yr.2).val % (2 * L)
          have hd0 : 2 * L * b0 + j0 = yr.1.val := Nat.div_add_mod _ _
          have hd1 : 2 * L * b1 + j1 = (yr.1 + yr.2).val := Nat.div_add_mod _ _
          have hd2 : 2 * L * b2 + j2 = (yr.1 + 2 * yr.2).val := Nat.div_add_mod _ _
          have hj0 : j0 < L := h0.2.2.2
          have hj1 : j1 < L := h1.2.2.2
          have hj2 : j2 < L := h2.2.2.2
          have hb_sum : b0 + b2 = b1 + b1 := by
            clear * - hd0 hd1 hd2 hj0 hj1 hj2 hval_eq
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : 2 * L * (b0 + b2 + 1) ≤ 2 * L * (b1 + b1) := Nat.mul_le_mul_left _ (by omega)
              nlinarith
            · have : 2 * L * (b1 + b1 + 1) ≤ 2 * L * (b0 + b2) := Nat.mul_le_mul_left _ (by omega)
              nlinarith
          have hb01 : b0 = b1 := hBfree h0.2.2.1 h1.2.2.1 h2.2.2.1 hb_sum
          exact hb01.symm
        have hb1_eq : (yr₁.1 + yr₁.2).val / (2 * L) = (yr₂.1 + yr₂.2).val / (2 * L) := by
          rw [hsame_b yr₁ hyr₁, hsame_b yr₂ hyr₂, hb_eq]
        have hy0_val : yr₁.1.val = yr₂.1.val := by
          have h1 := Nat.div_add_mod yr₁.1.val (2 * L)
          have h2 := Nat.div_add_mod yr₂.1.val (2 * L)
          rw [hb_eq, hj0_eq] at h1; omega
        have hy1_val : (yr₁.1 + yr₁.2).val = (yr₂.1 + yr₂.2).val := by
          have h1 := Nat.div_add_mod (yr₁.1 + yr₁.2).val (2 * L)
          have h2 := Nat.div_add_mod (yr₂.1 + yr₂.2).val (2 * L)
          rw [hb1_eq, hj1_eq] at h1; omega
        have hy0_eq : yr₁.1 = yr₂.1 := ZMod.val_injective P hy0_val
        have hy1_eq : yr₁.1 + yr₁.2 = yr₂.1 + yr₂.2 := ZMod.val_injective P hy1_val
        have hr_eq : yr₁.2 = yr₂.2 := by
          rw [hy0_eq] at hy1_eq
          exact add_left_cancel hy1_eq
        exact Prod.ext hy0_eq hr_eq
    simpa [Finset.card_product, Finset.card_range, sq, mul_assoc] using hcard_le
  -- Parameter space Ω = U ×ˢ univ (size P * (P - 1))
  let Ω : Finset (ZMod P × ZMod P) := U ×ˢ Finset.univ
  have hΩ_card : Ω.card = (P - 1) * P := by
    dsimp only [Ω]
    rw [Finset.card_product, hU_card, Finset.card_univ, ZMod.card]
  let Dof : (ZMod P × ZMod P) → Finset ℕ :=
    fun us => (Icc 1 N).filter (fun x => us.1 * (x : ZMod P) + us.2 ∈ W)
  -- 1. Sum of |D_{u,s}| over Ω equals (P - 1) * N * W.card
  have hsum_D : ∑ us ∈ Ω, (Dof us).card = (P - 1) * N * W.card := by
    have hswap : ∑ us ∈ Ω, (Dof us).card =
        ∑ x ∈ Icc 1 N, (Ω.filter (fun us => us.1 * (x : ZMod P) + us.2 ∈ W)).card := by
      simp_rw [Dof, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    have heach : ∀ x ∈ Icc 1 N,
        (Ω.filter (fun us => us.1 * (x : ZMod P) + us.2 ∈ W)).card = (P - 1) * W.card := by
      intro x _
      have hbij : (Ω.filter (fun us => us.1 * (x : ZMod P) + us.2 ∈ W)).card = (U ×ˢ W).card := by
        refine Finset.card_bij (fun us _ => (us.1, us.1 * (x : ZMod P) + us.2)) ?_ ?_ ?_
        · intro us hus
          rcases Finset.mem_filter.mp hus with ⟨husΩ, hW⟩
          exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp husΩ).1, hW⟩
        · intro us₁ _ us₂ _ heq
          obtain ⟨h1, h2⟩ := Prod.mk.inj heq
          rw [h1] at h2
          exact Prod.ext h1 (add_left_cancel h2)
        · intro uw huw
          rcases Finset.mem_product.mp huw with ⟨hu, hw⟩
          refine ⟨(uw.1, uw.2 - uw.1 * (x : ZMod P)), ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, Finset.mem_univ _⟩, ?_⟩
            simpa [add_sub_cancel] using hw
          · ext <;> simp [add_sub_cancel]
      rw [hbij, Finset.card_product, hU_card]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    have hN1 : N + 1 - 1 = N := by omega
    rw [hN1]; ring
  -- 2. Sum of Q(D_{u,s}, d) over Ω is ≤ N * APW.card for every d ∈ Icc 1 N!
  have hsum_QD : ∀ d ∈ Icc 1 N,
      ∑ us ∈ Ω, ((Dof us).filter (fun x => x + d ∈ Dof us ∧ x + 2 * d ∈ Dof us)).card ≤
        N * APW.card := by
    intro d hd
    have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_le : d ≤ N := (Finset.mem_Icc.mp hd).2
    have hd_ne0 : (d : ZMod P) ≠ 0 := by
      intro hz
      have hdP : P ∣ d := (ZMod.natCast_eq_zero_iff d P).mp hz
      have := Nat.le_of_dvd (by omega) hdP
      omega
    have hswap : ∑ us ∈ Ω, ((Dof us).filter (fun x => x + d ∈ Dof us ∧ x + 2 * d ∈ Dof us)).card ≤
        ∑ x ∈ Icc 1 N, (Ω.filter (fun us =>
          us.1 * (x : ZMod P) + us.2 ∈ W ∧
          us.1 * ((x + d : ℕ) : ZMod P) + us.2 ∈ W ∧
          us.1 * ((x + 2 * d : ℕ) : ZMod P) + us.2 ∈ W)).card := by
      have hle_each : ∀ us ∈ Ω,
          ((Dof us).filter (fun x => x + d ∈ Dof us ∧ x + 2 * d ∈ Dof us)).card ≤
          ((Icc 1 N).filter (fun x : ℕ =>
            us.1 * (x : ZMod P) + us.2 ∈ W ∧
            us.1 * ((x + d : ℕ) : ZMod P) + us.2 ∈ W ∧
            us.1 * ((x + 2 * d : ℕ) : ZMod P) + us.2 ∈ W)).card := by
        intro us _
        apply Finset.card_le_card
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxD, hxdD, hx2dD⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxD).1,
          (Finset.mem_filter.mp hxD).2, (Finset.mem_filter.mp hxdD).2, (Finset.mem_filter.mp hx2dD).2⟩
      calc ∑ us ∈ Ω, ((Dof us).filter (fun x => x + d ∈ Dof us ∧ x + 2 * d ∈ Dof us)).card
          ≤ ∑ us ∈ Ω, ((Icc 1 N).filter (fun x : ℕ =>
              us.1 * (x : ZMod P) + us.2 ∈ W ∧
              us.1 * ((x + d : ℕ) : ZMod P) + us.2 ∈ W ∧
              us.1 * ((x + 2 * d : ℕ) : ZMod P) + us.2 ∈ W)).card := Finset.sum_le_sum hle_each
        _ = ∑ x ∈ Icc 1 N, (Ω.filter (fun us =>
              us.1 * (x : ZMod P) + us.2 ∈ W ∧
              us.1 * ((x + d : ℕ) : ZMod P) + us.2 ∈ W ∧
              us.1 * ((x + 2 * d : ℕ) : ZMod P) + us.2 ∈ W)).card := by
            simp_rw [Finset.card_filter]; exact Finset.sum_comm
    have heach_le : ∀ x ∈ Icc 1 N,
        (Ω.filter (fun us =>
          us.1 * (x : ZMod P) + us.2 ∈ W ∧
          us.1 * ((x + d : ℕ) : ZMod P) + us.2 ∈ W ∧
          us.1 * ((x + 2 * d : ℕ) : ZMod P) + us.2 ∈ W)).card ≤ APW.card := by
      intro x _
      refine Finset.card_le_card_of_injOn
        (fun us : ZMod P × ZMod P => (us.1 * (x : ZMod P) + us.2, us.1 * (d : ZMod P))) ?_ ?_
      · intro us hus
        rcases Finset.mem_filter.mp hus with ⟨husΩ, h0, h1, h2⟩
        have hu0 : us.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp husΩ).1).2
        have hud_ne0 : us.1 * (d : ZMod P) ≠ 0 := mul_ne_zero hu0 hd_ne0
        have heq1 : us.1 * (x : ZMod P) + us.2 + us.1 * (d : ZMod P) = us.1 * ((x + d : ℕ) : ZMod P) + us.2 := by
          push_cast; ring
        have heq2 : us.1 * (x : ZMod P) + us.2 + 2 * (us.1 * (d : ZMod P)) = us.1 * ((x + 2 * d : ℕ) : ZMod P) + us.2 := by
          push_cast; ring
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hud_ne0⟩⟩, h0, heq1 ▸ h1, heq2 ▸ h2⟩)
      · intro us₁ _ us₂ _ heq
        dsimp only at heq
        obtain ⟨h1, h2⟩ := Prod.mk.inj heq
        have hu_eq : us₁.1 = us₂.1 := mul_right_cancel₀ hd_ne0 h2
        rw [hu_eq] at h1
        exact Prod.ext hu_eq (add_left_cancel h1)
    calc ∑ us ∈ Ω, ((Dof us).filter (fun x => x + d ∈ Dof us ∧ x + 2 * d ∈ Dof us)).card
        ≤ ∑ x ∈ Icc 1 N, (Ω.filter (fun us =>
            us.1 * (x : ZMod P) + us.2 ∈ W ∧
            us.1 * ((x + d : ℕ) : ZMod P) + us.2 ∈ W ∧
            us.1 * ((x + 2 * d : ℕ) : ZMod P) + us.2 ∈ W)).card := hswap
      _ ≤ ∑ _x ∈ Icc 1 N, APW.card := Finset.sum_le_sum heach_le
      _ = N * APW.card := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
  -- 3. Sum of R(D_{u,s}) over Ω is ≤ A.card * q * N * APW.card ≤ A.card * (P - 1) * N * W.card!
  have hsum_R : ∑ us ∈ Ω, (∑ d ∈ Icc 1 N,
      ((A.filter fun x => x + d ∈ A ∧ x + 2 * d ∈ A).card) *
        ((Dof us).filter fun x => x + d ∈ Dof us ∧ x + 2 * d ∈ Dof us).card) ≤
      A.card * ((P - 1) * N * W.card) := by
    rw [Finset.sum_comm]
    have h1 : ∑ d ∈ Icc 1 N, ∑ us ∈ Ω,
        ((A.filter fun x => x + d ∈ A ∧ x + 2 * d ∈ A).card) *
          ((Dof us).filter fun x => x + d ∈ Dof us ∧ x + 2 * d ∈ Dof us).card ≤
        ∑ d ∈ Icc 1 N, ((A.filter fun x => x + d ∈ A ∧ x + 2 * d ∈ A).card) * (N * APW.card) := by
      refine Finset.sum_le_sum fun d hd => ?_
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ (hsum_QD d hd)
    have hqL_le : q * L ≤ P - 1 := by
      have h1 : 2 * (q * L) ≤ 8 * q * L := by nlinarith
      have h2 : 1 ≤ q * L := Nat.mul_pos hq (by omega)
      omega
    calc _ ≤ (∑ d ∈ Icc 1 N, (A.filter fun x => x + d ∈ A ∧ x + 2 * d ∈ A).card) * (N * APW.card) := by
            simpa [Finset.sum_mul] using h1
      _ ≤ (A.card * q) * (N * (B.card * L ^ 2)) :=
            Nat.mul_le_mul hQsum (Nat.mul_le_mul_left N hAPW_le)
      _ = A.card * (q * L) * N * (B.card * L) := by ring
      _ ≤ A.card * (P - 1) * N * (B.card * L) := by
            have := Nat.mul_le_mul_left A.card hqL_le
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
      _ = A.card * ((P - 1) * N * W.card) := by rw [hW_card]; ring
  -- 4. Sum of cubic energy E(D_{u,s}) over Ω:
  -- For each D ⊆ Icc 1 N, (A.card * D.card)^3 ≤ (2*N)^2 * E D.
  have hE_each : ∀ D : Finset ℕ, D ⊆ Icc 1 N →
      (A.card * D.card) ^ 3 ≤ (2 * N) ^ 2 * ∑ t ∈ Icc 2 (2 * N), ((A.filter fun a => ∃ y ∈ D, a + y = t).card) ^ 3 := by
    intro D hD
    let F : ℕ → Finset ℕ := fun t => A.filter (fun a => ∃ y ∈ D, a + y = t)
    have hsum_F : ∑ t ∈ Icc 2 (2 * N), (F t).card = A.card * D.card := by
      have hcard_prod : (A ×ˢ D).card = A.card * D.card := Finset.card_product A D
      rw [← hcard_prod, Finset.card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => p.1 + p.2)
        (t := Icc 2 (2 * N))]
      · refine Finset.sum_congr rfl fun t _ => ?_
        symm
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpAD, hsum⟩
          rcases Finset.mem_product.mp hpAD with ⟨haA, hyD⟩
          exact Finset.mem_filter.mpr ⟨haA, p.2, hyD, hsum⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 := (Finset.mem_filter.mp hp₁).2
          have h2 := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext heq (by omega)
        · intro a ha
          rcases Finset.mem_filter.mp ha with ⟨haA, y, hyD, hsum⟩
          exact ⟨(a, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haA, hyD⟩, hsum⟩, rfl⟩
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨haA, hyD⟩
        have haI := Finset.mem_Icc.mp (hA haA)
        have hyI := Finset.mem_Icc.mp (hD hyD)
        dsimp only
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hj := cube_sum_le_card_sq_mul_sum_cube (Icc 2 (2 * N)) (fun t => (F t).card)
    rw [hsum_F, Nat.card_Icc] at hj
    have hsq : (2 * N + 1 - 2) ^ 2 ≤ (2 * N) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    exact hj.trans (Nat.mul_le_mul_right _ hsq)
  -- Apply cubic Jensen across Ω to get (∑ |D|)^3 ≤ |Ω|^2 * ∑ |D|^3
  have hjΩ := cube_sum_le_card_sq_mul_sum_cube Ω (fun us => (Dof us).card)
  rw [hsum_D, hΩ_card] at hjΩ
  -- Show ∑_{us ∈ Ω} LHS(D_{u,s}) < ∑_{us ∈ Ω} RHS(D_{u,s})!
  let LHS (us : ZMod P × ZMod P) : ℕ :=
    A.card ^ 3 * (A.card * (Dof us).card +
      ∑ d ∈ Icc 1 N, ((A.filter fun x => x + d ∈ A ∧ x + 2 * d ∈ A).card) *
        ((Dof us).filter fun x => x + d ∈ Dof us ∧ x + 2 * d ∈ Dof us).card)
  let RHS (us : ZMod P × ZMod P) : ℕ :=
    K * N * ∑ t ∈ Icc 2 (2 * N), ((A.filter fun a => ∃ y ∈ Dof us, a + y = t).card) ^ 3
  have hsum_LHS_le : ∑ us ∈ Ω, LHS us ≤ 2 * A.card ^ 4 * ((P - 1) * N * W.card) := by
    dsimp only [LHS]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_D]
    have h2 : A.card * ((P - 1) * N * W.card) +
        ∑ us ∈ Ω, ∑ d ∈ Icc 1 N, ((A.filter fun x => x + d ∈ A ∧ x + 2 * d ∈ A).card) *
          ((Dof us).filter fun x => x + d ∈ Dof us ∧ x + 2 * d ∈ Dof us).card ≤
        2 * (A.card * ((P - 1) * N * W.card)) := by
      have := hsum_R; omega
    calc A.card ^ 3 * _ ≤ A.card ^ 3 * (2 * (A.card * ((P - 1) * N * W.card))) :=
          Nat.mul_le_mul_left _ h2
      _ = 2 * A.card ^ 4 * ((P - 1) * N * W.card) := by ring
  have hsum_RHS_ge : K * A.card ^ 3 * ((P - 1) * N * W.card) ^ 3 ≤
      4 * N * ((P - 1) * P) ^ 2 * ∑ us ∈ Ω, RHS us := by
    have hstep1 : A.card ^ 3 * ∑ us ∈ Ω, (Dof us).card ^ 3 ≤
        (2 * N) ^ 2 * ∑ us ∈ Ω, ∑ t ∈ Icc 2 (2 * N),
          ((A.filter fun a => ∃ y ∈ Dof us, a + y = t).card) ^ 3 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun us _ => ?_
      have h := hE_each (Dof us) (Finset.filter_subset _ _)
      simpa [mul_pow] using h
    calc K * A.card ^ 3 * ((P - 1) * N * W.card) ^ 3
        ≤ K * A.card ^ 3 * (((P - 1) * P) ^ 2 * ∑ us ∈ Ω, (Dof us).card ^ 3) :=
          Nat.mul_le_mul_left _ hjΩ
      _ = K * ((P - 1) * P) ^ 2 * (A.card ^ 3 * ∑ us ∈ Ω, (Dof us).card ^ 3) := by ring
      _ ≤ K * ((P - 1) * P) ^ 2 * ((2 * N) ^ 2 * ∑ us ∈ Ω, ∑ t ∈ Icc 2 (2 * N),
            ((A.filter fun a => ∃ y ∈ Dof us, a + y = t).card) ^ 3) :=
          Nat.mul_le_mul_left _ hstep1
      _ = 4 * N * ((P - 1) * P) ^ 2 * ∑ us ∈ Ω, RHS us := by
          dsimp only [RHS]; rw [← Finset.mul_sum]; ring
  have hstrict_sum : ∑ us ∈ Ω, LHS us < ∑ us ∈ Ω, RHS us := by
    apply Nat.lt_of_mul_lt_mul_left (a := 4 * N * ((P - 1) * P) ^ 2)
    have hA_pos : 0 < A.card := Finset.card_pos.mpr hAne
    have hB_pos : 0 < B.card := Finset.card_pos.mpr hBne
    have hPm1_pos : 0 < P - 1 := by clear * - hN_lt_P hN; omega
    have hmult_lt := final_mult_lt hA_pos hB_pos hN hq hL_pos hPm1_pos hW_card hP_le_16qL hKbound
    calc 4 * N * ((P - 1) * P) ^ 2 * ∑ us ∈ Ω, LHS us
        ≤ 4 * N * ((P - 1) * P) ^ 2 * (2 * A.card ^ 4 * ((P - 1) * N * W.card)) :=
          Nat.mul_le_mul_left _ hsum_LHS_le
      _ < K * A.card ^ 3 * ((P - 1) * N * W.card) ^ 3 := hmult_lt
      _ ≤ 4 * N * ((P - 1) * P) ^ 2 * ∑ us ∈ Ω, RHS us := hsum_RHS_ge
  -- Extract a witness us ∈ Ω with LHS us < RHS us (hence RHS us > 0, hence (Dof us).Nonempty!)
  have hex : ∃ us ∈ Ω, LHS us < RHS us := by
    by_contra hnone
    push Not at hnone
    have hge : ∑ us ∈ Ω, RHS us ≤ ∑ us ∈ Ω, LHS us := Finset.sum_le_sum hnone
    clear * - hge hstrict_sum
    omega
  obtain ⟨us, _, hus_lt⟩ := hex
  have hD_ne : (Dof us).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hRHS0 : RHS us = 0 := by
      dsimp only [RHS]
      rw [hemp]
      simp only [Finset.notMem_empty, false_and, exists_false, Finset.filter_false,
        Finset.card_empty, zero_pow (by decide : 3 ≠ 0), Finset.sum_const_zero, mul_zero]
    clear * - hus_lt hRHS0
    omega
  exact ⟨Dof us, Finset.filter_subset _ _, hD_ne, le_of_lt hus_lt⟩

end OMA.Proof_Erdos142_Up83878_H1

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R1_H2_R1.H1 :=
  OMA.Proof_Erdos142_Up83878_H1.solution_aux
