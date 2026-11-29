import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1_H2_R3
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R2.H2.R1.H2.R3.H1

Credit: @DPS0340
-/

namespace W66P_Erdos101_R2H1R1H1R1H1R2H2R1H2R3H1

open scoped BigOperators Classical

theorem sol : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1_H2_R3.H1 := by
  classical
  intro μ hμ
  refine ⟨μ ^ 4 / 32, by positivity, Nat.ceil (4 / μ ^ 2) + 2, fun X _ hN E hE => ?_⟩
  let n : ℕ := Fintype.card X
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hN_le : 4 / μ ^ 2 ≤ (n : ℝ) := by
    have h1 : (Nat.ceil (4 / μ ^ 2) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show Nat.ceil (4 / μ ^ 2) ≤ n by omega)
    exact (Nat.le_ceil _).trans h1
  have h4_le : 4 ≤ μ ^ 2 * (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hN_le (sq_nonneg μ)
    rw [mul_div_cancel₀ _ (sq_pos_of_pos hμ).ne'] at this
    exact this
  let deg : X → ℕ := fun y => (E.filter (fun e => e.2 = y)).card
  have hsum_deg : ∑ y : X, deg y = E.card := by
    have hmaps : (E : Set (X × X)).MapsTo Prod.snd (Finset.univ : Finset X) := fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
    exact (Finset.card_eq_sum_card_fiberwise hmaps).symm
  let cn : X → X → ℕ := fun x₁ x₂ => (Finset.univ.filter (fun y : X => (x₁, y) ∈ E ∧ (x₂, y) ∈ E)).card
  let P2 : Finset (X × X) := Finset.univ.filter (fun p : X × X => p.1 ≠ p.2)
  let S : ℕ := ∑ p ∈ P2, cn p.1 p.2
  have hS_eq : S = ∑ y : X, deg y * (deg y - 1) := by
    let Cherries := ((Finset.univ : Finset (X × X × X)).filter (fun t => t.1 ≠ t.2.1 ∧ (t.1, t.2.2) ∈ E ∧ (t.2.1, t.2.2) ∈ E))
    have h1 : S = Cherries.card := by
      have hmaps : (Cherries : Set (X × X × X)).MapsTo (fun t => (t.1, t.2.1)) P2 := by
        intro t ht; exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.1⟩)
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      dsimp only [cn]
      refine Finset.card_bij (fun y _ => (p.1, p.2, y)) ?_ ?_ ?_
      · intro y hy
        obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpne, h1, h2⟩, rfl⟩
      · intro y₁ _ y₂ _ h; exact (Prod.mk.inj (Prod.mk.inj h).2).2
      · intro t ht
        obtain ⟨htC, hteq⟩ := Finset.mem_filter.mp ht
        obtain ⟨_, _, h1, h2⟩ := Finset.mem_filter.mp htC
        have hp1 : t.1 = p.1 := congrArg Prod.fst hteq
        have hp2 : t.2.1 = p.2 := congrArg Prod.snd hteq
        exact ⟨t.2.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1 ▸ h1, hp2 ▸ h2⟩, by ext <;> simp [hp1, hp2]⟩
    have h2 : Cherries.card = ∑ y : X, deg y * (deg y - 1) := by
      have hmaps : (Cherries : Set (X × X × X)).MapsTo (fun t => t.2.2) (Finset.univ : Finset X) :=
        fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun y _ => ?_
      let Fy := E.filter (fun e => e.2 = y)
      have hcard_off : Fy.offDiag.card = deg y * (deg y - 1) := by
        rw [Finset.offDiag_card]; dsimp only [deg, Fy]; rw [Nat.mul_sub, mul_one]
      rw [← hcard_off]
      refine Finset.card_bij (fun t _ => ((t.1, y), (t.2.1, y))) ?_ ?_ ?_
      · intro t ht
        obtain ⟨htC, rfl⟩ := Finset.mem_filter.mp ht
        obtain ⟨_, hne, h1, h2⟩ := Finset.mem_filter.mp htC
        refine Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨h1, rfl⟩, Finset.mem_filter.mpr ⟨h2, rfl⟩, ?_⟩
        intro heq; exact hne (congrArg Prod.fst heq)
      · intro t₁ ht₁ t₂ ht₂ heq
        have hy₁ := (Finset.mem_filter.mp ht₁).2
        have hy₂ := (Finset.mem_filter.mp ht₂).2
        have hx1 : t₁.1 = t₂.1 := congrArg (fun z => z.1.1) heq
        have hx2 : t₁.2.1 = t₂.2.1 := congrArg (fun z => z.2.1) heq
        ext <;> simp [hx1, hx2, hy₁, hy₂]
      · intro q hq
        obtain ⟨hq1, hq2, hqne⟩ := Finset.mem_offDiag.mp hq
        obtain ⟨h1E, h1y⟩ := Finset.mem_filter.mp hq1
        obtain ⟨h2E, h2y⟩ := Finset.mem_filter.mp hq2
        have hxne : q.1.1 ≠ q.2.1 := by
          intro h; apply hqne; ext
          · exact h
          · exact h1y.trans h2y.symm
        have h1E' : (q.1.1, y) ∈ E := by
          have : (q.1.1, y) = q.1 := Prod.ext rfl h1y.symm
          exact this ▸ h1E
        have h2E' : (q.2.1, y) ∈ E := by
          have : (q.2.1, y) = q.2 := Prod.ext rfl h2y.symm
          exact this ▸ h2E
        refine ⟨(q.1.1, q.2.1, y), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxne, h1E', h2E'⟩, rfl⟩, ?_⟩
        ext <;> simp [h1y, h2y]
    exact h1.trans h2
  have hC4_eq : ((E ×ˢ E).filter (fun p => p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧ (p.1.1, p.2.2) ∈ E ∧ (p.2.1, p.1.2) ∈ E)).card =
      ∑ p ∈ P2, cn p.1 p.2 * (cn p.1 p.2 - 1) := by
    let C4 := (E ×ˢ E).filter (fun p => p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧ (p.1.1, p.2.2) ∈ E ∧ (p.2.1, p.1.2) ∈ E)
    have hmaps : (C4 : Set ((X × X) × (X × X))).MapsTo (fun p => (p.1.1, p.2.1)) P2 := fun p hp =>
      Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    let Ny := Finset.univ.filter (fun y : X => (p.1, y) ∈ E ∧ (p.2, y) ∈ E)
    have hoff : Ny.offDiag.card = cn p.1 p.2 * (cn p.1 p.2 - 1) := by
      rw [Finset.offDiag_card]; dsimp only [cn, Ny]; rw [Nat.mul_sub, mul_one]
    rw [← hoff]
    refine Finset.card_bij (fun q _ => (q.1.2, q.2.2)) ?_ ?_ ?_
    · intro q hq
      obtain ⟨hqC4, hqeq⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqEE, _, hyne, h12, h21⟩ := Finset.mem_filter.mp hqC4
      obtain ⟨he1, he2⟩ := Finset.mem_product.mp hqEE
      have hp1 : q.1.1 = p.1 := by simpa using congrArg Prod.fst hqeq
      have hp2 : q.2.1 = p.2 := by simpa using congrArg Prod.snd hqeq
      refine Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1 ▸ he1, hp2 ▸ h21⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1 ▸ h12, hp2 ▸ he2⟩, hyne⟩
    · intro q₁ hq₁ q₂ hq₂ heq
      have hp₁ : (q₁.1.1, q₁.2.1) = p := (Finset.mem_filter.mp hq₁).2
      have hp₂ : (q₂.1.1, q₂.2.1) = p := (Finset.mem_filter.mp hq₂).2
      have hx1 : q₁.1.1 = q₂.1.1 := (by simpa using congrArg Prod.fst hp₁ : q₁.1.1 = p.1).trans (by simpa using congrArg Prod.fst hp₂ : q₂.1.1 = p.1).symm
      have hx2 : q₁.2.1 = q₂.2.1 := (by simpa using congrArg Prod.snd hp₁ : q₁.2.1 = p.2).trans (by simpa using congrArg Prod.snd hp₂ : q₂.2.1 = p.2).symm
      simp only [Prod.mk.injEq] at heq
      ext <;> simp [hx1, hx2, heq.1, heq.2]
    · intro yy hyy
      obtain ⟨hy1, hy2, hyne⟩ := Finset.mem_offDiag.mp hyy
      obtain ⟨_, h11, h21⟩ := Finset.mem_filter.mp hy1
      obtain ⟨_, h12, h22⟩ := Finset.mem_filter.mp hy2
      exact ⟨((p.1, yy.1), (p.2, yy.2)),
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h11, h22⟩, hpne, hyne, h12, h21⟩, rfl⟩, rfl⟩
  have hCS1 : ((E.card : ℝ) ^ 2) ≤ (n : ℝ) * ∑ y : X, (deg y : ℝ) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset X) (fun _ => (1 : ℝ)) (fun y => (deg y : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
    have hsumR : ∑ y : X, (deg y : ℝ) = (E.card : ℝ) := by exact_mod_cast hsum_deg
    rw [hsumR] at hcs; exact hcs
  have hS_real : (∑ y : X, (deg y : ℝ) ^ 2) - (E.card : ℝ) = (S : ℝ) := by
    have hnat : ∀ y : X, ((deg y * (deg y - 1) : ℕ) : ℝ) = (deg y : ℝ) ^ 2 - (deg y : ℝ) := by
      intro y
      by_cases hy : deg y = 0
      · simp [hy]
      · rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hy)]; push_cast; ring
    rw [hS_eq, Nat.cast_sum]
    simp_rw [hnat, Finset.sum_sub_distrib]
    have hsumR : ∑ y : X, (deg y : ℝ) = (E.card : ℝ) := by exact_mod_cast hsum_deg
    rw [hsumR]
  have hE_le : (E.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : E.card ≤ Fintype.card (X × X) := Finset.card_le_univ E
    rw [Fintype.card_prod] at this
    exact_mod_cast (show E.card ≤ n ^ 2 by dsimp only [n]; rw [sq]; exact this)
  have hS_lb : (μ ^ 2 / 2) * (n : ℝ) ^ 3 ≤ (S : ℝ) := by
    have hE2 : μ ^ 2 * (n : ℝ) ^ 4 ≤ (E.card : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hE 2
      linarith [show (μ * (n : ℝ) ^ 2) ^ 2 = μ ^ 2 * (n : ℝ) ^ 4 by ring]
    have hsum_sq : μ ^ 2 * (n : ℝ) ^ 3 ≤ ∑ y : X, (deg y : ℝ) ^ 2 := by
      have : (n : ℝ) * (μ ^ 2 * (n : ℝ) ^ 3) ≤ (n : ℝ) * ∑ y : X, (deg y : ℝ) ^ 2 := by
        linarith [show (n : ℝ) * (μ ^ 2 * (n : ℝ) ^ 3) = μ ^ 2 * (n : ℝ) ^ 4 by ring]
      exact le_of_mul_le_mul_left this hn_pos
    have hn2_le : (n : ℝ) ^ 2 ≤ (μ ^ 2 / 2) * (n : ℝ) ^ 3 := by
      nlinarith [sq_nonneg (n : ℝ)]
    linarith
  have hCS2 : (S : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * ∑ p ∈ P2, (cn p.1 p.2 : ℝ) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq P2 (fun _ => (1 : ℝ)) (fun p => (cn p.1 p.2 : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hP2_le : (P2.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : P2.card ≤ Fintype.card (X × X) := Finset.card_le_univ P2
      rw [Fintype.card_prod] at this
      exact_mod_cast (show P2.card ≤ n ^ 2 by dsimp only [n]; rw [sq]; exact this)
    have hSR : ∑ p ∈ P2, (cn p.1 p.2 : ℝ) = (S : ℝ) := by exact_mod_cast (rfl : ∑ p ∈ P2, cn p.1 p.2 = S)
    rw [hSR] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hP2_le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hC4_real : (∑ p ∈ P2, (cn p.1 p.2 : ℝ) ^ 2) - (S : ℝ) =
      (((E ×ˢ E).filter (fun p => p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧ (p.1.1, p.2.2) ∈ E ∧ (p.2.1, p.1.2) ∈ E)).card : ℝ) := by
    have hnat : ∀ p : X × X, ((cn p.1 p.2 * (cn p.1 p.2 - 1) : ℕ) : ℝ) = (cn p.1 p.2 : ℝ) ^ 2 - (cn p.1 p.2 : ℝ) := by
      intro p
      by_cases hp : cn p.1 p.2 = 0
      · simp [hp]
      · rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hp)]; push_cast; ring
    conv_rhs => rw [hC4_eq, Nat.cast_sum, Finset.sum_congr rfl (fun p _ => hnat p), Finset.sum_sub_distrib]
    have hSR : ∑ p ∈ P2, (cn p.1 p.2 : ℝ) = (S : ℝ) := by exact_mod_cast (rfl : ∑ p ∈ P2, cn p.1 p.2 = S)
    rw [hSR]
  have hS_ge_2n2 : 2 * (n : ℝ) ^ 2 ≤ (S : ℝ) := by
    have : 2 * (n : ℝ) ^ 2 ≤ (μ ^ 2 / 2) * (n : ℝ) ^ 3 := by nlinarith [sq_nonneg (n : ℝ)]
    linarith
  have hS_nn : 0 ≤ (S : ℝ) := Nat.cast_nonneg S
  have hmul_c4 : (n : ℝ) ^ 2 * ((μ ^ 4 / 32) * (n : ℝ) ^ 4) ≤
      (n : ℝ) ^ 2 * (((E ×ˢ E).filter (fun p => p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧ (p.1.1, p.2.2) ∈ E ∧ (p.2.1, p.1.2) ∈ E)).card : ℝ) := by
    have h1 : (S : ℝ) ^ 2 - (n : ℝ) ^ 2 * (S : ℝ) ≤
        (n : ℝ) ^ 2 * (((E ×ˢ E).filter (fun p => p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧ (p.1.1, p.2.2) ∈ E ∧ (p.2.1, p.1.2) ∈ E)).card : ℝ) := by
      rw [← hC4_real]; linarith
    have h2 : (S : ℝ) ^ 2 / 2 ≤ (S : ℝ) ^ 2 - (n : ℝ) ^ 2 * (S : ℝ) := by nlinarith
    have h3 : ((μ ^ 2 / 2) * (n : ℝ) ^ 3) ^ 2 ≤ (S : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hS_lb 2
    have h4 : (n : ℝ) ^ 2 * ((μ ^ 4 / 32) * (n : ℝ) ^ 4) ≤ ((μ ^ 2 / 2) * (n : ℝ) ^ 3) ^ 2 / 2 := by
      have : (n : ℝ) ^ 2 * ((μ ^ 4 / 32) * (n : ℝ) ^ 4) = (μ ^ 4 * (n : ℝ) ^ 6) / 32 := by ring
      have : ((μ ^ 2 / 2) * (n : ℝ) ^ 3) ^ 2 / 2 = (μ ^ 4 * (n : ℝ) ^ 6) / 8 := by ring
      have hnn : 0 ≤ μ ^ 4 * (n : ℝ) ^ 6 := by positivity
      linarith
    linarith
  exact le_of_mul_le_mul_left hmul_c4 (sq_pos_of_pos hn_pos)

end W66P_Erdos101_R2H1R1H1R1H1R2H2R1H2R3H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1_H2_R3.H1 :=
  W66P_Erdos101_R2H1R1H1R1H1R2H2R1H2R3H1.sol
