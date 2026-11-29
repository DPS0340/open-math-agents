import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R3_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R3_H2_R1.H2 := by
  intro k N p hk hp h2N S hS hno ⟨a, d, hd, hap⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hchoose : ∀ i : ℕ, i < k → ∃ x ∈ S, (x : ZMod p) = a + (i : ZMod p) * d := by
    intro i hi
    rcases Finset.mem_image.mp (hap i hi) with ⟨x, hxS, hxeq⟩
    exact ⟨x, hxS, hxeq⟩
  choose x hxS hxeq using hchoose
  have hxle : ∀ i (hi : i < k), x i hi ≤ N := fun i hi => (Finset.mem_Icc.mp (hS (hxS i hi))).2
  have hstep : ∀ i (h2 : i + 2 < k),
      x i (by omega) + x (i + 2) h2 = 2 * x (i + 1) (by omega) := by
    intro i h2
    have hmod : ((x i (by omega) + x (i + 2) h2 : ℕ) : ZMod p) =
        ((2 * x (i + 1) (by omega) : ℕ) : ZMod p) := by
      push_cast
      rw [hxeq i (by omega), hxeq (i + 1) (by omega), hxeq (i + 2) h2]
      push_cast
      ring
    have hlt1 : x i (by omega) + x (i + 2) h2 < p := by
      have := hxle i (by omega); have := hxle (i + 2) h2; omega
    have hlt2 : 2 * x (i + 1) (by omega) < p := by
      have := hxle (i + 1) (by omega); omega
    have hval := congrArg ZMod.val hmod
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
    exact hval
  have hne : x 0 (by omega) ≠ x 1 (by omega) := by
    intro heq
    have h1 := hxeq 0 (by omega)
    have h2 := hxeq 1 (by omega)
    rw [heq] at h1
    have : a + (0 : ℕ) * d = a + (1 : ℕ) * d := h1.symm.trans h2
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at this
    exact hd (add_left_cancel (this.symm.trans (add_zero a).symm))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · set δ := x 1 (by omega) - x 0 (by omega)
    have hlin : ∀ i (hi : i < k), x i hi = x 0 (by omega) + i * δ := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro hi
        match i with
        | 0 => simp
        | 1 => omega
        | j + 2 =>
          have h1 := ih j (by omega) (by omega)
          have h2 := ih (j + 1) (by omega) (by omega)
          have hs := hstep j hi
          have : (j + 2) * δ = j * δ + 2 * δ := by ring
          have : (j + 1) * δ = j * δ + δ := by ring
          omega
    apply hno
    refine ⟨x 0 (by omega), δ, by omega, fun i hi => ?_⟩
    rw [← hlin i hi]
    exact hxS i hi
  · set δ := x 0 (by omega) - x 1 (by omega)
    have hlin : ∀ i (hi : i < k), x i hi + i * δ = x 0 (by omega) := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro hi
        match i with
        | 0 => simp
        | 1 => omega
        | j + 2 =>
          have h1 := ih j (by omega) (by omega)
          have h2 := ih (j + 1) (by omega) (by omega)
          have hs := hstep j hi
          have : (j + 2) * δ = j * δ + 2 * δ := by ring
          have : (j + 1) * δ = j * δ + δ := by ring
          omega
    apply hno
    refine ⟨x (k - 1) (by omega), δ, by omega, fun i hi => ?_⟩
    have hrev : x (k - 1) (by omega) + i * δ = x (k - 1 - i) (by omega) := by
      have ha := hlin (k - 1) (by omega)
      have hb := hlin (k - 1 - i) (by omega)
      have hmul : (k - 1 - i) * δ + i * δ = (k - 1) * δ := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    rw [hrev]
    exact hxS (k - 1 - i) (by omega)
