import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R2_H2_R1.H2 := by
  intro k N p hk hp h2Np S hS hno
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hNp : N < p := by omega
  rintro ⟨a, d, hd, hAP⟩
  let f : ℕ → ℕ := fun i => (a + (i : ZMod p) * d).val
  have hf_mem : ∀ i < k, f i ∈ S ∧ (f i : ZMod p) = a + (i : ZMod p) * d := by
    intro i hi
    obtain ⟨y, hyS, hyz⟩ := Finset.mem_image.mp (hAP i hi)
    have hyN : y < p := lt_of_le_of_lt (Finset.mem_Icc.mp (hS hyS)).2 hNp
    have hfy : f i = y := by
      dsimp only [f]
      rw [← hyz, ZMod.val_natCast_of_lt hyN]
    exact ⟨hfy ▸ hyS, by rw [hfy, hyz]⟩
  have hf_le : ∀ i < k, 1 ≤ f i ∧ f i ≤ N := fun i hi =>
    Finset.mem_Icc.mp (hS (hf_mem i hi).1)
  set δ : ℤ := (f 1 : ℤ) - (f 0 : ℤ)
  have hδ0 : δ ≠ 0 := by
    intro h0
    have hf10 : f 1 = f 0 := by omega
    have hz1 := (hf_mem 1 (by omega)).2
    have hz0 := (hf_mem 0 (by omega)).2
    rw [hf10] at hz1
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at hz0 hz1
    have : a + d = a := hz1.symm.trans hz0
    exact hd (add_left_cancel (this.trans (add_zero a).symm))
  have hlin : ∀ i < k, (f i : ℤ) = (f 0 : ℤ) + (i : ℤ) * δ := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have ihi := ih (by omega)
      have hstep_z : ((((f (i + 1) : ℤ) - (f i : ℤ) - δ : ℤ)) : ZMod p) = 0 := by
        have hz1 := (hf_mem (i + 1) hi).2
        have hz0 := (hf_mem i (by omega)).2
        have ha1 := (hf_mem 1 (by omega)).2
        have ha0 := (hf_mem 0 (by omega)).2
        dsimp only [δ]
        push_cast
        rw [hz1, hz0, ha1, ha0]
        push_cast
        ring
      have hdvd : (p : ℤ) ∣ ((f (i + 1) : ℤ) - (f i : ℤ) - δ) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hstep_z
      obtain ⟨c, hc⟩ := hdvd
      have hb1 := hf_le (i + 1) hi
      have hb2 := hf_le i (by omega)
      have hb3 := hf_le 1 (by omega)
      have hb4 := hf_le 0 (by omega)
      have hlow : -(p : ℤ) < (f (i + 1) : ℤ) - (f i : ℤ) - δ := by dsimp only [δ]; omega
      have hhi : (f (i + 1) : ℤ) - (f i : ℤ) - δ < (p : ℤ) := by dsimp only [δ]; omega
      have hc0 : c = 0 := by nlinarith
      have heq : (f (i + 1) : ℤ) - (f i : ℤ) = δ := by nlinarith
      push_cast
      linarith
  rcases lt_or_gt_of_ne hδ0 with hneg | hpos
  · refine hno ⟨f (k - 1), (-δ).toNat, by omega, fun i hi => ?_⟩
    have hki : k - 1 - i < k := by omega
    have heq : f (k - 1) + i * (-δ).toNat = f (k - 1 - i) := by
      have h1 := hlin (k - 1) (by omega)
      have h2 := hlin (k - 1 - i) hki
      have hsub : ((k - 1 - i : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) - (i : ℤ) := by omega
      have hto : ((-δ).toNat : ℤ) = -δ := Int.toNat_of_nonneg (by omega)
      zify
      rw [hto, h1, h2, hsub]
      ring
    rw [heq]
    exact (hf_mem (k - 1 - i) hki).1
  · refine hno ⟨f 0, δ.toNat, by omega, fun i hi => ?_⟩
    have heq : f 0 + i * δ.toNat = f i := by
      have h1 := hlin i hi
      have hto : (δ.toNat : ℤ) = δ := Int.toNat_of_nonneg (by omega)
      zify
      rw [hto, h1]
    rw [heq]
    exact (hf_mem i hi).1
