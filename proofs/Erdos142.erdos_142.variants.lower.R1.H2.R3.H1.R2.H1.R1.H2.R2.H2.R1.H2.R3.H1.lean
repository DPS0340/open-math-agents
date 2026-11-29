import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R1_H2_R3
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H2.R2.H2.R1.H2.R3.H1

Credit: @DPS0340
-/

namespace W77P_Erdos142_variantslowerR1H2R3H1R2H1R1H2R2H2R1H2R3H1

private lemma r_empty_free (k : ℕ) : ((∅ : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  by_cases hk0 : k = 0
  · subst hk0; exact Set.isAPOfLengthFree_zero _
  · intro t ht hap
    have hte : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    subst hte
    exact absurd hap (Set.not_isAPOfLength_empty (by exact_mod_cast Nat.pos_of_ne_zero hk0))

private lemma r_mono (k : ℕ) {a b : ℕ} (hab : a ≤ b) : Erdos142.r k a ≤ Erdos142.r k b := by
  let M : ℕ → Set ℕ := fun L =>
    {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 L) (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hMne : (M a).Nonempty := ⟨0, ∅, Finset.empty_subset _, r_empty_free k, rfl⟩
  have hMbdd : ∀ L, BddAbove (M L) := fun L =>
    ⟨L, by rintro c ⟨S, hS, _, rfl⟩; exact (Finset.card_le_card hS).trans (by simp)⟩
  obtain ⟨A, hAsub, hAfree, hAcard⟩ := Nat.sSup_mem hMne (hMbdd a)
  change sSup (M a) ≤ sSup (M b)
  rw [← hAcard]
  exact le_csSup (hMbdd b) ⟨A, hAsub.trans (Finset.Icc_subset_Icc_right hab), hAfree, rfl⟩

private lemma r_subadd_gen (k m n : ℕ) : Erdos142.r k (m + n) ≤ Erdos142.r k m + Erdos142.r k n := by
  classical
  let M : ℕ → Set ℕ := fun L =>
    {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 L) (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hMne : ∀ L, (M L).Nonempty := fun L => ⟨0, ∅, Finset.empty_subset _, r_empty_free k, rfl⟩
  have hMbdd : ∀ L, BddAbove (M L) := fun L =>
    ⟨L, by rintro c ⟨S, hS, _, rfl⟩; exact (Finset.card_le_card hS).trans (by simp)⟩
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
  have hA₁free : (A₁ : Set ℕ).IsAPOfLengthFree k := fun t ht hap =>
    hAfree t (ht.trans (Finset.coe_subset.mpr (Finset.filter_subset _ A))) hap
  have hB₂sub : B₂ ⊆ Finset.Icc 1 n := by
    intro y hy
    obtain ⟨x, hx₂, rfl⟩ := Finset.mem_image.mp hy
    have hxI := Finset.mem_Icc.mp (hAsub (Finset.mem_filter.mp hx₂).1)
    have hxm : m < x := (Finset.mem_filter.mp hx₂).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hB₂free : (B₂ : Set ℕ).IsAPOfLengthFree k := by
    intro t ht ⟨a, d, hcard, hteq⟩
    let t' : Set ℕ := (· + m) '' t
    have ht'sub : t' ⊆ (A : Set ℕ) := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx₂, hxy⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (ht hy))
      have hxm : m < x := (Finset.mem_filter.mp hx₂).2
      have hxeq : x - m + m = x := by omega
      dsimp only; rw [← hxy, hxeq]
      exact Finset.mem_coe.mpr (Finset.mem_filter.mp hx₂).1
    have ht'card : ENat.card t' = (k : ℕ∞) := by
      have hinj : Function.Injective (fun y : ℕ => y + m) := fun x y h => by dsimp only at h; omega
      rw [← hcard]
      exact ENat.card_congr (Equiv.Set.image (fun y : ℕ => y + m) t hinj).symm
    have ht'eq : t' = {(a + m) + i • d | (i : ℕ) (_ : i < (k : ℕ∞))} := by
      ext z; simp only [t', Set.mem_image, hteq, Set.mem_setOf_eq]
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, by simp [smul_eq_mul]; ring⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨a + i • d, ⟨i, hi, rfl⟩, by simp [smul_eq_mul]; ring⟩
    exact hAfree t' ht'sub ⟨a + m, d, ht'card, ht'eq⟩
  have hle1 : A₁.card ≤ Erdos142.r k m := le_csSup (hMbdd m) ⟨A₁, hA₁sub, hA₁free, rfl⟩
  have hle2 : B₂.card ≤ Erdos142.r k n := le_csSup (hMbdd n) ⟨B₂, hB₂sub, hB₂free, rfl⟩
  have hAeq : Erdos142.r k (m + n) = A.card := hAcard.symm
  omega


theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R1_H2_R3.H1 := by
  intro k p M hk hp hpM E hEfree
  haveI : NeZero p := ⟨hp.ne_zero⟩
  let S : Finset ℕ := E.image (fun x : ZMod p => x.val + 1)
  have hScard : S.card = E.card :=
    Finset.card_image_of_injective E fun x y hxy => ZMod.val_injective p (Nat.succ.inj hxy)
  have hSsub : S ⊆ Finset.Icc 1 p := by
    intro n hn
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_of_lt (ZMod.val_lt x)⟩
  have hSfree : (S : Set ℕ).IsAPOfLengthFree k := by
    intro T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem : ∀ i < k, a + i * d ∈ T := fun i hi => by
      rw [hterms]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra h
      have he : d = 0 := by omega
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]; rintro _ ⟨i, -, rfl⟩; simp
        · exact Set.singleton_subset_iff.mpr (by simpa using hmem 0 (by omega))
      rw [hs] at hcard
      have h1k : (1 : ℕ∞) = (k : ℕ∞) := by simpa using hcard
      have : (1 : ℕ) = k := Nat.cast_injective h1k
      omega
    have ha_bd := Finset.mem_Icc.mp (hSsub (Finset.mem_coe.mp (hsub (by simpa using hmem 0 (by omega)))))
    have ha1_bd := Finset.mem_Icc.mp (hSsub (Finset.mem_coe.mp (hsub (by simpa using hmem 1 (by omega)))))
    have hdp : d < p := by omega
    have hd_ne : (d : ZMod p) ≠ 0 := by
      intro h0
      have hval := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt hdp, ZMod.val_zero] at hval
      omega
    exfalso
    refine hEfree ⟨((a - 1 : ℕ) : ZMod p), (d : ZMod p), hd_ne, fun i hi => ?_⟩
    obtain ⟨x, hxE, hxeq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hsub (hmem i hi)))
    have hx_eq : ((a - 1 : ℕ) : ZMod p) + (i : ZMod p) * (d : ZMod p) = x := by
      have hnat : (a - 1) + i * d = x.val := by omega
      have hcast := congrArg (Nat.cast (R := ZMod p)) hnat
      simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using hcast
    rwa [hx_eq]
  have hEr : E.card ≤ Erdos142.r k p := by
    rw [← hScard]
    change S.card ≤ sSup {Finset.card U | (U : Finset ℕ) (_ : U ⊆ Finset.Icc 1 p) (_ : (U : Set ℕ).IsAPOfLengthFree k)}
    refine le_csSup ⟨p, ?_⟩ ⟨S, hSsub, hSfree, rfl⟩
    rintro _ ⟨U, hU, -, rfl⟩
    exact (Finset.card_le_card hU).trans (by simp)
  have h2 : Erdos142.r k (2 * M) ≤ 2 * Erdos142.r k M := by
    have := r_subadd_gen k M M
    rw [show 2 * M = M + M by omega]
    omega
  exact hEr.trans ((r_mono k hpM).trans h2)

end W77P_Erdos142_variantslowerR1H2R3H1R2H1R1H2R2H2R1H2R3H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R1_H2_R3.H1 :=
  W77P_Erdos142_variantslowerR1H2R3H1R2H1R1H2R2H2R1H2R3H1.sol
