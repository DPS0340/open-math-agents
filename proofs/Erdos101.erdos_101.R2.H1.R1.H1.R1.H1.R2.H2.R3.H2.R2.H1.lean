import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3_H2_R2
import Mathlib

-- Credit: @DPS0340

namespace OMA.Proof_Erdos101_Up79382_H1

open Finset
open scoped BigOperators Classical

private lemma cs_finset {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) := by
  have hnn : (0 : ℝ) ≤ ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 =
      2 * ((∑ i ∈ s, a i ^ 2) * (∑ j ∈ s, b j ^ 2) - (∑ i ∈ s, a i * b i) ^ 2) := by
    have hterm : ∀ i j : ι, (a i * b j - a j * b i) ^ 2 =
        a i ^ 2 * b j ^ 2 - 2 * ((a i * b i) * (a j * b j)) + a j ^ 2 * b i ^ 2 := fun i j => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

theorem solution_aux :
    OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3_H2_R2.H1 := by
  intro μ hμ
  refine ⟨μ ^ 4 / 8, by positivity, Nat.ceil (8 / μ ^ 4) + Nat.ceil (2 / μ ^ 2) + 2, ?_⟩
  intro X _ hN E hE _
  set n : ℝ := (Fintype.card X : ℝ)
  have hn_pos : 0 < n := by
    have : 2 ≤ Fintype.card X := by omega
    have : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast this
    linarith
  have hn_ge1 : 2 / μ ^ 2 ≤ n := by
    have h1 : (Nat.ceil (2 / μ ^ 2) : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast (show Nat.ceil (2 / μ ^ 2) ≤ Fintype.card X by omega)
    exact (Nat.le_ceil _).trans h1
  have hn_ge2 : 8 / μ ^ 4 ≤ n := by
    have h1 : (Nat.ceil (8 / μ ^ 4) : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast (show Nat.ceil (8 / μ ^ 4) ≤ Fintype.card X by omega)
    exact (Nat.le_ceil _).trans h1
  let d : X → ℕ := fun x => (E.filter (fun p => p.1 = x)).card
  have hsum_d : ∑ x : X, d x = E.card :=
    (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := E) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm
  have hE_le : (E.card : ℝ) ≤ n ^ 2 := by
    have h1 : E.card ≤ Fintype.card (X × X) := Finset.card_le_univ E
    rw [Fintype.card_prod, ← sq] at h1
    dsimp only [n]; exact_mod_cast h1
  -- Cherries: C = {(x, (y₁, y₂)) | y₁ ≠ y₂ ∧ (x, y₁) ∈ E ∧ (x, y₂) ∈ E}
  let C : Finset (X × (X × X)) :=
    (Finset.univ : Finset (X × (X × X))).filter (fun t => t.2.1 ≠ t.2.2 ∧ (t.1, t.2.1) ∈ E ∧ (t.1, t.2.2) ∈ E)
  have hC_by_x : C.card = ∑ x : X, d x * (d x - 1) := by
    have h1 : C.card = ∑ x : X, (C.filter (fun t => t.1 = x)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    rw [h1]
    apply Finset.sum_congr rfl; intro x _
    let Nx : Finset X := (E.filter (fun p => p.1 = x)).image Prod.snd
    have hNx_card : Nx.card = d x := by
      dsimp only [Nx, d]
      refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
      exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hab
    have hbij : (C.filter (fun t => t.1 = x)).card = Nx.offDiag.card := by
      refine Finset.card_bij (fun t _ => t.2) ?_ ?_ ?_
      · intro t ht
        rcases Finset.mem_filter.mp ht with ⟨htC, htx⟩
        rcases Finset.mem_filter.mp htC with ⟨_, hne, h1, h2⟩
        rw [htx] at h1 h2
        exact Finset.mem_offDiag.mpr ⟨Finset.mem_image.mpr ⟨(x, t.2.1), Finset.mem_filter.mpr ⟨h1, rfl⟩, rfl⟩,
          Finset.mem_image.mpr ⟨(x, t.2.2), Finset.mem_filter.mpr ⟨h2, rfl⟩, rfl⟩, hne⟩
      · intro a ha b hb hab
        exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hab
      · intro yy hyy
        rcases Finset.mem_offDiag.mp hyy with ⟨h1, h2, hne⟩
        obtain ⟨p₁, hp₁, hp₁y⟩ := Finset.mem_image.mp h1
        obtain ⟨p₂, hp₂, hp₂y⟩ := Finset.mem_image.mp h2
        rcases Finset.mem_filter.mp hp₁ with ⟨hp₁E, hp₁x⟩
        rcases Finset.mem_filter.mp hp₂ with ⟨hp₂E, hp₂x⟩
        have he1 : (x, yy.1) ∈ E := by rw [← hp₁y, ← hp₁x]; exact hp₁E
        have he2 : (x, yy.2) ∈ E := by rw [← hp₂y, ← hp₂x]; exact hp₂E
        exact ⟨(x, yy), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, he1, he2⟩, rfl⟩, rfl⟩
    rw [hbij, Finset.offDiag_card, hNx_card]
    zify [show d x ≤ d x * d x from Nat.le_mul_self (d x)]
    have hge : d x ≤ d x * d x := Nat.le_mul_self (d x)
    rcases eq_or_ne (d x) 0 with h0 | hne
    · simp [h0]
    · zify [show 1 ≤ d x by omega]; ring
  let offY : Finset (X × X) := (Finset.univ : Finset X).offDiag
  let c : X × X → ℕ := fun yy => (Finset.univ.filter (fun x : X => (x, yy.1) ∈ E ∧ (x, yy.2) ∈ E)).card
  have hC_by_y : C.card = ∑ yy ∈ offY, c yy := by
    have h1 : C.card = ∑ yy ∈ offY, (C.filter (fun t => t.2 = yy)).card :=
      Finset.card_eq_sum_card_fiberwise (fun t ht => by
        have hne := (Finset.mem_filter.mp ht).2.1
        exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩)
    rw [h1]
    apply Finset.sum_congr rfl; intro yy hyy
    have hne : yy.1 ≠ yy.2 := (Finset.mem_offDiag.mp hyy).2.2
    refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htC, hty⟩
      rcases Finset.mem_filter.mp htC with ⟨_, _, h1, h2⟩
      rw [hty] at h1 h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
    · intro a ha b hb hab
      exact Prod.ext hab ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨_, h1, h2⟩
      exact ⟨(x, yy), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, h1, h2⟩, rfl⟩, rfl⟩
  let Q := (E ×ˢ E).filter (fun q => q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2 ∧
    (q.1.1, q.2.2) ∈ E ∧ (q.2.1, q.1.2) ∈ E)
  have hQ_by_y : Q.card = ∑ yy ∈ offY, c yy * (c yy - 1) := by
    have h1 : Q.card = ∑ yy ∈ offY, (Q.filter (fun q => (q.1.2, q.2.2) = yy)).card :=
      Finset.card_eq_sum_card_fiberwise (fun q hq => by
        have hne := (Finset.mem_filter.mp hq).2.2.1
        exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩)
    rw [h1]
    apply Finset.sum_congr rfl; intro yy hyy
    have hne_y : yy.1 ≠ yy.2 := (Finset.mem_offDiag.mp hyy).2.2
    let Sxy : Finset X := Finset.univ.filter (fun x : X => (x, yy.1) ∈ E ∧ (x, yy.2) ∈ E)
    have hbij : (Q.filter (fun q => (q.1.2, q.2.2) = yy)).card = Sxy.offDiag.card := by
      refine Finset.card_bij (fun q _ => (q.1.1, q.2.1)) ?_ ?_ ?_
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqQ, hqy⟩
        rcases Finset.mem_filter.mp hqQ with ⟨hqEE, hxne, _, h12, h21⟩
        rcases Finset.mem_product.mp hqEE with ⟨h11, h22⟩
        have hy1 : q.1.2 = yy.1 := (Prod.mk.inj hqy).1
        have hy2 : q.2.2 = yy.2 := (Prod.mk.inj hqy).2
        have h11' : (q.1.1, yy.1) ∈ E := by rw [← hy1]; exact h11
        have h22' : (q.2.1, yy.2) ∈ E := by rw [← hy2]; exact h22
        rw [hy1] at h21
        rw [hy2] at h12
        exact Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h11', h12⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h21, h22'⟩, hxne⟩
      · intro a ha b hb hab
        have h1 : a.1.1 = b.1.1 := (Prod.mk.inj hab).1
        have h2 : a.2.1 = b.2.1 := (Prod.mk.inj hab).2
        have hy : (a.1.2, a.2.2) = (b.1.2, b.2.2) :=
          (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
        exact Prod.ext (Prod.ext h1 (Prod.mk.inj hy).1) (Prod.ext h2 (Prod.mk.inj hy).2)
      · intro xx hxx
        rcases Finset.mem_offDiag.mp hxx with ⟨h1, h2, hxne⟩
        rcases Finset.mem_filter.mp h1 with ⟨_, h11, h12⟩
        rcases Finset.mem_filter.mp h2 with ⟨_, h21, h22⟩
        refine ⟨((xx.1, yy.1), (xx.2, yy.2)), ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨h11, h22⟩, hxne, hne_y, h12, h21⟩, rfl⟩
    rw [hbij, Finset.offDiag_card]
    change Sxy.card * Sxy.card - Sxy.card = Sxy.card * (Sxy.card - 1)
    rcases eq_or_ne Sxy.card 0 with h0 | hne
    · simp [h0]
    · zify [show Sxy.card ≤ Sxy.card * Sxy.card from Nat.le_mul_self _, show 1 ≤ Sxy.card by omega]; ring
  -- Cauchy-Schwarz 1: C ≥ (μ^2 / 2) * n^3
  have hC_real : (C.card : ℝ) = ∑ x : X, ((d x : ℝ) ^ 2 - (d x : ℝ)) := by
    rw [hC_by_x, Nat.cast_sum]
    apply Finset.sum_congr rfl; intro x _
    rcases eq_or_ne (d x) 0 with h0 | hne
    · simp [h0]
    · rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d x), Nat.cast_one]; ring
  have hsum_d_sq : (E.card : ℝ) ^ 2 ≤ n * ∑ x : X, (d x : ℝ) ^ 2 := by
    have hcs := cs_finset (Finset.univ : Finset X) (fun _ => (1 : ℝ)) (fun x => (d x : ℝ))
    have hsumR : ∑ x : X, (d x : ℝ) = (E.card : ℝ) := by exact_mod_cast hsum_d
    simpa [n, hsumR] using hcs
  have hC_lb : (μ ^ 2 / 2) * n ^ 3 ≤ (C.card : ℝ) := by
    rw [hC_real, Finset.sum_sub_distrib]
    have hsumR : ∑ x : X, (d x : ℝ) = (E.card : ℝ) := by exact_mod_cast hsum_d
    rw [hsumR]
    have h1 : μ ^ 2 * n ^ 3 ≤ ∑ x : X, (d x : ℝ) ^ 2 := by
      have hsq : μ ^ 2 * n ^ 4 ≤ (E.card : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hE 2
        linarith
      nlinarith
    have h2 : n ^ 2 ≤ (μ ^ 2 / 2) * n ^ 3 := by
      have hmul : 2 ≤ n * μ ^ 2 := (div_le_iff₀ (by positivity)).mp hn_ge1
      nlinarith
    linarith
  have hC_ub : (C.card : ℝ) ≤ n ^ 3 := by
    have hle : C.card ≤ Fintype.card (X × (X × X)) := Finset.card_le_univ C
    rw [Fintype.card_prod, Fintype.card_prod] at hle
    have hleR : (C.card : ℝ) ≤ n * (n * n) := by dsimp only [n]; exact_mod_cast hle
    linarith
  -- Cauchy-Schwarz 2: Q ≥ (μ^4 / 8) * n^4
  have hQ_real : (Q.card : ℝ) = ∑ yy ∈ offY, ((c yy : ℝ) ^ 2 - (c yy : ℝ)) := by
    rw [hQ_by_y, Nat.cast_sum]
    apply Finset.sum_congr rfl; intro yy _
    rcases eq_or_ne (c yy) 0 with h0 | hne
    · simp [h0]
    · rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ c yy), Nat.cast_one]; ring
  have hoff_card : (offY.card : ℝ) ≤ n ^ 2 := by
    have h1 : offY.card ≤ Fintype.card (X × X) := Finset.card_le_univ offY
    rw [Fintype.card_prod, ← sq] at h1
    dsimp only [n]; exact_mod_cast h1
  have hsum_c_sq : (C.card : ℝ) ^ 2 ≤ n ^ 2 * ∑ yy ∈ offY, (c yy : ℝ) ^ 2 := by
    have hcs := cs_finset offY (fun _ => (1 : ℝ)) (fun yy => (c yy : ℝ))
    have hsumR : ∑ yy ∈ offY, (c yy : ℝ) = (C.card : ℝ) := by exact_mod_cast hC_by_y.symm
    have h1 : (C.card : ℝ) ^ 2 ≤ (offY.card : ℝ) * ∑ yy ∈ offY, (c yy : ℝ) ^ 2 := by
      simpa [hsumR] using hcs
    exact h1.trans (mul_le_mul_of_nonneg_right hoff_card (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [hQ_real, Finset.sum_sub_distrib]
  have hsumcR : ∑ yy ∈ offY, (c yy : ℝ) = (C.card : ℝ) := by exact_mod_cast hC_by_y.symm
  rw [hsumcR]
  have h1 : (μ ^ 4 / 4) * n ^ 4 ≤ ∑ yy ∈ offY, (c yy : ℝ) ^ 2 := by
    have hC2 : (μ ^ 4 / 4) * n ^ 6 ≤ (C.card : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hC_lb 2
      linarith
    have hmul : n ^ 2 * ((μ ^ 4 / 4) * n ^ 4) ≤ n ^ 2 * ∑ yy ∈ offY, (c yy : ℝ) ^ 2 := by linarith
    exact le_of_mul_le_mul_left hmul (by positivity)
  have h2 : n ^ 3 ≤ (μ ^ 4 / 8) * n ^ 4 := by
    have hmul : 8 ≤ n * μ ^ 4 := (div_le_iff₀ (by positivity)).mp hn_ge2
    nlinarith
  linarith

end OMA.Proof_Erdos101_Up79382_H1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3_H2_R2.H1 :=
  OMA.Proof_Erdos101_Up79382_H1.solution_aux
