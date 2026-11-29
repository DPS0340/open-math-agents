import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2_H3_R2_H2_R1

/-!
# Proof of Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R2.H3.R2.H2.R1.H1

Let `A = f.sylvester g m n`. By rank-nullity on `Aᵀ.mulVecLin`,
`Module.finrank ℝ (LinearMap.ker Aᵀ.mulVecLin) = m + n - A.rank`.
For each `x ∈ S`, define `v x : Fin (m + n) → ℝ` by `v (some t) i = t ^ (i : ℕ)` and
`v none i = if (i : ℕ) = m + n - 1 then 1 else 0`.
1. Every `v x` (`x ∈ S`) lies in `ker Aᵀ.mulVecLin` because `f.eval t = g.eval t = 0` for
   `some t ∈ S` and `f.coeff m = g.coeff n = 0` when `none ∈ S`.
2. The vectors `{v x | x ∈ S}` are linearly independent: any linear relation `∑ x ∈ S, c x • v x = 0`
   annihilates `P ↦ ∑_{some t ∈ S} c (some t) * P.eval t + (if none ∈ S then c none * P.coeff (m+n-1) else 0)`
   for every `P : ℝ[X]` of degree `< m + n`. Testing Lagrange products `∏_{t ≠ t₀} (X - C t)`
   forces `c (some t₀) = 0` for all `some t₀ ∈ S`, and then entry `m + n - 1` forces `c none = 0`.
Hence `S.card ≤ finrank (ker Aᵀ.mulVecLin) = m + n - A.rank`.
-/

namespace OMA.Proof_Erdos101_Up100921_H1

open Finset Polynomial Matrix
open scoped Classical BigOperators

theorem solution_aux :
    OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2_H3_R2_H2_R1.H1 := by
  intro m n f g S hfm hgn hScard hroots hinf
  by_cases hmn0 : m + n = 0
  · have : S.card = 0 := by omega
    omega
  have hmn_pos : 0 < m + n := by omega
  let A : Matrix (Fin (m + n)) (Fin (m + n)) ℝ := f.sylvester g m n
  let v : Option ℝ → (Fin (m + n) → ℝ) := fun x i =>
    match x with
    | some t => t ^ (i : ℕ)
    | none => if (i : ℕ) = m + n - 1 then 1 else 0
  -- Step 1: Each v x (x ∈ S) lies in ker Aᵀ.mulVecLin
  have hker : ∀ x ∈ S, v x ∈ LinearMap.ker Aᵀ.mulVecLin := by
    intro x hx
    rw [LinearMap.mem_ker]
    ext j
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
    cases x with
    | some t =>
      obtain ⟨hft, hgt⟩ := hroots t hx
      refine Fin.addCases (m := m) (n := n) ?_ ?_ j
      · intro j₁
        have hcol : ∀ i : Fin (m + n),
            A i (Fin.castAdd n j₁) * t ^ (i : ℕ) =
              if j₁.val ≤ i.val ∧ i.val ≤ j₁.val + n then g.coeff (i.val - j₁.val) * t ^ i.val else 0 := by
          intro i
          dsimp only [A, Polynomial.sylvester]
          rw [Matrix.of_apply, Fin.addCases_left]
          simp only [Set.mem_Icc]
          split_ifs <;> ring
        simp_rw [v, hcol]
        rw [← Finset.sum_filter]
        have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin (m + n) => j₁.val ≤ i.val ∧ i.val ≤ j₁.val + n),
              g.coeff (i.val - j₁.val) * t ^ i.val =
            ∑ k ∈ Finset.range (n + 1), g.coeff k * t ^ (j₁.val + k) := by
          refine Finset.sum_bij (fun i _ => i.val - j₁.val) ?_ ?_ ?_ ?_
          · intro i hi
            rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
            exact Finset.mem_range.mpr (by omega)
          · intro i₁ h1 i₂ h2 heq
            have h1' := (Finset.mem_filter.mp h1).2.1
            have h2' := (Finset.mem_filter.mp h2).2.1
            exact Fin.ext (by omega)
          · intro k hk
            have hk_lt : k < n + 1 := Finset.mem_range.mp hk
            have hlt : j₁.val + k < m + n := by omega
            refine ⟨⟨j₁.val + k, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega⟩
          · intro i hi
            have h1 := (Finset.mem_filter.mp hi).2.1
            congr 2; omega
        rw [hbij]
        have hfact : ∑ k ∈ Finset.range (n + 1), g.coeff k * t ^ (j₁.val + k) =
            t ^ j₁.val * ∑ k ∈ Finset.range (n + 1), g.coeff k * t ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by rw [pow_add]; ring
        rw [hfact, ← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hgn), hgt, mul_zero]
      · intro j₁
        have hcol : ∀ i : Fin (m + n),
            A i (Fin.natAdd m j₁) * t ^ (i : ℕ) =
              if j₁.val ≤ i.val ∧ i.val ≤ j₁.val + m then f.coeff (i.val - j₁.val) * t ^ i.val else 0 := by
          intro i
          dsimp only [A, Polynomial.sylvester]
          rw [Matrix.of_apply, Fin.addCases_right]
          simp only [Set.mem_Icc]
          split_ifs <;> ring
        simp_rw [v, hcol]
        rw [← Finset.sum_filter]
        have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin (m + n) => j₁.val ≤ i.val ∧ i.val ≤ j₁.val + m),
              f.coeff (i.val - j₁.val) * t ^ i.val =
            ∑ k ∈ Finset.range (m + 1), f.coeff k * t ^ (j₁.val + k) := by
          refine Finset.sum_bij (fun i _ => i.val - j₁.val) ?_ ?_ ?_ ?_
          · intro i hi
            rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
            exact Finset.mem_range.mpr (by omega)
          · intro i₁ h1 i₂ h2 heq
            have h1' := (Finset.mem_filter.mp h1).2.1
            have h2' := (Finset.mem_filter.mp h2).2.1
            exact Fin.ext (by omega)
          · intro k hk
            have hk_lt : k < m + 1 := Finset.mem_range.mp hk
            have hlt : j₁.val + k < m + n := by omega
            refine ⟨⟨j₁.val + k, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega⟩
          · intro i hi
            have h1 := (Finset.mem_filter.mp hi).2.1
            congr 2; omega
        rw [hbij]
        have hfact : ∑ k ∈ Finset.range (m + 1), f.coeff k * t ^ (j₁.val + k) =
            t ^ j₁.val * ∑ k ∈ Finset.range (m + 1), f.coeff k * t ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by rw [pow_add]; ring
        rw [hfact, ← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hfm), hft, mul_zero]
    | none =>
      obtain ⟨hfm0, hgn0⟩ := hinf hx
      let i_last : Fin (m + n) := ⟨m + n - 1, by omega⟩
      have hsum_last : ∑ i : Fin (m + n), A i j * v none i = A i_last j := by
        rw [Finset.sum_eq_single i_last]
        · simp [v, i_last]
        · intro i _ hi
          have hne : i.val ≠ m + n - 1 := fun h => hi (Fin.ext h)
          simp [v, hne]
        · intro h; exact absurd (Finset.mem_univ i_last) h
      rw [hsum_last]
      refine Fin.addCases (m := m) (n := n) ?_ ?_ j
      · intro j₁
        dsimp only [A, Polynomial.sylvester, i_last]
        rw [Matrix.of_apply, Fin.addCases_left]
        simp only [Set.mem_Icc]
        split_ifs with h
        · have heq : m + n - 1 - j₁.val = n := by omega
          rw [heq]; exact hgn0
        · rfl
      · intro j₁
        dsimp only [A, Polynomial.sylvester, i_last]
        rw [Matrix.of_apply, Fin.addCases_right]
        simp only [Set.mem_Icc]
        split_ifs with h
        · have heq : m + n - 1 - j₁.val = m := by omega
          rw [heq]; exact hfm0
        · rfl
  -- Step 2: The vectors {v x | x ∈ S} are linearly independent
  have hli : LinearIndependent ℝ (fun x : S => (⟨v x.1, hker x.1 x.2⟩ : LinearMap.ker Aᵀ.mulVecLin)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hvec : ∀ i : Fin (m + n), ∑ x : S, c x * v x.1 i = 0 := by
      intro i
      have h1 := congrArg (fun z : LinearMap.ker Aᵀ.mulVecLin => z.1 i) hc
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] at h1
      exact h1
    have hpoly : ∀ P : ℝ[X], P.natDegree < m + n →
        ∑ x : S, c x * (match x.1 with | some t => P.eval t | none => P.coeff (m + n - 1)) = 0 := by
      intro P hPdeg
      have h0 : ∑ i : Fin (m + n), P.coeff i.val * (∑ x : S, c x * v x.1 i) = 0 := by
        refine Finset.sum_eq_zero fun i _ => by rw [hvec i, mul_zero]
      have hswap : ∑ i : Fin (m + n), P.coeff i.val * (∑ x : S, c x * v x.1 i) =
          ∑ x : S, c x * (∑ i : Fin (m + n), P.coeff i.val * v x.1 i) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring
      rw [hswap] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      cases hx1 : x.1 with
      | some t =>
        simp only [v]
        rw [Polynomial.eval_eq_sum_range' hPdeg]
        exact (Fin.sum_univ_eq_sum_range (fun i => P.coeff i * t ^ i) (m + n)).symm
      | none =>
        let i_last : Fin (m + n) := ⟨m + n - 1, by omega⟩
        rw [Finset.sum_eq_single i_last]
        · simp [v, i_last]
        · intro i _ hi
          have hne : i.val ≠ m + n - 1 := fun h => hi (Fin.ext h)
          simp [v, hne]
        · intro h; exact absurd (Finset.mem_univ i_last) h
    let Sfin : Finset ℝ := S.filterMap id (fun _ _ _ h1 h2 =>
      (Option.mem_def.mp h1).trans (Option.mem_def.mp h2).symm)
    have hSfin_mem : ∀ t : ℝ, t ∈ Sfin ↔ some t ∈ S := by
      intro t; simp [Sfin]
    have hSfin_card : Sfin.card + (if none ∈ S then 1 else 0) = S.card := by
      let Snone : Finset (Option ℝ) := if none ∈ S then ({none} : Finset (Option ℝ)) else ∅
      have hdisj : Disjoint (Sfin.image some) Snone := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        rcases Finset.mem_image.mp h1 with ⟨t, _, rfl⟩
        dsimp only [Snone] at h2
        split_ifs at h2 with hn
        · simp at h2
        · exact absurd h2 (Finset.notMem_empty _)
      have hunion : Sfin.image some ∪ Snone = S := by
        ext x
        cases x with
        | some t =>
          simp only [Finset.mem_union, Finset.mem_image, hSfin_mem]
          constructor
          · rintro (⟨t', ht', heq⟩ | h2)
            · rcases Option.some.inj heq with rfl; exact ht'
            · dsimp only [Snone] at h2
              split_ifs at h2 with hn
              · simp at h2
              · exact absurd h2 (Finset.notMem_empty _)
          · intro ht; exact Or.inl ⟨t, ht, rfl⟩
        | none =>
          simp only [Finset.mem_union, Finset.mem_image]
          constructor
          · rintro (⟨_, _, heq⟩ | h2)
            · simp at heq
            · dsimp only [Snone] at h2
              split_ifs at h2 with hn
              · exact hn
              · exact absurd h2 (Finset.notMem_empty _)
          · intro hn; exact Or.inr (by dsimp only [Snone]; rw [if_pos hn]; exact Finset.mem_singleton_self none)
      have himg : (Sfin.image some).card = Sfin.card :=
        Finset.card_image_of_injective _ (Option.some_injective ℝ)
      have hc := Finset.card_union_of_disjoint hdisj
      rw [hunion, himg] at hc
      dsimp only [Snone] at hc
      split_ifs at hc with hn
      · rw [Finset.card_singleton] at hc; rw [if_pos hn]; exact hc.symm
      · rw [Finset.card_empty] at hc; rw [if_neg hn]; exact hc.symm
    have hcsome : ∀ x : S, ∀ t₀ : ℝ, x.1 = some t₀ → c x = 0 := by
      intro x t₀ hxt
      have ht0 : t₀ ∈ Sfin := (hSfin_mem t₀).mpr (hxt ▸ x.2)
      let P : ℝ[X] := ∏ t ∈ Sfin.erase t₀, (Polynomial.X - Polynomial.C t)
      have hPdeg : P.natDegree ≤ (Sfin.erase t₀).card := by
        calc P.natDegree
            ≤ ∑ t ∈ Sfin.erase t₀, (Polynomial.X - Polynomial.C t : ℝ[X]).natDegree :=
              Polynomial.natDegree_prod_le (Sfin.erase t₀) (fun t => (Polynomial.X - Polynomial.C t : ℝ[X]))
          _ ≤ ∑ _t ∈ Sfin.erase t₀, 1 := Finset.sum_le_sum fun t _ => by
              rw [Polynomial.natDegree_X_sub_C]
          _ = (Sfin.erase t₀).card := by simp
      have hcard_er : (Sfin.erase t₀).card = Sfin.card - 1 := Finset.card_erase_of_mem ht0
      have hPdeg_lt : P.natDegree < m + n := by
        have : Sfin.card ≤ S.card := by omega
        have : 1 ≤ Sfin.card := Finset.card_pos.mpr ⟨t₀, ht0⟩
        omega
      have hP_eval0 : ∀ t ∈ Sfin, t ≠ t₀ → P.eval t = 0 := by
        intro t ht hne
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, ht⟩) (by simp)
      have hP_eval_ne : P.eval t₀ ≠ 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_ne_zero_iff.mpr fun t ht => by
          have hne : t ≠ t₀ := (Finset.mem_erase.mp ht).1
          simp [sub_ne_zero.mpr hne.symm]
      have hP_top : none ∈ S → P.coeff (m + n - 1) = 0 := by
        intro hnone
        have hlt_top : P.natDegree < m + n - 1 := by
          rw [if_pos hnone] at hSfin_card
          have : 1 ≤ Sfin.card := Finset.card_pos.mpr ⟨t₀, ht0⟩
          omega
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt_top
      have h0 := hpoly P hPdeg_lt
      rw [Finset.sum_eq_single x] at h0
      · rw [hxt] at h0
        exact (mul_eq_zero.mp h0).resolve_right hP_eval_ne
      · intro y _ hy
        cases hy1 : y.1 with
        | some t =>
          dsimp only
          have hne : t ≠ t₀ := fun h => hy (Subtype.ext (by rw [hy1, hxt, h]))
          rw [hP_eval0 t ((hSfin_mem t).mpr (hy1 ▸ y.2)) hne, mul_zero]
        | none =>
          dsimp only
          rw [hP_top (hy1 ▸ y.2), mul_zero]
      · intro h; exact absurd (Finset.mem_univ x) h
    intro x
    cases hx1 : x.1 with
    | some t₀ => exact hcsome x t₀ hx1
    | none =>
      let i_last : Fin (m + n) := ⟨m + n - 1, by omega⟩
      have h0 := hvec i_last
      rw [Finset.sum_eq_single x] at h0
      · simp [hx1, v, i_last] at h0; exact h0
      · intro y _ hy
        cases hy1 : y.1 with
        | some t => rw [hcsome y t hy1, zero_mul]
        | none => exact absurd (Subtype.ext (by rw [hy1, hx1])) hy
      · intro h; exact absurd (Finset.mem_univ x) h
  -- Step 3: Card ≤ finrank(ker Aᵀ.mulVecLin) = m + n - A.rank
  have hcard_le_ker : S.card ≤ Module.finrank ℝ (LinearMap.ker Aᵀ.mulVecLin) := by
    have h1 := hli.fintype_card_le_finrank
    simpa only [Fintype.card_coe] using h1
  have hrn := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
  have hfin_dom : Module.finrank ℝ (Fin (m + n) → ℝ) = m + n := by
    simp [Module.finrank_pi]
  have hrank_eq : Module.finrank ℝ (LinearMap.range Aᵀ.mulVecLin) = A.rank := by
    rw [← Matrix.rank_transpose A]
    rfl
  change S.card ≤ m + n - A.rank
  rw [hrank_eq, hfin_dom] at hrn
  omega

end OMA.Proof_Erdos101_Up100921_H1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2_H3_R2_H2_R1.H1 :=
  OMA.Proof_Erdos101_Up100921_H1.solution_aux
