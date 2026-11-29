import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R3
import Mathlib

-- Credit: @DPS0340

namespace OMA.Proof_Erdos101_Up71670

open EuclideanGeometry Finset
open scoped Classical

theorem solution_aux :
    OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R3.H1 := by
  intro s hs
  let M : ℕ := 32 * s
  have hM_pos : 0 < M := by omega
  refine ⟨2 * M, ?_⟩
  intro T hT
  have hT_pos : 0 < T.card := by omega
  -- Avoid all pairwise slopes so p ↦ p 0 + a * p 1 is injective on T
  let Bad : Finset ℝ :=
    ((T ×ˢ T).filter (fun pq => pq.1 1 ≠ pq.2 1)).image
      (fun pq => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1))
  let a : ℝ := if h : Bad.Nonempty then Bad.max' h + 1 else 0
  have ha_not_mem : a ∉ Bad := by
    intro hmem
    have hne : Bad.Nonempty := ⟨a, hmem⟩
    have ha_eq : a = Bad.max' hne + 1 := dif_pos hne
    have hle : a ≤ Bad.max' hne := Finset.le_max' Bad a hmem
    linarith
  let φ : ℝ² → ℝ := fun p => p 0 + a * p 1
  have hφ_inj : ∀ p ∈ T, ∀ q ∈ T, φ p = φ q → p = q := by
    intro p hp q hq heq
    by_cases h1 : p 1 = q 1
    · have h0 : p 0 = q 0 := by
        dsimp only [φ] at heq
        rw [h1] at heq
        linarith
      ext i
      fin_cases i
      · exact h0
      · exact h1
    · exfalso
      apply ha_not_mem
      rw [Finset.mem_image]
      refine ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, h1⟩, ?_⟩
      have hsub : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
      rw [div_eq_iff hsub]
      dsimp only [φ] at heq
      linarith
  -- Rank of p in T under φ
  let rk : ℝ² → ℕ := fun p => (T.filter (fun q => φ q < φ p)).card
  have hrk_lt : ∀ p ∈ T, rk p < T.card := by
    intro p hp
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro heq
    have hmem : p ∈ T.filter (fun q => φ q < φ p) := heq.symm ▸ hp
    exact lt_irrefl (φ p) (Finset.mem_filter.mp hmem).2
  have hrk_mono : ∀ p ∈ T, ∀ q ∈ T, φ p < φ q → rk p < rk q := by
    intro p hp q hq hlt
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrT, hrlt⟩
      exact Finset.mem_filter.mpr ⟨hrT, lt_trans hrlt hlt⟩
    · intro heq
      have hp_rhs : p ∈ T.filter (fun r => φ r < φ q) := Finset.mem_filter.mpr ⟨hp, hlt⟩
      have hp_lhs : p ∈ T.filter (fun r => φ r < φ p) := heq ▸ hp_rhs
      exact lt_irrefl (φ p) (Finset.mem_filter.mp hp_lhs).2
  have hrk_inj : Set.InjOn rk (T : Set ℝ²) := by
    intro p hp q hq heq
    rcases lt_trichotomy (φ p) (φ q) with hlt | hφ | hgt
    · exact absurd heq (ne_of_lt (hrk_mono p hp q hq hlt))
    · exact hφ_inj p hp q hq hφ
    · exact absurd heq (ne_of_gt (hrk_mono q hq p hp hgt))
  have hrk_lt_iff : ∀ p ∈ T, ∀ q ∈ T, rk p < rk q → φ p < φ q := by
    intro p hp q hq hlt
    rcases lt_trichotomy (φ p) (φ q) with h | hφ | hgt
    · exact h
    · have hpq := hφ_inj p hp q hq hφ
      subst hpq; exact absurd hlt (lt_irrefl _)
    · have := hrk_mono q hq p hp hgt
      omega
  -- Bucket assignment f p = (rk p * M) / T.card
  let f : ℝ² → ℕ := fun p => (rk p * M) / T.card
  refine ⟨a, f, ?_, ?_, ?_⟩
  · intro p hp
    dsimp only [f]
    rw [Nat.div_lt_iff_lt_mul hT_pos, mul_comm (32 * s)]
    exact Nat.mul_lt_mul_of_pos_right (hrk_lt p hp) hM_pos
  · intro p hp q hq hlt
    have hrk : rk p < rk q := by
      by_contra hge
      push_neg at hge
      have hle : f q ≤ f p := Nat.div_le_div_right (Nat.mul_le_mul_right M hge)
      omega
    exact hrk_lt_iff p hp q hq hrk
  · -- Each bucket has card ≤ T.card / M + 2
    have hbucket : ∀ i ∈ Finset.range M,
        (T.filter (fun p => f p = i)).card ≤ T.card / M + 2 := by
      intro i _
      let lo : ℕ := (i * T.card) / M
      have hcard_le :
          (T.filter (fun p => f p = i)).card ≤ (Finset.Ico lo (lo + (T.card / M + 2))).card := by
        apply Finset.card_le_card_of_injOn rk
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpT, hfp⟩
          dsimp only [f] at hfp
          have hdiv := Nat.div_add_mod (rk p * M) T.card
          have hmod := Nat.mod_lt (rk p * M) hT_pos
          rw [hfp] at hdiv
          have hlow : i * T.card ≤ rk p * M := by
            rw [mul_comm i T.card]; omega
          have hhigh : rk p * M < (i + 1) * T.card := by
            rw [add_mul, one_mul, mul_comm i T.card]; omega
          have hlo1 : lo * M ≤ i * T.card := Nat.div_mul_le_self (i * T.card) M
          have hlo2 : i * T.card < (lo + 1) * M := by
            have hd := Nat.div_add_mod (i * T.card) M
            have hm := Nat.mod_lt (i * T.card) hM_pos
            dsimp only [lo]
            rw [add_mul, one_mul, mul_comm (i * T.card / M) M]; omega
          have hq2 : T.card < (T.card / M + 1) * M := by
            have hd := Nat.div_add_mod T.card M
            have hm := Nat.mod_lt T.card hM_pos
            rw [add_mul, one_mul, mul_comm (T.card / M) M]; omega
          have hrk_ge : lo ≤ rk p := Nat.le_of_mul_le_mul_right (hlo1.trans hlow) hM_pos
          have hrk_lt_ub : rk p < lo + (T.card / M + 2) := by
            apply Nat.lt_of_mul_lt_mul_right (a := M)
            have h1 : (lo + (T.card / M + 2)) * M = (lo + 1) * M + (T.card / M + 1) * M := by ring
            have h2 : (i + 1) * T.card = i * T.card + T.card := by ring
            omega
          exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨hrk_ge, hrk_lt_ub⟩)
        · exact hrk_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
      simpa [Nat.card_Ico] using hcard_le
    have hsum_le :
        (∑ i ∈ Finset.range M, (T.filter (fun p => f p = i)).card ^ 2) ≤
          M * (T.card / M + 2) ^ 2 := by
      calc (∑ i ∈ Finset.range M, (T.filter (fun p => f p = i)).card ^ 2)
          ≤ ∑ _i ∈ Finset.range M, (T.card / M + 2) ^ 2 :=
            Finset.sum_le_sum fun i hi => Nat.pow_le_pow_left (hbucket i hi) 2
        _ = M * (T.card / M + 2) ^ 2 := by simp
    have hmul : 4 * s * (∑ i ∈ Finset.range M, (T.filter (fun p => f p = i)).card ^ 2) ≤
        4 * s * (M * (T.card / M + 2) ^ 2) := Nat.mul_le_mul_left _ hsum_le
    have h8 : 8 * (4 * s * (M * (T.card / M + 2) ^ 2)) = (M * (T.card / M + 2)) ^ 2 := by
      dsimp only [M]; ring
    have hMdiv : M * (T.card / M) ≤ T.card := Nat.mul_div_le T.card M
    have hlin : M * (T.card / M + 2) ≤ 2 * T.card := by
      have : M * (T.card / M + 2) = M * (T.card / M) + 2 * M := by ring
      omega
    have hsq : (M * (T.card / M + 2)) ^ 2 ≤ (2 * T.card) ^ 2 := Nat.pow_le_pow_left hlin 2
    have hfinal : 8 * (4 * s * (M * (T.card / M + 2) ^ 2)) ≤ 8 * T.card ^ 2 := by
      rw [h8]
      calc (M * (T.card / M + 2)) ^ 2 ≤ (2 * T.card) ^ 2 := hsq
        _ = 4 * T.card ^ 2 := by ring
        _ ≤ 8 * T.card ^ 2 := by nlinarith
    have h8le : 8 * (4 * s * (∑ i ∈ Finset.range M, (T.filter (fun p => f p = i)).card ^ 2)) ≤
        8 * T.card ^ 2 := (Nat.mul_le_mul_left 8 hmul).trans hfinal
    change 4 * s * (∑ i ∈ Finset.range M, (T.filter (fun p => f p = i)).card ^ 2) ≤ T.card ^ 2
    omega

end OMA.Proof_Erdos101_Up71670

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R3.H1 :=
  OMA.Proof_Erdos101_Up71670.solution_aux
