import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R2_H2_R1
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R2.H2.R2.H2.R1.H1

Credit: @DPS0340
-/

namespace W50P_Erdos142_variantslowerR1H2R3H1R2H1R2H2R2H2R1H1

open scoped BigOperators

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R2_H2_R1.H1 := by
  classical
  intro k N m hk hm A hA hfree
  let M : ℕ := 3 ^ m
  have hM : 0 < M := pow_pos (by norm_num) m
  let q : ℕ := (N + M - 1) / M
  by_cases hq0 : q = 0
  · have hN0 : N = 0 := by
      by_contra hne
      have : M ≤ N + M - 1 := by omega
      have : 1 ≤ (N + M - 1) / M := Nat.div_pos this hM
      omega
    have hA0 : A = ∅ := by
      ext x; simp only [Finset.notMem_empty, iff_false]
      intro hx; have := Finset.mem_range.mp (hA hx); omega
    refine ⟨∅, Finset.empty_subset _, ?_, ?_⟩
    · rintro ⟨a, d, _, hap⟩; simpa using hap 0 (by omega)
    · simp [hA0]
  · have hNqM : N ≤ q * M := by
      have h1 := Nat.div_add_mod (N + M - 1) M
      have h2 := Nat.mod_lt (N + M - 1) hM
      have h3 : M * q = q * M := mul_comm M q
      dsimp only [q] at h3 ⊢
      omega
    let block : ℕ → Finset ℕ := fun b => (Finset.range M).filter (fun r => b * M + r ∈ A)
    have hsub : A ⊆ (Finset.range q).biUnion (fun b => (block b).image (fun r => b * M + r)) := by
      intro x hx
      have hxN : x < N := Finset.mem_range.mp (hA hx)
      have hxq : x / M < q := Nat.div_lt_of_lt_mul (by linarith)
      refine Finset.mem_biUnion.mpr ⟨x / M, Finset.mem_range.mpr hxq, Finset.mem_image.mpr ⟨x % M, ?_, ?_⟩⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x hM), ?_⟩
        have hdm : x / M * M + x % M = x := by rw [mul_comm]; exact Nat.div_add_mod x M
        rwa [hdm]
      · rw [mul_comm]; exact Nat.div_add_mod x M
    have hle_sum : A.card ≤ ∑ b ∈ Finset.range q, (block b).card := by
      calc A.card ≤ ((Finset.range q).biUnion (fun b => (block b).image (fun r => b * M + r))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ b ∈ Finset.range q, ((block b).image (fun r => b * M + r)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ b ∈ Finset.range q, (block b).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
    have hne : (Finset.range q).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hq0)⟩
    obtain ⟨b₀, _, hmax⟩ := Finset.exists_max_image (Finset.range q) (fun b => (block b).card) hne
    refine ⟨block b₀, Finset.filter_subset _ _, ?_, ?_⟩
    · rintro ⟨a, d, hdpos, hap⟩
      refine hfree ⟨b₀ * M + a, d, hdpos, fun i hi => ?_⟩
      have hm' := (Finset.mem_filter.mp (hap i hi)).2
      rwa [show b₀ * M + a + i * d = b₀ * M + (a + i * d) by ring]
    · calc A.card ≤ ∑ b ∈ Finset.range q, (block b).card := hle_sum
        _ ≤ ∑ _b ∈ Finset.range q, (block b₀).card := Finset.sum_le_sum fun b hb => hmax b hb
        _ = q * (block b₀).card := by simp

end W50P_Erdos142_variantslowerR1H2R3H1R2H1R2H2R2H2R1H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R2_H2_R1.H1 :=
  W50P_Erdos142_variantslowerR1H2R3H1R2H1R2H2R2H2R1H1.sol
