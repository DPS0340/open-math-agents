import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R3_H2_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R1.H2.R1.H2.R3.H2.R1.H1

Credit: @DPS0340
-/

namespace W61P_Erdos396_R3H2R1H2R2H3R1H2R1H2R3H2R1H1

open scoped BigOperators

theorem sol : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R3_H2_R1.H1 := by
  classical
  intro k T D b S hS hcard
  let bad := (Finset.range T).filter (fun t => ∃ p ∈ S, ∃ i ≤ k, D * (b + t) ≡ i + 1 [MOD p])
  have hcov : bad ⊆ S.biUnion (fun p => (Finset.range (k + 1)).biUnion
      (fun i => (Finset.range T).filter (fun t => D * (b + t) ≡ i + 1 [MOD p]))) := by
    intro t ht
    obtain ⟨htR, p, hpS, i, hik, hmod⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_biUnion.mpr ⟨p, hpS, Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨htR, hmod⟩⟩⟩
  have huniq : ∀ p ∈ S, ∀ i ∈ Finset.range (k + 1),
      ((Finset.range T).filter (fun t => D * (b + t) ≡ i + 1 [MOD p])).card ≤ 1 := by
    intro p hpS i _
    obtain ⟨hp, hTp, hndvd⟩ := hS p hpS
    refine Finset.card_le_one.mpr fun t₁ ht₁ t₂ ht₂ => ?_
    obtain ⟨ht₁R, hm₁⟩ := Finset.mem_filter.mp ht₁
    obtain ⟨ht₂R, hm₂⟩ := Finset.mem_filter.mp ht₂
    have ht₁lt : t₁ < T := Finset.mem_range.mp ht₁R
    have ht₂lt : t₂ < T := Finset.mem_range.mp ht₂R
    have hmeq : D * (b + t₁) ≡ D * (b + t₂) [MOD p] := hm₁.trans hm₂.symm
    have hsub_dvd : ∀ u v, u ≤ v → v < T → D * (b + u) ≡ D * (b + v) [MOD p] → u = v := by
      intro u v huv hvT hmod
      have hle : D * (b + u) ≤ D * (b + v) := Nat.mul_le_mul_left D (by omega)
      have hdvd : p ∣ D * (b + v) - D * (b + u) := (Nat.modEq_iff_dvd' hle).mp hmod
      have heq : D * (b + v) - D * (b + u) = D * (v - u) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.add_sub_add_left, ← Nat.mul_sub]
      rw [heq] at hdvd
      have hdvd2 : p ∣ v - u := (hp.dvd_mul.mp hdvd).resolve_left hndvd
      by_contra hne
      have hpos : 0 < v - u := by omega
      have hple : p ≤ v - u := Nat.le_of_dvd hpos hdvd2
      omega
    rcases le_total t₁ t₂ with hle | hle
    · exact hsub_dvd t₁ t₂ hle ht₂lt hmeq
    · exact (hsub_dvd t₂ t₁ hle ht₁lt hmeq.symm).symm
  have hbad_le : bad.card ≤ S.card * (k + 1) := by
    refine (Finset.card_le_card hcov).trans ?_
    calc (S.biUnion fun p => (Finset.range (k + 1)).biUnion fun i =>
            (Finset.range T).filter (fun t => D * (b + t) ≡ i + 1 [MOD p])).card
        ≤ ∑ p ∈ S, ((Finset.range (k + 1)).biUnion fun i =>
            (Finset.range T).filter (fun t => D * (b + t) ≡ i + 1 [MOD p])).card := Finset.card_biUnion_le
      _ ≤ ∑ p ∈ S, ∑ i ∈ Finset.range (k + 1),
            ((Finset.range T).filter (fun t => D * (b + t) ≡ i + 1 [MOD p])).card :=
          Finset.sum_le_sum fun p _ => Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ S, ∑ _i ∈ Finset.range (k + 1), 1 :=
          Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun i hi => huniq p hp i hi
      _ = S.card * (k + 1) := by simp
  have hlt : bad.card < (Finset.range T).card := by rw [Finset.card_range]; omega
  obtain ⟨t, htR, htnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨t, Finset.mem_range.mp htR, fun p hpS i hik hmod => ?_⟩
  exact htnot (Finset.mem_filter.mpr ⟨htR, p, hpS, i, hik, hmod⟩)

end W61P_Erdos396_R3H2R1H2R2H3R1H2R1H2R3H2R1H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R3_H2_R1.H1 :=
  W61P_Erdos396_R3H2R1H2R2H3R1H2R1H2R3H2R1H1.sol
