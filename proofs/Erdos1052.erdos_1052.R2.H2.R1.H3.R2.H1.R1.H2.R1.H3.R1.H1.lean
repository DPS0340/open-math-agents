import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R1_H3_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H1.R1.H2.R1.H3.R1.H1

Credit: @DPS0340
-/

namespace W33P_Erdos1052_R2H2R1H3R2H1R1H2R1H3R1H1

open scoped BigOperators

theorem sol : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R1_H3_R1.H1 := by
  classical
  intro a c z K S T hS hT hTK hbal
  by_contra hsub
  have hne : (T \ S).Nonempty := Finset.sdiff_nonempty.mpr hsub
  set m := (T \ S).max' hne
  have hm_mem : m ∈ T \ S := Finset.max'_mem (T \ S) hne
  obtain ⟨hmT, hmS⟩ := Finset.mem_sdiff.mp hm_mem
  obtain ⟨hm_prime, hm2, hmc⟩ := hT m hmT
  have hm_odd : m % 2 = 1 := hm_prime.eq_two_or_odd.resolve_left hm2
  have hnot_sdiff : ∀ r ∈ T \ S, ¬ m ∣ 1 + r := by
    intro r hr hmr
    have hle : r ≤ m := Finset.le_max' (T \ S) r hr
    obtain ⟨hr_prime, hr2, _⟩ := hT r (Finset.mem_sdiff.mp hr).1
    have hr_odd : r % 2 = 1 := hr_prime.eq_two_or_odd.resolve_left hr2
    have hmlt : m ≤ 1 + r := Nat.le_of_dvd (by omega) hmr
    have hrm : r = m := by omega
    subst hrm
    have hd1 : m ∣ 1 := (Nat.dvd_add_iff_left (dvd_refl m)).mpr hmr
    exact hm_prime.not_dvd_one hd1
  have hsplit : ∏ r ∈ T, (1 + r) = (∏ r ∈ T \ S, (1 + r)) * (∏ r ∈ T ∩ S, (1 + r)) := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter T S), Finset.sdiff_union_inter]
  have hm_dvd_T := hTK m hmT
  rw [hsplit, ← mul_assoc, mul_comm K, mul_assoc] at hm_dvd_T
  have hm_not_prod : ¬ m ∣ ∏ r ∈ T \ S, (1 + r) := by
    intro hd
    obtain ⟨r, hr, hmr⟩ := (hm_prime.prime.dvd_finsetProd_iff _).mp hd
    exact hnot_sdiff r hr hmr
  have hm_dvd_inter : m ∣ K * ∏ r ∈ T ∩ S, (1 + r) :=
    (hm_prime.prime.dvd_mul.mp hm_dvd_T).resolve_left hm_not_prod
  have hinter_dvd_S : K * ∏ r ∈ T ∩ S, (1 + r) ∣ z * K * ∏ r ∈ S, (1 + r) := by
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right (mul_dvd_mul_left K (Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right)) z
  have hm_rhs : m ∣ 2 * (2 ^ a * c) * ∏ r ∈ S, r := by
    rw [← hbal]
    exact dvd_trans hm_dvd_inter hinter_dvd_S
  rcases hm_prime.prime.dvd_mul.mp hm_rhs with hleft | hprodS
  · rcases hm_prime.prime.dvd_mul.mp hleft with hm2d | hpowc
    · have : m ≤ 2 := Nat.le_of_dvd (by decide) hm2d
      have := hm_prime.two_le; omega
    · rcases hm_prime.prime.dvd_mul.mp hpowc with hmpow | hmc'
      · have hm2d : m ∣ 2 := hm_prime.prime.dvd_of_dvd_pow hmpow
        have : m ≤ 2 := Nat.le_of_dvd (by decide) hm2d
        have := hm_prime.two_le; omega
      · exact hmc hmc'
  · obtain ⟨r, hrS, hmr⟩ := (hm_prime.prime.dvd_finsetProd_iff _).mp hprodS
    have heq : m = r := (Nat.prime_dvd_prime_iff_eq hm_prime (hS r hrS)).mp hmr
    exact hmS (heq ▸ hrS)

end W33P_Erdos1052_R2H2R1H3R2H1R1H2R1H3R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R1_H3_R1.H1 :=
  W33P_Erdos1052_R2H2R1H3R2H1R1H2R1H3R1H1.sol
