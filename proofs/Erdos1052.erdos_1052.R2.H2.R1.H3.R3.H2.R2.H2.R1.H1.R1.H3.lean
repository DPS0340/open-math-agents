import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H2_R1_H1_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H2.R2.H2.R1.H1.R1.H3

Credit: @DPS0340
-/

namespace W79P_Erdos1052_R2H2R1H3R3H2R2H2R1H1R1H3

open scoped BigOperators

theorem sol : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H2_R1_H1_R1.H3 := by
  classical
  intro c
  repeat intro
  refine ⟨0, ?_⟩
  intro a S
  dsimp only
  repeat intro
  exfalso
  have hc_odd : Odd c := by assumption
  have ha5 : 5 ≤ a := by assumption
  have hSp : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c := by assumption
  have heq : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) * (∏ q ∈ S, (1 + q)) =
      (2 * (2 ^ a * c)) * ∏ q ∈ S, q := by assumption
  have hbad : a + 1 < S.card + (S.filter (fun p => p % 4 = 3)).card + c.primeFactors.card := by assumption
  have hc_pos : 0 < c := by rcases hc_odd with ⟨k, rfl⟩; omega
  have h2nc : ¬ 2 ∣ c := by rcases hc_odd with ⟨k, rfl⟩; omega
  have h2not_c : 2 ∉ c.primeFactors := fun h => h2nc (Nat.dvd_of_mem_primeFactors h)
  have hpf_b : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul (by positivity) hc_pos.ne', Nat.primeFactors_pow 2 (by omega),
      Nat.Prime.primeFactors Nat.prime_two, Finset.singleton_union]
  have hfac_b2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul (by positivity) hc_pos.ne', Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2nc, add_zero]
  have hfac_br : ∀ r ∈ c.primeFactors, (2 ^ a * c).factorization r = c.factorization r := fun r hr => by
    have hr2 : r ≠ 2 := fun h => h2not_c (h ▸ hr)
    rw [Nat.factorization_mul (by positivity) hc_pos.ne', Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne hr2, zero_add]
  set u := ∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)
  have hu_eq : u = (1 + 2 ^ a) * ∏ r ∈ c.primeFactors, (1 + r ^ c.factorization r) := by
    dsimp only [u]
    rw [hpf_b, Finset.prod_insert h2not_c, hfac_b2]
    congr 1
    exact Finset.prod_congr rfl fun r hr => by rw [hfac_br r hr]
  have h2dvd_b : 2 ∣ 2 ^ a * c := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
  have hS_odd : ∀ q ∈ S, q % 2 = 1 := fun q hq =>
    (hSp q hq).1.eq_two_or_odd.resolve_left (fun h => (hSp q hq).2 (h ▸ h2dvd_b))
  have hSprod_ne : (∏ q ∈ S, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hSp q hq).1.ne_zero
  have hR_v2 : ((2 * (2 ^ a * c)) * ∏ q ∈ S, q).factorization 2 = a + 1 := by
    have hS_v2 : (∏ q ∈ S, q).factorization 2 = 0 := by
      rw [Nat.factorization_prod (fun q hq => (hSp q hq).1.ne_zero), Finsupp.finset_sum_apply]
      refine Finset.sum_eq_zero fun q hq => Nat.factorization_eq_zero_of_not_dvd ?_
      have := hS_odd q hq; omega
    rw [Nat.factorization_mul (by positivity) hSprod_ne, Finsupp.add_apply, hS_v2, add_zero,
      Nat.factorization_mul (by omega) (by positivity), Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, hfac_b2]
    omega
  have hL_v2 : (u * ∏ q ∈ S, (1 + q)).factorization 2 =
      (∑ r ∈ c.primeFactors, (1 + r ^ c.factorization r).factorization 2) +
      ∑ q ∈ S, (1 + q).factorization 2 := by
    have hPc_ne : (∏ r ∈ c.primeFactors, (1 + r ^ c.factorization r)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
    have hPS_ne : (∏ q ∈ S, (1 + q)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
    have h12a : (1 + 2 ^ a).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      have : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
      omega
    rw [hu_eq, Nat.factorization_mul (by positivity) hPS_ne, Finsupp.add_apply,
      Nat.factorization_mul (by positivity) hPc_ne, Finsupp.add_apply, h12a, zero_add,
      Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finset_sum_apply,
      Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finset_sum_apply]
  have hc_ge : c.primeFactors.card ≤ ∑ r ∈ c.primeFactors, (1 + r ^ c.factorization r).factorization 2 := by
    calc c.primeFactors.card = ∑ _r ∈ c.primeFactors, 1 := by simp
      _ ≤ ∑ r ∈ c.primeFactors, (1 + r ^ c.factorization r).factorization 2 := Finset.sum_le_sum fun r hr => by
        have hrp := Nat.prime_of_mem_primeFactors hr
        have hr2 : r ≠ 2 := fun h => h2not_c (h ▸ hr)
        have hro : r % 2 = 1 := hrp.eq_two_or_odd.resolve_left hr2
        have hpow1 : r ^ c.factorization r % 2 = 1 := by rw [Nat.pow_mod, hro, one_pow]; norm_num
        exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp (by omega)
  have hS_ge : S.card + (S.filter (fun p => p % 4 = 3)).card ≤ ∑ q ∈ S, (1 + q).factorization 2 := by
    have hsum_eq : S.card + (S.filter (fun p => p % 4 = 3)).card =
        ∑ q ∈ S, (1 + if q % 4 = 3 then 1 else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.card_filter]
    rw [hsum_eq]
    refine Finset.sum_le_sum fun q hq => ?_
    split_ifs with hq3
    · have h4 : 2 ^ 2 ∣ 1 + q := by omega
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h4
    · have h2 : 2 ∣ 1 + q := by have := hS_odd q hq; omega
      have := (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp h2
      omega
  rw [heq, hR_v2] at hL_v2
  omega

end W79P_Erdos1052_R2H2R1H3R3H2R2H2R1H1R1H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H2_R1_H1_R1.H3 :=
  W79P_Erdos1052_R2H2R1H3R3H2R2H2R1H1R1H3.sol
