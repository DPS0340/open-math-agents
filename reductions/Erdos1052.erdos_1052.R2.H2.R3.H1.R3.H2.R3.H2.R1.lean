import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R3

/-!
# Mersenne Primality, Seed Disjointness, and Root 2-Adic Lift (`R1`)

Reduces `Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R3.H2` by splitting off `q = 3` (contributing at most `1`) and enriching
both the Mersenne descendants `q > 3` and the seed root `r` with three invariants:
1. `H1`: Mersenne exponent primality `Nat.Prime (v_2(1 + q))` and `q % 24 = 7`.
2. `H2`: Mersenne primes `q > 3` satisfy `¬ q ∣ 2 ^ a + 1` and `8 ∣ 1 + q`.
3. `H3`: Seed root 2-adic lift `2 ^ (a.factorization 2 + 1) ∣ r - 1` and `r % 8 ≠ 7`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R3_H2_R1

open scoped Classical

/-- Exponent primality and mod-24 congruence for Mersenne primes `q > 3`. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 3 < q → ordCompl[2] (1 + q) = 1 →
    3 ≤ (1 + q).factorization 2 ∧ Nat.Prime ((1 + q).factorization 2) ∧ 7 ≤ q ∧ q % 24 = 7

/-- Mersenne primes `q > 3` never divide `2 ^ a + 1` and satisfy `8 ∣ 1 + q`. -/
def H2 : Prop :=
  ∀ q a : ℕ, q.Prime → 3 < q → ordCompl[2] (1 + q) = 1 →
    ¬ q ∣ 2 ^ a + 1 ∧ 8 ∣ 1 + q

/-- 2-adic order lift and mod-8 exclusion for odd prime divisors of `2 ^ a + 1`. -/
def H3 : Prop :=
  ∀ a r : ℕ, 1 ≤ a → r.Prime → 3 ≤ r → r ∣ 2 ^ a + 1 →
    2 ^ (a.factorization 2 + 1) ∣ r - 1 ∧ r % 8 ≠ 7

/-- Refined Mersenne descendant count from a fixed seed root `r`. -/
def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p)
      ∀ r ∈ S, r ∣ 2 ^ a + 1 → 2 ^ (a.factorization 2 + 1) ∣ r - 1 → r % 8 ≠ 7 →
        (S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧
          3 ≤ (1 + q).factorization 2 ∧ Nat.Prime ((1 + q).factorization 2) ∧
          7 ≤ q ∧ q % 24 = 7 ∧ ¬ q ∣ 2 ^ a + 1 ∧ 8 ∣ 1 + q ∧
          reaches r q ∧ ∀ t ∈ S, reaches t q → t ≤ r)).card ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R3.H2 := by
  intro h1 h2 h3 h4 c hc hpow
  obtain ⟨K, hK⟩ := h4 c hc hpow
  refine ⟨K + 1, fun a S ha hS4 hSsub hpS hbal r hrS hrseed => ?_⟩
  have hr3 := (Finset.mem_Icc.mp (hSsub hrS)).1
  obtain ⟨h2k, h8⟩ := h3 a r (by omega) (hpS r hrS).1 hr3 hrseed
  let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p)
  let A := S.filter (fun q => ordCompl[2] (1 + q) = 1 ∧ reaches r q ∧ ∀ t ∈ S, reaches t q → t ≤ r)
  let B := S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧
    3 ≤ (1 + q).factorization 2 ∧ Nat.Prime ((1 + q).factorization 2) ∧
    7 ≤ q ∧ q % 24 = 7 ∧ ¬ q ∣ 2 ^ a + 1 ∧ 8 ∣ 1 + q ∧
    reaches r q ∧ ∀ t ∈ S, reaches t q → t ≤ r)
  have hsub : A ⊆ B ∪ {3} := by
    intro q hq
    obtain ⟨hqS, hq1, hreach, hmax⟩ := Finset.mem_filter.mp hq
    by_cases hq3 : q = 3
    · subst hq3; simp
    · have hqlt : 3 < q := by have := (Finset.mem_Icc.mp (hSsub hqS)).1; omega
      obtain ⟨hv3, hvP, hq7, hq24⟩ := h1 q (hpS q hqS).1 hqlt hq1
      obtain ⟨hqnseed, h8q⟩ := h2 q a (hpS q hqS).1 hqlt hq1
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hqS, hqlt, hq1, hv3, hvP, hq7, hq24, hqnseed, h8q, hreach, hmax⟩)
  calc A.card ≤ (B ∪ {3}).card := Finset.card_le_card hsub
    _ ≤ B.card + ({3} : Finset ℕ).card := Finset.card_union_le B {3}
    _ ≤ K + 1 := Nat.add_le_add (hK a S ha hS4 hSsub hpS hbal r hrS hrseed h2k h8) (by simp)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R3_H2_R1
