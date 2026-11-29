import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3

/-!
# Primitive Zsigmondy Lower Bound, Mersenne Primality, and Odd-Order Exclusions (`R1`)

Reduces `Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R3.H1` by separating `q = 3` (which determines a unique maximal ancestor `r` in `S`,
contributing at most `1`) and attaching three unconditional arithmetic invariants:
1. `H1`: `2 * a + 1 ≤ r`, `11 ≤ r`, and `r % 8 ≠ 7` for primitive Zsigmondy divisors of `2 ^ a + 1`.
2. `H2`: For Mersenne primes `q > 3`, `3 ≤ v_2(1 + q)`, `Nat.Prime (v_2(1 + q))`, `7 ≤ q`, and `q % 24 = 7`.
3. `H3`: Odd-order prime exclusions `¬ 73 ∣ 2 ^ a + 1`, `¬ 337 ∣ 2 ^ a + 1`, `¬ 601 ∣ 2 ^ a + 1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H1_R1

open scoped Classical

/-- Lower bound and quadratic-residue exclusion for primitive divisors of `2 ^ a + 1`. -/
def H1 : Prop :=
  ∀ a r : ℕ, 5 ≤ a → r.Prime → r ∣ 2 ^ a + 1 → 2 * a ∣ r - 1 →
    2 * a + 1 ≤ r ∧ 11 ≤ r ∧ r % 8 ≠ 7

/-- Exponent primality and mod-24 congruence for Mersenne primes `q > 3`. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 3 < q → ordCompl[2] (1 + q) = 1 →
    3 ≤ (1 + q).factorization 2 ∧ Nat.Prime ((1 + q).factorization 2) ∧ 7 ≤ q ∧ q % 24 = 7

/-- Primes 73, 337, and 601 have odd multiplicative order of 2 and never divide `2 ^ a + 1`. -/
def H3 : Prop :=
  ∀ a : ℕ, ¬ 73 ∣ 2 ^ a + 1 ∧ ¬ 337 ∣ 2 ^ a + 1 ∧ ¬ 601 ∣ 2 ^ a + 1

/-- Refined count of primitive Zsigmondy seed roots reaching a Mersenne prime `q > 3`. -/
def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p)
      (S.filter (fun r => r ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization r = 1 ∧
        (∀ p ∈ S, ¬ r ∣ 1 + p) ∧
        orderOf (2 : ZMod r) = 2 * a ∧ 2 * a ∣ r - 1 ∧ (∀ d < a, ¬ r ∣ 2 ^ d + 1) ∧
        2 * a + 1 ≤ r ∧ 11 ≤ r ∧ r % 8 ≠ 7 ∧ r ≠ 73 ∧ r ≠ 337 ∧ r ≠ 601 ∧
        ∃ q ∈ S, 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧
          3 ≤ (1 + q).factorization 2 ∧ Nat.Prime ((1 + q).factorization 2) ∧ 7 ≤ q ∧ q % 24 = 7 ∧
          reaches r q ∧ ∀ t ∈ S, reaches t q → t ≤ r)).card ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3.H1 := by
  intro h1 h2 h3 h4 c hc hpow
  obtain ⟨K, hK⟩ := h4 c hc hpow
  refine ⟨K + 1, fun a S ha hS4 hSsub hpS hbal => ?_⟩
  let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p)
  let A := S.filter (fun r => r ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization r = 1 ∧
    (∀ p ∈ S, ¬ r ∣ 1 + p) ∧
    orderOf (2 : ZMod r) = 2 * a ∧ 2 * a ∣ r - 1 ∧ (∀ d < a, ¬ r ∣ 2 ^ d + 1) ∧
    ∃ q ∈ S, ordCompl[2] (1 + q) = 1 ∧ reaches r q ∧ ∀ t ∈ S, reaches t q → t ≤ r)
  let B := S.filter (fun r => r ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization r = 1 ∧
    (∀ p ∈ S, ¬ r ∣ 1 + p) ∧
    orderOf (2 : ZMod r) = 2 * a ∧ 2 * a ∣ r - 1 ∧ (∀ d < a, ¬ r ∣ 2 ^ d + 1) ∧
    2 * a + 1 ≤ r ∧ 11 ≤ r ∧ r % 8 ≠ 7 ∧ r ≠ 73 ∧ r ≠ 337 ∧ r ≠ 601 ∧
    ∃ q ∈ S, 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧
      3 ≤ (1 + q).factorization 2 ∧ Nat.Prime ((1 + q).factorization 2) ∧ 7 ≤ q ∧ q % 24 = 7 ∧
      reaches r q ∧ ∀ t ∈ S, reaches t q → t ≤ r)
  let C := A.filter (fun r => reaches r 3 ∧ ∀ t ∈ S, reaches t 3 → t ≤ r)
  have hC1 : C.card ≤ 1 := Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ => by
    obtain ⟨hr₁A, hreach1, hmax1⟩ := Finset.mem_filter.mp hr₁
    obtain ⟨hr₂A, hreach2, hmax2⟩ := Finset.mem_filter.mp hr₂
    have h12 := hmax2 r₁ (Finset.mem_filter.mp hr₁A).1 hreach1
    have h21 := hmax1 r₂ (Finset.mem_filter.mp hr₂A).1 hreach2
    omega
  have hsub : A ⊆ B ∪ C := by
    intro r hr
    obtain ⟨hrS, hrseed, hval, hnot, hord, h2a, hprim, q, hqS, hq1, hreach, hmax⟩ := Finset.mem_filter.mp hr
    by_cases hq3 : q = 3
    · subst hq3
      exact Finset.mem_union_right B (Finset.mem_filter.mpr ⟨hr, hreach, hmax⟩)
    · have hqlt : 3 < q := by have := (Finset.mem_Icc.mp (hSsub hqS)).1; omega
      obtain ⟨h2a1, h11, h8⟩ := h1 a r ha (hpS r hrS).1 hrseed h2a
      obtain ⟨hv3, hvP, hq7, hq24⟩ := h2 q (hpS q hqS).1 hqlt hq1
      obtain ⟨hn73, hn337, hn601⟩ := h3 a
      have hr73 : r ≠ 73 := fun he => hn73 (he ▸ hrseed)
      have hr337 : r ≠ 337 := fun he => hn337 (he ▸ hrseed)
      have hr601 : r ≠ 601 := fun he => hn601 (he ▸ hrseed)
      exact Finset.mem_union_left C (Finset.mem_filter.mpr
        ⟨hrS, hrseed, hval, hnot, hord, h2a, hprim, h2a1, h11, h8, hr73, hr337, hr601,
          q, hqS, hqlt, hq1, hv3, hvP, hq7, hq24, hreach, hmax⟩)
  calc A.card ≤ (B ∪ C).card := Finset.card_le_card hsub
    _ ≤ B.card + C.card := Finset.card_union_le B C
    _ ≤ K + 1 := Nat.add_le_add (hK a S ha hS4 hSsub hpS hbal) hC1

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H1_R1
