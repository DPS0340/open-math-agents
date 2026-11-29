import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3

/-!
# Odd-Quotient Imprimitive Divisor Law, Mersenne Primality, and Odd-Order Exclusions (`R1`)

Reduces `Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R3.H2` (imprimitive seed roots) by separating `q = 3` (at most 1 maximal ancestor)
and isolating three unconditional invariants:
1. `H1`: Any proper divisor `d ∣ a` with `r ∣ 2 ^ d + 1` and `r ∣ 2 ^ a + 1` has `Odd (a / d)`,
   `3 * d ≤ a`, and `r % 8 ≠ 7`.
2. `H2`: Mersenne exponent primality and mod-24 congruence for `q > 3`.
3. `H3`: Odd-order prime exclusions `73, 337, 601`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R1

open scoped Classical

/-- Imprimitive proper divisor `d ∣ a` with `r ∣ 2^d + 1` and `r ∣ 2^a + 1` forces `Odd (a / d)`, `3 * d ≤ a`, `r % 8 ≠ 7`. -/
def H1 : Prop :=
  ∀ a d r : ℕ, 1 ≤ a → r.Prime → 3 ≤ r → d ∣ a → d < a →
    r ∣ 2 ^ d + 1 → r ∣ 2 ^ a + 1 →
    Odd (a / d) ∧ 3 * d ≤ a ∧ r % 8 ≠ 7

/-- Exponent primality and mod-24 congruence for Mersenne primes `q > 3`. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 3 < q → ordCompl[2] (1 + q) = 1 →
    3 ≤ (1 + q).factorization 2 ∧ Nat.Prime ((1 + q).factorization 2) ∧ 7 ≤ q ∧ q % 24 = 7

/-- Primes 73, 337, and 601 never divide `2 ^ a + 1`. -/
def H3 : Prop :=
  ∀ a : ℕ, ¬ 73 ∣ 2 ^ a + 1 ∧ ¬ 337 ∣ 2 ^ a + 1 ∧ ¬ 601 ∣ 2 ^ a + 1

/-- Refined imprimitive seed-root count with odd quotient `a / d ≥ 3` and Mersenne invariants. -/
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
        orderOf (2 : ZMod r) < 2 * a ∧ 2 ^ (a.factorization 2 + 1) ∣ r - 1 ∧
        r % 8 ≠ 7 ∧ r ≠ 73 ∧ r ≠ 337 ∧ r ≠ 601 ∧
        (∃ d ∈ Finset.range a, d ∣ a ∧ r ∣ 2 ^ d + 1 ∧ Odd (a / d) ∧ 3 * d ≤ a) ∧
        ∃ q ∈ S, 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧
          3 ≤ (1 + q).factorization 2 ∧ Nat.Prime ((1 + q).factorization 2) ∧ 7 ≤ q ∧ q % 24 = 7 ∧
          reaches r q ∧ ∀ t ∈ S, reaches t q → t ≤ r)).card ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3.H2 := by
  intro h1 h2 h3 h4 c hc hpow
  obtain ⟨K, hK⟩ := h4 c hc hpow
  refine ⟨K + 1, fun a S ha hS4 hSsub hpS hbal => ?_⟩
  let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p)
  let A := S.filter (fun r => r ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization r = 1 ∧
    (∀ p ∈ S, ¬ r ∣ 1 + p) ∧
    orderOf (2 : ZMod r) < 2 * a ∧ 2 ^ (a.factorization 2 + 1) ∣ r - 1 ∧
    (∃ d ∈ Finset.range a, d ∣ a ∧ r ∣ 2 ^ d + 1) ∧
    ∃ q ∈ S, ordCompl[2] (1 + q) = 1 ∧ reaches r q ∧ ∀ t ∈ S, reaches t q → t ≤ r)
  let B := S.filter (fun r => r ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization r = 1 ∧
    (∀ p ∈ S, ¬ r ∣ 1 + p) ∧
    orderOf (2 : ZMod r) < 2 * a ∧ 2 ^ (a.factorization 2 + 1) ∣ r - 1 ∧
    r % 8 ≠ 7 ∧ r ≠ 73 ∧ r ≠ 337 ∧ r ≠ 601 ∧
    (∃ d ∈ Finset.range a, d ∣ a ∧ r ∣ 2 ^ d + 1 ∧ Odd (a / d) ∧ 3 * d ≤ a) ∧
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
    obtain ⟨hrS, hrseed, hval, hnot, hord, h2k, ⟨d, hdR, hda, hrd⟩, q, hqS, hq1, hreach, hmax⟩ :=
      Finset.mem_filter.mp hr
    by_cases hq3 : q = 3
    · subst hq3
      exact Finset.mem_union_right B (Finset.mem_filter.mpr ⟨hr, hreach, hmax⟩)
    · have hqlt : 3 < q := by have := (Finset.mem_Icc.mp (hSsub hqS)).1; omega
      have hr3 := (Finset.mem_Icc.mp (hSsub hrS)).1
      obtain ⟨hoddq, h3d, h8⟩ := h1 a d r (by omega) (hpS r hrS).1 hr3 hda (Finset.mem_range.mp hdR) hrd hrseed
      obtain ⟨hv3, hvP, hq7, hq24⟩ := h2 q (hpS q hqS).1 hqlt hq1
      obtain ⟨hn73, hn337, hn601⟩ := h3 a
      exact Finset.mem_union_left C (Finset.mem_filter.mpr
        ⟨hrS, hrseed, hval, hnot, hord, h2k, h8,
          fun h => hn73 (h ▸ hrseed), fun h => hn337 (h ▸ hrseed), fun h => hn601 (h ▸ hrseed),
          ⟨d, hdR, hda, hrd, hoddq, h3d⟩,
          q, hqS, hqlt, hq1, hv3, hvP, hq7, hq24, hreach, hmax⟩)
  calc A.card ≤ (B ∪ C).card := Finset.card_le_card hsub
    _ ≤ B.card + C.card := Finset.card_union_le B C
    _ ≤ K + 1 := Nat.add_le_add (hK a S ha hS4 hSsub hpS hbal) hC1

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R1
