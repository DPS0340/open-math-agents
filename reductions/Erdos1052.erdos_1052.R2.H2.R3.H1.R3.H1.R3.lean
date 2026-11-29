import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3

/-!
# Rational abundancy splitting and simple-prime subcriticality for Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1

We reduce `Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1` into three steps:
- `H1`: exact rational abundancy equation isolating `2 ^ a`, `c`, and `S`, together with the
  lower bound `(64 / 33 : ℚ)` on the odd abundancy product (from `5 ≤ a`).
- `H2`: strict upper bounds `< 2` on the odd abundancy product and on `∏_{p ∈ S} (1 + (p : ℚ)⁻¹)`,
  plus the integer subcriticality inequality `∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p`.
- `H3`: target bound carrying these rational abundancy and integer subcriticality bounds.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3

open scoped Classical

/-- Exact rational abundancy splitting over `2 ^ a`, `c`, `S`, and lower bound `64 / 33`
from `5 ≤ a`. -/
def H1 : Prop :=
  ∀ c a : ℕ, Odd c → 5 ≤ a → ∀ S : Finset ℕ,
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    ((1 : ℚ) + ((2 : ℚ) ^ a)⁻¹) *
      (∏ p ∈ c.primeFactors, (1 + ((p : ℚ) ^ c.factorization p)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) = 2 ∧
    (64 / 33 : ℚ) ≤
      (∏ p ∈ c.primeFactors, (1 + ((p : ℚ) ^ c.factorization p)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹))

/-- Strict upper bounds `< 2` on the odd and simple-prime abundancy products and integer
subcriticality `∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p`. -/
def H2 : Prop :=
  ∀ c a : ℕ, Odd c → 5 ≤ a → ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime) →
    ((1 : ℚ) + ((2 : ℚ) ^ a)⁻¹) *
      (∏ p ∈ c.primeFactors, (1 + ((p : ℚ) ^ c.factorization p)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) = 2 →
    (∏ p ∈ c.primeFactors, (1 + ((p : ℚ) ^ c.factorization p)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 ∧
    (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 ∧
    ∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p

/-- Target bound carrying rational abundancy bounds `64 / 33 ≤ prod < 2` and simple-prime
subcriticality `∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p`. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (64 / 33 : ℚ) ≤
        (∏ p ∈ c.primeFactors, (1 + ((p : ℚ) ^ c.factorization p)⁻¹)) *
        (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) →
      (∏ p ∈ c.primeFactors, (1 + ((p : ℚ) ^ c.factorization p)⁻¹)) *
        (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 →
      ∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p →
      (S.filter (fun r => r ∣ 2 ^ a + 1 ∧ ∃ q ∈ S, ordCompl[2] (1 + q) = 1 ∧ reaches r q ∧ ∀ t ∈ S, reaches t q → t ≤ r)).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3.H1 := by
  intro h1 h2 h3 c hc hpow
  obtain ⟨K, hB⟩ := h3 c hc hpow
  refine ⟨K, ?_⟩
  intro a S
  dsimp only
  intro ha5 hS4 hSsub hpS hbal
  obtain ⟨hrat, h64⟩ := h1 c a hc ha5 S hpS hbal
  obtain ⟨hlt2, _, hsubcrit⟩ := h2 c a hc ha5 S (fun p hp => (hpS p hp).1) hrat
  exact hB a S ha5 hS4 hSsub hpS hbal h64 hlt2 hsubcrit

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3
