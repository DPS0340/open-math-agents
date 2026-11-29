import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R1

/-!
# Dyadic Support Cap, Unique-Parent Forest Law, and Mod-12 Shift Divisibility (`R3`)

Reduces `Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R2.H3.R1.H2` by isolating three proved arithmetic invariants (`H1`, `H2`, `H3`) and equipping the target bound (`H4`) with all three.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R1_H2_R3

open scoped Classical
open scoped BigOperators

/-- Structural arithmetic invariant `H1`. -/
def H1 : Prop :=
  ∀ c a : ℕ, ∀ S : Finset ℕ, Odd c → 5 ≤ a →
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    S.card + c.primeFactors.card ≤ a + 1

/-- Structural arithmetic invariant `H2`. -/
def H2 : Prop :=
  ∀ c a : ℕ, ∀ S : Finset ℕ, Odd c → 5 ≤ a →
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    (∀ p₁ ∈ S, ∀ p₂ ∈ S, ∀ r ∈ S, r ∣ 1 + p₁ → r ∣ 1 + p₂ → p₁ = p₂) ∧
      (∀ p ∈ S, (2 ^ a + 1).factorization p ≤ 1)

/-- Structural arithmetic invariant `H3`. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    (p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11) ∧
      ((p % 12 = 7 ∨ p % 12 = 11) → 4 ∣ 1 + p) ∧
      ((p % 12 = 5 ∨ p % 12 = 11) → 6 ∣ 1 + p)

/-- Target `Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R2.H3.R1.H2` equipped with `H1`, `H2`, and `H3`. -/
def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ T : ℕ, ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      S.card + c.primeFactors.card ≤ a + 1 →
      (∀ p₁ ∈ S, ∀ p₂ ∈ S, ∀ r ∈ S, r ∣ 1 + p₁ → r ∣ 1 + p₂ → p₁ = p₂) →
      (∀ p ∈ S, (2 ^ a + 1).factorization p ≤ 1) →
      (∀ p ∈ S, 5 ≤ p →
        (p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11) ∧
          ((p % 12 = 7 ∨ p % 12 = 11) → 4 ∣ 1 + p) ∧
          ((p % 12 = 5 ∨ p % 12 = 11) → 6 ∣ 1 + p)) →
      a%4=2 →
      a.factorization 3 ≤ c.primeFactorsList.length+4 →
      (3∣c ∨ ¬3∣(∏p∈c.primeFactors,(1+p^c.factorization p)) ∨
        (Even a ∧ ∃p∈c.primeFactors,p%12=5 ∧ p∣2^a+1 ∧ a.factorization 2 < (p-1).factorization 2)) →
      2^(a/2).primeFactors.card ≤ T →
      (∑ d ∈ (a/2).divisors,
        ((((Polynomial.cyclotomic d ℤ).eval (-4)).natAbs.primeFactorsList.countP
          (fun q => decide (q%24=13))) - (if Squarefree d then 1 else 0))) ≤ B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R1.H2 := by
  intro h1 h2 h3 h4 c hc hpow T
  obtain ⟨B, hK⟩ := h4 c hc hpow T
  refine ⟨B, fun a S ha hx1 hSsub hpS hbal =>
    let h2res := h2 c a S hc ha hpS hbal
    hK a S ha hx1 hSsub hpS hbal
      (h1 c a S hc ha hpS hbal)
      h2res.1 h2res.2
      (fun p hp hp5 => h3 p (hpS p hp).1 hp5)⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R1_H2_R3
