import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R1

/-!
# Exact 2-Adic Valuation Conservation, Odd-Part Budget, and Mod-4 Shift Parity (`R3`)

Reduces `Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R1.H2.R1.H3` by isolating three proved arithmetic invariants (`H1`, `H2`, `H3`) and equipping the target bound (`H4`) with all three.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R1_H3_R3

open scoped Classical
open scoped BigOperators

/-- Structural arithmetic invariant `H1`. -/
def H1 : Prop :=
  ∀ c a : ℕ, ∀ S : Finset ℕ, Odd c → 5 ≤ a →
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    a + 1 = (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) +
      (∑ p ∈ S, (1 + p).factorization 2)

/-- Structural arithmetic invariant `H2`. -/
def H2 : Prop :=
  ∀ c a : ℕ, ∀ S : Finset ℕ, Odd c → 5 ≤ a →
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    (2 ^ a + 1) * (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * (∏ q ∈ S, q)

/-- Structural arithmetic invariant `H3`. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p →
    1 ≤ (1 + p).factorization 2 ∧
      (p % 4 = 3 → 2 ≤ (1 + p).factorization 2) ∧
      (p % 4 = 1 → (1 + p).factorization 2 = 1)

/-- Target `Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R1.H2.R1.H3` equipped with `H1`, `H2`, and `H3`. -/
def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let T := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3))
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a + 1 = (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) +
        (∑ p ∈ S, (1 + p).factorization 2) →
      (2 ^ a + 1) * (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * (∏ q ∈ S, q) →
      (∀ p ∈ S, 1 ≤ (1 + p).factorization 2 ∧
        (p % 4 = 3 → 2 ≤ (1 + p).factorization 2) ∧
        (p % 4 = 1 → (1 + p).factorization 2 = 1)) →
      (∀ F ⊆ T, ∀ par : ℕ → ℕ,
        (∀ q ∈ F, par q ∈ S ∧ ∃ m : ℕ, L < m ∧ 1 + par q = m * q) →
        ∑ q ∈ F, (1 : ℚ) / (1 + (par q : ℚ)) ≤ 1 / (118 * ((L : ℚ) + 1))) →
      (T.filter (fun q => ∃ s ∈ S, ∃ m w : ℕ,
        L < m ∧ ordCompl[2] m ≠ 1 ∧ 1 + s = m * q ∧
        118 * (L + 1) * (1 + ordCompl[2] (1 + q)) ≤ 1 + s ∧
        w ∈ S ∧ w ≠ q ∧ q * w ∣ ordCompl[2] (1 + s) ∧
        ∀ z ∈ S.erase s, ¬ q ∣ 1 + z ∧ ¬ w ∣ 1 + z)).card ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 c hc hpow
  obtain ⟨L, K, hK⟩ := h4 c hc hpow
  refine ⟨L, K, fun a S ha hx1 hSsub hpS hbal =>
    hK a S ha hx1 hSsub hpS hbal
      (h1 c a S hc ha hpS hbal)
      (h2 c a S hc ha hbal)
      (fun p hp => h3 p (hpS p hp).1 (Finset.mem_Icc.mp (hSsub hp)).1)⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R1_H3_R3
