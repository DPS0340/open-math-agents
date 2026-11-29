import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R2

/-!
# Exact 2-Adic Valuation Conservation, Odd-Part Budget, and Mod-4 Shift Parity (`R2`)

Reduces `Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R1.H2.R2.H1` by isolating three proved arithmetic invariants (`H1`, `H2`, `H3`) and equipping the target bound (`H4`) with all three.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R2_H1_R2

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

/-- Target `Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R1.H2.R2.H1` equipped with `H1`, `H2`, and `H3`. -/
def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ N : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      let B := max 3 c
      let L := (Finset.Icc 3 B).filter Nat.Prime
      let clean := fun p : ℕ => p ∉ L ∧ ∀ r ∈ L, ¬r ∣ 1+p
      let g := fun p : ℕ => ((S.filter clean).filter (fun r => r ∣ 1+p)).card
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S,p) →
      a + 1 = (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) +
        (∑ p ∈ S, (1 + p).factorization 2) →
      (2 ^ a + 1) * (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * (∏ q ∈ S, q) →
      (∀ p ∈ S, 1 ≤ (1 + p).factorization 2 ∧
        (p % 4 = 3 → 2 ≤ (1 + p).factorization 2) ∧
        (p % 4 = 1 → (1 + p).factorization 2 = 1)) →
      (∀ p ∈ S, clean p → B < p ∧ ordCompl[2] (1+p) =
        (∏ r ∈ S.filter (fun r => r ∣ 1+p),r) ∧ ∀ r ∈ S, r ∣ 1+p → B < r) →
      (∑ p ∈ S.filter (fun p => clean p ∧ 3 ≤ g p), g p) ≤ N

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R2.H1 := by
  intro h1 h2 h3 h4 c hc hpow
  obtain ⟨N, hK⟩ := h4 c hc hpow
  refine ⟨N, fun a S ha hx1 hSsub hpS hbal =>
    hK a S ha hx1 hSsub hpS hbal
      (h1 c a S hc ha hpS hbal)
      (h2 c a S hc ha hbal)
      (fun p hp => h3 p (hpS p hp).1 (Finset.mem_Icc.mp (hSsub hp)).1)⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R2_H1_R2
