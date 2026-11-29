import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2

/-!
# Exact 2-adic valuation balance and seed-prime support embedding for Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2

We reduce `Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2` into three steps:
- `H1`: exact 2-adic valuation identity
  `a + 1 = ∑_{p ∈ c.primeFactors} v_2(1 + p ^ e_p) + ∑_{p ∈ S} v_2(1 + p)` with all terms `≥ 1`.
- `H2`: cardinality budget `S.card + c.primeFactors.card ≤ a + 1` and seed-prime support
  embedding `(2 ^ a + 1).primeFactors ⊆ c.primeFactors ∪ S`.
- `H3`: target bound carrying these 2-adic and support invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R2

/-- Exact 2-adic valuation balance across `c.primeFactors` and `S` with unit lower bounds. -/
def H1 : Prop :=
  ∀ c a : ℕ, Odd c → 5 ≤ a → ∀ S : Finset ℕ,
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    a + 1 = (∑ p ∈ c.primeFactors, (1 + p ^ c.factorization p).factorization 2) +
        (∑ p ∈ S, (1 + p).factorization 2) ∧
      (∀ p ∈ c.primeFactors, 1 ≤ (1 + p ^ c.factorization p).factorization 2) ∧
      (∀ p ∈ S, 1 ≤ (1 + p).factorization 2)

/-- Support cardinality budget `S.card + c.primeFactors.card ≤ a + 1` and seed prime support
embedding `(2 ^ a + 1).primeFactors ⊆ c.primeFactors ∪ S`. -/
def H2 : Prop :=
  ∀ c a : ℕ, Odd c → 5 ≤ a → ∀ S : Finset ℕ,
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    a + 1 = (∑ p ∈ c.primeFactors, (1 + p ^ c.factorization p).factorization 2) +
        (∑ p ∈ S, (1 + p).factorization 2) →
    (∀ p ∈ c.primeFactors, 1 ≤ (1 + p ^ c.factorization p).factorization 2) →
    (∀ p ∈ S, 1 ≤ (1 + p).factorization 2) →
    S.card + c.primeFactors.card ≤ a + 1 ∧
    (2 ^ a + 1).primeFactors ⊆ c.primeFactors ∪ S

/-- Target bound carrying exact 2-adic valuation balance, cardinality budget, and seed support. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let d := fun q : ℕ => ordCompl[2] (1 + q)
      let E := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1 + q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a + 1 = (∑ p ∈ c.primeFactors, (1 + p ^ c.factorization p).factorization 2) +
          (∑ p ∈ S, (1 + p).factorization 2) →
      S.card + c.primeFactors.card ≤ a + 1 →
      (2 ^ a + 1).primeFactors ⊆ c.primeFactors ∪ S →
      (E.filter (fun q => d q ∈ E ∧ ¬ 5 ∣ (1 + q).factorization 2)).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2.H2 := by
  intro h1 h2 h3 c hc hpow
  obtain ⟨K, hB⟩ := h3 c hc hpow
  refine ⟨K, ?_⟩
  intro a S
  dsimp only
  intro ha5 hS4 hSsub hpS hbal
  obtain ⟨hsum2, hgeC, hgeS⟩ := h1 c a hc ha5 S hpS hbal
  obtain ⟨hcnt, hsub⟩ := h2 c a hc ha5 S hpS hbal hsum2 hgeC hgeS
  exact hB a S ha5 hS4 hSsub hpS hbal hsum2 hcnt hsub

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R2
