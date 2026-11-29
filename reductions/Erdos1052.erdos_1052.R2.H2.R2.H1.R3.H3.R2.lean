import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R2

open scoped BigOperators

def H1 : Prop :=
  ∀ a : ℕ, 1 ≤ a → 4 ∣ a →
    ¬ 3 ∣ 2 ^ a + 1 ∧ ¬ 5 ∣ 2 ^ a + 1 ∧
    ∀ p : ℕ, p.Prime → p ∣ 2 ^ a + 1 → 7 ≤ p

def H2 : Prop :=
  ∀ a p r : ℕ, 1 ≤ a → p.Prime → r.Prime → p ≠ r → p * r ∣ 2 ^ a + 1 →
    3 ≤ min p r ∧ (min p r) ^ 2 < 2 ^ a + 1

def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      4 ∣ a → (¬ 3 ∣ 2 ^ a + 1 ∧ ¬ 5 ∣ 2 ^ a + 1 ∧ ∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → 7 ≤ q) →
      ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 2 ^ a + 1 → p ∈ S → r ∈ S → p ≠ r →
      3 ≤ min p r → (min p r) ^ 2 < 2 ^ a + 1 →
      min p r ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3.H3 := by
  intro h1 h2 h3 c hc hpow
  obtain ⟨B, hB⟩ := h3 c hc hpow
  refine ⟨B, ?_⟩
  intro a S b u ha hS4 hsub hS hbal hcond p r hp hr hdvd hpS hrS hne
  have hmod := h1 a (by omega) hcond
  obtain ⟨h3, hsq⟩ := h2 a p r (by omega) hp hr hne hdvd
  exact hB a S ha hS4 hsub hS hbal hcond hmod p r hp hr hdvd hpS hrS hne h3 hsq

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R2
