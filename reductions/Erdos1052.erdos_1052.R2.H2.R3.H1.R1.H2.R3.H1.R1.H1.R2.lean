import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R1

/-!
# Core Prime Mod-4 Shift Parity, Mod-12 Divisibility, and Seed Order Lock (`R2`)

Reduces `Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R3.H1.R1.H1` by isolating three proved arithmetic invariants (`H1`, `H2`, `H3`) and equipping the target bound (`H4`) with all three.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R1_H1_R2

open scoped Classical
open scoped BigOperators

/-- Structural arithmetic invariant `H1`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p →
    1 ≤ (1 + p).factorization 2 ∧
      (p % 4 = 3 → 2 ≤ (1 + p).factorization 2) ∧
      (p % 4 = 1 → (1 + p).factorization 2 = 1)

/-- Structural arithmetic invariant `H2`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    (p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11) ∧
      ((p % 12 = 7 ∨ p % 12 = 11) → 4 ∣ 1 + p) ∧
      ((p % 12 = 5 ∨ p % 12 = 11) → 6 ∣ 1 + p)

/-- Structural arithmetic invariant `H3`. -/
def H3 : Prop :=
  ∀ a r : ℕ, 1 ≤ a → r.Prime → 3 ≤ r → r ∣ 2 ^ a + 1 →
    2 ^ (a.factorization 2 + 1) ∣ r - 1 ∧ r % 8 ≠ 7

/-- Target `Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R3.H1.R1.H1` equipped with `H1`, `H2`, and `H3`. -/
def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    
    (∀ p ∈ c.primeFactors, 3 ≤ p → 1 ≤ (1 + p).factorization 2 ∧ (p % 4 = 3 → 2 ≤ (1 + p).factorization 2) ∧ (p % 4 = 1 → (1 + p).factorization 2 = 1)) →
    (∀ p ∈ c.primeFactors, 5 ≤ p → (p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11) ∧ ((p % 12 = 7 ∨ p % 12 = 11) → 4 ∣ 1 + p) ∧ ((p % 12 = 5 ∨ p % 12 = 11) → 6 ∣ 1 + p)) →
    (∀ a : ℕ, 1 ≤ a → ∀ r ∈ c.primeFactors, 3 ≤ r → r ∣ 2 ^ a + 1 → 2 ^ (a.factorization 2 + 1) ∣ r - 1 ∧ r % 8 ≠ 7) →
    ∃ K : ℕ, ∀ a : ℕ, 5 ≤ a →
      (∃ S : Finset ℕ,
        let b := 2^a*c
        let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
        4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧ (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
          u * (∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p)) →
    let D := max 2 (max c (∏ q ∈ c.primeFactors, (1+q^c.factorization q)))
    let B := fun t : ℕ => (Finset.Ioc D t).filter (fun r =>
      r.Prime ∧ ordCompl[2] (1+r) = 1 ∧ ∃ p s : ℕ, p.Prime ∧ s.Prime ∧
        r < s ∧ s < p ∧ r ∣ 1+p ∧ s ∣ 1+p ∧
        Relation.ReflTransGen (fun x y : ℕ => x.Prime ∧ x < y ∧ x ∣ 1+y) p t)
    ((2^a+1).primeFactors.filter (fun t => (B t).Nonempty)).card ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R1.H1 := by
  intro h1 h2 h3 h4 c hc hpow
  exact h4 c hc hpow
    (fun p hp hp3 => h1 p (Nat.prime_of_mem_primeFactors hp) hp3)
    (fun p hp hp5 => h2 p (Nat.prime_of_mem_primeFactors hp) hp5)
    (fun a ha r hr hr3 hrd => h3 a r ha (Nat.prime_of_mem_primeFactors hr) hr3 hrd)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R1_H1_R2
