import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R1

/-!
# Euler Balance, Odd-Prime Support Cap, and Core Prime 2-Adic Valuation (`R3`)

Reduces `Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R3.H1.R1.H1` by isolating three proved arithmetic invariants (`H1`, `H2`, `H3`) and equipping the target bound (`H4`) with all three.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R1_H1_R3

open scoped Classical
open scoped BigOperators

/-- Structural arithmetic invariant `H1`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

/-- Structural arithmetic invariant `H2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

/-- Structural arithmetic invariant `H3`. -/
def H3 : Prop :=
  ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
    (1 + p ^ e).factorization 2 = 1

/-- Target `Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R3.H1.R1.H1` equipped with `H1`, `H2`, and `H3`. -/
def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    
    (∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    (∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1) →
    (∀ p ∈ c.primeFactors, p ≠ 2 → (Even (c.factorization p) ∨ p % 4 = 1) → (1 + p ^ c.factorization p).factorization 2 = 1) →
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
  exact h4 c hc hpow h1 (fun n hn => h2 n (h1 n hn).1 (h1 n hn).2)
    (fun p hp hp2 he => h3 p (c.factorization p) (Nat.prime_of_mem_primeFactors hp) hp2 he)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R1_H1_R3
