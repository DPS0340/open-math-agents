import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R1

/-!
# Core Prime Self-Coprimality, Mod-3 Dichotomy, and 3-Adic Class Bound (`R1`)

Reduces `Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R3.H1.R1.H1` by isolating three proved arithmetic invariants (`H1`, `H2`, `H3`) and equipping the target bound (`H4`) with all three.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R1_H1_R1

open scoped Classical
open scoped BigOperators

/-- Structural arithmetic invariant `H1`. -/
def H1 : Prop :=
  ∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)

/-- Structural arithmetic invariant `H2`. -/
def H2 : Prop :=
  ∀ p e : ℕ,
    (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)

/-- Structural arithmetic invariant `H3`. -/
def H3 : Prop :=
  ∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3

/-- Target `Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R3.H1.R1.H1` equipped with `H1`, `H2`, and `H3`. -/
def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    
    (∀ p ∈ c.primeFactors, Nat.Coprime (1 + p ^ c.factorization p) (p ^ c.factorization p)) →
    (∀ p ∈ c.primeFactors, (p % 3 = 2 ∧ Odd (c.factorization p) → 3 ∣ 1 + p ^ c.factorization p) ∧
      ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even (c.factorization p))) → ¬ 3 ∣ 1 + p ^ c.factorization p)) →
    (c.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (c.factorization p))).card ≤
      (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)).factorization 3 →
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
  exact h4 c hc hpow (fun p _ => h1 p (c.factorization p)) (fun p _ => h2 p (c.factorization p)) (h3 c.primeFactors c.factorization)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H1_R1_H1_R1
