import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2

/-!
# Coprimality, unitary Euler-product identity, and odd-prime cardinality cap (R1) for Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R2.H2

We reduce `Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R2.H2` into four hypotheses (`H1`, `H2`, `H3` proved; `H4` open):
- `H1`: Adjacent prime-power coprimality `Nat.Coprime (1 + p ^ e) (p ^ e)`.
- `H2`: Euler-product identity `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`.
- `H3`: Odd-prime cardinality bound `(n.primeFactors.erase 2).card ≤ n.factorization 2 + 1`.
- `H4`: `Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R2.H2` equipped with `H1`, `H2`, and `H3`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2_H2_R1

/-- Adjacent prime-power coprimality `Nat.Coprime (1 + p ^ e) (p ^ e)`. -/
def H1 : Prop :=
  ∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)

/-- Euler-product identity `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

/-- Odd-prime cardinality bound `(n.primeFactors.erase 2).card ≤ n.factorization 2 + 1`. -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n → (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

/-- Open core equipped with `H1`, `H2`, and `H3`. -/
def H4 : Prop :=
  (∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)) →
  (∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
  (∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n → (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1) →
  (
    ∀ c : ℕ, Odd c → (∀ l ∈ c.primeFactors, 2 ≤ c.factorization l) →
        ∃ K : ℕ, ∀ a : ℕ, ∀ T : Finset ℕ,
          let b := 2^a*c
          let u := ∏ l ∈ b.primeFactors, (1+l^b.factorization l)
          let m := ∏ l ∈ T, l
          let A := u*(∏ l ∈ T, (1+l))
          let B := (2*b)*m
          let n := A/(A.gcd B)
          let v := B/(A.gcd B)
          let k := (n+1).gcd v
          let P := (n+1)/k
          5 ≤ a → n.Prime → ¬n ∣ 2^a+1 → ¬ k.Coprime m →
          (let x := P.minFac
           let y := P/x
           x ≠ y ∧ x ≠ n ∧ y ≠ n ∧ x ∉ T ∧ y ∉ T ∧ n ∉ T ∧
            P=x*y ∧ v=k*((1+x)*(1+y)) ∧
            let W := insert n (insert x (insert y T))
            4 ≤ W.card ∧ W ⊆ Finset.Icc 3 u ∧ (∀ l ∈ W, l.Prime ∧ ¬l ∣ b)) →
            P ≤ K*(v/k-P)
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2_H2_R1
