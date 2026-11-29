import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2

/-!
# Rational abundancy splitting and integer simple-prime subcriticality for Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3

We reduce `Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3` into three steps:
- `H1`: `1 ≤ padicValNat 2 n`, exact rational abundancy factorization over `2`, `R`, `S`, and
  lower bound `(4 / 3 : ℚ)` on `prod_R * prod_S`.
- `H2`: strict upper bounds `< 2` on `prod_R * prod_S` and `prod_S`, plus integer subcriticality
  `∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p`.
- `H3`: target bound carrying `4 / 3 ≤ prod_R * prod_S < 2` and integer subcriticality.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2

/-- `1 ≤ a`, rational abundancy splitting over `2`, `R`, `S`, and `4 / 3` lower bound. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    1 ≤ padicValNat 2 n ∧
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) = 2 ∧
    (4 / 3 : ℚ) ≤
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹))

/-- Strict upper bounds `< 2` and integer simple-prime subcriticality. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    1 ≤ padicValNat 2 n →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) = 2 →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 ∧
    (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 ∧
    ∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p

/-- Target bound carrying `4 / 3 ≤ prod_R * prod_S < 2` and integer subcriticality. -/
def H3 : Prop :=
  (∀ p e : ℕ,
    (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)) →
  (∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3) →
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (4 / 3 : ℚ) ≤
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 →
    ∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p →
    n.primeFactors.card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2.H3 := by
  intro h1 h2 h3 hp1 hp2
  obtain ⟨K, hB⟩ := h3 hp1 hp2
  refine ⟨K, fun n hn => ?_⟩
  obtain ⟨ha1, hrat, h43⟩ := h1 n hn
  obtain ⟨hlt2, _, hsubcrit⟩ := h2 n hn ha1 hrat
  exact hB n hn h43 hlt2 hsubcrit

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2
