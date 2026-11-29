import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R3

/-!
# Exponential Descent, Seed Exclusion, and Mod-7/11/31 Sieve for `R2.H2.R3.H2.R3.H2.R3.H2`

Reduction of `Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H2.R3.H2` (modular-locked high-jump chain
length impossibility).

We strengthen the chain-impossibility hypothesis with three independent proved invariants:
1. `H1`: Exponential descent (`31 ^ L * f L ≤ f 0`) and strict monotonicity (`∀ i < L, f (i + 1) < f i`).
2. `H2`: Quadratic-reciprocity seed exclusion along the chain (`∀ i < L, ¬ f i ∣ 2 ^ a + 1`).
3. `H3`: Multiplicative-order prime sieve modulo `7`, `11`, and `31` at every link `i < L`.
4. `H4`: Uniform high-jump chain length impossibility strengthened with all three invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R3_H2_R1

open scoped Classical

/-- Exponential descent and strict monotonicity for high-jump shift chains `32 ∣ 1 + f i`. -/
def H1 : Prop :=
  ∀ (L : ℕ) (f : ℕ → ℕ), (∀ i ≤ L, 3 ≤ f i) →
    (∀ i < L, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1)) →
    31 ^ L * f L ≤ f 0 ∧ ∀ i < L, f (i + 1) < f i

/-- Quadratic-reciprocity exclusion of `32 ∣ 1 + q` primes from `2 ^ a + 1`. -/
def H2 : Prop :=
  ∀ q a : ℕ, q.Prime → 32 ∣ 1 + q → ¬ q ∣ 2 ^ a + 1

/-- Multiplicative-order sieve modulo 7, 11, and 31 on prime shifts `1 + q = 2 ^ v * r`. -/
def H3 : Prop :=
  ∀ q : ℕ, q.Prime →
    let r := ordCompl[2] (1 + q)
    3 ≤ r → 32 ∣ 1 + q →
    (2 ^ ((1 + q).factorization 2 % 3) * r) % 7 ≠ 1 ∧
      (2 ^ ((1 + q).factorization 2 % 10) * r) % 11 ≠ 1 ∧
      (2 ^ ((1 + q).factorization 2 % 5) * r) % 31 ≠ 1

/-- Uniform high-jump chain impossibility strengthened with exponential descent, seed exclusion, and sieves. -/
def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ f : ℕ → ℕ, (∀ i ≤ L, f i ∈ S) →
      (∀ i < L, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1)) →
      (∀ i < L, 95 ≤ f i ∧ f i % 3 ≠ 0 ∧ f i % 5 ≠ 0 ∧
        (f (i + 1) % 3 = 1 → Odd ((1 + f i).factorization 2) ∧ f i % 3 = 1)) →
      31 ^ L * f L ≤ f 0 → (∀ i < L, f (i + 1) < f i) →
      (∀ i < L, ¬ f i ∣ 2 ^ a + 1) →
      (∀ i < L, (2 ^ ((1 + f i).factorization 2 % 3) * f (i + 1)) % 7 ≠ 1 ∧
        (2 ^ ((1 + f i).factorization 2 % 10) * f (i + 1)) % 11 ≠ 1 ∧
        (2 ^ ((1 + f i).factorization 2 % 5) * f (i + 1)) % 31 ≠ 1) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R3.H2 := by
  intro h1 h2 h3 h4 c hc hpow
  obtain ⟨L, hL⟩ := h4 c hc hpow
  refine ⟨L, fun a S ha hS4 hSsub hpS hbal f hfS hstep hlock => ?_⟩
  have hf3 : ∀ i ≤ L, 3 ≤ f i := fun i hi => (Finset.mem_Icc.mp (hSsub (hfS i hi))).1
  obtain ⟨hexp, hdec⟩ := h1 L f hf3 hstep
  have hseed : ∀ i < L, ¬ f i ∣ 2 ^ a + 1 := fun i hi =>
    h2 (f i) a (hpS (f i) (hfS i (by omega))).1 (hstep i hi).1
  have hsieve : ∀ i < L, (2 ^ ((1 + f i).factorization 2 % 3) * f (i + 1)) % 7 ≠ 1 ∧
      (2 ^ ((1 + f i).factorization 2 % 10) * f (i + 1)) % 11 ≠ 1 ∧
      (2 ^ ((1 + f i).factorization 2 % 5) * f (i + 1)) % 31 ≠ 1 := by
    intro i hi
    have hord := (hstep i hi).2
    have hr3 : 3 ≤ ordCompl[2] (1 + f i) := hord.symm ▸ hf3 (i + 1) (by omega)
    simpa only [hord] using h3 (f i) (hpS (f i) (hfS i (by omega))).1 hr3 (hstep i hi).1
  exact hL a S ha hS4 hSsub hpS hbal f hfS hstep hlock hexp hdec hseed hsieve

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R3_H2_R1
