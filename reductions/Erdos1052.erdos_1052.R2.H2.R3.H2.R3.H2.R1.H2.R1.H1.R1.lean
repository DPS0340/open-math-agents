import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1

/-!
# Unitary Self-Coprimality, Mod-3 Shift Dichotomy, and 3-Adic Class Bound (`R1`)

Reduces `Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H2.R1.H2.R1.H1` by isolating three proved arithmetic invariants (`H1`, `H2`, `H3`) and equipping the target bound (`H4`) with all three.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H1_R1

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

/-- Target `Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H2.R1.H2.R1.H1` equipped with `H1`, `H2`, and `H3`. -/
def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      (∀ p ∈ S, Nat.Coprime (1 + p) p) →
      (∀ p ∈ S, (p % 3 = 2 → 3 ∣ 1 + p) ∧ (p % 3 = 1 → ¬ 3 ∣ 1 + p)) →
      (S.filter (fun p => p % 3 = 2)).card ≤ (∏ p ∈ S, (1 + p)).factorization 3 →
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ L : ℕ, ∀ f : ℕ → ℕ, (∀ i ≤ L, f i ∈ S) →
      (∀ i < L, 32 ∣ 1+f i ∧ ordCompl[2] (1+f i) = f (i+1)) →
      (∀ i < L, f i % 480 = 223 ∧ f (i+1)%480 = 223 ∧ (1+f i).factorization 2 % 4 = 3) →
      ((Finset.range L).filter (fun i => 32768 ∣ 1+f i)).card ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 c hc hpow
  obtain ⟨K, hK⟩ := h4 c hc hpow
  refine ⟨K, fun a S => hK a S
    (fun p _ => by simpa only [pow_one] using h1 p 1)
    (fun p _ => ⟨fun hp2 => by simpa only [pow_one] using (h2 p 1).1 ⟨hp2, ⟨0, rfl⟩⟩, fun hp1 => by simpa only [pow_one] using (h2 p 1).2 (Or.inl hp1)⟩)
    (by have h3s := h3 S (fun _ => 1); have hodd1 : Odd (1 : ℕ) := ⟨0, rfl⟩; simpa only [hodd1, and_true, pow_one] using h3s)⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H1_R1
