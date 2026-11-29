import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1

/-!
# Fermat-Layer 2-Adic Lock, Seed Exclusivity, and Odd-Order Elimination for `R2.H2.R3.H1.R1.H1.R1.H1`

Reduction of `Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1` (bounding simple Fermat-layer
seed primes `p ∈ S` dividing `2 ^ (2 ^ a.factorization 2) + 1` with `1 ≤ a.factorization 2`).

We isolate three independent proved number-theoretic obstructions and the refined count:
1. `H1`: Exact Fermat-layer 2-adic lock (`2 ^ (a.factorization 2 + 1) ∣ p - 1 ∧ p % 4 = 1 ∧ 5 ≤ p`)
   and lifting `p ∣ 2 ^ (2 ^ a.factorization 2) + 1 → p ∣ 2 ^ a + 1`.
2. `H2`: Balance seed exclusivity (`¬ p ∣ σ*(c) ∧ ∀ s ∈ S, ¬ p ∣ 1 + s`).
3. `H3`: Odd-order prime elimination (`¬ 73 ∣ 2 ^ a + 1 ∧ ¬ 337 ∣ 2 ^ a + 1 ∧ ¬ 601 ∣ 2 ^ a + 1`).
4. `H4`: Refined Fermat-layer seed-prime bound intersected with all three invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R3

open scoped Classical

/-- Every prime divisor `p` of `2 ^ (2 ^ v_2(a)) + 1` (`1 ≤ v_2(a)`) divides `2 ^ a + 1`, satisfies `2 ^ (v_2(a) + 1) ∣ p - 1`, `p % 4 = 1`, and `5 ≤ p`. -/
def H1 : Prop :=
  ∀ a p : ℕ, 1 ≤ a → 1 ≤ a.factorization 2 → p.Prime → p ∣ 2 ^ (2 ^ a.factorization 2) + 1 →
    p ∣ 2 ^ a + 1 ∧ 2 ^ (a.factorization 2 + 1) ∣ p - 1 ∧ p % 4 = 1 ∧ 5 ≤ p

/-- Balance seed exclusivity: any simple seed prime `p ∈ S` (`p ∣ 2 ^ a + 1`) divides neither `σ*(c)` nor any `1 + s` (`s ∈ S`). -/
def H2 : Prop :=
  ∀ c a : ℕ, ∀ S : Finset ℕ, Odd c → 5 ≤ a →
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    ∀ p ∈ S, p ∣ 2 ^ a + 1 →
      ¬ p ∣ (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) ∧ ∀ s ∈ S, ¬ p ∣ 1 + s

/-- Odd-order exclusion: `73`, `337`, and `601` divide `2 ^ a + 1` for no `a`. -/
def H3 : Prop :=
  ∀ a : ℕ, ¬ 73 ∣ 2 ^ a + 1 ∧ ¬ 337 ∣ 2 ^ a + 1 ∧ ¬ 601 ∣ 2 ^ a + 1

/-- Uniform Fermat-layer seed-prime bound refined with 2-adic lock, seed exclusivity, and odd-order exclusions. -/
def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 1 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => p ∣ 2 ^ (2 ^ a.factorization 2) + 1 ∧ p ∣ 2 ^ a + 1 ∧
        2 ^ (a.factorization 2 + 1) ∣ p - 1 ∧ p % 4 = 1 ∧ 5 ≤ p ∧
        p ≠ 73 ∧ p ≠ 337 ∧ p ≠ 601 ∧
        ¬ p ∣ (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) ∧
        ∀ s ∈ S, ¬ p ∣ 1 + s)).card ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1.H1 := by
  classical
  intro h1 h2 h3 h4 c hc hpow
  obtain ⟨K, hK⟩ := h4 c hc hpow
  refine ⟨K, fun a S ha hv2 hS4 hSsub hpS hbal => ?_⟩
  obtain ⟨h73, h337, h601⟩ := h3 a
  have hsub :
      S.filter (fun p => p ∣ 2 ^ (2 ^ a.factorization 2) + 1) ⊆
      S.filter (fun p => p ∣ 2 ^ (2 ^ a.factorization 2) + 1 ∧ p ∣ 2 ^ a + 1 ∧
        2 ^ (a.factorization 2 + 1) ∣ p - 1 ∧ p % 4 = 1 ∧ 5 ≤ p ∧
        p ≠ 73 ∧ p ≠ 337 ∧ p ≠ 601 ∧
        ¬ p ∣ (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) ∧
        ∀ s ∈ S, ¬ p ∣ 1 + s) := by
    intro p hp
    obtain ⟨hp_mem, hpf⟩ := Finset.mem_filter.mp hp
    have hpp := (hpS p hp_mem).1
    obtain ⟨hpa, hord, hp4, hp5⟩ := h1 a p (by omega) hv2 hpp hpf
    obtain ⟨hnotV, hnotS⟩ := h2 c a S hc ha hSsub hpS hbal p hp_mem hpa
    have hne73 : p ≠ 73 := fun h => h73 (h ▸ hpa)
    have hne337 : p ≠ 337 := fun h => h337 (h ▸ hpa)
    have hne601 : p ≠ 601 := fun h => h601 (h ▸ hpa)
    exact Finset.mem_filter.mpr
      ⟨hp_mem, hpf, hpa, hord, hp4, hp5, hne73, hne337, hne601, hnotV, hnotS⟩
  exact (Finset.card_le_card hsub).trans (hK a S ha hv2 hS4 hSsub hpS hbal)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R3
