import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1

/-!
# Mersenne Exponent Primality, Mod-24 Seed Exclusion, and Balance Sourcing for `R2.H2.R3.H2.R3.H1.R1.H2`

Reduction of `Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H1.R1.H2` (bounding the number of simple
Mersenne primes `q ∈ S` with `ordCompl[2] (1 + q) = 1` for a fixed odd powerful core `c`).

For every simple Mersenne prime `q ∈ S` with `3 < q`:
1. `H1`: Mersenne exponent primality (`3 ≤ (1 + q).factorization 2 ∧ Nat.Prime ((1 + q).factorization 2)`).
2. `H2`: Mod-24 congruence (`q % 24 = 7`) and quadratic-reciprocity seed exclusion (`¬ q ∣ 2 ^ a + 1`).
3. `H3`: Unitary balance sourcing: every `q ∈ S` with `¬ q ∣ 2 ^ a + 1` divides either the fixed
   core divisor sum `σ*(c)` or a shift `1 + s` for some strictly larger `s ∈ S`.
4. `H4`: Refined count bound for Mersenne primes `3 < q` sourced by a strictly larger shift `1 + s`
   carrying all invariants above (with `{3}` and `σ*(c)` contributing at most `1 + ω(σ*(c))`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H2_R1

open scoped Classical

/-- Every Mersenne prime `q > 3` has prime 2-adic exponent `e = v_2(1 + q) ≥ 3`. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 3 < q → ordCompl[2] (1 + q) = 1 →
    3 ≤ (1 + q).factorization 2 ∧ Nat.Prime ((1 + q).factorization 2)

/-- Every Mersenne prime `q > 3` satisfies `q % 24 = 7` and divides no `2 ^ a + 1`. -/
def H2 : Prop :=
  ∀ q a : ℕ, q.Prime → 3 < q → ordCompl[2] (1 + q) = 1 →
    q % 24 = 7 ∧ ¬ q ∣ 2 ^ a + 1

/-- In the unitary balance, any simple odd prime not dividing `2 ^ a + 1` divides `σ*(c)` or `1 + s` (`q < s ∈ S`). -/
def H3 : Prop :=
  ∀ c a : ℕ, ∀ S : Finset ℕ,
    Odd c → 5 ≤ a →
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    ∀ q ∈ S, ¬ q ∣ 2 ^ a + 1 →
      q ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) ∨
        ∃ s ∈ S, q < s ∧ q ∣ 1 + s

/-- Uniform count bound for Mersenne primes `q > 3` sourced from a strictly larger prime in `S`. -/
def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q =>
        3 < q ∧ ordCompl[2] (1 + q) = 1 ∧
        3 ≤ (1 + q).factorization 2 ∧ Nat.Prime ((1 + q).factorization 2) ∧
        q % 24 = 7 ∧ ¬ q ∣ 2 ^ a + 1 ∧
        ∃ s ∈ S, q < s ∧ q ∣ 1 + s)).card ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1.H2 := by
  classical
  intro h1 h2 h3 h4 c hc hpow
  obtain ⟨K, hK⟩ := h4 c hc hpow
  let V := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  refine ⟨1 + V.primeFactors.card + K, fun a S ha hS4 hSsub hpS hbal => ?_⟩
  have hV0 : V ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  let M := S.filter (fun q => ordCompl[2] (1 + q) = 1)
  let R := S.filter (fun q =>
    3 < q ∧ ordCompl[2] (1 + q) = 1 ∧
    3 ≤ (1 + q).factorization 2 ∧ Nat.Prime ((1 + q).factorization 2) ∧
    q % 24 = 7 ∧ ¬ q ∣ 2 ^ a + 1 ∧
    ∃ s ∈ S, q < s ∧ q ∣ 1 + s)
  have hcover : M ⊆ ({3} : Finset ℕ) ∪ (V.primeFactors ∪ R) := by
    intro q hq
    obtain ⟨hqS, hmer⟩ := Finset.mem_filter.mp hq
    have hq3le := (Finset.mem_Icc.mp (hSsub hqS)).1
    by_cases hq3 : q = 3
    · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr hq3)
    have hqgt3 : 3 < q := by omega
    have hqp := (hpS q hqS).1
    obtain ⟨he3, heprime⟩ := h1 q hqp hqgt3 hmer
    obtain ⟨hq24, hseed⟩ := h2 q a hqp hqgt3 hmer
    rcases h3 c a S hc ha hSsub hpS hbal q hqS hseed with hV | ⟨s, hs, hlt, hqs⟩
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hqp, hV, hV0⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hqS, hqgt3, hmer, he3, heprime, hq24, hseed, s, hs, hlt, hqs⟩))
  have h1c := Finset.card_le_card hcover
  have h2c := Finset.card_union_le ({3} : Finset ℕ) (V.primeFactors ∪ R)
  have h3c := Finset.card_union_le V.primeFactors R
  have hRle : R.card ≤ K := hK a S ha hS4 hSsub hpS hbal
  simp only [Finset.card_singleton] at h2c
  change M.card ≤ 1 + V.primeFactors.card + K
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H2_R1
