import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R3

/-!
# Mod-3/5 Parity Lock, Balance Sourcing, and Mod-11/17/73 Sieve for `R2.H2.R3.H2.R3.H1.R3.H2`

Reduction of `Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H1.R3.H2` (dyadic-ratio high-jump chain heads).

We isolate three independent proved number-theoretic obstructions and a refined head bound:
1. `H1`: Local lower bound and mod-3/mod-5 parity lock (`95 ≤ q`, `q % 3 ≠ 0`, `q % 5 ≠ 0`,
   `r % 3 = 1 → Odd (v_2(1 + q)) ∧ q % 3 = 1`).
2. `H2`: Quadratic-reciprocity seed exclusion and unitary-balance sourcing (`q ∣ σ*(c) ∨ ∃ s ∈ S, q < s ∧ q ∣ 1 + s`).
3. `H3`: Multiplicative-order prime sieve modulo `11`, `17`, and `73` on `1 + q = 2 ^ v * r`.
4. `H4`: Refined non-core chain-head bound intersected with all three invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R3_H2_R1

open scoped Classical

/-- Local lower bound and mod-3/mod-5 parity lock for prime high-jump transitions. -/
def H1 : Prop :=
  ∀ q r : ℕ, q.Prime → 3 ≤ r → 32 ∣ 1 + q → ordCompl[2] (1 + q) = r →
    95 ≤ q ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 0 ∧
      (r % 3 = 1 → Odd ((1 + q).factorization 2) ∧ q % 3 = 1)

/-- Unitary-balance sourcing: every `32 ∣ 1 + q` prime in `S` avoids `2 ^ a + 1` and divides `σ*(c)` or `1 + s` (`q < s`). -/
def H2 : Prop :=
  ∀ c a : ℕ, ∀ S : Finset ℕ,
    Odd c → 5 ≤ a →
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    ∀ q ∈ S, 32 ∣ 1 + q →
      ¬ q ∣ 2 ^ a + 1 ∧
        (q ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) ∨
          ∃ s ∈ S, q < s ∧ q ∣ 1 + s)

/-- Multiplicative-order sieve modulo 11, 17, and 73 on prime shifts `1 + q = 2 ^ v * r`. -/
def H3 : Prop :=
  ∀ q : ℕ, q.Prime →
    let r := ordCompl[2] (1 + q)
    3 ≤ r → 32 ∣ 1 + q →
    (2 ^ ((1 + q).factorization 2 % 10) * r) % 11 ≠ 1 ∧
      (2 ^ ((1 + q).factorization 2 % 8) * r) % 17 ≠ 1 ∧
      (2 ^ ((1 + q).factorization 2 % 9) * r) % 73 ≠ 1

/-- Uniform non-core chain-head bound refined with parity lock, balance sourcing, and mod-11/17/73 sieves. -/
def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧
        (¬ ∃ q' ∈ S, 32 ∣ 1 + q' ∧ ordCompl[2] (1 + q') = q) ∧
        5 ≤ (1 + q).factorization 2 ∧ Odd r ∧ 32 * r ≤ 1 + q ∧ 31 * r ≤ q ∧
        95 ≤ q ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 0 ∧
        (r % 3 = 1 → Odd ((1 + q).factorization 2) ∧ q % 3 = 1) ∧
        ¬ q ∣ 2 ^ a + 1 ∧
        (2 ^ ((1 + q).factorization 2 % 10) * r) % 11 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 8) * r) % 17 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 9) * r) % 73 ≠ 1 ∧
        ∃ s ∈ S, q < s ∧ q ∣ 1 + s)).card ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R3.H2 := by
  classical
  intro h1 h2 h3 h4 c hc hpow
  obtain ⟨K, hK⟩ := h4 c hc hpow
  let V := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  refine ⟨V.primeFactors.card + K, fun a S ha hS4 hSsub hpS hbal => ?_⟩
  have hV0 : V ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  let T := S.filter (fun q =>
    let r := ordCompl[2] (1 + q)
    r ∈ S ∧ 32 ∣ 1 + q ∧
    (¬ ∃ q' ∈ S, 32 ∣ 1 + q' ∧ ordCompl[2] (1 + q') = q) ∧
    5 ≤ (1 + q).factorization 2 ∧ Odd r ∧ 32 * r ≤ 1 + q ∧ 31 * r ≤ q)
  let R := S.filter (fun q =>
    let r := ordCompl[2] (1 + q)
    r ∈ S ∧ 32 ∣ 1 + q ∧
    (¬ ∃ q' ∈ S, 32 ∣ 1 + q' ∧ ordCompl[2] (1 + q') = q) ∧
    5 ≤ (1 + q).factorization 2 ∧ Odd r ∧ 32 * r ≤ 1 + q ∧ 31 * r ≤ q ∧
    95 ≤ q ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 0 ∧
    (r % 3 = 1 → Odd ((1 + q).factorization 2) ∧ q % 3 = 1) ∧
    ¬ q ∣ 2 ^ a + 1 ∧
    (2 ^ ((1 + q).factorization 2 % 10) * r) % 11 ≠ 1 ∧
    (2 ^ ((1 + q).factorization 2 % 8) * r) % 17 ≠ 1 ∧
    (2 ^ ((1 + q).factorization 2 % 9) * r) % 73 ≠ 1 ∧
    ∃ s ∈ S, q < s ∧ q ∣ 1 + s)
  have hcover : T ⊆ V.primeFactors ∪ R := by
    intro q hq
    obtain ⟨hqS, hrS, h32, hhead, hv5, hodd, h32r, h31r⟩ := Finset.mem_filter.mp hq
    have hqp := (hpS q hqS).1
    have hr3 := (Finset.mem_Icc.mp (hSsub hrS)).1
    obtain ⟨h95, hq3, hq5, hlock⟩ := h1 q (ordCompl[2] (1 + q)) hqp hr3 h32 rfl
    obtain ⟨hseed, hsrc⟩ := h2 c a S hc ha hSsub hpS hbal q hqS h32
    obtain ⟨h11, h17, h73⟩ := h3 q hqp hr3 h32
    rcases hsrc with hV | ⟨s, hs, hlt, hqs⟩
    · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hqp, hV, hV0⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hqS, hrS, h32, hhead, hv5, hodd, h32r, h31r, h95, hq3, hq5, hlock, hseed, h11, h17, h73, s, hs, hlt, hqs⟩)
  have hcard := (Finset.card_le_card hcover).trans (Finset.card_union_le V.primeFactors R)
  have hRle : R.card ≤ K := hK a S ha hS4 hSsub hpS hbal
  change T.card ≤ V.primeFactors.card + K
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R3_H2_R1
