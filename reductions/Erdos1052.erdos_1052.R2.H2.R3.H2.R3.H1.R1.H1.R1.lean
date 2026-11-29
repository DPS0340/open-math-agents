import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1

/-!
# Dyadic Predecessor Window, Seed Exclusion, and Mod-7/11/31 Sieve for `R2.H2.R3.H2.R3.H1.R1.H1`

Reduction of `Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H1.R1.H1` (bounding high-jump chain heads
`q ∈ S` outside the fixed core divisor sum reached by a short unary shift `p ∈ S`, `¬ 32 ∣ 1 + p`,
`ordCompl[2] (1 + p) = q`).

We isolate three independent number-theoretic invariants and the refined head count:
1. `H1`: Exact dyadic jump bounds for the head `q` (`5 ≤ v_2(1 + q)`, `95 ≤ q`, `31 * r ≤ q`).
2. `H2`: Short unary predecessor window (`1 ≤ v_2(1 + p) ≤ 4`, `2 * q ≤ 1 + p ≤ 16 * q`, `q < p`)
   and quadratic-reciprocity seed exclusion (`¬ q ∣ 2 ^ a + 1`).
3. `H3`: Multiplicative-order prime sieve modulo `7`, `11`, and `31` on `1 + q = 2 ^ v * r`.
4. `H4`: Refined chain-head count bound intersected with all three invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1

open scoped Classical

/-- Dyadic lower bounds and jump ratio for a high-jump chain head `q`. -/
def H1 : Prop :=
  ∀ q : ℕ,
    let r := ordCompl[2] (1 + q)
    3 ≤ r → 32 ∣ 1 + q →
    5 ≤ (1 + q).factorization 2 ∧ 95 ≤ q ∧ 31 * r ≤ q

/-- Short unary predecessor window (`2 * q ≤ 1 + p ≤ 16 * q`) and seed exclusion `¬ q ∣ 2 ^ a + 1`. -/
def H2 : Prop :=
  ∀ q p a : ℕ, q.Prime → p.Prime → 3 ≤ p → 32 ∣ 1 + q → ¬ 32 ∣ 1 + p →
    ordCompl[2] (1 + p) = q →
    ¬ q ∣ 2 ^ a + 1 ∧ 1 ≤ (1 + p).factorization 2 ∧ (1 + p).factorization 2 ≤ 4 ∧
      2 * q ≤ 1 + p ∧ 1 + p ≤ 16 * q ∧ q < p

/-- Multiplicative-order sieve modulo 7, 11, and 31 on prime shifts `1 + q = 2 ^ v * r`. -/
def H3 : Prop :=
  ∀ q : ℕ, q.Prime →
    let r := ordCompl[2] (1 + q)
    3 ≤ r → 32 ∣ 1 + q →
    (2 ^ ((1 + q).factorization 2 % 3) * r) % 7 ≠ 1 ∧
      (2 ^ ((1 + q).factorization 2 % 10) * r) % 11 ≠ 1 ∧
      (2 ^ ((1 + q).factorization 2 % 5) * r) % 31 ≠ 1

/-- Uniform short-predecessor chain-head bound refined with dyadic bounds, predecessor window, and sieves. -/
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
        (r ∈ S ∧ 32 ∣ 1 + q ∧ ¬ ∃ q' ∈ S, 32 ∣ 1 + q' ∧ ordCompl[2] (1 + q') = q) ∧
        ¬ q ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) ∧
        5 ≤ (1 + q).factorization 2 ∧ 95 ≤ q ∧ 31 * r ≤ q ∧ ¬ q ∣ 2 ^ a + 1 ∧
        (2 ^ ((1 + q).factorization 2 % 3) * r) % 7 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 10) * r) % 11 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 5) * r) % 31 ≠ 1 ∧
        ∃ p ∈ S, ¬ 32 ∣ 1 + p ∧ ordCompl[2] (1 + p) = q ∧
          1 ≤ (1 + p).factorization 2 ∧ (1 + p).factorization 2 ≤ 4 ∧
          2 * q ≤ 1 + p ∧ 1 + p ≤ 16 * q ∧ q < p)).card ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1.H1 := by
  classical
  intro h1 h2 h3 h4 c hc hpow
  obtain ⟨K, hK⟩ := h4 c hc hpow
  refine ⟨K, fun a S ha hS4 hSsub hpS hbal => ?_⟩
  have hsub :
      S.filter (fun q => (ordCompl[2] (1 + q) ∈ S ∧ 32 ∣ 1 + q ∧
        ¬ ∃ q' ∈ S, 32 ∣ 1 + q' ∧ ordCompl[2] (1 + q') = q) ∧
        ¬ q ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) ∧
        ∃ p ∈ S, ¬ 32 ∣ 1 + p ∧ ordCompl[2] (1 + p) = q) ⊆
      S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        (r ∈ S ∧ 32 ∣ 1 + q ∧ ¬ ∃ q' ∈ S, 32 ∣ 1 + q' ∧ ordCompl[2] (1 + q') = q) ∧
        ¬ q ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) ∧
        5 ≤ (1 + q).factorization 2 ∧ 95 ≤ q ∧ 31 * r ≤ q ∧ ¬ q ∣ 2 ^ a + 1 ∧
        (2 ^ ((1 + q).factorization 2 % 3) * r) % 7 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 10) * r) % 11 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 5) * r) % 31 ≠ 1 ∧
        ∃ p ∈ S, ¬ 32 ∣ 1 + p ∧ ordCompl[2] (1 + p) = q ∧
          1 ≤ (1 + p).factorization 2 ∧ (1 + p).factorization 2 ≤ 4 ∧
          2 * q ≤ 1 + p ∧ 1 + p ≤ 16 * q ∧ q < p) := by
    intro q hq
    obtain ⟨hqS, ⟨hrS, h32, hhead⟩, hnotV, p, hp, hnot32p, hordp⟩ := Finset.mem_filter.mp hq
    have hqp := (hpS q hqS).1
    have hpp := (hpS p hp).1
    have hr3 := (Finset.mem_Icc.mp (hSsub hrS)).1
    have hp3 := (Finset.mem_Icc.mp (hSsub hp)).1
    obtain ⟨hv5, h95, h31r⟩ := h1 q hr3 h32
    obtain ⟨hseed, hv1p, hv4p, h2q, h16q, hqp_lt⟩ := h2 q p a hqp hpp hp3 h32 hnot32p hordp
    obtain ⟨h7, h11, h31⟩ := h3 q hqp hr3 h32
    exact Finset.mem_filter.mpr
      ⟨hqS, ⟨hrS, h32, hhead⟩, hnotV, hv5, h95, h31r, hseed, h7, h11, h31,
        p, hp, hnot32p, hordp, hv1p, hv4p, h2q, h16q, hqp_lt⟩
  exact (Finset.card_le_card hsub).trans (hK a S ha hS4 hSsub hpS hbal)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1
