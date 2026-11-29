import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2

/-!
# Exact 2-Adic Valuation Lock, Non-Residue Euler Criterion, and Half-Exponent Square Root for `R2.H2.R3.H1.R3.H1.R2.H3`

Reduction of `Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R2.H3` (bounding the multiplicity of
`q % 24 = 13` prime factors of `2 ^ a + 1` when `a % 4 = 2`).

We isolate three independent proved number-theoretic obstructions and the refined count:
1. `H1`: Sharp threshold and exact 2-adic lock (`13 ≤ q ∧ 4 ∣ q - 1 ∧ ¬ 8 ∣ q - 1`).
2. `H2`: Quadratic non-residue Euler criterion (`2 ^ ((q - 1) / 2) % q = q - 1` for `q % 24 = 13`).
3. `H3`: Half-exponent square-root of `-1` and odd-part power lock
   (`(2 ^ (a / 2)) ^ 2 % q = q - 1 ∧ 2 ^ (2 * ordCompl[2] (q - 1)) % q = q - 1`).
4. `H4`: Refined `countP` bound intersected with all three invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R2

open scoped Classical

/-- Sharp lower bound `13 ≤ q` and exact 2-adic divisibility `4 ∣ q - 1`, `¬ 8 ∣ q - 1` for `q % 24 = 13`. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q % 24 = 13 → 13 ≤ q ∧ 4 ∣ q - 1 ∧ ¬ 8 ∣ q - 1

/-- Quadratic non-residue Euler criterion: `2 ^ ((q - 1) / 2) % q = q - 1` for `q % 24 = 13`. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → q % 24 = 13 → 2 ^ ((q - 1) / 2) % q = q - 1

/-- Half-exponent square root of `-1` and odd-part power lock for `a % 4 = 2` and `q % 24 = 13`. -/
def H3 : Prop :=
  ∀ a q : ℕ, q.Prime → a % 4 = 2 → q ∣ 2 ^ a + 1 → q % 24 = 13 →
    (2 ^ (a / 2)) ^ 2 % q = q - 1 ∧ 2 ^ (2 * ordCompl[2] (q - 1)) % q = q - 1

/-- Uniform `q % 24 = 13` seed-factor count refined with `13 ≤ q`, Euler criterion, and half-exponent lock. -/
def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a % 4 = 2 →
      a.factorization 3 ≤ c.primeFactorsList.length + 4 →
      (3 ∣ c ∨ ¬ 3 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) ∨
        (Even a ∧ ∃ p ∈ c.primeFactors, p % 12 = 5 ∧ p ∣ 2 ^ a + 1 ∧ a.factorization 2 < (p - 1).factorization 2)) →
      (2 ^ a + 1).primeFactorsList.countP (fun q => decide (q % 24 = 13 ∧ 13 ≤ q ∧ 4 ∣ q - 1 ∧ ¬ 8 ∣ q - 1 ∧
        2 ^ ((q - 1) / 2) % q = q - 1 ∧ (2 ^ (a / 2)) ^ 2 % q = q - 1 ∧
        2 ^ (2 * ordCompl[2] (q - 1)) % q = q - 1)) ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2.H3 := by
  intro h1 h2 h3 h4 c hc hpow
  obtain ⟨K, hK⟩ := h4 c hc hpow
  refine ⟨K, fun a S ha hS4 hSsub hpS hbal ha4 ha3 hcore => ?_⟩
  have hmono : (2 ^ a + 1).primeFactorsList.countP (fun q => decide (q % 24 = 13)) ≤
      (2 ^ a + 1).primeFactorsList.countP (fun q => decide (q % 24 = 13 ∧ 13 ≤ q ∧ 4 ∣ q - 1 ∧ ¬ 8 ∣ q - 1 ∧
        2 ^ ((q - 1) / 2) % q = q - 1 ∧ (2 ^ (a / 2)) ^ 2 % q = q - 1 ∧
        2 ^ (2 * ordCompl[2] (q - 1)) % q = q - 1)) := by
    apply List.countP_mono_left
    intro q hq hmod
    have hqp : q.Prime := Nat.prime_of_mem_primeFactorsList hq
    have hqd : q ∣ 2 ^ a + 1 := Nat.dvd_of_mem_primeFactorsList hq
    have hq24 : q % 24 = 13 := of_decide_eq_true hmod
    obtain ⟨h13, h4d, hnot8⟩ := h1 q hqp hq24
    have heuler := h2 q hqp hq24
    obtain ⟨hsq, hord⟩ := h3 a q hqp ha4 hqd hq24
    exact decide_eq_true ⟨hq24, h13, h4d, hnot8, heuler, hsq, hord⟩
  exact hmono.trans (hK a S ha hS4 hSsub hpS hbal ha4 ha3 hcore)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R2
