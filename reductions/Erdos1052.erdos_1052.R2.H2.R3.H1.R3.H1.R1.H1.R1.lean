import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R1

/-!
# 2-Adic Seed Order Lock, Mersenne Leaf Primality, and Strict Seed-to-Leaf Descent for `R2.H2.R3.H1.R3.H1.R1.H1`

Reduction of `Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R1.H1` (bounding clean unary seed trees
rooted at `r ∣ 2 ^ a + 1` reaching a Mersenne leaf `q ∈ S`).

We isolate three independent proved number-theoretic invariants and equip the target with all three:
1. `H1`: 2-adic seed order lock (`2 ^ (a.factorization 2 + 1) ∣ r - 1 ∧ r % 8 ≠ 7`).
2. `H2`: Mersenne leaf primality and mod-24 exclusion (`3 ≤ v_2(1 + q)`, `Nat.Prime (v_2(1 + q))`,
   `q % 24 = 7`, `¬ q ∣ 2 ^ a + 1`).
3. `H3`: Strict seed-to-leaf descent (`q < r ∧ 7 ≤ q ∧ 13 ≤ r`) forced by `q % 3 = 1`, `r % 3 = 1`,
   and `¬ q ∣ 2 ^ a + 1`.
4. `H4`: Target unary seed-tree count bound equipped with all three invariants on `S`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R1_H1_R1

open scoped Classical
open Finset

/-- Every odd prime `r ∣ 2 ^ a + 1` (`1 ≤ a`) satisfies `2 ^ (v_2(a) + 1) ∣ r - 1` and `r % 8 ≠ 7`. -/
def H1 : Prop :=
  ∀ a r : ℕ, 1 ≤ a → r.Prime → 3 ≤ r → r ∣ 2 ^ a + 1 →
    2 ^ (a.factorization 2 + 1) ∣ r - 1 ∧ r % 8 ≠ 7

/-- Every Mersenne prime `q > 3` has prime 2-adic exponent `≥ 3`, satisfies `q % 24 = 7`, and avoids `2 ^ a + 1`. -/
def H2 : Prop :=
  ∀ q a : ℕ, q.Prime → 3 < q → ordCompl[2] (1 + q) = 1 →
    3 ≤ (1 + q).factorization 2 ∧ Nat.Prime ((1 + q).factorization 2) ∧
      q % 24 = 7 ∧ ¬ q ∣ 2 ^ a + 1

/-- Any clean `1 mod 3` seed root reaching a Mersenne prime `q` (`q % 3 = 1`) satisfies `7 ≤ q`, `q < r`, and `13 ≤ r`. -/
def H3 : Prop :=
  ∀ (S : Finset ℕ) (a r q : ℕ), r.Prime → q.Prime → r % 3 = 1 → q % 3 = 1 →
    r ∣ 2 ^ a + 1 → ordCompl[2] (1 + q) = 1 →
    Relation.ReflTransGen (fun p s : ℕ => s ∈ S ∧ s < p ∧ s ∣ 1 + p) r q →
    7 ≤ q ∧ q < r ∧ 13 ≤ r

/-- Uniform unary clean seed-tree count equipped with seed-order lock, Mersenne primality, and strict descent on `S`. -/
def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = 2*b*(∏ p ∈ S, p) →
      (∀ r ∈ S, r ∣ 2 ^ a + 1 → 2 ^ (a.factorization 2 + 1) ∣ r - 1 ∧ r % 8 ≠ 7) →
      (∀ q ∈ S, 3 < q → ordCompl[2] (1 + q) = 1 →
        3 ≤ (1 + q).factorization 2 ∧ Nat.Prime ((1 + q).factorization 2) ∧
          q % 24 = 7 ∧ ¬ q ∣ 2 ^ a + 1) →
      (∀ r ∈ S, ∀ q ∈ S, r % 3 = 1 → q % 3 = 1 → r ∣ 2 ^ a + 1 → ordCompl[2] (1 + q) = 1 →
        Relation.ReflTransGen (fun p s : ℕ => s ∈ S ∧ s < p ∧ s ∣ 1 + p) r q →
        7 ≤ q ∧ q < r ∧ 13 ≤ r) →
      let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)
      (S.filter (fun r => r ∣ 2^a+1 ∧
        (∃ q ∈ S, ordCompl[2] (1+q) = 1 ∧ reaches r q) ∧
        ((1+r).factorization 2 = 1 ∧ ∀ t ∈ S, reaches r t →
          t%3 = 1 ∧ Odd ((1+t).factorization 2) ∧
          (1+t = 2^((1+t).factorization 2) * ∏ d ∈ (1+t).primeFactors.erase 2, d) ∧
          (∀ d ∈ (1+t).primeFactors.erase 2, d ∈ S ∧ d < t ∧ (1+t).factorization d = 1)) ∧
        (∀ t ∈ S, reaches r t → ((1+t).primeFactors.erase 2).card ≤ 1))).card ≤ L

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R1.H1 := by
  intro h1 h2 h3 h4 c hc hpow
  obtain ⟨L, hL⟩ := h4 c hc hpow
  refine ⟨L, fun a S ha hS4 hSsub hpS hbal =>
    hL a S ha hS4 hSsub hpS hbal
      (fun r hr hrd => h1 a r (by omega) (hpS r hr).1 (Finset.mem_Icc.mp (hSsub hr)).1 hrd)
      (fun q hq hq3 hqm => h2 q a (hpS q hq).1 hq3 hqm)
      (fun r hr q hq hr3 hq3 hrd hqm hrq => h3 S a r q (hpS r hr).1 (hpS q hq).1 hr3 hq3 hrd hqm hrq)⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R1_H1_R1
