import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3

/-!
# Stripped 2-adic valuation balance, mod-4 weight, and odd-demand divisibility for R2.H2.R1.H2.R3.H2

We reduce `Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2` into three steps:
- `H1`: exact stripped 2-adic balance `a + 1 - k₀ = ∑ p ∈ S', (1 + p).factorization 2`, unit lower
  bounds `1 ≤ v_2(1 + p)`, and `2 ≤ v_2(1 + p)` for `p % 4 = 3`.
- `H2`: mod-4 weight bound `(S'.filter (· % 4 = 3)).card + S'.card ≤ a + 1 - k₀` and odd-demand
  divisibility `(∏ p ∈ S', ordCompl[2] (1 + p)) ∣ q ^ j * ∏ p ∈ S', p`.
- `H3`: finiteness carrying the mod-4 weight bound and odd-demand divisibility.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3

/-- Exact stripped 2-adic balance and mod-4 valuation lower bounds on `S'`. -/
def H1 : Prop :=
  ∀ q k₀ j a : ℕ, q.Prime → q ≠ 2 → 2 ≤ k₀ → k₀ ≤ a →
    ∀ S' : Finset ℕ, (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p →
      a + 1 - k₀ = ∑ p ∈ S', (1 + p).factorization 2 ∧
      (∀ p ∈ S', 1 ≤ (1 + p).factorization 2) ∧
      (∀ p ∈ S', p % 4 = 3 → 2 ≤ (1 + p).factorization 2)

/-- Mod-4 weight inequality and odd-demand divisibility for the stripped residual equation. -/
def H2 : Prop :=
  ∀ q k₀ j a : ℕ, q.Prime → q ≠ 2 → 2 ≤ k₀ → k₀ ≤ a →
    ∀ S' : Finset ℕ, (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p →
      a + 1 - k₀ = ∑ p ∈ S', (1 + p).factorization 2 →
      (∀ p ∈ S', 1 ≤ (1 + p).factorization 2) →
      (∀ p ∈ S', p % 4 = 3 → 2 ≤ (1 + p).factorization 2) →
      (S'.filter (fun p => p % 4 = 3)).card + S'.card ≤ a + 1 - k₀ ∧
      (∏ p ∈ S', ordCompl[2] (1 + p)) ∣ q ^ j * ∏ p ∈ S', p

/-- Stripped residual finiteness carrying the mod-4 weight bound and odd-demand divisibility. -/
def H3 : Prop :=
  ∀ q k₀ j : ℕ, q.Prime → q ≠ 2 → 2 ≤ k₀ → 1 ≤ j → 2 ^ (k₀ - 1) < q ^ j →
    {a : ℕ | k₀ ≤ a ∧ q ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization q ≤ j ∧
      Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p ∧
        (S'.filter (fun p => p % 4 = 3)).card + S'.card ≤ a + 1 - k₀ ∧
        (∏ p ∈ S', ordCompl[2] (1 + p)) ∣ q ^ j * ∏ p ∈ S', p}.Finite

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3.H2 := by
  intro h1 h2 h3 q k₀ j hq hq2 hk0 hj hlt
  refine (h3 q k₀ j hq hq2 hk0 hj hlt).subset ?_
  rintro a ⟨ha, hqd, hqv, hsqf, S', hS1, hSlen, hpS, hord, hbal⟩
  obtain ⟨hsum, hge1, hmod3⟩ := h1 q k₀ j a hq hq2 hk0 ha S' hpS hbal
  obtain ⟨hwt, hdem⟩ := h2 q k₀ j a hq hq2 hk0 ha S' hpS hbal hsum hge1 hmod3
  exact ⟨ha, hqd, hqv, hsqf, S', hS1, hSlen, hpS, hord, hbal, hwt, hdem⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3
