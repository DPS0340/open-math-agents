import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R2

open scoped BigOperators

def H1 : Prop :=
  ∀ q e a : ℕ, ∀ S : Finset ℕ,
    q.Prime → q ≠ 2 → 1 ≤ a →
    (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
    (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) →
    (∑ p ∈ S, (1 + p).factorization 2) + (1 + q ^ e).factorization 2 = a + 1 ∧
    S.card + 1 ≤ a + 1

def H2 : Prop :=
  ∀ q e a : ℕ, ∀ S : Finset ℕ,
    q.Prime → q ≠ 2 → 1 ≤ a →
    (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
    (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) →
    (∏ p ∈ S, ordCompl[2] (1 + p)) ∣ q ^ e * (∏ p ∈ S, p) ∧
    ∀ p ∈ S, 2 * ordCompl[2] (1 + p) ≤ 1 + p ∧ ordCompl[2] (1 + p) < p

def H3 : Prop :=
  ∀ q e : ℕ, q.Prime → q ≠ 2 → 2 ≤ e → Even e → q ^ e ≠ 9 →
    (1 + q ^ e) % 4 = 2 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    {a : ℕ | 5 ≤ a ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧
        S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) ∧
        (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
          2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) ∧
        (∑ p ∈ S, (1 + p).factorization 2) + (1 + q ^ e).factorization 2 = a + 1 ∧
        S.card + 1 ≤ a + 1 ∧
        (∏ p ∈ S, ordCompl[2] (1 + p)) ∣ q ^ e * (∏ p ∈ S, p) ∧
        ∀ p ∈ S, 2 * ordCompl[2] (1 + p) ≤ 1 + p ∧ ordCompl[2] (1 + p) < p}.Finite

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1.H1 := by
  intro hH1 hH2 hH3 q e hq hq2 he hev hne9 hmod hsqf
  refine (hH3 q e hq hq2 he hev hne9 hmod hsqf).subset fun a ha => ?_
  obtain ⟨ha5, hsqa, hdisj, S, hS4, hsub, hSp, h1, h2a, hbal⟩ := ha
  obtain ⟨hsum, hcard⟩ := hH1 q e a S hq hq2 (by omega) hSp hbal
  obtain ⟨hodd, hdesc⟩ := hH2 q e a S hq hq2 (by omega) hSp hbal
  exact ⟨ha5, hsqa, hdisj, S, hS4, hsub, hSp, h1, h2a, hbal, hsum, hcard, hodd, hdesc⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R2
