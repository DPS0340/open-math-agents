import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R3

open scoped BigOperators

def H1 : Prop :=
  ∀ a : ℕ,
    (a % 2 = 1 → 3 ∣ 2 ^ a + 1) ∧
    (a % 4 = 2 → 5 ∣ 2 ^ a + 1) ∧
    (4 ∣ a → ¬ 3 ∣ 2 ^ a + 1 ∧ ¬ 5 ∣ 2 ^ a + 1)

def H2 : Prop :=
  ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ≠ 2) →
    (∀ t ∈ T, ordCompl[2] (1 + t) = 1 →
      2 ≤ (1 + t).factorization 2 ∧ ((1 + t).factorization 2).Prime ∧
        1 + t = 2 ^ (1 + t).factorization 2) ∧
    Set.InjOn (fun t => (1 + t).factorization 2)
      ((T.filter (fun t => ordCompl[2] (1 + t) = 1) : Finset ℕ) : Set ℕ)

def H3 : Prop :=
  ∀ q k₀ j : ℕ, q.Prime → q ≠ 2 → 2 ≤ k₀ → 1 ≤ j → 2 ^ (k₀ - 1) < q ^ j →
    {a : ℕ | k₀ ≤ a ∧ ¬ q ∣ 2 ^ a + 1 ∧ Squarefree (2 ^ a + 1) ∧
      (a % 2 = 1 → 3 ∣ 2 ^ a + 1) ∧ (a % 4 = 2 → 5 ∣ 2 ^ a + 1) ∧
      (4 ∣ a → ¬ 3 ∣ 2 ^ a + 1 ∧ ¬ 5 ∣ 2 ^ a + 1) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        2 ^ a + 1 ∣ ∏ p ∈ S', p ∧ q ^ j ∣ ∏ p ∈ S', (1 + p) ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p ∧
        (∀ t ∈ S', ordCompl[2] (1 + t) = 1 →
          2 ≤ (1 + t).factorization 2 ∧ ((1 + t).factorization 2).Prime ∧
            1 + t = 2 ^ (1 + t).factorization 2)}.Finite

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3.H1 := by
  intro hH1 hH2 hH3 q k₀ j hq hq2 hk0 hj hlt
  refine (hH3 q k₀ j hq hq2 hk0 hj hlt).subset fun a ha => ?_
  obtain ⟨hak, hndvd, hsqf, S', hS1, hSlen, hSp, h2dvd, hqdvd, hbal⟩ := ha
  obtain ⟨hm1, hm2, hm4⟩ := hH1 a
  have hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hSp p hp).1, (hSp p hp).2.1⟩
  obtain ⟨hchar, _⟩ := hH2 S' hS'
  exact ⟨hak, hndvd, hsqf, hm1, hm2, hm4, S', hS1, hSlen, hSp, h2dvd, hqdvd, hbal, hchar⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R3
