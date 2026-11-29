import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R1_H3_R1_H1_R1

/-!
# Proof of Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H2.R1.H3.R1.H1.R1.H2

By Euclid's theorem (`Nat.exists_infinite_primes`), there exist arbitrarily large primes,
so the premise `¬ (∀ k : ℕ, ∃ p : ℕ, k < p ∧ p.Prime)` is vacuous.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro hnot
  exfalso
  apply hnot
  intro k
  obtain ⟨p, hp, hpr⟩ := Nat.exists_infinite_primes (k + 1)
  exact ⟨p, by omega, hpr⟩
