import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R2

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R1.H2.R1.H2.R2.H1

Every `s ∈ S` is a prime not dividing `2 ^ a * c` (`0 < a`), so `s ≠ 2` and `s` is odd.
Hence `2 ∣ 1 + s` for every `s ∈ S`, giving `2 ^ S.card ∣ ∏ s ∈ S, (1 + s) ∣ 2 ^ (a + 1) * (c * ∏ s ∈ S, s)`.
Since `c * ∏ s ∈ S, s` is odd, `2 ^ S.card ∣ 2 ^ (a + 1)`, so `S.card ≤ a + 1`.
-/

namespace OMA.Proof_Erdos1052_Up106850_H1

open Finset
open scoped BigOperators

theorem solution_aux :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro a c S ha hc hS u heq
  have hodd_s : ∀ s ∈ S, Odd s := by
    intro s hs
    obtain ⟨hp, hnd⟩ := hS s hs
    have hs2 : s ≠ 2 := by
      rintro rfl
      exact hnd ((dvd_pow_self 2 ha.ne').trans (dvd_mul_right _ c))
    exact hp.odd_of_ne_two hs2
  have h2dvd_each : ∀ s ∈ S, 2 ∣ 1 + s := by
    intro s hs
    obtain ⟨k, hk⟩ := hodd_s s hs
    exact ⟨k + 1, by omega⟩
  have h2pow_dvd : 2 ^ S.card ∣ ∏ s ∈ S, (1 + s) := by
    have h := Finset.prod_dvd_prod_of_dvd (fun _ => (2 : ℕ)) (fun s => 1 + s) h2dvd_each
    simpa [Finset.prod_const] using h
  have h2pow_rhs : 2 ^ S.card ∣ 2 ^ (a + 1) * (c * ∏ s ∈ S, s) := by
    have h1 : 2 ^ S.card ∣ u * ∏ s ∈ S, (1 + s) := h2pow_dvd.trans (dvd_mul_left _ u)
    rw [heq] at h1
    have hrew : (2 * (2 ^ a * c)) * ∏ s ∈ S, s = 2 ^ (a + 1) * (c * ∏ s ∈ S, s) := by
      rw [pow_succ']; ring
    rwa [hrew] at h1
  have hodd_prod_aux : ∀ T : Finset ℕ, (∀ s ∈ T, Odd s) → Odd (∏ s ∈ T, s) := by
    intro T
    induction T using Finset.induction with
    | empty => intro _; simp
    | insert s T hs ih =>
      intro hT
      rw [Finset.prod_insert hs]
      exact (hT s (Finset.mem_insert_self s T)).mul
        (ih (fun x hx => hT x (Finset.mem_insert_of_mem hx)))
  have hodd_prod : Odd (∏ s ∈ S, s) := hodd_prod_aux S hodd_s
  have hodd_rhs : Odd (c * ∏ s ∈ S, s) := hc.mul hodd_prod
  have hcop : Nat.Coprime (2 ^ S.card) (c * ∏ s ∈ S, s) :=
    (Nat.coprime_two_left.mpr hodd_rhs).pow_left S.card
  have hdvd : 2 ^ S.card ∣ 2 ^ (a + 1) := hcop.dvd_of_dvd_mul_right h2pow_rhs
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd

end OMA.Proof_Erdos1052_Up106850_H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R2.H1 :=
  OMA.Proof_Erdos1052_Up106850_H1.solution_aux
