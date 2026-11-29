import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1.H2 := by
  intro n r hn hr hr2 hrf b hb c hc hbc hrb hrc
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hc_er : c ∈ n.primeFactors.erase b := Finset.mem_erase.mpr ⟨hbc.symm, hc⟩
  have hdvd_prod :
      (1 + b ^ n.factorization b) * (1 + c ^ n.factorization c) ∣
        ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [← Finset.mul_prod_erase _ _ hb, ← Finset.mul_prod_erase _ _ hc_er, ← mul_assoc]
    exact dvd_mul_right _ _
  rw [hprod] at hdvd_prod
  have hr2_2n : r ^ 2 ∣ 2 * n := by
    rw [sq]
    exact (mul_dvd_mul hrb hrc).trans hdvd_prod
  have hcop : Nat.Coprime (r ^ 2) 2 :=
    ((hr.coprime_iff_not_dvd.mpr fun h => hr2 (by
      rcases Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two r h with rfl | rfl
      · exact absurd rfl hr.ne_one
      · rfl)).pow_left 2)
  have hr2_n : r ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hr2_2n
  have hle2 : 2 ≤ n.factorization r :=
    (hr.pow_dvd_iff_le_factorization hn.2.ne').mp hr2_n
  omega
