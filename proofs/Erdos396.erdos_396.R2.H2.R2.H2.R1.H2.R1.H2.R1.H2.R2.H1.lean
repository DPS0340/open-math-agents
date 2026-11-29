import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R2
import Mathlib


namespace OMA.KummerShift

theorem kummer_shift (p v u : ℕ) (hp : p.Prime) :
    (p ^ v * u).centralBinom.factorization p =
      ((Finset.Icc 1 (Nat.log p (2 * u))).filter
        (fun j => p ^ j ≤ 2 * (u % p ^ j))).card := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp
  · set n := p ^ v * u
    have hn_pos : 0 < n := Nat.mul_pos (pow_pos hp.pos v) hu
    have hkey := Nat.factorization_choose' (p := p) (n := n) (k := n) (b := Nat.log p (2 * n) + 1) hp
      (by rw [← two_mul]; omega)
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul, hkey]
    have hset : (Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun j => p ^ j ≤ n % p ^ j + n % p ^ j)
        = (Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
      ext j; simp only [Finset.mem_filter, two_mul]
    rw [hset]
    symm
    refine Finset.card_bij (fun k _ => v + k) ?_ ?_ ?_
    · intro k hk
      obtain ⟨hkI, hkc⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk1, hkl⟩ := Finset.mem_Icc.mp hkI
      have hmod : n % p ^ (v + k) = p ^ v * (u % p ^ k) := by
        dsimp only [n]
        rw [pow_add, Nat.mul_mod_mul_left]
      have hle_2n : p ^ (v + k) ≤ 2 * n := by
        have h1 : p ^ k ≤ 2 * u := le_trans hkc (Nat.mul_le_mul_left 2 (Nat.mod_le u (p ^ k)))
        calc p ^ (v + k) = p ^ v * p ^ k := pow_add p v k
          _ ≤ p ^ v * (2 * u) := Nat.mul_le_mul_left (p ^ v) h1
          _ = 2 * n := by dsimp only [n]; ring
      have hlog : v + k ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt hle_2n
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [hmod, pow_add]
      calc p ^ v * p ^ k ≤ p ^ v * (2 * (u % p ^ k)) := Nat.mul_le_mul_left (p ^ v) hkc
        _ = 2 * (p ^ v * (u % p ^ k)) := by ring
    · intro a _ b _ hab
      omega
    · intro j hj
      obtain ⟨hjI, hjc⟩ := Finset.mem_filter.mp hj
      obtain ⟨hj1, _⟩ := Finset.mem_Ico.mp hjI
      have hvj : v < j := by
        by_contra hle
        have hjv : j ≤ v := by omega
        have hdvd : p ^ j ∣ n := dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hjv) u
        rw [Nat.mod_eq_zero_of_dvd hdvd] at hjc
        have hpos : 0 < p ^ j := pow_pos hp.pos j
        omega
      refine ⟨j - v, ?_, by omega⟩
      have hj_eq : j = v + (j - v) := by omega
      have hmod : n % p ^ j = p ^ v * (u % p ^ (j - v)) := by
        conv_lhs => rw [hj_eq]
        dsimp only [n]
        rw [pow_add, Nat.mul_mod_mul_left]
      rw [hmod] at hjc
      have hkc : p ^ (j - v) ≤ 2 * (u % p ^ (j - v)) := by
        have h1 : p ^ v * p ^ (j - v) ≤ p ^ v * (2 * (u % p ^ (j - v))) := by
          calc p ^ v * p ^ (j - v) = p ^ (v + (j - v)) := (pow_add p v (j - v)).symm
            _ = p ^ j := by rw [← hj_eq]
            _ ≤ 2 * (p ^ v * (u % p ^ (j - v))) := hjc
            _ = p ^ v * (2 * (u % p ^ (j - v))) := by ring
        exact Nat.le_of_mul_le_mul_left h1 (pow_pos hp.pos v)
      have hle_2u : p ^ (j - v) ≤ 2 * u :=
        le_trans hkc (Nat.mul_le_mul_left 2 (Nat.mod_le u (p ^ (j - v))))
      have hlog : j - v ≤ Nat.log p (2 * u) := Nat.le_log_of_pow_le hp.one_lt hle_2u
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hlog⟩, hkc⟩

end OMA.KummerShift


theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro q p hp hdvd
  have hfac := OMA.KummerShift.kummer_shift p 0 q hp
  simp only [pow_zero, one_mul] at hfac
  have hpos : 0 < q.centralBinom.factorization p :=
    hp.factorization_pos_of_dvd (Nat.centralBinom_pos q).ne' hdvd
  rw [hfac] at hpos
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  obtain ⟨hjI, hjc⟩ := Finset.mem_filter.mp hj
  exact ⟨j, (Finset.mem_Icc.mp hjI).1, hjc⟩
