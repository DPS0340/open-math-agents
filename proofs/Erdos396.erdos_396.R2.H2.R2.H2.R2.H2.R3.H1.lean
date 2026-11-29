import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R3.H1 := by
  classical
  intro p q hp
  have hsplit : ∀ r : ℕ, q % p ^ (r + 1) = p ^ r * ((q / p ^ r) % p) + q % p ^ r := by
    intro r
    have h1 : q = p ^ (r + 1) * (q / p ^ (r + 1)) + q % p ^ (r + 1) := (Nat.div_add_mod q (p ^ (r + 1))).symm
    have h2 : q = p ^ r * (q / p ^ r) + q % p ^ r := (Nat.div_add_mod q (p ^ r)).symm
    have h3 : q / p ^ r = p * (q / p ^ r / p) + (q / p ^ r) % p := (Nat.div_add_mod (q / p ^ r) p).symm
    have h4 : q / p ^ r / p = q / p ^ (r + 1) := by rw [Nat.div_div_eq_div_mul, ← pow_succ]
    have h5 : p ^ (r + 1) * (q / p ^ (r + 1)) + q % p ^ (r + 1) =
        p ^ (r + 1) * (q / p ^ (r + 1)) + (p ^ r * ((q / p ^ r) % p) + q % p ^ r) := by
      calc p ^ (r + 1) * (q / p ^ (r + 1)) + q % p ^ (r + 1)
          = q := h1.symm
        _ = p ^ r * (q / p ^ r) + q % p ^ r := h2
        _ = p ^ r * (p * (q / p ^ (r + 1)) + (q / p ^ r) % p) + q % p ^ r := by rw [← h4, ← h3]
        _ = p ^ (r + 1) * (q / p ^ (r + 1)) + (p ^ r * ((q / p ^ r) % p) + q % p ^ r) := by rw [pow_succ]; ring
    exact Nat.add_left_cancel h5
  constructor
  · intro hex
    set j := Nat.find hex with hj_def
    have hj_spec := Nat.find_spec hex
    rw [← hj_def] at hj_spec
    obtain ⟨hj1, hjle⟩ := hj_spec
    let r := j - 1
    have hj_eq : j = r + 1 := by omega
    refine ⟨r, ?_⟩
    rw [hj_eq, hsplit r, pow_succ] at hjle
    have hprev : 2 * (q % p ^ r) < p ^ r := by
      rcases Nat.eq_zero_or_pos r with hr0 | hrpos
      · rw [hr0, pow_zero, Nat.mod_one]; omega
      · have hmin := Nat.find_min hex (show r < Nat.find hex by omega)
        by_contra hge
        exact hmin ⟨hrpos, by omega⟩
    have hlt : p ^ r * p < p ^ r * (2 * ((q / p ^ r) % p) + 1) := by
      calc p ^ r * p ≤ 2 * (p ^ r * ((q / p ^ r) % p) + q % p ^ r) := hjle
        _ = p ^ r * (2 * ((q / p ^ r) % p)) + 2 * (q % p ^ r) := by ring
        _ < p ^ r * (2 * ((q / p ^ r) % p)) + p ^ r := by omega
        _ = p ^ r * (2 * ((q / p ^ r) % p) + 1) := by ring
    have hpl := Nat.lt_of_mul_lt_mul_left hlt
    omega
  · rintro ⟨r, hr⟩
    refine ⟨r + 1, by omega, ?_⟩
    rw [hsplit r, pow_succ]
    calc p ^ r * p ≤ p ^ r * (2 * ((q / p ^ r) % p)) := Nat.mul_le_mul_left _ hr
      _ = 2 * (p ^ r * ((q / p ^ r) % p)) := by ring
      _ ≤ 2 * (p ^ r * ((q / p ^ r) % p) + q % p ^ r) := Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)
