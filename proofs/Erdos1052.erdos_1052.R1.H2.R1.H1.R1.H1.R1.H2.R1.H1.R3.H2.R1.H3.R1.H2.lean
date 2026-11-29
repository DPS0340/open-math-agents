import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3_H2_R1_H3_R1

/-! Orders of 2 modulo the six depth-two primes dividing 2^a + 1. -/

namespace OMA.R3H2R1H3R1H2Proof

private lemma dvd_two_pow_add_one {a t p : ℕ} (ha : a % (2 * t) = t)
    (hpow : (2 : ZMod p) ^ t = -1) : p ∣ 2 ^ a + 1 := by
  have ha' : a = 2 * t * (a / (2 * t)) + t := by
    have h := Nat.div_add_mod a (2 * t)
    omega
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ha', pow_add, pow_mul, mul_comm 2 t, pow_mul, hpow]
  norm_num

end OMA.R3H2R1H3R1H2Proof

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3_H2_R1_H3_R1.H2 := by
  intro a
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact OMA.R3H2R1H3R1H2Proof.dvd_two_pow_add_one (t := 48) h (by decide +kernel)
  · intro h; exact OMA.R3H2R1H3R1H2Proof.dvd_two_pow_add_one (t := 59) h (by decide +kernel)
  · intro h; exact OMA.R3H2R1H3R1H2Proof.dvd_two_pow_add_one (t := 57) h (by decide +kernel)
  · intro h; exact OMA.R3H2R1H3R1H2Proof.dvd_two_pow_add_one (t := 46) h (by decide +kernel)
  · intro h; exact OMA.R3H2R1H3R1H2Proof.dvd_two_pow_add_one (t := 83) h (by decide +kernel)
  · intro h; exact OMA.R3H2R1H3R1H2Proof.dvd_two_pow_add_one (t := 81) h (by decide +kernel)
