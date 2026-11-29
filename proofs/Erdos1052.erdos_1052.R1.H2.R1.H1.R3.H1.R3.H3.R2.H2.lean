import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3_H3_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R3.H3.R2.H2

Credit: @DPS0340
-/

namespace W34P_Erdos1052_R1H2R1H1R3H1R3H3R2H2

open scoped BigOperators

private lemma coprime_totient_of_orderOf_ne_zero (p k q : ℕ) (hp : p.Prime) (hk : 1 ≤ k)
    (hord : orderOf (q : ZMod (p ^ k)) ≠ 0) :
    Nat.Coprime q p ∧ orderOf (q : ZMod (p ^ k)) ∣ Nat.totient (p ^ k) := by
  have hpow1 : (q : ZMod (p ^ k)) ^ orderOf (q : ZMod (p ^ k)) = 1 := pow_orderOf_eq_one _
  have hmod_pk : Nat.ModEq (p ^ k) (q ^ orderOf (q : ZMod (p ^ k))) 1 := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa [Nat.cast_pow, Nat.cast_one] using hpow1
  have hndvd : ¬ p ∣ q := by
    intro hpq
    have hp_pk : p ∣ p ^ k := dvd_pow_self p (by omega)
    have hmod_p : Nat.ModEq p (q ^ orderOf (q : ZMod (p ^ k))) 1 := hmod_pk.of_dvd hp_pk
    have hp_qpow : p ∣ q ^ orderOf (q : ZMod (p ^ k)) := dvd_pow hpq hord
    have h0 : q ^ orderOf (q : ZMod (p ^ k)) % p = 0 := Nat.mod_eq_zero_of_dvd hp_qpow
    have h1 : 1 % p = 1 := Nat.mod_eq_of_lt hp.one_lt
    change q ^ orderOf (q : ZMod (p ^ k)) % p = 1 % p at hmod_p
    omega
  have hcop : Nat.Coprime q p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
  have hcop_pk : Nat.Coprime q (p ^ k) := hcop.pow_right k
  have heuler : Nat.ModEq (p ^ k) (q ^ Nat.totient (p ^ k)) 1 := Nat.ModEq.pow_totient hcop_pk
  have hcast : (q : ZMod (p ^ k)) ^ Nat.totient (p ^ k) = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr heuler
    simpa [Nat.cast_pow, Nat.cast_one] using h
  exact ⟨hcop, orderOf_dvd_of_pow_eq_one hcast⟩

private lemma orderOf_of_dvd_one_add_pow (p k q e : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hdvd : p ^ k ∣ 1 + q ^ e) :
    0 < e ∧ Nat.Coprime q p ∧ orderOf (q : ZMod (p ^ k)) ≠ 0 ∧
    orderOf (q : ZMod (p ^ k)) ∣ 2 * e ∧ ¬ orderOf (q : ZMod (p ^ k)) ∣ e ∧
    orderOf (q : ZMod (p ^ k)) ∣ Nat.totient (p ^ k) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpk3 : 3 ≤ p ^ k := le_trans hp3 (Nat.le_self_pow (by omega) p)
  have he_pos : 0 < e := by
    by_contra h0
    have he0 : e = 0 := by omega
    subst he0
    have hle : p ^ k ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hneg1 : (q : ZMod (p ^ k)) ^ e = -1 := by
    have h0 : ((1 + q ^ e : ℕ) : ZMod (p ^ k)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_right h0
  have hpow2e : (q : ZMod (p ^ k)) ^ (2 * e) = 1 := by
    rw [mul_comm, pow_mul, hneg1]; norm_num
  have hne1 : (q : ZMod (p ^ k)) ^ e ≠ 1 := by
    intro h1
    have h20 : ((2 : ℕ) : ZMod (p ^ k)) = 0 := by
      have hsum : (1 : ZMod (p ^ k)) + 1 = 0 := by
        have := congrArg (fun x : ZMod (p ^ k) => 1 + x) h1
        rw [hneg1, add_neg_cancel] at this
        exact this.symm
      simpa [Nat.cast_ofNat, one_add_one_eq_two] using hsum
    have hpk2 : p ^ k ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (p ^ k)).mp h20
    have hle : p ^ k ≤ 2 := Nat.le_of_dvd (by decide) hpk2
    omega
  have hdvd2e : orderOf (q : ZMod (p ^ k)) ∣ 2 * e := orderOf_dvd_of_pow_eq_one hpow2e
  have hndvde : ¬ orderOf (q : ZMod (p ^ k)) ∣ e := fun h => hne1 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hord0 : orderOf (q : ZMod (p ^ k)) ≠ 0 := ne_zero_of_dvd_ne_zero (by omega) hdvd2e
  obtain ⟨hcop, htot⟩ := coprime_totient_of_orderOf_ne_zero p k q hp hk hord0
  exact ⟨he_pos, hcop, hord0, hdvd2e, hndvde, htot⟩

theorem sol : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3_H3_R2.H2 := by
  intro a z _ hz hz2 d hd_pos ⟨heven, hda, hodd⟩
  have h2d : 2 * d = orderOf (2 : ZMod z) := by
    obtain ⟨k, hk⟩ := heven
    dsimp [d]; omega
  have hord0 : orderOf ((2 : ℕ) : ZMod (z ^ 1)) ≠ 0 := by
    rw [pow_one]; simp only [Nat.cast_ofNat]; omega
  obtain ⟨_, htot⟩ := coprime_totient_of_orderOf_ne_zero z 1 2 hz le_rfl hord0
  rw [pow_one, Nat.totient_prime hz] at htot
  have htot' : 2 * d ∣ z - 1 := by
    simpa [Nat.cast_ofNat, ← h2d] using htot
  have hz3 : 3 ≤ z := by have := hz.two_le; omega
  have h2d_le : 2 * d ≤ z - 1 := Nat.le_of_dvd (by omega) htot'
  have ha_eq : a = d * (a / d) := (Nat.mul_div_cancel' hda).symm
  have hnot2 : ¬ 2 ∣ a / d := fun h => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)
  have hfac_eq : d.factorization 2 = a.factorization 2 := by
    conv_rhs => rw [ha_eq]
    rw [Nat.factorization_mul (by omega) hodd.pos.ne', Finsupp.coe_add, Pi.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnot2, add_zero]
  have hpow_le : 2 ^ d.factorization 2 ≤ d :=
    Nat.le_of_dvd hd_pos (Nat.ordProj_dvd d 2)
  have hpow_succ : 2 ^ (a.factorization 2 + 1) ≤ 2 * d := by
    rw [← hfac_eq, pow_succ']
    omega
  exact ⟨htot', by omega, hfac_eq, by omega⟩

end W34P_Erdos1052_R1H2R1H1R3H1R3H3R2H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3_H3_R2.H2 :=
  W34P_Erdos1052_R1H2R1H1R3H1R3H3R2H2.sol
