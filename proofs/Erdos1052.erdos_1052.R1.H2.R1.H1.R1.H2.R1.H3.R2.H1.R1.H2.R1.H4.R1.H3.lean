import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1_H2_R1_H4_R1
import Mathlib.NumberTheory.LucasPrimality

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R2.H1.R1.H2.R1.H4.R1.H3

For any unitary perfect `n` with `e = n.factorization 5` satisfying `e % 2^24 = 2^23`,
we have `1 + 5 ^ (2 ^ 23) ∣ 1 + 5 ^ e ∣ 2 * n`.
The Proth prime `p = 167772161 = 5 * 2^25 + 1` divides `1 + 5 ^ (2 ^ 23)` and satisfies
`3 ∣ p + 1` (`p ≡ 2 [MOD 3]`), forcing `p ∈ n.primeFactors` and contradicting the hypothesis
`∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → ¬ 3 ∣ q + 1`.
-/

namespace OMA.Proof_Erdos1052_Up90145_H3

open Finset

private lemma zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro h'
  apply h
  have h2 : ((c : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h'
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp h2

private lemma prime_167772161 : Nat.Prime 167772161 := by
  refine lucas_primality 167772161 (3 : ZMod 167772161) ?_ (fun q hq hd => ?_)
  · rw [show 167772161 - 1 = 167772160 from by norm_num]; reduce_mod_char
  · have e : 167772161 - 1 = [2 ^ 25, 5 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (167772161 - 1) / 2 = 83886080 from by norm_num]
      have h2 : (3 : ZMod 167772161) ^ 83886080 = ((167772160 : ℕ) : ZMod 167772161) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (167772161 - 1) / 5 = 33554432 from by norm_num]
      have h2 : (3 : ZMod 167772161) ^ 33554432 = ((124765 : ℕ) : ZMod 167772161) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

private def sq5Mod (p : ℕ) : ℕ → ℕ
  | 0 => 5 % p
  | k + 1 => (sq5Mod p k * sq5Mod p k) % p

private lemma sq5Mod_eq (p v : ℕ) : sq5Mod p v = 5 ^ (2 ^ v) % p := by
  induction v with
  | zero => simp [sq5Mod]
  | succ k ih =>
    simp [sq5Mod, ih, pow_succ, pow_mul, Nat.mul_mod]

private lemma dvd_one_add_five_pow_23 : 167772161 ∣ 1 + 5 ^ (2 ^ 23) := by
  have h : (1 + sq5Mod 167772161 23) % 167772161 = 0 := by decide
  rw [sq5Mod_eq, Nat.add_mod_mod] at h
  exact Nat.dvd_of_mod_eq_zero h

private lemma five_pow_two_pow_dvd {e v : ℕ} (hev : e % 2 ^ (v + 1) = 2 ^ v) :
    1 + 5 ^ (2 ^ v) ∣ 1 + 5 ^ e := by
  let q := e / 2 ^ (v + 1)
  have he_eq : e = 2 ^ v * (2 * q + 1) := by
    have hdiv : e = 2 ^ (v + 1) * q + e % 2 ^ (v + 1) := (Nat.div_add_mod e (2 ^ (v + 1))).symm
    have h2 : 2 ^ (v + 1) = 2 ^ v * 2 := pow_succ 2 v
    rw [hev, h2] at hdiv
    linarith
  have hodd : Odd (2 * q + 1) := ⟨q, rfl⟩
  have hpow : (5 ^ (2 ^ v)) ^ (2 * q + 1) + 1 ^ (2 * q + 1) = 5 ^ e + 1 := by
    rw [one_pow, ← pow_mul, ← he_eq]
  rw [add_comm (1 : ℕ) (5 ^ (2 ^ v)), add_comm (1 : ℕ) (5 ^ e), ← hpow]
  exact hodd.nat_add_dvd_pow_add_pow (5 ^ (2 ^ v)) 1

private lemma unitary_factor_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (he : 1 ≤ n.factorization 5) : 1 + 5 ^ n.factorization 5 ∣ 2 * n := by
  classical
  have hn_pos : 0 < n := hn.2
  set e := n.factorization 5
  set P := 5 ^ e
  set m := n / P
  have hP_gt1 : 1 < P := one_lt_pow₀ (by norm_num) (by omega)
  have hP_pos : 0 < P := by omega
  have hP_dvd : P ∣ n := Nat.ordProj_dvd n 5
  have hPm : P * m = n := Nat.mul_div_cancel' hP_dvd
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 => by rw [hm0, mul_zero] at hPm; omega
  have h5_ndvd_m : ¬ 5 ∣ m := Nat.not_dvd_ordCompl Nat.prime_five hn_pos.ne'
  have hcop_Pm : Nat.Coprime P m :=
    (Nat.prime_five.coprime_iff_not_dvd.mpr h5_ndvd_m).pow_left e
  let U (k : ℕ) : Finset ℕ := k.divisors.filter (fun d => d.Coprime (k / d))
  have hsum_Un : ∑ d ∈ U n, d = 2 * n := by
    have hset : U n = insert n (Erdos1052.properUnitaryDivisors n) := by
      ext d
      simp only [U, mem_filter, Nat.mem_divisors, mem_insert,
        Erdos1052.properUnitaryDivisors, mem_Ico]
      constructor
      · rintro ⟨⟨hd, _⟩, hc⟩
        rcases (Nat.le_of_dvd hn_pos hd).lt_or_eq with hlt | rfl
        · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn_pos, hlt⟩, hd, hc⟩
        · left; rfl
      · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
        · exact ⟨⟨dvd_rfl, hn_pos.ne'⟩, by rw [Nat.div_self hn_pos]; exact Nat.coprime_one_right _⟩
        · exact ⟨⟨hd, hn_pos.ne'⟩, hc⟩
    have hnot : n ∉ Erdos1052.properUnitaryDivisors n := by
      simp [Erdos1052.properUnitaryDivisors]
    rw [hset, Finset.sum_insert hnot, hn.1]
    ring
  have hbij : ∑ d ∈ U n, d = ∑ ab ∈ ({1, P} : Finset ℕ) ×ˢ U m, ab.1 * ab.2 := by
    refine (Finset.sum_bij (fun (ab : ℕ × ℕ) _ => ab.1 * ab.2) ?_ ?_ ?_ ?_).symm
    · intro ab hab
      rcases mem_product.mp hab with ⟨ha, hb⟩
      rcases mem_filter.mp hb with ⟨hb_div, hb_cop⟩
      rcases Nat.mem_divisors.mp hb_div with ⟨hb_dvd, _⟩
      simp only [mem_insert, mem_singleton] at ha
      have ha_dvd : ab.1 ∣ P := by rcases ha with h | h <;> rw [h] <;> simp
      have ha_cop : ab.1.Coprime (P / ab.1) := by
        rcases ha with h | h
        · rw [h]; simp
        · rw [h, Nat.div_self hP_pos]; exact Nat.coprime_one_right _
      have hab_dvd : ab.1 * ab.2 ∣ n := by rw [← hPm]; exact Nat.mul_dvd_mul ha_dvd hb_dvd
      have hdiv_eq : n / (ab.1 * ab.2) = (P / ab.1) * (m / ab.2) := by
        have hab_pos : 0 < ab.1 * ab.2 :=
          Nat.mul_pos (Nat.pos_of_dvd_of_pos ha_dvd hP_pos) (Nat.pos_of_dvd_of_pos hb_dvd hm_pos)
        refine Nat.div_eq_of_eq_mul_left hab_pos ?_
        calc n = P * m := hPm.symm
          _ = (P / ab.1 * ab.1) * (m / ab.2 * ab.2) := by
              rw [Nat.div_mul_cancel ha_dvd, Nat.div_mul_cancel hb_dvd]
          _ = P / ab.1 * (m / ab.2) * (ab.1 * ab.2) := by ring
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hab_dvd, hn_pos.ne'⟩, ?_⟩
      rw [hdiv_eq]
      have hc1 : ab.1.Coprime (m / ab.2) :=
        hcop_Pm.coprime_dvd_left ha_dvd |>.coprime_dvd_right (Nat.div_dvd_of_dvd hb_dvd)
      have hc2 : ab.2.Coprime (P / ab.1) :=
        hcop_Pm.symm.coprime_dvd_left hb_dvd |>.coprime_dvd_right (Nat.div_dvd_of_dvd ha_dvd)
      exact (ha_cop.mul_right hc1).mul_left (hc2.mul_right hb_cop)
    · intro ab₁ hab₁ ab₂ hab₂ heq
      rcases mem_product.mp hab₁ with ⟨ha1, hb1⟩
      rcases mem_product.mp hab₂ with ⟨ha2, hb2⟩
      have hb1_dvd : ab₁.2 ∣ m := (Nat.mem_divisors.mp (mem_filter.mp hb1).1).1
      have hb2_dvd : ab₂.2 ∣ m := (Nat.mem_divisors.mp (mem_filter.mp hb2).1).1
      simp only [mem_insert, mem_singleton] at ha1 ha2
      have hiff : ∀ a b : ℕ, (a = 1 ∨ a = P) → b ∣ m → (P ∣ a * b ↔ a = P) := by
        intro a b ha hb
        constructor
        · intro h
          rcases ha with rfl | rfl
          · rw [one_mul] at h
            have := Nat.eq_one_of_dvd_coprimes hcop_Pm dvd_rfl (h.trans hb)
            omega
          · rfl
        · rintro rfl; exact dvd_mul_right P b
      have ha_eq : ab₁.1 = ab₂.1 := by
        rcases ha1 with h1 | h1 <;> rcases ha2 with h2 | h2
        · exact h1.trans h2.symm
        · exfalso
          have hP2 : P ∣ ab₂.1 * ab₂.2 := (hiff _ _ (Or.inr h2) hb2_dvd).mpr h2
          rw [← heq] at hP2
          have := (hiff _ _ (Or.inl h1) hb1_dvd).mp hP2
          omega
        · exfalso
          have hP1 : P ∣ ab₁.1 * ab₁.2 := (hiff _ _ (Or.inr h1) hb1_dvd).mpr h1
          rw [heq] at hP1
          have := (hiff _ _ (Or.inl h2) hb2_dvd).mp hP1
          omega
        · exact h1.trans h2.symm
      have ha1_pos : 0 < ab₁.1 := by rcases ha1 with h | h <;> rw [h] <;> omega
      have hb_eq : ab₁.2 = ab₂.2 := by
        rw [ha_eq] at ha1_pos heq
        exact Nat.eq_of_mul_eq_mul_left ha1_pos heq
      exact Prod.ext ha_eq hb_eq
    · intro d hd
      rcases mem_filter.mp hd with ⟨hd_div, hd_cop⟩
      rcases Nat.mem_divisors.mp hd_div with ⟨hd_dvd, _⟩
      let a := Nat.gcd d P
      let b := Nat.gcd d m
      have hab_eq : a * b = d := by
        have ha_dvd_d : a ∣ d := Nat.gcd_dvd_left d P
        have hb_dvd_d : b ∣ d := Nat.gcd_dvd_left d m
        have hcop_ab : a.Coprime b :=
          (hcop_Pm.coprime_dvd_left (Nat.gcd_dvd_right d P)).coprime_dvd_right (Nat.gcd_dvd_right d m)
        have h1 : a * b ∣ d := hcop_ab.mul_dvd_of_dvd_of_dvd ha_dvd_d hb_dvd_d
        have h2 : d ∣ a * b := by
          have ha_pos : 0 < a := Nat.gcd_pos_of_pos_right d hP_pos
          have hcop_div : (d / a).Coprime (P / a) := Nat.coprime_div_gcd_div_gcd ha_pos
          have hd_mul : a * (d / a) ∣ a * ((P / a) * m) := by
            rw [Nat.mul_div_cancel' ha_dvd_d, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right d P), hPm]
            exact hd_dvd
          have hda_dvd_pm : d / a ∣ (P / a) * m := (Nat.mul_dvd_mul_iff_left ha_pos).mp hd_mul
          have hda_dvd_m : d / a ∣ m := hcop_div.dvd_of_dvd_mul_left hda_dvd_pm
          have hda_dvd_b : d / a ∣ b := Nat.dvd_gcd (Nat.div_dvd_of_dvd ha_dvd_d) hda_dvd_m
          rw [← Nat.mul_div_cancel' ha_dvd_d]
          exact Nat.mul_dvd_mul_left a hda_dvd_b
        exact Nat.dvd_antisymm h1 h2
      have ha_mem : a ∈ ({1, P} : Finset ℕ) := by
        simp only [mem_insert, mem_singleton]
        by_cases h5d : 5 ∣ d
        · right
          have h5_ndvd : ¬ 5 ∣ n / d := fun h5q => by
            have := Nat.dvd_gcd h5d h5q
            rw [hd_cop.gcd_eq_one] at this
            omega
          have hcop_Pnd : P.Coprime (n / d) :=
            (Nat.prime_five.coprime_iff_not_dvd.mpr h5_ndvd).pow_left e
          have hP_dn : P ∣ d * (n / d) := by rw [Nat.mul_div_cancel' hd_dvd]; exact hP_dvd
          exact Nat.gcd_eq_right (hcop_Pnd.dvd_of_dvd_mul_right hP_dn)
        · left
          exact (Nat.prime_five.coprime_iff_not_dvd.mpr h5d).symm.pow_right e |>.gcd_eq_one
      have hb_dvd : b ∣ m := Nat.gcd_dvd_right d m
      have hb_cop : b.Coprime (m / b) := by
        have hmb_dvd : m / b ∣ n / d := by
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hn_pos
          have ha_dvd : a ∣ P := Nat.gcd_dvd_right d P
          have heq : (P / a) * (m / b) * d = n := by
            calc (P / a) * (m / b) * d = (P / a) * (m / b) * (a * b) := by rw [hab_eq]
              _ = (P / a * a) * (m / b * b) := by ring
              _ = P * m := by rw [Nat.div_mul_cancel ha_dvd, Nat.div_mul_cancel hb_dvd]
              _ = n := hPm
          have hnd : n / d = (P / a) * (m / b) := Nat.div_eq_of_eq_mul_left hd_pos heq.symm
          rw [hnd]
          exact dvd_mul_left _ _
        exact hd_cop.coprime_dvd_left (Nat.gcd_dvd_left d m) |>.coprime_dvd_right hmb_dvd
      exact ⟨(a, b), mem_product.mpr ⟨ha_mem, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hb_dvd, hm_pos.ne'⟩, hb_cop⟩⟩, hab_eq⟩
    · intro _ _; rfl
  refine ⟨∑ b ∈ U m, b, ?_⟩
  rw [← hsum_Un, hbij, Finset.sum_product, Finset.sum_pair (by omega : 1 ≠ P)]
  simp only [one_mul]
  rw [← Finset.mul_sum]
  ring

theorem solution_aux :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1_H2_R1_H4_R1.H3 := by
  refine ⟨0, fun n hn _ he41 _ _ _ _ _ clean _ hv23 => ?_⟩
  exfalso
  have hdvd_2n : 167772161 ∣ 2 * n :=
    dvd_one_add_five_pow_23.trans
      ((five_pow_two_pow_dvd (v := 23) hv23).trans (unitary_factor_dvd hn (by omega)))
  have hcop2 : Nat.Coprime 167772161 2 :=
    (Nat.coprime_primes prime_167772161 Nat.prime_two).mpr (by decide)
  have hdvd_n : 167772161 ∣ n := hcop2.dvd_of_dvd_mul_left hdvd_2n
  have hmem : 167772161 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨prime_167772161, hdvd_n, hn.2.ne'⟩
  exact clean 167772161 hmem (by decide) (by decide) (by decide)

end OMA.Proof_Erdos1052_Up90145_H3

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1_H2_R1_H4_R1.H3 :=
  OMA.Proof_Erdos1052_Up90145_H3.solution_aux
