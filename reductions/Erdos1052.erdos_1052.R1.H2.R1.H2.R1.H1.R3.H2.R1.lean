import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3

/-!
# Root-source parity decomposition and admissible `2100 ≤ z` sieve in H2.R1.H1.R3.H2

Reduction of `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R3.H2` (bounding the number of root-generated
simple odd primes `p ∈ P = (n.primeFactors.erase 2) \ S` dividing either `2^a + 1` or
`1 + z ^ n.factorization z` for some `z ∈ S`):
1. Admissibility unconditionally upgrades `128 ≤ z` to `∀ z ∈ S, 2100 ≤ z` and eliminates
   `padicValNat 2 n % 64 = 32` via `641 ∣ 2^32 + 1`.
2. Every root-generated simple odd prime `p ∈ P` falls into one of three mathematically distinct
   classes, bounding the total count by `K₁ + K₂ + K₃`:
   - `H1`: Seed primes `p ∈ P` dividing `2^a + 1` (each automatically satisfying `p % 32 = 1`).
   - `H2`: Even-exponent core primes `p ∈ P` dividing `1 + z ^ e_z` for some `z ∈ S` with
     `Even e_z` (each automatically satisfying `p % 4 = 1`).
   - `H3`: Odd-exponent core primes `p ∈ P` dividing `1 + z ^ e_z` for some `z ∈ S` with
     `Odd e_z`, `3 ≤ e_z`, and `z + 1 ∣ 2 * n`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H2_R1

open scoped Classical

/-- Seed-generated simple odd primes `p ∈ P` dividing `2^a + 1` (necessarily `p % 32 = 1`),
with `∀ z ∈ S, 2100 ≤ z` and `a % 64 ≠ 32`. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (((n.primeFactors.erase 2) \ S).filter
      (fun p => p ∣ 2 ^ padicValNat 2 n + 1 ∧ p % 32 = 1)).card ≤ K

/-- Even-exponent repeated-core simple odd primes `p ∈ P` dividing `1 + z ^ e_z` (`z ∈ S`,
`Even e_z`), necessarily satisfying `p % 4 = 1`. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (((n.primeFactors.erase 2) \ S).filter
      (fun p => p % 4 = 1 ∧ ∃ z ∈ S, Even (n.factorization z) ∧ p ∣ 1 + z ^ n.factorization z)).card ≤ K

/-- Odd-exponent repeated-core simple odd primes `p ∈ P` dividing `1 + z ^ e_z` (`z ∈ S`,
`Odd e_z`, `3 ≤ e_z`, `z + 1 ∣ 2 * n`). -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (((n.primeFactors.erase 2) \ S).filter
      (fun p => ∃ z ∈ S, Odd (n.factorization z) ∧ 3 ≤ n.factorization z ∧
        z + 1 ∣ 2 * n ∧ p ∣ 1 + z ^ n.factorization z)).card ≤ K

lemma mem_S_ge_2100 {S : Finset ℕ}
    (hSz : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hSprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    ∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z := by
  intro z hz
  refine ⟨?_, (hSz z hz).2⟩
  have hge1 : ∀ w ∈ S, (1 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)) := by
    intro w hw
    have hden : (0 : ℚ) < (w : ℚ) - 2 - (S.card : ℚ) := by
      have : (S.card : ℚ) + 3 ≤ (w : ℚ) := by exact_mod_cast (hSz w hw).2
      linarith
    rw [one_le_div hden]
    have : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg _
    linarith
  have hsingle : ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) ≤ 2101 / 2097 := by
    refine le_trans ?_ hSprod
    rw [← Finset.mul_prod_erase S _ hz]
    exact le_mul_of_one_le_right (by linarith [hge1 z hz])
      (Finset.one_le_prod fun w hw => hge1 w (Finset.mem_of_mem_erase hw))
  have hcard1 : (1 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast Finset.one_le_card.mpr ⟨z, hz⟩
  have hdenz : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ) := by
    have : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast (hSz z hz).2
    linarith
  have hden3 : (0 : ℚ) < (z : ℚ) - 3 := by linarith
  have hbound : ((z : ℚ) + 1) / ((z : ℚ) - 3) ≤ 2101 / 2097 :=
    le_trans (div_le_div_of_nonneg_left (by positivity) hdenz (by linarith)) hsingle
  have hmul : ((z : ℚ) + 1) * 2097 ≤ 2101 * ((z : ℚ) - 3) :=
    (div_le_div_iff₀ hden3 (by norm_num : (0 : ℚ) < 2097)).mp hbound
  have hz_rat : (2100 : ℚ) ≤ (z : ℚ) := by linarith
  exact_mod_cast hz_rat

lemma fermat_dvd_of_mod {a d : ℕ} (hmod : a % (2 * d) = d) : 2 ^ d + 1 ∣ 2 ^ a + 1 := by
  have ha : a = d * (2 * (a / (2 * d)) + 1) := by
    have hh := Nat.div_add_mod a (2 * d)
    rw [hmod] at hh
    nlinarith only [hh]
  rw [ha, pow_mul]
  simpa using Odd.nat_add_dvd_pow_add_pow (2 ^ d) 1 ⟨a / (2 * d), rfl⟩

lemma not_mod64_eq32 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hSz2 : ∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) (ha16 : 16 ≤ padicValNat 2 n)
    (honly5 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) :
    padicValNat 2 n % 64 ≠ 32 := by
  intro hm64
  have hpos : 0 < n := hn.2
  have h2fac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hseed : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3.prod_eq_two_mul_up hn, add_comm, ← h2fac]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have h641p : Nat.Prime 641 := by norm_num
  have h641n : 641 ∣ n :=
    (h641p.dvd_mul.mp (((by decide : 641 ∣ 2 ^ 32 + 1).trans (fermat_dvd_of_mod (d := 32) hm64)).trans hseed)).resolve_left (by decide)
  have h641notS : 641 ∉ S := fun hm => by have := (hSz2 641 hm).1; omega
  have hm1 := honly5 641 (Nat.mem_primeFactors.mpr ⟨h641p, h641n, hpos.ne'⟩)
    (by decide) (by decide) (by decide) h641notS
  omega

lemma mod_pow2_of_dvd_one_add_pow {b q e t : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hdvd_e : 2 ^ t ∣ e) (hdvd : q ∣ 1 + b ^ e) : q % (2 ^ (t + 1)) = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨k, rfl⟩ := hdvd_e
  have hcast : ((1 + b ^ (2 ^ t * k) : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at hcast
  have hneg : ((b : ZMod q) ^ k) ^ (2 ^ t) = -1 := by
    rw [← pow_mul, mul_comm k (2 ^ t)]
    exact eq_neg_of_add_eq_zero_right hcast
  have hne0 : ((b : ZMod q) ^ k) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by positivity : 2 ^ t ≠ 0)] at hneg
    have h01 : (0 : ZMod q) = 1 := by
      have := congrArg Neg.neg hneg
      simp at this
    exact zero_ne_one h01
  let u : (ZMod q)ˣ := Units.mk0 ((b : ZMod q) ^ k) hne0
  have hut : u ^ (2 ^ t) = -1 := Units.ext (by simpa [u] using hneg)
  have hut1 : u ^ (2 ^ (t + 1)) = 1 := by
    rw [pow_succ, pow_mul, hut]
    exact Units.ext (by simp)
  have hne1 : u ^ (2 ^ t) ≠ 1 := by
    rw [hut]
    intro heq
    have h2z : (2 : ZMod q) = 0 := by
      have hval := congrArg Units.val heq
      simp only [Units.val_neg, Units.val_one] at hval
      have : (1 : ZMod q) + 1 = 0 := by
        calc
          (1 : ZMod q) + 1 = 1 + -1 := by rw [hval]
          _ = 0 := add_neg_cancel 1
      simpa [one_add_one_eq_two] using this
    have h2dvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2z)
    exact hq2 ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp h2dvd).symm
  have hord : orderOf u = 2 ^ (t + 1) := by
    have hd : orderOf u ∣ 2 ^ (t + 1) := orderOf_dvd_of_pow_eq_one hut1
    obtain ⟨j, hjle, hjeq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have hnotle : ¬ j ≤ t := by
      intro hjt
      have hdt : orderOf u ∣ 2 ^ t := by rw [hjeq]; exact Nat.pow_dvd_pow 2 hjt
      exact hne1 (orderOf_dvd_iff_pow_eq_one.mp hdt)
    have hjeqt : j = t + 1 := by omega
    rw [hjeq, hjeqt]
  have hdiv : 2 ^ (t + 1) ∣ q - 1 := by
    have hc : orderOf u ∣ Fintype.card (ZMod q)ˣ := orderOf_dvd_card
    rwa [hord, ZMod.card_units_eq_totient, Nat.totient_prime hq] at hc
  obtain ⟨r, hr⟩ := hdiv
  have hqge : 1 ≤ q := hq.one_lt.le
  have hqeq : q = 2 ^ (t + 1) * r + 1 := by omega
  have hlt1 : 1 < 2 ^ (t + 1) := by
    have : 2 ^ 1 ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [hqeq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt1]

lemma odd_core_shift_facts {n z : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hzS : z ∈ S) (hodd : Odd (n.factorization z)) :
    3 ≤ n.factorization z ∧ z + 1 ∣ 2 * n := by
  obtain ⟨hzp, _, hz2d⟩ := (hS z).mp hzS
  have hge2 : 2 ≤ n.factorization z := (hzp.pow_dvd_iff_le_factorization hn.2.ne').mp hz2d
  have hge3 : 3 ≤ n.factorization z := by obtain ⟨k, hk⟩ := hodd; omega
  have hmem : z ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hzp, (dvd_pow_self z (by decide : 2 ≠ 0)).trans hz2d, hn.2.ne'⟩
  have hshift : 1 + z ^ n.factorization z ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3.prod_eq_two_mul_up hn]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hmem
  have hz1 : z + 1 ∣ 1 + z ^ n.factorization z := by
    rw [add_comm 1 _]; simpa using hodd.nat_add_dvd_pow_add_pow z 1
  exact ⟨hge3, hz1.trans hshift⟩

lemma card_le_of_union_three {V A B C : Finset ℕ} {a b c : ℕ}
    (hcov : V ⊆ A ∪ (B ∪ C)) (ha : A.card ≤ a) (hb : B.card ≤ b) (hc : C.card ≤ c) :
    V.card ≤ a + b + c := by
  have c1 := Finset.card_le_card hcov
  have c2 := Finset.card_union_le A (B ∪ C)
  have c3 := Finset.card_union_le B C
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3.H2 := by
  rintro ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩ ⟨K₃, hK₃⟩
  refine ⟨K₁ + K₂ + K₃, ?_⟩
  intro n hn hnsq S hS hSz hSprod ha16 h16 h3 h5 h7 h19 hnot13 honly5
  have hSz2 := mem_S_ge_2100 hSz hSprod
  have hnot64 := not_mod64_eq32 hn hSz2 ha16 honly5
  let P := (n.primeFactors.erase 2) \ S
  let V := P.filter (fun p => p ∣ 2 ^ padicValNat 2 n + 1 ∨ ∃ z ∈ S, p ∣ 1 + z ^ n.factorization z)
  let A := P.filter (fun p => p ∣ 2 ^ padicValNat 2 n + 1 ∧ p % 32 = 1)
  let B := P.filter (fun p => p % 4 = 1 ∧ ∃ z ∈ S, Even (n.factorization z) ∧ p ∣ 1 + z ^ n.factorization z)
  let C := P.filter (fun p => ∃ z ∈ S, Odd (n.factorization z) ∧ 3 ≤ n.factorization z ∧
    z + 1 ∣ 2 * n ∧ p ∣ 1 + z ^ n.factorization z)
  have hcov : V ⊆ A ∪ (B ∪ C) := by
    intro p hpV
    obtain ⟨hpP, hsrc⟩ := Finset.mem_filter.mp hpV
    obtain ⟨hp_er, _⟩ := Finset.mem_sdiff.mp hpP
    obtain ⟨hp2, hp_mem⟩ := Finset.mem_erase.mp hp_er
    have hpp := Nat.prime_of_mem_primeFactors hp_mem
    rcases hsrc with hseed | ⟨z, hzS, hpz⟩
    · apply Finset.mem_union_left
      have hp32 : p % 32 = 1 :=
        mod_pow2_of_dvd_one_add_pow (b := 2) (t := 4) hpp hp2 h16 (by rwa [add_comm])
      exact Finset.mem_filter.mpr ⟨hpP, hseed, hp32⟩
    · apply Finset.mem_union_right
      by_cases hev : Even (n.factorization z)
      · apply Finset.mem_union_left
        have h2d : 2 ^ 1 ∣ n.factorization z := by simpa using even_iff_two_dvd.mp hev
        have hp4 : p % 4 = 1 := mod_pow2_of_dvd_one_add_pow (t := 1) hpp hp2 h2d hpz
        exact Finset.mem_filter.mpr ⟨hpP, hp4, z, hzS, hev, hpz⟩
      · apply Finset.mem_union_right
        have hodd : Odd (n.factorization z) := Nat.not_even_iff_odd.mp hev
        obtain ⟨hge3, hz1⟩ := odd_core_shift_facts hn hS hzS hodd
        exact Finset.mem_filter.mpr ⟨hpP, z, hzS, hodd, hge3, hz1, hpz⟩
  have hb1 : A.card ≤ K₁ := hK₁ n hn hnsq S hS hSz2 hSprod ha16 h16 hnot64 h3 h5 h7 h19 hnot13 honly5
  have hb2 : B.card ≤ K₂ := hK₂ n hn hnsq S hS hSz2 hSprod ha16 h16 hnot64 h3 h5 h7 h19 hnot13 honly5
  have hb3 : C.card ≤ K₃ := hK₃ n hn hnsq S hS hSz2 hSprod ha16 h16 hnot64 h3 h5 h7 h19 hnot13 honly5
  exact card_le_of_union_three hcov hb1 hb2 hb3

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H2_R1
