import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3

/-!
# Fermat-prime 2-adic stratification (`17`, `257`, `65537`, `32 ∣ a`) in H3.R3.H3

Reduction of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H3` (`4 ≤ a`, `4 ∣ a`) by splitting 4-way
on `a = padicValNat 2 n mod 32` and deriving the forced Fermat prime divisors, non-divisibilities,
and `ZMod` multiplicative-order congruences on every prime dividing `2^a + 1`:
- `H1`: `a % 8 = 4` with `17 ∣ 2^a + 1` and `17 ∣ n`.
- `H2`: `a % 16 = 8` with `257 ∣ 2^a + 1`, `257 ∣ n`, `¬ 17 ∣ 2^a + 1`, and `q % 16 = 1`.
- `H3`: `a % 32 = 16` with `65537 ∣ 2^a + 1`, `65537 ∣ n`, `¬ 17, 257 ∣ 2^a + 1`, and `q % 32 = 1`.
- `H4`: `32 ≤ a`, `32 ∣ a` with `¬ 17, 257, 65537 ∣ 2^a + 1` and `q % 64 = 1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R1

open scoped Classical

/-- `a % 8 = 4` branch: `17 ∣ 2^a + 1` and `17 ∣ n`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    padicValNat 2 n % 8 = 4 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    17 ∣ 2 ^ padicValNat 2 n + 1 → 17 ∣ n →
    ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1) →
    padicValNat 2 n ≤ A

/-- `a % 16 = 8` branch: `257 ∣ 2^a + 1`, `257 ∣ n`, `¬ 17 ∣ 2^a + 1`, and `q % 16 = 1`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    padicValNat 2 n % 16 = 8 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    257 ∣ 2 ^ padicValNat 2 n + 1 → 257 ∣ n →
    ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 17 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 16 = 1) →
    padicValNat 2 n ≤ A

/-- `a % 32 = 16` branch: `65537 ∣ 2^a + 1`, `65537 ∣ n`, `¬ 17, 257 ∣ 2^a + 1`, and `q % 32 = 1`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    padicValNat 2 n % 32 = 16 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    65537 ∣ 2 ^ padicValNat 2 n + 1 → 65537 ∣ n →
    ¬ 17 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 257 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 32 = 1) →
    padicValNat 2 n ≤ A

/-- `32 ∣ a` (`32 ≤ a`) branch: `¬ 17, 257, 65537 ∣ 2^a + 1` and `q % 64 = 1`. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    32 ≤ padicValNat 2 n → 32 ∣ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    ¬ 17 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 257 ∣ 2 ^ padicValNat 2 n + 1 →
    ¬ 65537 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 64 = 1) →
    padicValNat 2 n ≤ A

lemma mod_pow2_of_dvd_two_pow_add_one {q a t : ℕ} (hq : q.Prime) (ha : 1 ≤ a)
    (hdvd_a : 2 ^ t ∣ a) (hdvd : q ∣ 2 ^ a + 1) : q % (2 ^ (t + 1)) = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨k, rfl⟩ := hdvd_a
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hpow : 2 ∣ 2 ^ (2 ^ t * k) := dvd_pow_self 2 (by omega)
    have : 2 ∣ 1 := (Nat.dvd_add_iff_right hpow).mpr hdvd
    omega
  have hcast : ((2 ^ (2 ^ t * k) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at hcast
  have hneg : ((2 : ZMod q) ^ k) ^ (2 ^ t) = -1 := by
    rw [← pow_mul, mul_comm k (2 ^ t)]
    exact eq_neg_of_add_eq_zero_left hcast
  have hne0 : ((2 : ZMod q) ^ k) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by positivity : 2 ^ t ≠ 0)] at hneg
    have h01 : (0 : ZMod q) = 1 := by
      have := congrArg Neg.neg hneg
      simp at this
    exact zero_ne_one h01
  let u : (ZMod q)ˣ := Units.mk0 ((2 : ZMod q) ^ k) hne0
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

lemma fermat_dvd_of_mod {a d : ℕ} (hmod : a % (2 * d) = d) :
    2 ^ d + 1 ∣ 2 ^ a + 1 := by
  have ha : a = d * (2 * (a / (2 * d)) + 1) := by
    have hh := Nat.div_add_mod a (2 * d)
    rw [hmod] at hh
    nlinarith only [hh]
  rw [ha, pow_mul]
  simpa using Odd.nat_add_dvd_pow_add_pow (2 ^ d) 1 ⟨a / (2 * d), rfl⟩

lemma not_fermat_dvd_of_two_mul_dvd {a d : ℕ} (hd : 1 ≤ d) (hdvd : 2 * d ∣ a) :
    ¬ 2 ^ d + 1 ∣ 2 ^ a + 1 := by
  obtain ⟨k, rfl⟩ := hdvd
  have h2d : 2 ≤ 2 ^ d := by
    have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
    omega
  have hm : (2 ^ (2 * d)) % (2 ^ d + 1) = 1 := by
    have hsq : 2 ^ (2 * d) = (2 ^ d + 1) * (2 ^ d - 1) + 1 := by
      have : 2 ^ (2 * d) = 2 ^ d * 2 ^ d := by rw [two_mul, pow_add]
      rw [this]
      zify [show 1 ≤ 2 ^ d by omega]
      ring
    rw [hsq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ d + 1)]
  intro h
  have h0 := Nat.mod_eq_zero_of_dvd h
  rw [Nat.add_mod, show 2 * d * k = (2 * d) * k by rfl, pow_mul, Nat.pow_mod, hm, one_pow] at h0
  have h1lt : 1 < 2 ^ d + 1 := by omega
  have h2lt : 2 < 2 ^ d + 1 := by omega
  rw [Nat.mod_eq_of_lt h1lt, show 1 + 1 = 2 by decide, Nat.mod_eq_of_lt h2lt] at h0
  omega

lemma mod32_partition {a : ℕ} (ha4 : 4 ≤ a) (h4 : 4 ∣ a) :
    (a % 8 = 4 ∧ 1 ≤ a) ∨
    (a % 16 = 8 ∧ 8 ∣ a ∧ 1 ≤ a) ∨
    (a % 32 = 16 ∧ 8 ∣ a ∧ 16 ∣ a ∧ 1 ≤ a) ∨
    (32 ≤ a ∧ 8 ∣ a ∧ 16 ∣ a ∧ 32 ∣ a ∧ 1 ≤ a) := by
  obtain ⟨k, rfl⟩ := h4
  by_cases h1 : (4 * k) % 8 = 4
  · exact Or.inl ⟨h1, by omega⟩
  · by_cases h2 : (4 * k) % 16 = 8
    · exact Or.inr (Or.inl ⟨h2, Nat.dvd_of_mod_eq_zero (by omega), by omega⟩)
    · by_cases h3 : (4 * k) % 32 = 16
      · exact Or.inr (Or.inr (Or.inl ⟨h3, Nat.dvd_of_mod_eq_zero (by omega),
          Nat.dvd_of_mod_eq_zero (by omega), by omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, Nat.dvd_of_mod_eq_zero (by omega),
          Nat.dvd_of_mod_eq_zero (by omega), Nat.dvd_of_mod_eq_zero (by omega), by omega⟩))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3.H3 := by
  rintro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩ ⟨A₃, hA₃⟩ ⟨A₄, hA₄⟩
  refine ⟨max A₁ (max A₂ (max A₃ A₄)), ?_⟩
  intro n hn S hS hcard hbad ha4 h4 hbud hnot3 hnot5 hq8
  rcases mod32_partition ha4 h4 with ⟨hm8, ha1⟩ | ⟨hm16, hd8, ha1⟩ | ⟨hm32, hd8, hd16, ha1⟩ | ⟨ha32, hd8, hd16, hd32, ha1⟩
  · have hseed := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3.seed_dvd_two_mul hn ha1
    have h17s : 17 ∣ 2 ^ padicValNat 2 n + 1 := by
      simpa using fermat_dvd_of_mod (d := 4) hm8
    have h17n : 17 ∣ n :=
      ((by decide : Nat.Prime 17).dvd_mul.mp (h17s.trans hseed)).resolve_left (by decide)
    exact (hA₁ n hn S hS hcard hbad hm8 hbud h17s h17n hnot3 hnot5 hq8).trans (le_max_left _ _)
  · have hseed := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3.seed_dvd_two_mul hn ha1
    have h257s : 257 ∣ 2 ^ padicValNat 2 n + 1 := by
      simpa using fermat_dvd_of_mod (d := 8) hm16
    have h257p : Nat.Prime 257 := by norm_num
    have h257n : 257 ∣ n := (h257p.dvd_mul.mp (h257s.trans hseed)).resolve_left (by decide)
    have hnot17 : ¬ 17 ∣ 2 ^ padicValNat 2 n + 1 := by
      simpa using not_fermat_dvd_of_two_mul_dvd (d := 4) (by decide) hd8
    have hq16 : ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 16 = 1 :=
      fun q hq hd => mod_pow2_of_dvd_two_pow_add_one (t := 3) hq ha1 hd8 hd
    exact (hA₂ n hn S hS hcard hbad hm16 hbud h257s h257n hnot3 hnot5 hnot17 hq16).trans
      ((le_max_left A₂ _).trans (le_max_right A₁ _))
  · have hseed := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3.seed_dvd_two_mul hn ha1
    have h65537s : 65537 ∣ 2 ^ padicValNat 2 n + 1 := by
      simpa using fermat_dvd_of_mod (d := 16) hm32
    have h65537p : Nat.Prime 65537 := by norm_num
    have h65537n : 65537 ∣ n := (h65537p.dvd_mul.mp (h65537s.trans hseed)).resolve_left (by decide)
    have hnot17 : ¬ 17 ∣ 2 ^ padicValNat 2 n + 1 := by
      simpa using not_fermat_dvd_of_two_mul_dvd (d := 4) (by decide) hd8
    have hnot257 : ¬ 257 ∣ 2 ^ padicValNat 2 n + 1 := by
      simpa using not_fermat_dvd_of_two_mul_dvd (d := 8) (by decide) hd16
    have hq32 : ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 32 = 1 :=
      fun q hq hd => mod_pow2_of_dvd_two_pow_add_one (t := 4) hq ha1 hd16 hd
    exact (hA₃ n hn S hS hcard hbad hm32 hbud h65537s h65537n hnot17 hnot257 hq32).trans
      (((le_max_left A₃ A₄).trans (le_max_right A₂ _)).trans (le_max_right A₁ _))
  · have hnot17 : ¬ 17 ∣ 2 ^ padicValNat 2 n + 1 := by
      simpa using not_fermat_dvd_of_two_mul_dvd (d := 4) (by decide) hd8
    have hnot257 : ¬ 257 ∣ 2 ^ padicValNat 2 n + 1 := by
      simpa using not_fermat_dvd_of_two_mul_dvd (d := 8) (by decide) hd16
    have hnot65537 : ¬ 65537 ∣ 2 ^ padicValNat 2 n + 1 := by
      simpa using not_fermat_dvd_of_two_mul_dvd (d := 16) (by decide) hd32
    have hq64 : ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 64 = 1 :=
      fun q hq hd => mod_pow2_of_dvd_two_pow_add_one (t := 5) hq ha1 hd32 hd
    exact (hA₄ n hn S hS hcard hbad ha32 hd32 hbud hnot17 hnot257 hnot65537 hq64).trans
      (((le_max_right A₃ A₄).trans (le_max_right A₂ _)).trans (le_max_right A₁ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R1
