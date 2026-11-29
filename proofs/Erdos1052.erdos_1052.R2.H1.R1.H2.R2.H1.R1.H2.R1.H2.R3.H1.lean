import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R3
import Mathlib

/-!
Proof of `Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H2.R1.H2.R3.H1`:
Unconditional 2-adic support bound, strict simple-prime abundance `∏ (p + 1) < 2 * ∏ p`,
prime-power divisibility of `∏ (p + 1)`, and `25 ^ T.card ≤ ∏ (p + 1)`.
-/

namespace OMA.Proof_Erdos1052_Up82259_H1

open Finset
open scoped BigOperators Classical

private lemma unitary_perfect_prod_eq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  have hpos : 0 < n := hn.2
  have hproper : ∑ i ∈ Erdos1052.properUnitaryDivisors n, i = n := hn.1
  have hdiv_eq_ins : n.divisors.filter (fun d => Nat.Coprime d (n / d)) =
      insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hcop⟩
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd hpos
      have hd_le : d ≤ n := Nat.le_of_dvd hpos hdvd
      rcases eq_or_lt_of_le hd_le with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hd_pos, hlt⟩, hdvd, hcop⟩
    · rintro (hd_eq | ⟨⟨_, _⟩, hdvd, hcop⟩)
      · rw [hd_eq]; exact ⟨⟨dvd_refl n, hpos.ne'⟩, by rw [Nat.div_self hpos]; exact Nat.coprime_one_right n⟩
      · exact ⟨⟨hdvd, hpos.ne'⟩, hcop⟩
  have hn_not : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have hsum : ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), d = 2 * n := by
    rw [hdiv_eq_ins, Finset.sum_insert hn_not, hproper, two_mul]
  have hbij :
      (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) =
        ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), d := by
    have hcomm : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
        ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) :=
      Finset.prod_congr rfl fun p _ => add_comm 1 _
    rw [hcomm, Finset.prod_add]
    have hterm : ∀ S ∈ n.primeFactors.powerset,
        (∏ p ∈ S, p ^ n.factorization p) * (∏ p ∈ n.primeFactors \ S, (1 : ℕ)) =
          ∏ p ∈ S, p ^ n.factorization p := by
      intro S _; simp
    rw [Finset.sum_congr rfl hterm]
    apply Finset.sum_bij (fun S _ => ∏ p ∈ S, p ^ n.factorization p)
    · intro S hS
      rw [Finset.mem_powerset] at hS
      have hsplit : (∏ p ∈ S, p ^ n.factorization p) *
          (∏ p ∈ n.primeFactors \ S, p ^ n.factorization p) = n := by
        rw [mul_comm, Finset.prod_sdiff hS]
        exact Nat.prod_factorization_pow_eq_self hpos.ne'
      have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := ⟨_, hsplit.symm⟩
      have hd_pos : 0 < ∏ p ∈ S, p ^ n.factorization p :=
        Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (hS hp)).pos _
      have hdiv_eq : n / (∏ p ∈ S, p ^ n.factorization p) =
          ∏ p ∈ n.primeFactors \ S, p ^ n.factorization p := by
        have h1 := Nat.mul_div_cancel_left (∏ p ∈ n.primeFactors \ S, p ^ n.factorization p) hd_pos
        rwa [hsplit] at h1
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hpos.ne'⟩, ?_⟩
      rw [hdiv_eq]
      apply Nat.Coprime.prod_left; intro p hpS
      apply Nat.Coprime.prod_right; intro q hqS
      have hne : p ≠ q := fun h => (Finset.mem_sdiff.mp hqS).2 (h ▸ hpS)
      have hpp := Nat.prime_of_mem_primeFactors (hS hpS)
      have hpq := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hqS).1
      exact ((Nat.coprime_primes hpp hpq).mpr hne).pow _ _
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [Finset.mem_powerset] at hS₁ hS₂
      ext p
      constructor <;> intro hp
      · have hpp := Nat.prime_of_mem_primeFactors (hS₁ hp)
        have hvp_pos : 0 < n.factorization p :=
          Nat.Prime.factorization_pos_of_dvd hpp hpos.ne' (Nat.dvd_of_mem_primeFactors (hS₁ hp))
        have hpdvd : p ∣ ∏ q ∈ S₂, q ^ n.factorization q := by
          rw [← heq]
          exact dvd_trans (dvd_pow_self p hvp_pos.ne') (Finset.dvd_prod_of_mem _ hp)
        obtain ⟨q, hqS₂, hpq⟩ := hpp.prime.dvd_finset_prod_iff _ |>.mp hpdvd
        have hqp := Nat.prime_of_mem_primeFactors (hS₂ hqS₂)
        have : p = q := (Nat.prime_dvd_prime_iff_eq hpp hqp).mp (hpp.dvd_of_dvd_pow hpq)
        rwa [this]
      · have hpp := Nat.prime_of_mem_primeFactors (hS₂ hp)
        have hvp_pos : 0 < n.factorization p :=
          Nat.Prime.factorization_pos_of_dvd hpp hpos.ne' (Nat.dvd_of_mem_primeFactors (hS₂ hp))
        have hpdvd : p ∣ ∏ q ∈ S₁, q ^ n.factorization q := by
          rw [heq]
          exact dvd_trans (dvd_pow_self p hvp_pos.ne') (Finset.dvd_prod_of_mem _ hp)
        obtain ⟨q, hqS₁, hpq⟩ := hpp.prime.dvd_finset_prod_iff _ |>.mp hpdvd
        have hqp := Nat.prime_of_mem_primeFactors (hS₁ hqS₁)
        have : p = q := (Nat.prime_dvd_prime_iff_eq hpp hqp).mp (hpp.dvd_of_dvd_pow hpq)
        rwa [this]
    · intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdiv, hcop⟩
      rcases Nat.mem_divisors.mp hdiv with ⟨hdvd, _⟩
      have hd_ne : d ≠ 0 := fun h => hpos.ne' (zero_dvd_iff.mp (h ▸ hdvd))
      refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdvd hpos.ne'), ?_⟩
      have hfac_eq : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
        have hpnd : ¬ p ∣ n / d := fun h =>
          hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpd h)
        have hnd_ne : n / d ≠ 0 := by
          intro hz
          have := Nat.mul_div_cancel' hdvd
          rw [hz, mul_zero] at this
          exact hpos.ne' this.symm
        have hmul := Nat.mul_div_cancel' hdvd
        have h1 := congrArg (fun m => m.factorization p) hmul
        rw [Nat.factorization_mul hd_ne hnd_ne, Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hpnd, add_zero] at h1
        exact h1.symm
      rw [Finset.prod_congr rfl fun p hp => by rw [hfac_eq p hp]]
      exact Nat.factorization_prod_pow_eq_self hd_ne
    · intro _ _; rfl
  exact ⟨hpos, hbij.trans hsum⟩

private lemma unitary_perfect_even {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 2 ∣ n := by
  by_contra hnot
  have hprod := (unitary_perfect_prod_eq hn).2
  have h2_each : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := fun h => hnot (h ▸ Nat.dvd_of_mem_primeFactors hp)
    have hodd : Odd (p ^ n.factorization p) := (hp_pr.odd_of_ne_two hp2).pow
    obtain ⟨m, hm⟩ := hodd
    exact ⟨m + 1, by omega⟩
  have h2k : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hprod, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ h2_each
  rcases Nat.lt_trichotomy n.primeFactors.card 1 with h0 | h1 | hge2
  · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hemp, Finset.prod_empty] at hprod
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    have hn_eq : n = p ^ n.factorization p := by
      have hself : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n :=
        Nat.prod_factorization_pow_eq_self hn.2.ne'
      rw [hp, Finset.prod_singleton] at hself
      exact hself.symm
    rw [hp, Finset.prod_singleton] at hprod
    have hp_mem : p ∈ n.primeFactors := by rw [hp]; simp
    have hvp : 0 < n.factorization p :=
      Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp_mem) hn.2.ne'
        (Nat.dvd_of_mem_primeFactors hp_mem)
    have hgt1 : 1 < p ^ n.factorization p :=
      one_lt_pow₀ (Nat.prime_of_mem_primeFactors hp_mem).one_lt hvp.ne'
    omega
  · have h4 : 2 ^ 2 ∣ 2 ^ n.primeFactors.card := pow_dvd_pow 2 hge2
    have h4_2n : 4 ∣ 2 * n := dvd_trans h4 h2k
    obtain ⟨m, hm⟩ := h4_2n
    exact hnot ⟨m, by omega⟩

theorem solution_aux :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R3.H1 := by
  intro n hn
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  set T := R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
    2 ≤ (S.filter (fun p => q ∣ p + 1)).card ∧
    (S.filter (fun p => q ∣ p + 1)).card ≤ n.factorization q ∧
    n.factorization q = ∑ p ∈ S.filter (fun p => q ∣ p + 1), (p + 1).factorization q ∧
    ∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ < p₂ ∧ 2 * q ∣ p₁ + 1 ∧ 2 * q ∣ p₂ + 1 ∧ 4 * q ≤ p₂ + 1)
  intro hS4
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := (unitary_perfect_prod_eq hn).2
  have h2dvd := unitary_perfect_even hn
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hdisjSR : Disjoint S R := by
    rw [Finset.disjoint_left]
    intro p hpS hpR
    exact (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have hunionSR : S ∪ R = n.primeFactors.erase 2 := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase, S, R]
    constructor
    · rintro (⟨hpf, h2, _⟩ | ⟨hpf, h2, _⟩) <;> exact ⟨h2, hpf⟩
    · rintro ⟨h2, hpf⟩
      by_cases h1 : n.factorization p = 1
      · exact Or.inl ⟨hpf, h2, h1⟩
      · exact Or.inr ⟨hpf, h2, h1⟩
  have h2adic : S.card + R.card ≤ n.factorization 2 + 1 := by
    rw [← Finset.card_union_of_disjoint hdisjSR, hunionSR]
    have h2each : ∀ p ∈ n.primeFactors.erase 2, 2 ∣ 1 + p ^ n.factorization p := by
      intro p hp
      have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
      obtain ⟨m, hm⟩ := (hp_pr.odd_of_ne_two hp2).pow (n := n.factorization p)
      exact ⟨m + 1, by omega⟩
    have hpow_dvd : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
      rw [← hprod, ← Finset.mul_prod_erase _ _ h2mem]
      refine dvd_mul_of_dvd_right ?_ _
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ h2each
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hpow_dvd
    have h2ne : (2 : ℕ) ≠ 0 := by decide
    rw [Nat.factorization_mul h2ne hn0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two] at hle
    omega
  have hv2 : 3 ≤ n.factorization 2 := by omega
  -- 2. Strict simple-prime abundance
  have habund : (∏ p ∈ S, (p + 1)) < 2 * ∏ p ∈ S, p := by
    have hSsub : S ⊆ n.primeFactors := Finset.filter_subset _ _
    have hrest_pos : 0 < ∏ p ∈ n.primeFactors \ S, p ^ n.factorization p :=
      Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos _
    have h2in_rest : 2 ∈ n.primeFactors \ S :=
      Finset.mem_sdiff.mpr ⟨h2mem, fun h => (Finset.mem_filter.mp h).2.1 rfl⟩
    have hrest_lt : (∏ p ∈ n.primeFactors \ S, p ^ n.factorization p) <
        ∏ p ∈ n.primeFactors \ S, (1 + p ^ n.factorization p) := by
      rw [← Finset.mul_prod_erase _ _ h2in_rest,
        ← Finset.mul_prod_erase (n.primeFactors \ S) (fun p => 1 + p ^ n.factorization p) h2in_rest]
      have h1 : 2 ^ n.factorization 2 < 1 + 2 ^ n.factorization 2 := by omega
      have h2 : ∏ p ∈ (n.primeFactors \ S).erase 2, p ^ n.factorization p ≤
          ∏ p ∈ (n.primeFactors \ S).erase 2, (1 + p ^ n.factorization p) :=
        Finset.prod_le_prod' fun _ _ => by omega
      have h3 : 0 < ∏ p ∈ (n.primeFactors \ S).erase 2, p ^ n.factorization p :=
        Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (Finset.mem_erase.mp hp).2).1).pos _
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 h3) (Nat.mul_le_mul_left _ h2)
    have hS_pos : 0 < ∏ p ∈ S, (p + 1) := Finset.prod_pos fun _ _ => by omega
    have hS_eq1 : ∏ p ∈ S, (1 + p ^ n.factorization p) = ∏ p ∈ S, (p + 1) :=
      Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one, add_comm]
    have hS_eq2 : ∏ p ∈ S, p ^ n.factorization p = ∏ p ∈ S, p :=
      Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
    have hself : (∏ p ∈ n.primeFactors \ S, p ^ n.factorization p) * (∏ p ∈ S, p) = n := by
      rw [← hS_eq2, Finset.prod_sdiff hSsub]
      exact Nat.prod_factorization_pow_eq_self hn0
    have hprod2 : (∏ p ∈ n.primeFactors \ S, (1 + p ^ n.factorization p)) * (∏ p ∈ S, (p + 1)) = 2 * n := by
      rw [← hS_eq1, Finset.prod_sdiff hSsub]
      exact hprod
    have hmul_lt : (∏ p ∈ n.primeFactors \ S, p ^ n.factorization p) * (∏ p ∈ S, (p + 1)) <
        (∏ p ∈ n.primeFactors \ S, p ^ n.factorization p) * (2 * ∏ p ∈ S, p) := by
      calc (∏ p ∈ n.primeFactors \ S, p ^ n.factorization p) * (∏ p ∈ S, (p + 1))
          < (∏ p ∈ n.primeFactors \ S, (1 + p ^ n.factorization p)) * (∏ p ∈ S, (p + 1)) :=
            Nat.mul_lt_mul_of_pos_right hrest_lt hS_pos
        _ = 2 * n := hprod2
        _ = (∏ p ∈ n.primeFactors \ S, p ^ n.factorization p) * (2 * ∏ p ∈ S, p) := by
            conv_lhs => rw [← hself]
            ring
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  -- 3. Prime-power divisibility
  have hdvd : (∏ q ∈ T, q ^ (n.factorization q)) ∣ ∏ p ∈ S, (p + 1) := by
    have haux : ∀ U : Finset ℕ, U ⊆ T → (∏ q ∈ U, q ^ (n.factorization q)) ∣ ∏ p ∈ S, (p + 1) := by
      intro U hU
      induction U using Finset.induction_on with
      | empty => simp
      | @insert q U hqU ih =>
        rw [Finset.prod_insert hqU]
        have hqT : q ∈ T := hU (Finset.mem_insert_self q U)
        have hUsub : U ⊆ T := fun x hx => hU (Finset.mem_insert_of_mem hx)
        have hcop : Nat.Coprime (q ^ n.factorization q) (∏ r ∈ U, r ^ n.factorization r) := by
          refine Nat.Coprime.prod_right fun r hrU => ?_
          have hpq := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hqT).1).1
          have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp (hUsub hrU)).1).1
          have hne : q ≠ r := fun h => hqU (h ▸ hrU)
          exact ((Nat.coprime_primes hpq hpr).mpr hne).pow _ _
        have hq_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hqT).1).1
        have hsum_eq : n.factorization q = ∑ p ∈ S.filter (fun p => q ∣ p + 1), (p + 1).factorization q :=
          (Finset.mem_filter.mp hqT).2.2.2.2.2.1
        have hpos_S : (∏ p ∈ S, (p + 1)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun _ _ => (Nat.succ_ne_zero _)
        have hq_dvd : q ^ n.factorization q ∣ ∏ p ∈ S, (p + 1) := by
          rw [hq_pr.pow_dvd_iff_le_factorization hpos_S,
            Nat.factorization_prod (fun _ _ => Nat.succ_ne_zero _), Finsupp.finset_sum_apply, hsum_eq]
          exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        exact hcop.mul_dvd_of_dvd_of_dvd hq_dvd (ih hUsub)
    exact haux T (Finset.Subset.refl _)
  -- 4. 25 ^ T.card ≤ ∏ (p + 1)
  have hpow : 25 ^ T.card ≤ ∏ p ∈ S, (p + 1) := by
    have hpos_S : 0 < ∏ p ∈ S, (p + 1) := Finset.prod_pos fun _ _ => by omega
    calc 25 ^ T.card = ∏ _q ∈ T, 25 := by simp
      _ ≤ ∏ q ∈ T, q ^ (n.factorization q) := by
          refine Finset.prod_le_prod' fun q hq => ?_
          have hq5 : 5 ≤ q := (Finset.mem_filter.mp hq).2.1
          have hq2 : 2 ≤ n.factorization q := (Finset.mem_filter.mp hq).2.2.1
          calc 25 = 5 ^ 2 := by decide
            _ ≤ q ^ 2 := Nat.pow_le_pow_left hq5 2
            _ ≤ q ^ n.factorization q := Nat.pow_le_pow_right (by omega) hq2
      _ ≤ ∏ p ∈ S, (p + 1) := Nat.le_of_dvd hpos_S hdvd
  exact ⟨⟨h2adic, hv2⟩, habund, hdvd, hpow⟩

end OMA.Proof_Erdos1052_Up82259_H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R3.H1 :=
  OMA.Proof_Erdos1052_Up82259_H1.solution_aux
