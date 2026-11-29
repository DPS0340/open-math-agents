import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H2_R2
import Mathlib

/-!
Proof of `Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H2.R1.H1.R1.H2.R2.H1`:
Unconditional 2-adic cardinality bound, maximal simple-prime divisibility into the
external unitary product, and quadratic shifted-product lower bound.
-/

namespace OMA.Proof_Erdos1052_Up82007_H1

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
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H2_R2.H1 := by
  intro n hn
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  intro hS4 q hqR hq5 hqfac _ hdisj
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
  have hcard_eq : S.card + R.card = (n.primeFactors.erase 2).card := by
    rw [← Finset.card_union_of_disjoint hdisjSR, hunionSR]
  -- 1. 2-adic support bound
  have h2adic : S.card + R.card ≤ n.factorization 2 + 1 := by
    rw [hcard_eq]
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
  have hv2 : 4 ≤ n.factorization 2 := by
    have hR1 : 1 ≤ R.card := Finset.card_pos.mpr ⟨q, hqR⟩
    omega
  -- 2. Maximal simple prime divisibility
  have hpmax : ∃ pmax ∈ S, (∀ p ∈ S, p ≤ pmax) ∧
      pmax ∣ (2 ^ (n.factorization 2) + 1) * ∏ r ∈ R, (1 + r ^ (n.factorization r)) := by
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let pmax := S.max' hSne
    have hpmax_S : pmax ∈ S := Finset.max'_mem S hSne
    have hpmax_pf : pmax ∈ n.primeFactors := (Finset.mem_filter.mp hpmax_S).1
    have hpmax_pr : pmax.Prime := Nat.prime_of_mem_primeFactors hpmax_pf
    have hpmax_ne2 : pmax ≠ 2 := (Finset.mem_filter.mp hpmax_S).2.1
    have hpmax_dvd_2n : pmax ∣ 2 * n := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hpmax_pf) 2
    have hprod_split : 2 * n =
        ((2 ^ (n.factorization 2) + 1) * ∏ r ∈ R, (1 + r ^ (n.factorization r))) *
          ∏ p ∈ S, (1 + p) := by
      rw [← hprod, ← Finset.mul_prod_erase _ _ h2mem, ← hunionSR,
        Finset.prod_union hdisjSR]
      have hSprod : ∏ p ∈ S, (1 + p ^ n.factorization p) = ∏ p ∈ S, (1 + p) :=
        Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
      rw [hSprod, add_comm 1 (2 ^ n.factorization 2)]
      ring
    rw [hprod_split] at hpmax_dvd_2n
    have hndvd_S : ¬ pmax ∣ ∏ p ∈ S, (1 + p) := by
      intro hd
      obtain ⟨p, hpS, hpmax_p1⟩ := hpmax_pr.prime.dvd_finset_prod_iff _ |>.mp hd
      have hp_le : p ≤ pmax := Finset.le_max' S p hpS
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpS).1
      have hp_ne2 : p ≠ 2 := (Finset.mem_filter.mp hpS).2.1
      have hodd_p : p % 2 = 1 := Nat.odd_iff.mp (hp_pr.odd_of_ne_two hp_ne2)
      have hodd_pm : pmax % 2 = 1 := Nat.odd_iff.mp (hpmax_pr.odd_of_ne_two hpmax_ne2)
      rcases eq_or_lt_of_le hp_le with rfl | hlt
      · have h1 : pmax ∣ 1 := (Nat.dvd_add_left (dvd_refl pmax)).mp hpmax_p1
        exact hpmax_pr.not_dvd_one h1
      · have hlt2 : 1 + p < pmax := by omega
        have hle2 : pmax ≤ 1 + p := Nat.le_of_dvd (by omega) hpmax_p1
        omega
    have hdvd_ext : pmax ∣ (2 ^ (n.factorization 2) + 1) * ∏ r ∈ R, (1 + r ^ (n.factorization r)) :=
      (hpmax_pr.dvd_mul.mp hpmax_dvd_2n).resolve_right hndvd_S
    exact ⟨pmax, hpmax_S, fun p hp => Finset.le_max' S p hp, hdvd_ext⟩
  -- 3. Quadratic shifted-product lower bound
  have hprod_lb : 2 * q ^ 2 ≤ ∏ p ∈ S.filter (fun p => q ∣ p + 1), (p + 1) := by
    let F := S.filter (fun p => q ∣ p + 1)
    have hge1 : ∀ p ∈ F, 1 ≤ p + 1 := fun _ _ => by omega
    rcases hdisj with ⟨p, hpS, h2q_dvd, h2q2_le⟩ | ⟨p₁, hp1S, p₂, hp2S, hlt, h2q1, h2q2, h4q2⟩
    · have hpF : p ∈ F := Finset.mem_filter.mpr ⟨hpS,
        dvd_trans (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) 2) h2q_dvd⟩
      have hle : p + 1 ≤ ∏ x ∈ F, (x + 1) := by
        rw [← Finset.mul_prod_erase F (fun x => x + 1) hpF]
        exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun x _ => by omega)
      exact le_trans h2q2_le hle
    · have hp1F : p₁ ∈ F := Finset.mem_filter.mpr ⟨hp1S, dvd_of_mul_left_dvd h2q1⟩
      have hp2F : p₂ ∈ F := Finset.mem_filter.mpr ⟨hp2S, dvd_of_mul_left_dvd h2q2⟩
      have hne : p₁ ≠ p₂ := ne_of_lt hlt
      have hsub : ({p₁, p₂} : Finset ℕ) ⊆ F := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hp1F
        · exact (Finset.mem_singleton.mp hx) ▸ hp2F
      have hle_prod : (p₁ + 1) * (p₂ + 1) ≤ ∏ x ∈ F, (x + 1) := by
        have hpair : ∏ x ∈ ({p₁, p₂} : Finset ℕ), (x + 1) = (p₁ + 1) * (p₂ + 1) :=
          Finset.prod_pair hne
        rw [← hpair]
        exact Finset.prod_le_prod_of_subset_of_one_le' hsub (fun x _ _ => by omega)
      have h2q_le1 : 2 * q ≤ p₁ + 1 := Nat.le_of_dvd (by omega) h2q1
      have h8q2 : 2 * q ^ 2 ≤ (p₁ + 1) * (p₂ + 1) := by nlinarith
      exact le_trans h8q2 hle_prod
  exact ⟨⟨h2adic, hv2⟩, hpmax, hprod_lb⟩

end OMA.Proof_Erdos1052_Up82007_H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H2_R2.H1 :=
  OMA.Proof_Erdos1052_Up82007_H1.solution_aux
