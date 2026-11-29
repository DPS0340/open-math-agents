import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3_H3_R1

/-!
Proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R3.H3.R1.H2`:
Unconditional unitary-perfect structural invariants from `∏_{p ∈ n.primeFactors} (1 + p^v_p) = 2 * n`:
1. 2-adic valuation balance `∑_{p ∈ n.primeFactors.erase 2} v_2(1 + p^v_p) = v_2(n) + 1`.
2. Parity-1 valuation law `(Even v_p ∨ p % 4 = 1) → v_2(1 + p^v_p) = 1`.
3. `S ⊆ n.primeFactors.erase 2` and `n.factorization p = 1` on `(n.primeFactors.erase 2) \ S`.
4. 3-adic `mod 3` class budget `|{p ∈ n.primeFactors | p % 3 = 2 ∧ Odd v_p}| ≤ v_3(n)`.
-/

namespace OMA.Proof_Erdos1052_Up81245_H2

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
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3_H3_R1.H2 := by
  intro n hn S hS
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := (unitary_perfect_prod_eq hn).2
  have h2dvd := unitary_perfect_even hn
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have ha_pos : 1 ≤ n.factorization 2 := Nat.prime_two.factorization_pos_of_dvd hn0 h2dvd
  have hne_all : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by omega
  -- 1. 2-adic valuation balance
  have hbal2 : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      padicValNat 2 n + 1 := by
    have hfac := congrArg (fun x : ℕ => x.factorization 2) hprod
    rw [← Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem] at hfac
    have hprod_ne : (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p _ => (Nat.add_pos_left Nat.one_pos _).ne'
    have h2ne : (2 : ℕ) ≠ 0 := by decide
    have h12ne : 1 + 2 ^ n.factorization 2 ≠ 0 := (Nat.add_pos_left Nat.one_pos _).ne'
    rw [Nat.factorization_mul h12ne hprod_ne, Finsupp.add_apply,
      Nat.factorization_prod (fun p _ => (Nat.add_pos_left Nat.one_pos _).ne'), Finsupp.finset_sum_apply,
      Nat.factorization_mul h2ne hn0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two] at hfac
    have h2odd : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
      intro h2
      have h2p : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
      exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_left h2p).mp h2)
    rw [Nat.factorization_eq_zero_of_not_dvd h2odd, zero_add,
      Nat.factorization_def n Nat.prime_two] at hfac
    omega
  -- 2. Parity-1 valuation law
  have hpar1 : ∀ p ∈ n.primeFactors.erase 2, (Even (n.factorization p) ∨ p % 4 = 1) →
      (1 + p ^ n.factorization p).factorization 2 = 1 := by
    intro p hp hor
    have hp_ne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
    have hpow4 : p ^ n.factorization p % 4 = 1 := by
      rcases hor with ⟨k, hk⟩ | hp4
      · have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp_pr.odd_of_ne_two hp_ne2)
        have hsq4 : p ^ 2 % 4 = 1 := by
          have : p % 4 = 1 ∨ p % 4 = 3 := by omega
          rcases this with h | h <;> rw [pow_two, Nat.mul_mod, h]
        rw [hk, show k + k = 2 * k by omega, pow_mul, Nat.pow_mod, hsq4, one_pow]
        norm_num
      · rw [Nat.pow_mod, hp4, one_pow]
        norm_num
    have hmod4 : (1 + p ^ n.factorization p) % 4 = 2 := by
      rw [Nat.add_mod, hpow4]
    have h2d : 2 ∣ 1 + p ^ n.factorization p := Nat.dvd_of_mod_eq_zero (by omega)
    have h4nd : ¬ 4 ∣ 1 + p ^ n.factorization p := fun h => by
      have := Nat.mod_eq_zero_of_dvd h; omega
    have hge1 : 1 ≤ (1 + p ^ n.factorization p).factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2d
    have hlt2 : ¬ 2 ≤ (1 + p ^ n.factorization p).factorization 2 := fun h =>
      h4nd ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr h)
    omega
  -- 3. S ⊆ n.primeFactors.erase 2
  have hSsub : S ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨hp_pr, hp2, hp_sq⟩ := (hS p).mp hp
    exact Finset.mem_erase.mpr ⟨hp2,
      Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_trans (dvd_pow_self p (by decide)) hp_sq, hn0⟩⟩
  -- 4. Simple primes outside S
  have hsimp : ∀ p ∈ (n.primeFactors.erase 2) \ S, n.factorization p = 1 := by
    intro p hp
    rcases Finset.mem_sdiff.mp hp with ⟨hp_er, hp_notS⟩
    rcases Finset.mem_erase.mp hp_er with ⟨hp2, hp_pf⟩
    have hp_pr := Nat.prime_of_mem_primeFactors hp_pf
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp_pf
    have hge1 : 1 ≤ n.factorization p := hp_pr.factorization_pos_of_dvd hn0 hp_dvd
    have hlt2 : ¬ 2 ≤ n.factorization p := fun h =>
      hp_notS ((hS p).mpr ⟨hp_pr, hp2, (hp_pr.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  -- 5. 3-adic mod 3 budget
  have hmod3 : (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤
      n.factorization 3 := by
    have hfac3 := congrArg (fun x : ℕ => x.factorization 3) hprod
    have h2ne : (2 : ℕ) ≠ 0 := by decide
    rw [Nat.factorization_prod hne_all, Finsupp.finset_sum_apply,
      Nat.factorization_mul h2ne hn0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), zero_add] at hfac3
    rw [← hfac3]
    let F := n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
    calc F.card = ∑ _p ∈ F, 1 := by simp
      _ ≤ ∑ p ∈ F, (1 + p ^ n.factorization p).factorization 3 := by
          apply Finset.sum_le_sum; intro p hp
          rcases Finset.mem_filter.mp hp with ⟨_, hp3, hodd⟩
          have h3_p1 : 3 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
          have hp1_pow : p + 1 ∣ p ^ n.factorization p + 1 := by
            simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow p 1
          have h3_dvd : 3 ∣ 1 + p ^ n.factorization p := by
            rw [add_comm]; exact dvd_trans h3_p1 hp1_pow
          exact (Nat.prime_three.dvd_iff_one_le_factorization (by omega)).mp h3_dvd
      _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 3 :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  exact ⟨hbal2, hpar1, hSsub, hsimp, hmod3⟩

end OMA.Proof_Erdos1052_Up81245_H2

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3_H3_R1.H2 :=
  OMA.Proof_Erdos1052_Up81245_H2.solution_aux
