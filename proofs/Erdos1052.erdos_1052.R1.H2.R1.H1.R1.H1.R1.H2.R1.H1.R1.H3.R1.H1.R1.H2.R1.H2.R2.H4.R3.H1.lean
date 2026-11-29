import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R3

/-!
Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R3.H1 (k in {401, 347, 359, 367}).
Eliminates all four residue classes via Pocklington primality certificates, binary modular
exponentiation (`powMod`), and squarefree prime-factor chains (`facts`).
Credit: @adammcarter (`kernel_balance_one`, `facts`).
-/



namespace OMA.PockBundle_401_347_359_367

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)

private def powMod (a e m : ℕ) : ℕ :=
  if m = 0 then 0 else go (a % m) e 1
where
  go (base exp acc : ℕ) : ℕ :=
    if exp = 0 then acc
    else
      let acc' := if exp % 2 = 1 then (acc * base) % m else acc
      go ((base * base) % m) (exp / 2) acc'
  termination_by exp

private lemma powMod_go_modEq (m : ℕ) (base exp acc : ℕ) :
    powMod.go m base exp acc ≡ acc * base ^ exp [MOD m] := by
  induction exp using Nat.strong_induction_on generalizing base acc with
  | h e ih =>
    unfold powMod.go
    split_ifs with he0 hodd
    · subst he0
      simp [Nat.ModEq]
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide)
      have h1 := ih (e / 2) hlt ((base * base) % m) ((acc * base) % m)
      have h2 : (acc * base) % m * ((base * base) % m) ^ (e / 2) ≡
          (acc * base) * (base * base) ^ (e / 2) [MOD m] :=
        (Nat.mod_modEq _ _).mul ((Nat.mod_modEq _ _).pow _)
      have h3 : (acc * base) * (base * base) ^ (e / 2) = acc * base ^ e := by
        have hdecomp : e = 2 * (e / 2) + 1 := by omega
        conv_rhs => rw [hdecomp, pow_succ, pow_mul, sq]
        ring
      exact h1.trans (h3 ▸ h2)
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide)
      have h1 := ih (e / 2) hlt ((base * base) % m) acc
      have h2 : acc * ((base * base) % m) ^ (e / 2) ≡ acc * (base * base) ^ (e / 2) [MOD m] :=
        Nat.ModEq.mul_left acc ((Nat.mod_modEq _ _).pow _)
      have h3 : acc * (base * base) ^ (e / 2) = acc * base ^ e := by
        have hdecomp : e = 2 * (e / 2) := by omega
        conv_rhs => rw [hdecomp, pow_mul, sq]
      exact h1.trans (h3 ▸ h2)

private lemma powMod_go_lt (m : ℕ) (hm : 0 < m) (base exp acc : ℕ) (hacc : acc < m) :
    powMod.go m base exp acc < m := by
  induction exp using Nat.strong_induction_on generalizing base acc with
  | h e ih =>
    unfold powMod.go
    split_ifs with he0 hodd
    · exact hacc
    · exact ih (e / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide))
        ((base * base) % m) ((acc * base) % m) (Nat.mod_lt _ hm)
    · exact ih (e / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide))
        ((base * base) % m) acc hacc

private lemma powMod_eq (a e m : ℕ) (hm : 1 < m) :
    powMod a e m = a ^ e % m := by
  have hm0 : m ≠ 0 := by omega
  have hmpos : 0 < m := by omega
  unfold powMod
  rw [if_neg hm0]
  have hlt : powMod.go m (a % m) e 1 < m := powMod_go_lt m hmpos (a % m) e 1 hm
  have hmeq : powMod.go m (a % m) e 1 ≡ a ^ e [MOD m] := by
    have h1 := powMod_go_modEq m (a % m) e 1
    rw [one_mul] at h1
    exact h1.trans ((Nat.mod_modEq a m).pow e)
  rw [← Nat.mod_eq_of_lt hlt]
  exact hmeq

private lemma dvd_two_pow_add_one_of_powMod {d p : ℕ} (hp : 1 < p)
    (h : powMod 2 d p = p - 1) : p ∣ 2 ^ d + 1 := by
  have hmod : 2 ^ d % p = p - 1 := by rwa [← powMod_eq 2 d p hp]
  have h1 : (2 ^ d + 1) % p = 0 := by
    rw [Nat.add_mod, hmod]
    have : p - 1 + 1 % p = p := by rw [Nat.mod_eq_of_lt hp]; omega
    rw [this, Nat.mod_self]
  exact Nat.dvd_of_mod_eq_zero h1

private lemma two_pow_add_one_dvd_of_mod {m d : ℕ} (hmd : m % (2 * d) = d) :
    2 ^ d + 1 ∣ 2 ^ m + 1 := by
  have hm : m = d * (2 * (m / (2 * d)) + 1) := by have hdm := Nat.div_add_mod m (2 * d); linarith
  rw [hm, pow_mul]
  have hodd : Odd (2 * (m / (2 * d)) + 1) := ⟨m / (2 * d), rfl⟩
  simpa using hodd.nat_add_dvd_pow_add_pow (2 ^ d) 1

private lemma setup_facts {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) :
    ∃ (P : Finset ℕ),
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1) := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  rw [ha] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ n.factorization 3 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨S1, S2, S3, _, _, S6, _, _⟩ := facts hP hK E
  refine ⟨(n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)), ?_, ?_, ?_, ?_⟩
  · intro c hc h2 h3 p hp hd; exact S1 c hc h2 (by simp [h3]) p hp hd
  · intro c hc h2 h3 hd; exact S2 c hc h2 (by simp [h3]) hd
  · intro c hc h2 h3 p hp p' hp' h1 h2'; exact S3 c hc h2 (by simp [h3]) p hp p' hp' h1 h2'
  · intro c hc h2 h3 p hp hsq; exact S6 c hc h2 (by simp [h3]) p hp hsq


private def facProd (L : List (ℕ × ℕ)) : ℕ :=
  L.foldr (fun qe acc => qe.1 ^ qe.2 * acc) 1

private lemma dvd_facProd_imp_mem (L : List (ℕ × ℕ)) (hL : ∀ qe ∈ L, qe.1.Prime)
    (r : ℕ) (hr : r.Prime) (hdvd : r ∣ facProd L) :
    ∃ qe ∈ L, qe.1 = r := by
  induction L with
  | nil =>
    simp [facProd] at hdvd
    exact absurd hdvd hr.ne_one
  | cons hd tl ih =>
    simp only [facProd, List.foldr_cons] at hdvd
    rcases hr.dvd_mul.mp hdvd with h1 | h2
    · have hhd : hd.1.Prime := hL hd (List.mem_cons_self ..)
      have hr1 : r ∣ hd.1 := hr.dvd_of_dvd_pow h1
      have heq : hd.1 = r := ((Nat.prime_dvd_prime_iff_eq hr hhd).mp hr1).symm
      exact ⟨hd, List.mem_cons_self .., heq⟩
    · obtain ⟨qe, hmem, heq⟩ := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)) h2
      exact ⟨qe, List.mem_cons_of_mem _ hmem, heq⟩

private lemma prime_of_pocklington (N a : ℕ) (L : List (ℕ × ℕ))
    (hN : 1 < N)
    (hL : ∀ qe ∈ L, qe.1.Prime)
    (hFdvd : facProd L ∣ N - 1)
    (hF2 : N < facProd L * facProd L)
    (ha1 : powMod a (N - 1) N = 1)
    (hag : ∀ qe ∈ L, 1 < powMod a ((N - 1) / qe.1) N ∧
      Nat.gcd (powMod a ((N - 1) / qe.1) N - 1) N = 1) :
    N.Prime := by
  by_contra hnot
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hp2 : p * p ≤ N := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnot
  have hFlt : p < facProd L := by nlinarith
  have : Fact p.Prime := ⟨hp⟩
  set x : ZMod p := (a : ZMod p)
  have hpow1 : a ^ (N - 1) % N = 1 := by rwa [← powMod_eq a (N - 1) N hN]
  have hxpow : x ^ (N - 1) = 1 := by
    have hmod : a ^ (N - 1) % p = 1 := by
      have h1 : (a ^ (N - 1) % N) % p = a ^ (N - 1) % p := Nat.mod_mod_of_dvd _ hpN
      rw [hpow1, Nat.mod_eq_of_lt hp.one_lt] at h1
      exact h1.symm
    have hcast : ((a ^ (N - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff', hmod, Nat.mod_eq_of_lt hp.one_lt]
    simpa [x] using hcast
  have hN1pos : 0 < N - 1 := Nat.sub_pos_of_lt hN
  have hxne : x ≠ 0 := by
    intro hx0
    rw [hx0, zero_pow hN1pos.ne'] at hxpow
    exact zero_ne_one hxpow
  set d := orderOf x
  have hdpos : 0 < d := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨N - 1, hN1pos, hxpow⟩)
  have hdN1 : d ∣ N - 1 := orderOf_dvd_of_pow_eq_one hxpow
  have hdp1 : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hxne)
  have hFd : facProd L ∣ d := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro q k hq hqk
    by_cases hk0 : k = 0
    · simp [hk0]
    · have hqF : q ∣ facProd L := (dvd_pow_self q hk0).trans hqk
      obtain ⟨qe, hqemem, hqeq⟩ := dvd_facProd_imp_mem L hL q hq hqF
      have hqN1 : q ^ k ∣ N - 1 := hqk.trans hFdvd
      have hk_le : k ≤ (N - 1).factorization q :=
        (hq.pow_dvd_iff_le_factorization hN1pos.ne').mp hqN1
      suffices hle_d : (N - 1).factorization q ≤ d.factorization q by
        exact (hq.pow_dvd_iff_le_factorization hdpos.ne').mpr (hk_le.trans hle_d)
      by_contra hlt_d
      push Not at hlt_d
      have hd_dvd_div : d ∣ (N - 1) / q := by
        have hq_dvd_N1 : q ∣ N - 1 := hqF.trans hFdvd
        have hdiv0 : (N - 1) / q ≠ 0 :=
          (Nat.div_pos (Nat.le_of_dvd hN1pos hq_dvd_N1) hq.pos).ne'
        rw [← Nat.factorization_le_iff_dvd hdpos.ne' hdiv0]
        intro r
        have hfac_div : ((N - 1) / q).factorization r =
            (N - 1).factorization r - q.factorization r := by
          rw [Nat.factorization_div hq_dvd_N1]
          rfl
        rw [hfac_div]
        have hd_le_N1 : d.factorization r ≤ (N - 1).factorization r :=
          ((Nat.factorization_le_iff_dvd hdpos.ne' hN1pos.ne').mpr hdN1) r
        by_cases hrq : r = q
        · subst hrq
          rw [hq.factorization_self]
          omega
        · rw [hq.factorization, Finsupp.single_eq_of_ne hrq]
          omega
      have hxdiv : x ^ ((N - 1) / q) = 1 := by
        obtain ⟨t, ht⟩ := hd_dvd_div
        rw [ht, pow_mul, pow_orderOf_eq_one, one_pow]
      set r := powMod a ((N - 1) / q) N
      have hr_eq : r = a ^ ((N - 1) / q) % N := powMod_eq a ((N - 1) / q) N hN
      have hrg : 1 < r ∧ Nat.gcd (r - 1) N = 1 := by
        have := hag qe hqemem
        rwa [hqeq] at this
      have hr_mod_p : r ≡ 1 [MOD p] := by
        have h1 : r % p = a ^ ((N - 1) / q) % p := by
          rw [hr_eq]
          exact Nat.mod_mod_of_dvd _ hpN
        have h2 : ((a ^ ((N - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
          simpa [x] using hxdiv
        have h3 : a ^ ((N - 1) / q) % p = 1 % p := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h2
        exact h1.trans h3
      have hp_dvd_r1 : p ∣ r - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hr_mod_p.symm
      have hp_dvd_gcd : p ∣ Nat.gcd (r - 1) N := Nat.dvd_gcd hp_dvd_r1 hpN
      rw [hrg.2] at hp_dvd_gcd
      exact hp.ne_one (Nat.dvd_one.mp hp_dvd_gcd)
  have hFle : facProd L ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (hFd.trans hdp1)
  omega

private def p_50695961 : ℕ := 50695961
private def facs_50695961 : List (ℕ × ℕ) := [(2, 3), (5, 1), (7, 1), (331, 1)]
private lemma prime_50695961 : Nat.Prime p_50695961 := by
  refine prime_of_pocklington p_50695961 6 facs_50695961 (by norm_num [p_50695961]) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_50695961, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_50695961, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private def p_16913794860353 : ℕ := 16913794860353
private def facs_16913794860353 : List (ℕ × ℕ) := [(2, 6), (13, 1), (401, 1), (50695961, 1)]
private lemma prime_16913794860353 : Nat.Prime p_16913794860353 := by
  refine prime_of_pocklington p_16913794860353 3 facs_16913794860353 (by norm_num [p_16913794860353]) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_16913794860353, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_50695961
  · intro qe h
    simp only [facs_16913794860353, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private def p_640667 : ℕ := 640667
private def facs_640667 : List (ℕ × ℕ) := [(2, 1), (13, 1), (41, 1)]
private lemma prime_640667 : Nat.Prime p_640667 := by
  refine prime_of_pocklington p_640667 2 facs_640667 (by norm_num [p_640667]) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_640667, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_640667, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

private def p_8956757 : ℕ := 8956757
private def facs_8956757 : List (ℕ × ℕ) := [(2, 2), (17, 1), (107, 1)]
private lemma prime_8956757 : Nat.Prime p_8956757 := by
  refine prime_of_pocklington p_8956757 2 facs_8956757 (by norm_num [p_8956757]) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_8956757, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_8956757, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

private def p_214962169 : ℕ := 214962169
private def facs_214962169 : List (ℕ × ℕ) := [(2, 3), (3, 1), (8956757, 1)]
private lemma prime_214962169 : Nat.Prime p_214962169 := by
  refine prime_of_pocklington p_214962169 13 facs_214962169 (by norm_num [p_214962169]) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_214962169, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_8956757
  · intro qe h
    simp only [facs_214962169, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

private def p_260104224491 : ℕ := 260104224491
private def facs_260104224491 : List (ℕ × ℕ) := [(2, 1), (5, 1), (11, 2), (214962169, 1)]
private lemma prime_260104224491 : Nat.Prime p_260104224491 := by
  refine prime_of_pocklington p_260104224491 2 facs_260104224491 (by norm_num [p_260104224491]) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_260104224491, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_214962169
  · intro qe h
    simp only [facs_260104224491, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private def p_826484815160392955864414742678250969029857 : ℕ := 826484815160392955864414742678250969029857
private def facs_826484815160392955864414742678250969029857 : List (ℕ × ℕ) := [(2, 5), (13, 1), (347, 1), (640667, 1), (260104224491, 1)]
private lemma prime_826484815160392955864414742678250969029857 : Nat.Prime p_826484815160392955864414742678250969029857 := by
  refine prime_of_pocklington p_826484815160392955864414742678250969029857 3 facs_826484815160392955864414742678250969029857 (by norm_num [p_826484815160392955864414742678250969029857]) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_826484815160392955864414742678250969029857, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_640667
    · exact prime_260104224491
  · intro qe h
    simp only [facs_826484815160392955864414742678250969029857, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private def p_5316192419977633 : ℕ := 5316192419977633
private def facs_5316192419977633 : List (ℕ × ℕ) := [(2, 5), (3, 1), (41, 1), (347, 1), (709, 1)]
private lemma prime_5316192419977633 : Nat.Prime p_5316192419977633 := by
  refine prime_of_pocklington p_5316192419977633 5 facs_5316192419977633 (by norm_num [p_5316192419977633]) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_5316192419977633, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_5316192419977633, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private def p_556867 : ℕ := 556867
private def facs_556867 : List (ℕ × ℕ) := [(2, 1), (3, 2), (30937, 1)]
private lemma prime_556867 : Nat.Prime p_556867 := by
  refine prime_of_pocklington p_556867 3 facs_556867 (by norm_num [p_556867]) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_556867, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_556867, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

private def p_167383082861 : ℕ := 167383082861
private def facs_167383082861 : List (ℕ × ℕ) := [(2, 2), (5, 1), (7, 1), (19, 1), (113, 1), (556867, 1)]
private lemma prime_167383082861 : Nat.Prime p_167383082861 := by
  refine prime_of_pocklington p_167383082861 2 facs_167383082861 (by norm_num [p_167383082861]) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_167383082861, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_556867
  · intro qe h
    simp only [facs_167383082861, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private def p_2008596994333 : ℕ := 2008596994333
private def facs_2008596994333 : List (ℕ × ℕ) := [(2, 2), (3, 1), (167383082861, 1)]
private lemma prime_2008596994333 : Nat.Prime p_2008596994333 := by
  refine prime_of_pocklington p_2008596994333 2 facs_2008596994333 (by norm_num [p_2008596994333]) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_2008596994333, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_167383082861
  · intro qe h
    simp only [facs_2008596994333, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

private def p_137294835511840148801 : ℕ := 137294835511840148801
private def facs_137294835511840148801 : List (ℕ × ℕ) := [(2, 6), (5, 2), (7, 1), (17, 1), (359, 1), (2008596994333, 1)]
private lemma prime_137294835511840148801 : Nat.Prime p_137294835511840148801 := by
  refine prime_of_pocklington p_137294835511840148801 3 facs_137294835511840148801 (by norm_num [p_137294835511840148801]) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_137294835511840148801, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2008596994333
  · intro qe h
    simp only [facs_137294835511840148801, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private def p_269259496138438753 : ℕ := 269259496138438753
private def facs_269259496138438753 : List (ℕ × ℕ) := [(2, 5), (3, 1), (47, 1), (367, 1), (76961, 1)]
private lemma prime_269259496138438753 : Nat.Prime p_269259496138438753 := by
  refine prime_of_pocklington p_269259496138438753 11 facs_269259496138438753 (by norm_num [p_269259496138438753]) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_269259496138438753, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_269259496138438753, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem refute_401 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hmod : padicValNat 2 n % 6416 = 3208) : False := by
  obtain ⟨P, S1, S2, S3, S6⟩ := setup_facts h hiff
  have hd : 2 ^ 3208 + 1 ∣ 2 ^ padicValNat 2 n + 1 := two_pow_add_one_dvd_of_mod hmod
  have h_16913794860353 : 16913794860353 ∈ P := S2 16913794860353 prime_16913794860353 (by norm_num) (by norm_num)
    ((dvd_two_pow_add_one_of_powMod (by norm_num) (by decide +kernel)).trans hd)
  exact S6 7 (by norm_num) (by decide) (by decide) 16913794860353 h_16913794860353 (by norm_num)

private theorem refute_347 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hmod : padicValNat 2 n % 5552 = 2776) : False := by
  obtain ⟨P, S1, S2, S3, S6⟩ := setup_facts h hiff
  have hd : 2 ^ 2776 + 1 ∣ 2 ^ padicValNat 2 n + 1 := two_pow_add_one_dvd_of_mod hmod
  have h_826484815160392955864414742678250969029857 : 826484815160392955864414742678250969029857 ∈ P := S2 826484815160392955864414742678250969029857 prime_826484815160392955864414742678250969029857 (by norm_num) (by norm_num)
    ((dvd_two_pow_add_one_of_powMod (by norm_num) (by decide +kernel)).trans hd)
  have h_55201 : 55201 ∈ P := S1 55201 (by norm_num) (by decide) (by decide) 826484815160392955864414742678250969029857 h_826484815160392955864414742678250969029857 (by norm_num)
  have h_5316192419977633 : 5316192419977633 ∈ P := S2 5316192419977633 prime_5316192419977633 (by norm_num) (by norm_num)
    ((dvd_two_pow_add_one_of_powMod (by norm_num) (by decide +kernel)).trans hd)
  have h_13 : 13 ∈ P := S1 13 (by norm_num) (by decide) (by decide) 5316192419977633 h_5316192419977633 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by decide) (by decide) 55201 h_55201 13 h_13 (by decide) (by decide)) (by decide)

private theorem refute_359 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hmod : padicValNat 2 n % 5744 = 2872) : False := by
  obtain ⟨P, S1, S2, S3, S6⟩ := setup_facts h hiff
  have hd : 2 ^ 2872 + 1 ∣ 2 ^ padicValNat 2 n + 1 := two_pow_add_one_dvd_of_mod hmod
  have h_137294835511840148801 : 137294835511840148801 ∈ P := S2 137294835511840148801 prime_137294835511840148801 (by norm_num) (by norm_num)
    ((dvd_two_pow_add_one_of_powMod (by norm_num) (by decide +kernel)).trans hd)
  have h_257 : 257 ∈ P := S2 257 (by norm_num) (by decide) (by decide)
    ((dvd_two_pow_add_one_of_powMod (by decide) (by decide +kernel)).trans hd)
  have h_43 : 43 ∈ P := S1 43 (by norm_num) (by decide) (by decide) 257 h_257 (by decide)
  exact absurd (S3 11 (by norm_num) (by decide) (by decide) 137294835511840148801 h_137294835511840148801 43 h_43 (by norm_num) (by decide)) (by norm_num)

private theorem refute_367 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hmod : padicValNat 2 n % 5872 = 2936) : False := by
  obtain ⟨P, S1, S2, S3, S6⟩ := setup_facts h hiff
  have hd : 2 ^ 2936 + 1 ∣ 2 ^ padicValNat 2 n + 1 := two_pow_add_one_dvd_of_mod hmod
  have h_269259496138438753 : 269259496138438753 ∈ P := S2 269259496138438753 prime_269259496138438753 (by norm_num) (by norm_num)
    ((dvd_two_pow_add_one_of_powMod (by norm_num) (by decide +kernel)).trans hd)
  exact S6 13 (by norm_num) (by decide) (by decide) 269259496138438753 h_269259496138438753 (by norm_num)

end OMA.PockBundle_401_347_359_367

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R3.H1 := by
  refine ⟨0, fun n h hiff hk => ?_⟩
  obtain ⟨k, hkmem, hmod⟩ := hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hkmem
  rcases hkmem with rfl | rfl | rfl | rfl
  · exact False.elim (OMA.PockBundle_401_347_359_367.refute_401 h hiff (by simpa using hmod))
  · exact False.elim (OMA.PockBundle_401_347_359_367.refute_347 h hiff (by simpa using hmod))
  · exact False.elim (OMA.PockBundle_401_347_359_367.refute_359 h hiff (by simpa using hmod))
  · exact False.elim (OMA.PockBundle_401_347_359_367.refute_367 h hiff (by simpa using hmod))
