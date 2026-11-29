import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R3

/-!
Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R3.H2 (k in {373, 271, 307, 337}).
Eliminates all four residue classes via Pocklington primality certificates, binary modular
exponentiation (`powMod`), and squarefree prime-factor chains (`facts`).
Credit: @adammcarter (`kernel_balance_one`, `facts`).
-/



namespace OMA.PockBundle_373_271_307_337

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

private def p_49502879 : ℕ := 49502879
private def facs_49502879 : List (ℕ × ℕ) := [(2, 1), (17, 1), (223, 1)]
private lemma prime_49502879 : Nat.Prime p_49502879 := by
  refine prime_of_pocklington p_49502879 23 facs_49502879 (by norm_num [p_49502879]) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_49502879, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_49502879, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

private def p_194579040647273078183873 : ℕ := 194579040647273078183873
private def facs_194579040647273078183873 : List (ℕ × ℕ) := [(2, 6), (31, 1), (373, 1), (49502879, 1)]
private lemma prime_194579040647273078183873 : Nat.Prime p_194579040647273078183873 := by
  refine prime_of_pocklington p_194579040647273078183873 3 facs_194579040647273078183873 (by norm_num [p_194579040647273078183873]) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_194579040647273078183873, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_49502879
  · intro qe h
    simp only [facs_194579040647273078183873, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private def p_483727 : ℕ := 483727
private def facs_483727 : List (ℕ × ℕ) := [(2, 1), (3, 1), (80621, 1)]
private lemma prime_483727 : Nat.Prime p_483727 := by
  refine prime_of_pocklington p_483727 3 facs_483727 (by norm_num [p_483727]) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_483727, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_483727, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

private def p_32429840107878846363979 : ℕ := 32429840107878846363979
private def facs_32429840107878846363979 : List (ℕ × ℕ) := [(2, 1), (3, 2), (13, 1), (23, 1), (131, 1), (337, 1), (483727, 1)]
private lemma prime_32429840107878846363979 : Nat.Prime p_32429840107878846363979 := by
  refine prime_of_pocklington p_32429840107878846363979 3 facs_32429840107878846363979 (by norm_num [p_32429840107878846363979]) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_32429840107878846363979, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_483727
  · intro qe h
    simp only [facs_32429840107878846363979, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private def p_24403009 : ℕ := 24403009
private def facs_24403009 : List (ℕ × ℕ) := [(2, 6), (3, 1), (7, 1), (67, 1)]
private lemma prime_24403009 : Nat.Prime p_24403009 := by
  refine prime_of_pocklington p_24403009 39 facs_24403009 (by norm_num [p_24403009]) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_24403009, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_24403009, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private def p_2440301 : ℕ := 2440301
private def facs_2440301 : List (ℕ × ℕ) := [(2, 2), (5, 2), (23, 1)]
private lemma prime_2440301 : Nat.Prime p_2440301 := by
  refine prime_of_pocklington p_2440301 3 facs_2440301 (by norm_num [p_2440301]) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_2440301, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_2440301, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

private def p_406717 : ℕ := 406717
private def facs_406717 : List (ℕ × ℕ) := [(2, 2), (3, 1), (33893, 1)]
private lemma prime_406717 : Nat.Prime p_406717 := by
  refine prime_of_pocklington p_406717 6 facs_406717 (by norm_num [p_406717]) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_406717, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_406717, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

private def p_95096321 : ℕ := 95096321
private def facs_95096321 : List (ℕ × ℕ) := [(2, 9), (5, 1), (11, 2)]
private lemma prime_95096321 : Nat.Prime p_95096321 := by
  refine prime_of_pocklington p_95096321 3 facs_95096321 (by norm_num [p_95096321]) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_95096321, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_95096321, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

private def p_2289009015169 : ℕ := 2289009015169
private def facs_2289009015169 : List (ℕ × ℕ) := [(2, 7), (3, 1), (307, 1), (1117, 1)]
private lemma prime_2289009015169 : Nat.Prime p_2289009015169 := by
  refine prime_of_pocklington p_2289009015169 13 facs_2289009015169 (by norm_num [p_2289009015169]) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_2289009015169, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_2289009015169, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private def p_1146421 : ℕ := 1146421
private def facs_1146421 : List (ℕ × ℕ) := [(2, 2), (3, 3), (5, 1), (11, 1)]
private lemma prime_1146421 : Nat.Prime p_1146421 := by
  refine prime_of_pocklington p_1146421 6 facs_1146421 (by norm_num [p_1146421]) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_1146421, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_1146421, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private def p_59741803560483780592286849 : ℕ := 59741803560483780592286849
private def facs_59741803560483780592286849 : List (ℕ × ℕ) := [(2, 7), (11, 1), (67, 1), (337, 1), (17989, 1), (1146421, 1)]
private lemma prime_59741803560483780592286849 : Nat.Prime p_59741803560483780592286849 := by
  refine prime_of_pocklington p_59741803560483780592286849 3 facs_59741803560483780592286849 (by norm_num [p_59741803560483780592286849]) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_59741803560483780592286849, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1146421
  · intro qe h
    simp only [facs_59741803560483780592286849, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem refute_373 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hmod : padicValNat 2 n % 5968 = 2984) : False := by
  obtain ⟨P, S1, S2, S3, S6⟩ := setup_facts h hiff
  have hd : 2 ^ 2984 + 1 ∣ 2 ^ padicValNat 2 n + 1 := two_pow_add_one_dvd_of_mod hmod
  have h_23873 : 23873 ∈ P := S2 23873 (by norm_num) (by decide) (by decide)
    ((dvd_two_pow_add_one_of_powMod (by decide) (by decide +kernel)).trans hd)
  have h_173 : 173 ∈ P := S1 173 (by norm_num) (by decide) (by decide) 23873 h_23873 (by decide)
  have h_29 : 29 ∈ P := S1 29 (by norm_num) (by decide) (by decide) 173 h_173 (by decide)
  have h_194579040647273078183873 : 194579040647273078183873 ∈ P := S2 194579040647273078183873 prime_194579040647273078183873 (by norm_num) (by norm_num)
    ((dvd_two_pow_add_one_of_powMod (by norm_num) (by decide +kernel)).trans hd)
  have h_32429840107878846363979 : 32429840107878846363979 ∈ P := S1 32429840107878846363979 prime_32429840107878846363979 (by norm_num) (by norm_num) 194579040647273078183873 h_194579040647273078183873 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by decide) (by decide) 29 h_29 32429840107878846363979 h_32429840107878846363979 (by decide) (by norm_num)) (by norm_num)

private theorem refute_271 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hmod : padicValNat 2 n % 4336 = 2168) : False := by
  obtain ⟨P, S1, S2, S3, S6⟩ := setup_facts h hiff
  have hd : 2 ^ 2168 + 1 ∣ 2 ^ padicValNat 2 n + 1 := two_pow_add_one_dvd_of_mod hmod
  have h_24403009 : 24403009 ∈ P := S2 24403009 prime_24403009 (by decide) (by decide)
    ((dvd_two_pow_add_one_of_powMod (by decide) (by decide +kernel)).trans hd)
  have h_2440301 : 2440301 ∈ P := S1 2440301 prime_2440301 (by decide) (by decide) 24403009 h_24403009 (by decide)
  have h_406717 : 406717 ∈ P := S1 406717 prime_406717 (by decide) (by decide) 2440301 h_2440301 (by decide)
  have h_15643 : 15643 ∈ P := S1 15643 (by norm_num) (by decide) (by decide) 406717 h_406717 (by decide)
  have h_3911 : 3911 ∈ P := S1 3911 (by norm_num) (by decide) (by decide) 15643 h_15643 (by decide)
  have h_163 : 163 ∈ P := S1 163 (by norm_num) (by decide) (by decide) 3911 h_3911 (by decide)
  have h_41 : 41 ∈ P := S1 41 (by norm_num) (by decide) (by decide) 163 h_163 (by decide)
  have h_13 : 13 ∈ P := S1 13 (by norm_num) (by decide) (by decide) 406717 h_406717 (by decide)
  exact absurd (S3 7 (by norm_num) (by decide) (by decide) 41 h_41 13 h_13 (by decide) (by decide)) (by decide)

private theorem refute_307 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hmod : padicValNat 2 n % 4912 = 2456) : False := by
  obtain ⟨P, S1, S2, S3, S6⟩ := setup_facts h hiff
  have hd : 2 ^ 2456 + 1 ∣ 2 ^ padicValNat 2 n + 1 := two_pow_add_one_dvd_of_mod hmod
  have h_95096321 : 95096321 ∈ P := S2 95096321 prime_95096321 (by decide) (by decide)
    ((dvd_two_pow_add_one_of_powMod (by decide) (by decide +kernel)).trans hd)
  have h_89 : 89 ∈ P := S1 89 (by norm_num) (by decide) (by decide) 95096321 h_95096321 (by decide)
  have h_2289009015169 : 2289009015169 ∈ P := S2 2289009015169 prime_2289009015169 (by norm_num) (by norm_num)
    ((dvd_two_pow_add_one_of_powMod (by norm_num) (by decide +kernel)).trans hd)
  exact absurd (S3 5 (by norm_num) (by decide) (by decide) 89 h_89 2289009015169 h_2289009015169 (by decide) (by norm_num)) (by norm_num)

private theorem refute_337 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hmod : padicValNat 2 n % 5392 = 2696) : False := by
  obtain ⟨P, S1, S2, S3, S6⟩ := setup_facts h hiff
  have hd : 2 ^ 2696 + 1 ∣ 2 ^ padicValNat 2 n + 1 := two_pow_add_one_dvd_of_mod hmod
  have h_59741803560483780592286849 : 59741803560483780592286849 ∈ P := S2 59741803560483780592286849 prime_59741803560483780592286849 (by norm_num) (by norm_num)
    ((dvd_two_pow_add_one_of_powMod (by norm_num) (by decide +kernel)).trans hd)
  exact S6 5 (by norm_num) (by decide) (by decide) 59741803560483780592286849 h_59741803560483780592286849 (by norm_num)

end OMA.PockBundle_373_271_307_337

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R3.H2 := by
  refine ⟨0, fun n h hiff hk => ?_⟩
  obtain ⟨k, hkmem, hmod⟩ := hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hkmem
  rcases hkmem with rfl | rfl | rfl | rfl
  · exact False.elim (OMA.PockBundle_373_271_307_337.refute_373 h hiff (by simpa using hmod))
  · exact False.elim (OMA.PockBundle_373_271_307_337.refute_271 h hiff (by simpa using hmod))
  · exact False.elim (OMA.PockBundle_373_271_307_337.refute_307 h hiff (by simpa using hmod))
  · exact False.elim (OMA.PockBundle_373_271_307_337.refute_337 h hiff (by simpa using hmod))
