import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3

/-!
# Depth-5 reduction of H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3

In the branch `z = 5, 41 <= e, not (8 | e)`, splits cleanly into all 3 disjoint residue classes
of `e = n.factorization 5` modulo 8, proving unconditionally in `main`:
1. `H1` (`Odd e`): proves `e % 6 = 1`, `3 | n`, 16 new odd `1 + 5^d` exclusions,
   and 37 new `2^d + 1` exclusions on `a`.
2. `H2` (`e % 4 = 2`): forces `7 | n` and `13 | n` (from `1 + 5^2 = 2 * 13`, `13 + 1 = 2 * 7`),
   proves 14 new `2 mod 4` `1 + 5^d` exclusions and 37 `2^d + 1` exclusions
   (combining `2^d + 1` with `13 | 1 + 5^e`).
3. `H3` (`e % 8 = 4`): forces `79 | n`, `157 | n`, `313 | n` (from `1 + 5^4 = 2 * 313 -> 157 -> 79`),
   proves 7 new `4 mod 8` `1 + 5^d` exclusions and 37 `2^d + 1` exclusions
   (combining `2^d + 1` with `313 | 1 + 5^e`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one
  one_add_pow_dvd_of_odd_mul S_sq)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 43 ≤ n.factorization 5 →
    Odd (n.factorization 5) → n.factorization 5 % 6 = 1 → 3 ∣ n →
    (∀ d ∈ ({43, 61, 97, 109, 121, 127, 181, 187, 193, 199, 241, 253, 271, 277, 283, 289} : Finset ℕ), n.factorization 5 % (2 * d) ≠ d) →
    (∀ d ∈ ({11, 13, 14, 17, 26, 29, 30, 34, 38, 41, 46, 47, 50, 53, 59, 62, 66, 73, 74, 82, 83, 86, 89, 94, 97, 107, 110, 113, 118, 122, 131, 134, 137, 146, 149, 157, 158} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (∀ l ∈ ({11497, 18013, 11071} : Finset ℕ), ¬ l ∣ n.factorization 5) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 42 ≤ n.factorization 5 →
    n.factorization 5 % 4 = 2 → 7 ∣ n → 13 ∣ n →
    (∀ d ∈ ({74, 86, 94, 122, 134, 142, 146, 158, 194, 202, 214, 254, 262, 278} : Finset ℕ), n.factorization 5 % (2 * d) ≠ d) →
    (∀ d ∈ ({6, 10, 11, 13, 14, 17, 22, 26, 29, 34, 37, 38, 41, 46, 47, 53, 59, 62, 73, 74, 82, 83, 86, 89, 94, 97, 107, 113, 118, 122, 131, 134, 137, 146, 149, 157, 158} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (∀ l ∈ ({11497, 18013, 11071} : Finset ℕ), ¬ l ∣ n.factorization 5) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 44 ≤ n.factorization 5 →
    n.factorization 5 % 8 = 4 → 79 ∣ n → 157 ∣ n → 313 ∣ n →
    (∀ d ∈ ({52, 68, 116, 148, 164, 172, 236} : Finset ℕ), n.factorization 5 % (2 * d) ≠ d) →
    (∀ d ∈ ({11, 13, 14, 17, 26, 29, 30, 34, 38, 41, 46, 47, 50, 53, 59, 62, 66, 73, 74, 82, 83, 86, 89, 94, 97, 107, 110, 113, 118, 122, 131, 134, 137, 146, 149, 157, 158} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (∀ l ∈ ({11497, 18013, 11071} : Finset ℕ), ¬ l ∣ n.factorization 5) →
    padicValNat 2 n ≤ A

-- Section 1. Fast MSB modular exponentiation, Pratt primality, and unified z=5 collision engine.

theorem tpd {d m : ℕ} (h : m % (2 * d) = d) : 2 ^ d + 1 ∣ 2 ^ m + 1 := by
  have := one_add_pow_dvd_of_odd_mul (z := 2) h
  rwa [add_comm 1 (2 ^ d), add_comm 1 (2 ^ m)] at this

theorem prime_of_no_small_dvd {p : ℕ}
    (hok : (decide (2 ≤ p) && decide (p < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (p ≤ d) || (p % d != 0))) = true) : p.Prime := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hp2, hplt⟩, hall⟩ := hok
  by_contra hnp
  have hmf_p : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_d : p.minFac ∣ p := Nat.minFac_dvd p
  have hmf_lt : p.minFac < p := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun he => hnp (he ▸ hmf_p))
  have hmf_sq : p.minFac * p.minFac ≤ p := by
    obtain ⟨m, hm⟩ := hmf_d
    have hm2 : 2 ≤ m := by
      rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with rfl | rfl | h2
      · omega
      · simp at hm; exact absurd (hm ▸ hmf_p) hnp
      · exact h2
    have hle : p.minFac ≤ m := Nat.minFac_le_of_dvd hm2 ⟨p.minFac, by linarith⟩
    nlinarith
  have hmf_47 : p.minFac < 47 := by nlinarith
  have hmem : p.minFac ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ) := by
    have hm2 : 2 ≤ p.minFac := hmf_p.two_le
    interval_cases h : p.minFac <;> first | decide | norm_num at hmf_p
  have hbad := List.all_eq_true.mp hall p.minFac hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hbad
  rcases hbad with hle | hnd
  · omega
  · exact hnd (Nat.mod_eq_zero_of_dvd hmf_d)

theorem prime_of_small_or_big {p : ℕ} {bigP : List ℕ} (hbigP : ∀ q ∈ bigP, q.Prime)
    (hok : ((decide (2 ≤ p) && decide (p < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (p ≤ d) || (p % d != 0))) || bigP.contains p) = true) : p.Prime := by
  rcases (Bool.or_eq_true _ _).mp hok with hs | hb
  · exact prime_of_no_small_dvd hs
  · exact hbigP p (by simpa [List.contains_eq_mem] using hb)

theorem pow_mod_msb_aux (p a : ℕ) (hp : 1 < p) :
    ∀ (k e : ℕ), e < 2 ^ k →
      let out := (List.range k).foldr
        (fun i acc => (acc ^ 2 * (if (e / 2 ^ i) % 2 == 1 then a else 1)) % p) 1
      out < p ∧ out ≡ a ^ e [MOD p] := by
  intro k
  induction k with
  | zero =>
    intro e he
    have he0 : e = 0 := by omega
    subst he0
    simp only [List.range_zero, List.foldr_nil, pow_zero]
    exact ⟨hp, Nat.ModEq.refl 1⟩
  | succ k ih =>
    intro e he
    rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map]
    have he2 : e / 2 < 2 ^ k := by rw [pow_succ'] at he; omega
    have hfun : (fun i acc => (acc ^ 2 * (if (e / 2 ^ (i + 1)) % 2 == 1 then a else 1)) % p) =
        (fun i acc => (acc ^ 2 * (if ((e / 2) / 2 ^ i) % 2 == 1 then a else 1)) % p) := by
      funext i acc
      rw [Nat.div_div_eq_div_mul, pow_succ' 2 i]
    dsimp only
    rw [hfun]
    have hih := ih (e / 2) he2
    dsimp only at hih
    set r := (List.range k).foldr (fun i acc => (acc ^ 2 * (if ((e / 2) / 2 ^ i) % 2 == 1 then a else 1)) % p) 1
    refine ⟨Nat.mod_lt _ (by omega), (Nat.mod_modEq _ p).trans ?_⟩
    have hr2 : r ^ 2 ≡ (a ^ (e / 2)) ^ 2 [MOD p] := hih.2.pow 2
    by_cases h1 : e % 2 = 1
    · simp only [pow_zero, Nat.div_one, h1, beq_self_eq_true, ↓reduceIte]
      have hmul := hr2.mul (Nat.ModEq.refl a)
      have hexp : (a ^ (e / 2)) ^ 2 * a = a ^ e := by
        rw [← pow_mul, ← pow_succ]; congr 1; omega
      rwa [hexp] at hmul
    · have h1f : (e % 2 == 1) = false := beq_false_of_ne h1
      simp only [pow_zero, Nat.div_one, h1f, Bool.false_eq_true, ↓reduceIte, mul_one]
      have hexp : (a ^ (e / 2)) ^ 2 = a ^ e := by
        rw [← pow_mul]; congr 1; omega
      rwa [hexp] at hr2

theorem pow_mod_msb_eq {p a e k : ℕ} (hp : 1 < p) (he : e < 2 ^ k) :
    (List.range k).foldr
      (fun i acc => (acc ^ 2 * (if (e / 2 ^ i) % 2 == 1 then a else 1)) % p) 1 = a ^ e % p := by
  have haux := pow_mod_msb_aux p a hp k e he
  dsimp only at haux
  have hmod : _ % p = a ^ e % p := haux.2
  rwa [Nat.mod_eq_of_lt haux.1] at hmod

theorem dvd_one_add_pow_of_msb {m base d : ℕ} (hm : 1 < m) (hd : d < 4096)
    (hzero : ((List.range 12).foldr
      (fun i acc => (acc ^ 2 * (if (d / 2 ^ i) % 2 == 1 then base else 1)) % m) 1 + 1) % m = 0) :
    m ∣ 1 + base ^ d := by
  have heq := pow_mod_msb_eq (k := 12) (a := base) hm (by omega : d < 2 ^ 12)
  rw [heq] at hzero
  have hmod : (1 + base ^ d) % m = 0 := by
    rw [add_comm, Nat.add_mod, ← Nat.mod_mod (base ^ d) m, ← Nat.add_mod]
    exact hzero
  exact Nat.dvd_of_mod_eq_zero hmod

theorem prime_of_lucas_msb {p a : ℕ} (hp2 : 2 ≤ p) (hplt : p < 16777216)
    (hb1_res : (List.range 24).foldr
      (fun i r => (r ^ 2 * (if ((p - 1) / 2 ^ i) % 2 == 1 then a else 1)) % p) 1 = 1)
    (fac : List (ℕ × ℕ))
    (hprod : fac.foldl (fun acc it => acc * it.1 ^ it.2) 1 = p - 1)
    (hfac_p : ∀ it ∈ fac, it.1.Prime)
    (hfac_ok : fac.all (fun it =>
      (List.range 24).foldr
        (fun i r => (r ^ 2 * (if (((p - 1) / it.1) / 2 ^ i) % 2 == 1 then a else 1)) % p) 1 != 1) = true) :
    p.Prime := by
  have hp1 : 1 < p := by omega
  have ha1_mod : a ^ (p - 1) % p = 1 :=
    (pow_mod_msb_eq (k := 24) hp1 (by omega : p - 1 < 2 ^ 24)).symm.trans hb1_res
  have ha1 : (a : ZMod p) ^ (p - 1) = 1 := by
    have hmeq : a ^ (p - 1) ≡ 1 [MOD p] := by rw [Nat.ModEq, ha1_mod, Nat.mod_eq_of_lt hp1]
    have := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmeq
    push_cast at this; exact this
  apply lucas_primality p (a : ZMod p) ha1
  intro q hq hqd
  have hmem : ∃ it ∈ fac, it.1 = q := by
    have hd : q ∣ fac.foldl (fun acc it => acc * it.1 ^ it.2) 1 := hprod ▸ hqd
    have haux : ∀ (xs : List (ℕ × ℕ)) (init : ℕ),
        (∀ it ∈ xs, it.1.Prime) →
        q ∣ xs.foldl (fun acc it => acc * it.1 ^ it.2) init →
        q ∣ init ∨ ∃ it ∈ xs, it.1 = q := by
      intro xs
      induction xs with
      | nil => intro init _ h; exact Or.inl h
      | cons x rest ih =>
        intro init hxp h
        simp only [List.foldl_cons] at h
        rcases ih (init * x.1 ^ x.2) (fun it hit => hxp it (List.mem_cons_of_mem x hit)) h with h1 | ⟨it, hit, heq⟩
        · rcases hq.dvd_mul.mp h1 with hi | hx
          · exact Or.inl hi
          · have hqeq := (Nat.prime_dvd_prime_iff_eq hq (hxp x (List.mem_cons_self ..))).mp (hq.dvd_of_dvd_pow hx)
            exact Or.inr ⟨x, List.mem_cons_self .., hqeq.symm⟩
        · exact Or.inr ⟨it, List.mem_cons_of_mem x hit, heq⟩
    rcases haux fac 1 hfac_p hd with h1 | h2
    · exact absurd (Nat.dvd_one.mp h1) hq.ne_one
    · exact h2
  obtain ⟨⟨q0, k0⟩, hmem_fac, heq⟩ := hmem
  dsimp only at heq; subst heq
  have hok := List.all_eq_true.mp hfac_ok (q0, k0) hmem_fac
  have hne1 : (List.range 24).foldr
      (fun i r => (r ^ 2 * (if (((p - 1) / q0) / 2 ^ i) % 2 == 1 then a else 1)) % p) 1 ≠ 1 := by
    simpa [bne_iff_ne] using hok
  have hqlt : (p - 1) / q0 < 2 ^ 24 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hmod_ne : a ^ ((p - 1) / q0) % p ≠ 1 := by
    rw [← pow_mod_msb_eq (k := 24) hp1 hqlt]; exact hne1
  intro hbad
  have hmod : a ^ ((p - 1) / q0) ≡ 1 [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
    push_cast; exact hbad
  change a ^ ((p - 1) / q0) % p = 1 % p at hmod
  rw [Nat.mod_eq_of_lt hp1] at hmod
  exact hmod_ne hmod

theorem pratt_chunk_all_prime
    (xs : List (ℕ × ℕ × List (ℕ × ℕ))) (seen : List ℕ)
    (hseen : ∀ q ∈ seen, q.Prime)
    (hok : (xs.foldl (fun (acc : Bool × List ℕ) item =>
      let p := item.1; let a := item.2.1; let fac := item.2.2
      (acc.1 && decide (2 ≤ p) && decide (p < 16777216) &&
        ((List.range 24).foldr (fun i r => (r ^ 2 * (if ((p - 1) / 2 ^ i) % 2 == 1 then a else 1)) % p) 1 == 1) &&
        (fac.foldl (fun r it => r * it.1 ^ it.2) 1 == p - 1) &&
        fac.all (fun it =>
          ((decide (2 ≤ it.1) && decide (it.1 < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (it.1 ≤ d) || (it.1 % d != 0))) || acc.2.contains it.1) &&
          ((List.range 24).foldr (fun i r => (r ^ 2 * (if (((p - 1) / it.1) / 2 ^ i) % 2 == 1 then a else 1)) % p) 1 != 1)),
       p :: acc.2)) (true, seen)).1 = true) :
    ∀ p ∈ xs.map Prod.fst ++ seen, p.Prime := by
  induction xs generalizing seen with
  | nil => simpa using hseen
  | cons item rest ih =>
    rcases item with ⟨p, a, fac⟩
    simp only [List.foldl_cons, Bool.true_and] at hok
    have hstep : (decide (2 ≤ p) && decide (p < 16777216) &&
        ((List.range 24).foldr (fun i r => (r ^ 2 * (if ((p - 1) / 2 ^ i) % 2 == 1 then a else 1)) % p) 1 == 1) &&
        (fac.foldl (fun r it => r * it.1 ^ it.2) 1 == p - 1) &&
        fac.all (fun it =>
          ((decide (2 ≤ it.1) && decide (it.1 < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (it.1 ≤ d) || (it.1 % d != 0))) || seen.contains it.1) &&
          ((List.range 24).foldr (fun i r => (r ^ 2 * (if (((p - 1) / it.1) / 2 ^ i) % 2 == 1 then a else 1)) % p) 1 != 1))) = true := by
      by_contra hf
      have hf' := Bool.eq_false_iff.mpr hf
      rw [hf'] at hok
      have hfls : ∀ (ys : List (ℕ × ℕ × List (ℕ × ℕ))) (s : List ℕ),
          (ys.foldl (fun (acc : Bool × List ℕ) item =>
            let p0 := item.1; let a0 := item.2.1; let f0 := item.2.2
            (acc.1 && decide (2 ≤ p0) && decide (p0 < 16777216) &&
              ((List.range 24).foldr (fun i r => (r ^ 2 * (if ((p0 - 1) / 2 ^ i) % 2 == 1 then a0 else 1)) % p0) 1 == 1) &&
              (f0.foldl (fun r it => r * it.1 ^ it.2) 1 == p0 - 1) &&
              f0.all (fun it =>
                ((decide (2 ≤ it.1) && decide (it.1 < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (it.1 ≤ d) || (it.1 % d != 0))) || acc.2.contains it.1) &&
                ((List.range 24).foldr (fun i r => (r ^ 2 * (if (((p0 - 1) / it.1) / 2 ^ i) % 2 == 1 then a0 else 1)) % p0) 1 != 1)),
             p0 :: acc.2)) (false, s)).1 = false := by
        intro ys; induction ys with
        | nil => intro s; rfl
        | cons y ys2 ih2 => intro s; simp only [List.foldl_cons, Bool.false_and]; exact ih2 _
      rw [hfls] at hok; exact Bool.false_ne_true hok
    rw [hstep] at hok
    have hs1 := (Bool.and_eq_true _ _).mp hstep
    have hs2 := (Bool.and_eq_true _ _).mp hs1.1
    have hs3 := (Bool.and_eq_true _ _).mp hs2.1
    have hs4 := (Bool.and_eq_true _ _).mp hs3.1
    have hfac_all := List.all_eq_true.mp hs1.2
    have hpp : p.Prime := prime_of_lucas_msb (decide_eq_true_eq.mp hs4.1) (decide_eq_true_eq.mp hs4.2)
      (beq_iff_eq.mp hs3.2) fac (beq_iff_eq.mp hs2.2)
      (fun it hit => prime_of_small_or_big hseen ((Bool.and_eq_true _ _).mp (hfac_all it hit)).1)
      (List.all_eq_true.mpr fun it hit => ((Bool.and_eq_true _ _).mp (hfac_all it hit)).2)
    have hseen' : ∀ q ∈ p :: seen, q.Prime := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hqs
      · exact hpp
      · exact hseen q hqs
    have hres := ih (p :: seen) hseen' hok
    intro q hq
    simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hq
    apply hres
    simp only [List.mem_append, List.mem_cons]
    rcases hq with rfl | h1 | h2
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl h1
    · exact Or.inr (Or.inr h2)

set_option maxRecDepth 8192 in
theorem pratt_all_prime : ∀ p ∈ ([2389, 2731, 2833, 2953, 3061, 3257, 3541, 3761, 3769, 7537, 8681, 9029, 9293, 9547, 9769, 10169, 12409, 15073, 18233, 18797, 19403, 20369, 25253, 25997, 28867, 28961, 29683, 37171, 40849, 41081, 43691, 49477, 51169, 61001, 69481] : List ℕ), p.Prime := by
  let pt : List (ℕ × ℕ × List (ℕ × ℕ)) := [
    (2389, 2, [(2, 2), (3, 1), (199, 1)]),
    (2731, 3, [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]),
    (2833, 5, [(2, 4), (3, 1), (59, 1)]),
    (2953, 13, [(2, 3), (3, 2), (41, 1)]),
    (3061, 6, [(2, 2), (3, 2), (5, 1), (17, 1)]),
    (3257, 3, [(2, 3), (11, 1), (37, 1)]),
    (3541, 7, [(2, 2), (3, 1), (5, 1), (59, 1)]),
    (3761, 3, [(2, 4), (5, 1), (47, 1)]),
    (3769, 7, [(2, 3), (3, 1), (157, 1)]),
    (7537, 7, [(2, 4), (3, 1), (157, 1)]),
    (8681, 15, [(2, 3), (5, 1), (7, 1), (31, 1)]),
    (9029, 2, [(2, 2), (37, 1), (61, 1)]),
    (9293, 2, [(2, 2), (23, 1), (101, 1)]),
    (9547, 2, [(2, 1), (3, 1), (37, 1), (43, 1)]),
    (9769, 13, [(2, 3), (3, 1), (11, 1), (37, 1)]),
    (10169, 3, [(2, 3), (31, 1), (41, 1)]),
    (12409, 7, [(2, 3), (3, 1), (11, 1), (47, 1)]),
    (15073, 5, [(2, 5), (3, 1), (157, 1)]),
    (18233, 3, [(2, 3), (43, 1), (53, 1)]),
    (18797, 3, [(2, 2), (37, 1), (127, 1)]),
    (19403, 2, [(2, 1), (89, 1), (109, 1)]),
    (20369, 3, [(2, 4), (19, 1), (67, 1)]),
    (25253, 2, [(2, 2), (59, 1), (107, 1)]),
    (25997, 2, [(2, 2), (67, 1), (97, 1)]),
    (28867, 3, [(2, 1), (3, 1), (17, 1), (283, 1)]),
    (28961, 3, [(2, 5), (5, 1), (181, 1)]),
    (29683, 11, [(2, 1), (3, 2), (17, 1), (97, 1)]),
    (37171, 3, [(2, 1), (3, 2), (5, 1), (7, 1), (59, 1)]),
    (40849, 11, [(2, 4), (3, 1), (23, 1), (37, 1)]),
    (41081, 3, [(2, 3), (5, 1), (13, 1), (79, 1)]),
    (43691, 6, [(2, 1), (5, 1), (17, 1), (257, 1)]),
    (49477, 11, [(2, 2), (3, 1), (7, 1), (19, 1), (31, 1)]),
    (51169, 14, [(2, 5), (3, 1), (13, 1), (41, 1)]),
    (61001, 3, [(2, 3), (5, 3), (61, 1)]),
    (69481, 7, [(2, 3), (3, 2), (5, 1), (193, 1)])
  ]
  have hok : (pt.foldl (fun (acc : Bool × List ℕ) item =>
    let p := item.1; let a := item.2.1; let fac := item.2.2
    (acc.1 && decide (2 ≤ p) && decide (p < 16777216) &&
      ((List.range 24).foldr (fun i r => (r ^ 2 * (if ((p - 1) / 2 ^ i) % 2 == 1 then a else 1)) % p) 1 == 1) &&
      (fac.foldl (fun r it => r * it.1 ^ it.2) 1 == p - 1) &&
      fac.all (fun it =>
        ((decide (2 ≤ it.1) && decide (it.1 < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (it.1 ≤ d) || (it.1 % d != 0))) || acc.2.contains it.1) &&
        ((List.range 24).foldr (fun i r => (r ^ 2 * (if (((p - 1) / it.1) / 2 ^ i) % 2 == 1 then a else 1)) % p) 1 != 1)),
     p :: acc.2)) (true, [])).1 = true := by decide
  have hres := pratt_chunk_all_prime pt [] (by simp) hok
  have hseq : pt.map Prod.fst ++ [] = [2389, 2731, 2833, 2953, 3061, 3257, 3541, 3761, 3769, 7537, 8681, 9029, 9293, 9547, 9769, 10169, 12409, 15073, 18233, 18797, 19403, 20369, 25253, 25997, 28867, 28961, 29683, 37171, 40849, 41081, 43691, 49477, 51169, 61001, 69481] := by decide
  rw [← hseq]; exact hres

theorem foldl_chain_in_P5 {m e base d extra : ℕ} {P : Finset ℕ} {bigP : List ℕ}
    (hbigP : ∀ p ∈ bigP, p.Prime)
    (hd : d < 4096)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hAB : (1 + base ^ d) * extra ∣ (2 ^ m + 1) * (1 + 5 ^ e))
    (l : List ℕ) (prev : ℕ) (hprev : prev = 0 ∨ prev ∈ P)
    (hok : (l.foldl (fun (acc : Bool × ℕ) y =>
      (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != 5) &&
        (if acc.2 == 0 then
           ((extra % y == 0) ||
            (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then base else 1)) % y) 1 + 1) % y == 0))
         else (acc.2 + 1) % y == 0), y)) (true, prev)).1 = true) :
    ∀ p, l.getLast? = some p → p ∈ P := by
  obtain ⟨F1, F2, -, -, -, -, F7, -⟩ := facts hP (prime_dvd_prime_pow Nat.prime_five) E
  induction l generalizing prev with
  | nil => intro p hp; simp at hp
  | cons y ys ih =>
    simp only [List.foldl_cons, Bool.true_and] at hok
    have hstep : (((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != 5) &&
        (if prev == 0 then
           ((extra % y == 0) ||
            (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then base else 1)) % y) 1 + 1) % y == 0))
         else (prev + 1) % y == 0)) = true := by
      by_contra hf
      have hf' := Bool.eq_false_iff.mpr hf
      rw [hf'] at hok
      have hfls : ∀ (xs : List ℕ) (u : ℕ),
          (xs.foldl (fun (acc : Bool × ℕ) w =>
            (acc.1 && ((decide (2 ≤ w) && decide (w < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (w ≤ d) || (w % d != 0))) || bigP.contains w) && (w != 2) && (w != 5) &&
              (if acc.2 == 0 then
                 ((extra % w == 0) ||
                  (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then base else 1)) % w) 1 + 1) % w == 0))
               else (acc.2 + 1) % w == 0), w)) (false, u)).1 = false := by
        intro xs; induction xs with
        | nil => intro u; rfl
        | cons w ws ih2 => intro u; simp only [List.foldl_cons, Bool.false_and]; exact ih2 w
      rw [hfls] at hok; exact Bool.false_ne_true hok
    rw [hstep] at hok
    have hs1 := (Bool.and_eq_true _ _).mp hstep
    have hs2 := (Bool.and_eq_true _ _).mp hs1.1
    have hs3 := (Bool.and_eq_true _ _).mp hs2.1
    have hyp : y.Prime := prime_of_small_or_big hbigP hs3.1
    have hy2 : y ≠ 2 := by simpa [bne_iff_ne] using hs3.2
    have hy5 : y ≠ 5 := by simpa [bne_iff_ne] using hs2.2
    have hyP : y ∈ P := by
      have hcond := hs1.2
      by_cases hp0 : prev = 0
      · simp only [hp0, beq_self_eq_true, ↓reduceIte] at hcond
        have hyAB : y ∣ (1 + base ^ d) * extra := by
          rcases (Bool.or_eq_true _ _).mp hcond with hex | hpw
          · exact (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hex)).trans (dvd_mul_left _ _)
          · exact (dvd_one_add_pow_of_msb hyp.one_lt hd (beq_iff_eq.mp hpw)).trans (dvd_mul_right _ _)
        rcases hyp.dvd_mul.mp (hyAB.trans hAB) with h2m | h5e
        · exact F2 y hyp hy2 (by simpa using hy5) h2m
        · exact F7 y hyp hy2 (by simpa using hy5) h5e
      · simp only [beq_false_of_ne hp0, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hcond
        exact F1 y hyp hy2 (by simpa using hy5) prev (hprev.resolve_left hp0) (Nat.dvd_of_mod_eq_zero hcond)
    intro p hp
    cases ys with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hp
      subst hp; exact hyP
    | cons w ws =>
      exact ih y (Or.inr hyP) hok p (by simpa using hp)

theorem kill_of_z5_cert {m e base d extra q : ℕ} {P : Finset ℕ} {bigP l1 l2 : List ℕ}
    (hbigP : ∀ p ∈ bigP, p.Prime)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hAB : (1 + base ^ d) * extra ∣ (2 ^ m + 1) * (1 + 5 ^ e))
    (hcert : (decide (d < 4096) && ((decide (2 ≤ q) && decide (q < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (q ≤ d) || (q % d != 0))) || bigP.contains q) && (q != 2) && (q != 5) &&
      (l1.foldl (fun (acc : Bool × ℕ) y =>
        (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != 5) &&
          (if acc.2 == 0 then
             ((extra % y == 0) ||
              (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then base else 1)) % y) 1 + 1) % y == 0))
           else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
      (l2.foldl (fun (acc : Bool × ℕ) y =>
        (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != 5) &&
          (if acc.2 == 0 then
             ((extra % y == 0) ||
              (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then base else 1)) % y) 1 + 1) % y == 0))
           else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
      (match l1.getLast?, l2.getLast? with
       | none, none =>
           (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then base else 1)) % (q * q)) 1 + 1) % (q * q) == 0) ||
           ((extra % q == 0) && (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then base else 1)) % q) 1 + 1) % q == 0))
       | some a, none =>
           ((a + 1) % q == 0) &&
           ((extra % q == 0) || (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then base else 1)) % q) 1 + 1) % q == 0))
       | none, some b =>
           ((b + 1) % q == 0) &&
           ((extra % q == 0) || (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then base else 1)) % q) 1 + 1) % q == 0))
       | some a, some b =>
           if a == b then (a + 1) % (q * q) == 0 else ((a + 1) % q == 0) && ((b + 1) % q == 0))) = true) :
    False := by
  obtain ⟨-, -, F3, -, -, F6, -, -⟩ := facts hP (prime_dvd_prime_pow Nat.prime_five) E
  have hc1 := (Bool.and_eq_true _ _).mp hcert
  have hc2 := (Bool.and_eq_true _ _).mp hc1.1
  have hc3 := (Bool.and_eq_true _ _).mp hc2.1
  have hc4 := (Bool.and_eq_true _ _).mp hc3.1
  have hc5 := (Bool.and_eq_true _ _).mp hc4.1
  have hc6 := (Bool.and_eq_true _ _).mp hc5.1
  have hd : d < 4096 := decide_eq_true_eq.mp hc6.1
  have hqp : q.Prime := prime_of_small_or_big hbigP hc6.2
  have hq2 : q ≠ 2 := by simpa [bne_iff_ne] using hc5.2
  have hq5 : q ≠ 5 := by simpa [bne_iff_ne] using hc4.2
  have hqsq_gt1 : 1 < q * q := by have := hqp.two_le; nlinarith
  have hr1 := foldl_chain_in_P5 hbigP hd hP E hAB l1 0 (Or.inl rfl) hc3.2
  have hr2 := foldl_chain_in_P5 hbigP hd hP E hAB l2 0 (Or.inl rfl) hc2.2
  have hfin := hc1.2
  cases h1 : l1.getLast? with
  | none =>
    cases h2 : l2.getLast? with
    | none =>
      rw [h1, h2] at hfin
      have hqq : q * q ∣ (1 + base ^ d) * extra := by
        rcases (Bool.or_eq_true _ _).mp hfin with hsq | hboth
        · exact (dvd_one_add_pow_of_msb hqsq_gt1 hd (beq_iff_eq.mp hsq)).trans (dvd_mul_right _ _)
        · have hb := (Bool.and_eq_true _ _).mp hboth
          exact mul_dvd_mul (dvd_one_add_pow_of_msb hqp.one_lt hd (beq_iff_eq.mp hb.2))
            (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hb.1))
      exact S_sq hP (prime_dvd_prime_pow Nat.prime_five) E hqp hq2 (by simpa using hq5)
        ((hqq.trans hAB).mul_right _)
    | some b =>
      rw [h1, h2] at hfin
      have hbP : b ∈ P := hr2 b h2
      have hf' := (Bool.and_eq_true _ _).mp hfin
      have hqb : q ∣ b + 1 := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hf'.1)
      have hqAB : q ∣ (1 + base ^ d) * extra := by
        rcases (Bool.or_eq_true _ _).mp hf'.2 with hex | hpw
        · exact (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hex)).trans (dvd_mul_left _ _)
        · exact (dvd_one_add_pow_of_msb hqp.one_lt hd (beq_iff_eq.mp hpw)).trans (dvd_mul_right _ _)
      exact S_sq hP (prime_dvd_prime_pow Nat.prime_five) E hqp hq2 (by simpa using hq5)
        (mul_dvd_mul (hqAB.trans hAB) (hqb.trans (Finset.dvd_prod_of_mem _ hbP)))
  | some a =>
    cases h2 : l2.getLast? with
    | none =>
      rw [h1, h2] at hfin
      have haP : a ∈ P := hr1 a h1
      have hf' := (Bool.and_eq_true _ _).mp hfin
      have hqa : q ∣ a + 1 := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hf'.1)
      have hqAB : q ∣ (1 + base ^ d) * extra := by
        rcases (Bool.or_eq_true _ _).mp hf'.2 with hex | hpw
        · exact (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hex)).trans (dvd_mul_left _ _)
        · exact (dvd_one_add_pow_of_msb hqp.one_lt hd (beq_iff_eq.mp hpw)).trans (dvd_mul_right _ _)
      exact S_sq hP (prime_dvd_prime_pow Nat.prime_five) E hqp hq2 (by simpa using hq5)
        (mul_dvd_mul (hqAB.trans hAB) (hqa.trans (Finset.dvd_prod_of_mem _ haP)))
    | some b =>
      rw [h1, h2] at hfin
      have haP : a ∈ P := hr1 a h1
      have hbP : b ∈ P := hr2 b h2
      by_cases hab : a = b
      · subst hab
        simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hfin
        exact F6 q hqp hq2 (by simpa using hq5) a haP (Nat.dvd_of_mod_eq_zero hfin)
      · have hne : (a == b) = false := beq_false_of_ne hab
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hfin
        have hf' := (Bool.and_eq_true _ _).mp hfin
        exact hab (F3 q hqp hq2 (by simpa using hq5) a haP b hbP
          (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hf'.1))
          (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hf'.2)))



theorem setup5 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) :
    (∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)), p.Prime ∧ p ≠ 2) ∧
    (2 ^ padicValNat 2 n + 1) * (1 + 5 ^ n.factorization 5) *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)), (p + 1) =
      2 ^ (padicValNat 2 n + 1) * 5 ^ n.factorization 5 *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)), p := by
  have hn0 := h.2.ne'
  have h5sq : 5 ^ 2 ∣ n := ((hS 5).mpr rfl).2.2
  have h5 : 5 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_five, (dvd_pow_self 5 (by norm_num)).trans h5sq, hn0⟩
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 5 → n.factorization r = 1 := by
    intro r hr hr2 hr5
    have rp := Nat.prime_of_mem_primeFactors hr
    have hpos := rp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hx : ¬ 2 ≤ n.factorization r := fun k =>
      hr5 ((hS r).mp ⟨rp, hr2, (rp.pow_dvd_iff_le_factorization hn0).mpr k⟩)
    omega
  obtain ⟨hP, E⟩ := kernel_balance_one h h5 (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  exact ⟨hP, E⟩


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem kill_eo_table {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ({43, 61, 97, 109, 121, 127, 181, 187, 193, 199, 241, 253, 271, 277, 283, 289} : Finset ℕ), e % (2 * d) ≠ d := by
  let bigP : List ℕ := [2389, 2731, 2833, 2953, 3061, 3257, 3541, 3761, 3769, 7537, 8681, 9029, 9293, 9547, 9769, 10169, 12409, 15073, 18233, 18797, 19403, 20369, 25253, 25997, 28867, 28961, 29683, 37171, 40849, 41081, 43691, 49477, 51169, 61001, 69481]
  have hbigP : ∀ p ∈ bigP, p.Prime := pratt_all_prime
  let certs : List (ℕ × ℕ × List ℕ × List ℕ) := [
    (43, 31, [1549], [9547]), (61, 3, [], [9029]), (97, 3, [], [29683, 41]),
    (109, 3, [19403], [19403]), (121, 3, [], [23]), (127, 3, [], [509]),
    (181, 3, [28961], [28961]), (187, 3, [], [23]), (193, 7, [69481], [69481]),
    (199, 3, [], [2389, 239]), (241, 7, [1447, 181], [1447, 181, 13]), (253, 23, [], []),
    (271, 3, [], [1627, 11]), (277, 3, [], [1109]), (283, 3, [], [28867, 1031]),
    (289, 3, [], [3061, 1531, 383])
  ]
  let checkCert : (ℕ × ℕ × List ℕ × List ℕ) → Bool := fun c =>
    let d := c.1; let q := c.2.1; let l1 := c.2.2.1; let l2 := c.2.2.2
    decide (d < 4096) && ((decide (2 ≤ q) && decide (q < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (q ≤ d) || (q % d != 0))) || bigP.contains q) && (q != 2) && (q != 5) &&
    (l1.foldl (fun (acc : Bool × ℕ) y =>
      (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != 5) &&
        (if acc.2 == 0 then
           ((1 % y == 0) ||
            (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 5 else 1)) % y) 1 + 1) % y == 0))
         else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
    (l2.foldl (fun (acc : Bool × ℕ) y =>
      (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != 5) &&
        (if acc.2 == 0 then
           ((1 % y == 0) ||
            (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 5 else 1)) % y) 1 + 1) % y == 0))
         else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
    (match l1.getLast?, l2.getLast? with
     | none, none =>
         (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 5 else 1)) % (q * q)) 1 + 1) % (q * q) == 0) ||
         ((1 % q == 0) && (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 5 else 1)) % q) 1 + 1) % q == 0))
     | some a, none =>
         ((a + 1) % q == 0) &&
         ((1 % q == 0) || (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 5 else 1)) % q) 1 + 1) % q == 0))
     | none, some b =>
         ((b + 1) % q == 0) &&
         ((1 % q == 0) || (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 5 else 1)) % q) 1 + 1) % q == 0))
     | some a, some b =>
         if a == b then (a + 1) % (q * q) == 0 else ((a + 1) % q == 0) && ((b + 1) % q == 0))
  have hAll : certs.all checkCert = true := by decide
  have hCov : ([43, 61, 97, 109, 121, 127, 181, 187, 193, 199, 241, 253, 271, 277, 283, 289] : List ℕ).all (fun d0 => certs.any (fun c => c.1 == d0)) = true := by decide
  intro d hd hmod
  have hdl : d ∈ ([43, 61, 97, 109, 121, 127, 181, 187, 193, 199, 241, 253, 271, 277, 283, 289] : List ℕ) := by simpa using hd
  have hcov := List.all_eq_true.mp hCov d hdl
  simp only [List.any_eq_true, beq_iff_eq] at hcov
  obtain ⟨⟨d0, q, l1, l2⟩, hmem, heq⟩ := hcov
  dsimp only at heq; subst heq
  have hok := List.all_eq_true.mp hAll (d0, q, l1, l2) hmem
  have hAB : (1 + 5 ^ d0) * 1 ∣ (2 ^ m + 1) * (1 + 5 ^ e) := by simpa only [mul_one] using (one_add_pow_dvd_of_odd_mul (z := 5) hmod).trans (dvd_mul_left _ _)
  exact kill_of_z5_cert hbigP hP E hAB hok


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem kill_e2_table {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ({74, 86, 94, 122, 134, 142, 146, 158, 194, 202, 214, 254, 262, 278} : Finset ℕ), e % (2 * d) ≠ d := by
  let bigP : List ℕ := [2389, 2731, 2833, 2953, 3061, 3257, 3541, 3761, 3769, 7537, 8681, 9029, 9293, 9547, 9769, 10169, 12409, 15073, 18233, 18797, 19403, 20369, 25253, 25997, 28867, 28961, 29683, 37171, 40849, 41081, 43691, 49477, 51169, 61001, 69481]
  have hbigP : ∀ p ∈ bigP, p.Prime := pratt_all_prime
  let certs : List (ℕ × ℕ × List ℕ × List ℕ) := [
    (74, 3, [9769, 977], [40849, 43, 11]), (86, 3, [173], [173, 29]), (94, 3, [12409, 17], [12409, 17]),
    (122, 3, [61001], [61001]), (134, 7, [13], [20369]), (142, 7, [13], [853]),
    (146, 7, [293], [293]), (158, 3, [317], [41081]), (194, 7, [13], [25997]),
    (202, 3, [809], [809]), (214, 3, [25253], [25253]), (254, 13, [], [18797]),
    (262, 7, [13], [1049]), (278, 3, [557], [557])
  ]
  let checkCert : (ℕ × ℕ × List ℕ × List ℕ) → Bool := fun c =>
    let d := c.1; let q := c.2.1; let l1 := c.2.2.1; let l2 := c.2.2.2
    decide (d < 4096) && ((decide (2 ≤ q) && decide (q < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (q ≤ d) || (q % d != 0))) || bigP.contains q) && (q != 2) && (q != 5) &&
    (l1.foldl (fun (acc : Bool × ℕ) y =>
      (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != 5) &&
        (if acc.2 == 0 then
           ((1 % y == 0) ||
            (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 5 else 1)) % y) 1 + 1) % y == 0))
         else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
    (l2.foldl (fun (acc : Bool × ℕ) y =>
      (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != 5) &&
        (if acc.2 == 0 then
           ((1 % y == 0) ||
            (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 5 else 1)) % y) 1 + 1) % y == 0))
         else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
    (match l1.getLast?, l2.getLast? with
     | none, none =>
         (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 5 else 1)) % (q * q)) 1 + 1) % (q * q) == 0) ||
         ((1 % q == 0) && (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 5 else 1)) % q) 1 + 1) % q == 0))
     | some a, none =>
         ((a + 1) % q == 0) &&
         ((1 % q == 0) || (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 5 else 1)) % q) 1 + 1) % q == 0))
     | none, some b =>
         ((b + 1) % q == 0) &&
         ((1 % q == 0) || (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 5 else 1)) % q) 1 + 1) % q == 0))
     | some a, some b =>
         if a == b then (a + 1) % (q * q) == 0 else ((a + 1) % q == 0) && ((b + 1) % q == 0))
  have hAll : certs.all checkCert = true := by decide
  have hCov : ([74, 86, 94, 122, 134, 142, 146, 158, 194, 202, 214, 254, 262, 278] : List ℕ).all (fun d0 => certs.any (fun c => c.1 == d0)) = true := by decide
  intro d hd hmod
  have hdl : d ∈ ([74, 86, 94, 122, 134, 142, 146, 158, 194, 202, 214, 254, 262, 278] : List ℕ) := by simpa using hd
  have hcov := List.all_eq_true.mp hCov d hdl
  simp only [List.any_eq_true, beq_iff_eq] at hcov
  obtain ⟨⟨d0, q, l1, l2⟩, hmem, heq⟩ := hcov
  dsimp only at heq; subst heq
  have hok := List.all_eq_true.mp hAll (d0, q, l1, l2) hmem
  have hAB : (1 + 5 ^ d0) * 1 ∣ (2 ^ m + 1) * (1 + 5 ^ e) := by simpa only [mul_one] using (one_add_pow_dvd_of_odd_mul (z := 5) hmod).trans (dvd_mul_left _ _)
  exact kill_of_z5_cert hbigP hP E hAB hok


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem kill_e4_table {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ({52, 68, 116, 148, 164, 172, 236} : Finset ℕ), e % (2 * d) ≠ d := by
  let bigP : List ℕ := [2389, 2731, 2833, 2953, 3061, 3257, 3541, 3761, 3769, 7537, 8681, 9029, 9293, 9547, 9769, 10169, 12409, 15073, 18233, 18797, 19403, 20369, 25253, 25997, 28867, 28961, 29683, 37171, 40849, 41081, 43691, 49477, 51169, 61001, 69481]
  have hbigP : ∀ p ∈ bigP, p.Prime := pratt_all_prime
  let certs : List (ℕ × ℕ × List ℕ × List ℕ) := [
    (52, 3, [51169, 17], [51169, 17]), (68, 3, [137], [137, 23]), (116, 3, [233], [233]),
    (148, 3, [3257], [3257]), (164, 3, [2953, 211, 53], [2953, 211, 53]), (172, 3, [18233], [18233]),
    (236, 3, [1889], [1889])
  ]
  let checkCert : (ℕ × ℕ × List ℕ × List ℕ) → Bool := fun c =>
    let d := c.1; let q := c.2.1; let l1 := c.2.2.1; let l2 := c.2.2.2
    decide (d < 4096) && ((decide (2 ≤ q) && decide (q < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (q ≤ d) || (q % d != 0))) || bigP.contains q) && (q != 2) && (q != 5) &&
    (l1.foldl (fun (acc : Bool × ℕ) y =>
      (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != 5) &&
        (if acc.2 == 0 then
           ((1 % y == 0) ||
            (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 5 else 1)) % y) 1 + 1) % y == 0))
         else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
    (l2.foldl (fun (acc : Bool × ℕ) y =>
      (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != 5) &&
        (if acc.2 == 0 then
           ((1 % y == 0) ||
            (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 5 else 1)) % y) 1 + 1) % y == 0))
         else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
    (match l1.getLast?, l2.getLast? with
     | none, none =>
         (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 5 else 1)) % (q * q)) 1 + 1) % (q * q) == 0) ||
         ((1 % q == 0) && (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 5 else 1)) % q) 1 + 1) % q == 0))
     | some a, none =>
         ((a + 1) % q == 0) &&
         ((1 % q == 0) || (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 5 else 1)) % q) 1 + 1) % q == 0))
     | none, some b =>
         ((b + 1) % q == 0) &&
         ((1 % q == 0) || (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 5 else 1)) % q) 1 + 1) % q == 0))
     | some a, some b =>
         if a == b then (a + 1) % (q * q) == 0 else ((a + 1) % q == 0) && ((b + 1) % q == 0))
  have hAll : certs.all checkCert = true := by decide
  have hCov : ([52, 68, 116, 148, 164, 172, 236] : List ℕ).all (fun d0 => certs.any (fun c => c.1 == d0)) = true := by decide
  intro d hd hmod
  have hdl : d ∈ ([52, 68, 116, 148, 164, 172, 236] : List ℕ) := by simpa using hd
  have hcov := List.all_eq_true.mp hCov d hdl
  simp only [List.any_eq_true, beq_iff_eq] at hcov
  obtain ⟨⟨d0, q, l1, l2⟩, hmem, heq⟩ := hcov
  dsimp only at heq; subst heq
  have hok := List.all_eq_true.mp hAll (d0, q, l1, l2) hmem
  have hAB : (1 + 5 ^ d0) * 1 ∣ (2 ^ m + 1) * (1 + 5 ^ e) := by simpa only [mul_one] using (one_add_pow_dvd_of_odd_mul (z := 5) hmod).trans (dvd_mul_left _ _)
  exact kill_of_z5_cert hbigP hP E hAB hok


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem kill_a_gen_table {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ({11, 13, 14, 17, 26, 29, 30, 34, 38, 41, 46, 47, 50, 53, 59, 62, 66, 73, 74, 82, 83, 86, 89, 94, 97, 107, 110, 113, 118, 122, 131, 134, 137, 146, 149, 157, 158} : Finset ℕ), m % (2 * d) ≠ d := by
  let bigP : List ℕ := [2389, 2731, 2833, 2953, 3061, 3257, 3541, 3761, 3769, 7537, 8681, 9029, 9293, 9547, 9769, 10169, 12409, 15073, 18233, 18797, 19403, 20369, 25253, 25997, 28867, 28961, 29683, 37171, 40849, 41081, 43691, 49477, 51169, 61001, 69481]
  have hbigP : ∀ p ∈ bigP, p.Prime := pratt_all_prime
  let certs : List (ℕ × ℕ × List ℕ × List ℕ) := [
    (11, 3, [683], [683]), (13, 3, [2731, 683], [2731, 683]), (14, 3, [29], [113]),
    (17, 3, [], [43691]), (26, 3, [53], [53]), (29, 3, [], [59]),
    (30, 7, [13], [41]), (34, 3, [953], [953]), (38, 229, [], [457]),
    (41, 3, [], [83]), (46, 13, [1013], [1013]), (47, 3, [283, 71], [283, 71]),
    (50, 3, [41], [101]), (53, 3, [107], [107]), (59, 3, [], [37171, 9293]),
    (62, 3, [8681], [49477, 11]), (66, 7, [13], [2113]), (73, 3, [], [1753, 877, 439, 11]),
    (74, 3, [593], [593]), (82, 3, [10169], [10169]), (83, 3, [], [1163]),
    (86, 3, [173], [173, 29]), (89, 3, [179], [179]), (94, 3, [3761], [3761]),
    (97, 3, [971], [971]), (107, 3, [], [643, 23]), (110, 7, [41], [2113]),
    (113, 3, [], [227]), (118, 3, [1181, 197], [1181, 197]), (122, 3, [1709], [1709]),
    (131, 3, [], [1049]), (134, 3, [269], [269]), (137, 3, [1097], [1097]),
    (146, 7, [293], [293]), (149, 3, [], [1193]), (157, 3, [], [15073, 7537, 3769, 29]),
    (158, 3, [317, 53], [317, 53])
  ]
  let checkCert : (ℕ × ℕ × List ℕ × List ℕ) → Bool := fun c =>
    let d := c.1; let q := c.2.1; let l1 := c.2.2.1; let l2 := c.2.2.2
    decide (d < 4096) && ((decide (2 ≤ q) && decide (q < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (q ≤ d) || (q % d != 0))) || bigP.contains q) && (q != 2) && (q != 5) &&
    (l1.foldl (fun (acc : Bool × ℕ) y =>
      (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != 5) &&
        (if acc.2 == 0 then
           ((1 % y == 0) ||
            (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % y) 1 + 1) % y == 0))
         else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
    (l2.foldl (fun (acc : Bool × ℕ) y =>
      (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != 5) &&
        (if acc.2 == 0 then
           ((1 % y == 0) ||
            (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % y) 1 + 1) % y == 0))
         else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
    (match l1.getLast?, l2.getLast? with
     | none, none =>
         (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % (q * q)) 1 + 1) % (q * q) == 0) ||
         ((1 % q == 0) && (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % q) 1 + 1) % q == 0))
     | some a, none =>
         ((a + 1) % q == 0) &&
         ((1 % q == 0) || (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % q) 1 + 1) % q == 0))
     | none, some b =>
         ((b + 1) % q == 0) &&
         ((1 % q == 0) || (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % q) 1 + 1) % q == 0))
     | some a, some b =>
         if a == b then (a + 1) % (q * q) == 0 else ((a + 1) % q == 0) && ((b + 1) % q == 0))
  have hAll : certs.all checkCert = true := by decide
  have hCov : ([11, 13, 14, 17, 26, 29, 30, 34, 38, 41, 46, 47, 50, 53, 59, 62, 66, 73, 74, 82, 83, 86, 89, 94, 97, 107, 110, 113, 118, 122, 131, 134, 137, 146, 149, 157, 158] : List ℕ).all (fun d0 => certs.any (fun c => c.1 == d0)) = true := by decide
  intro d hd hmod
  have hdl : d ∈ ([11, 13, 14, 17, 26, 29, 30, 34, 38, 41, 46, 47, 50, 53, 59, 62, 66, 73, 74, 82, 83, 86, 89, 94, 97, 107, 110, 113, 118, 122, 131, 134, 137, 146, 149, 157, 158] : List ℕ) := by simpa using hd
  have hcov := List.all_eq_true.mp hCov d hdl
  simp only [List.any_eq_true, beq_iff_eq] at hcov
  obtain ⟨⟨d0, q, l1, l2⟩, hmem, heq⟩ := hcov
  dsimp only at heq; subst heq
  have hok := List.all_eq_true.mp hAll (d0, q, l1, l2) hmem
  have hAB : (1 + 2 ^ d0) * 1 ∣ (2 ^ m + 1) * (1 + 5 ^ e) := by simpa only [mul_one, add_comm 1 (2 ^ d0)] using (tpd hmod).trans (dvd_mul_right _ _)
  exact kill_of_z5_cert hbigP hP E hAB hok


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem kill_a_e2_table {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) (hextra : 13 ∣ 1 + 5 ^ e) :
    ∀ d ∈ ({6, 10, 11, 13, 14, 17, 22, 26, 29, 34, 37, 38, 41, 46, 47, 53, 59, 62, 73, 74, 82, 83, 86, 89, 94, 97, 107, 113, 118, 122, 131, 134, 137, 146, 149, 157, 158} : Finset ℕ), m % (2 * d) ≠ d := by
  let bigP : List ℕ := [2389, 2731, 2833, 2953, 3061, 3257, 3541, 3761, 3769, 7537, 8681, 9029, 9293, 9547, 9769, 10169, 12409, 15073, 18233, 18797, 19403, 20369, 25253, 25997, 28867, 28961, 29683, 37171, 40849, 41081, 43691, 49477, 51169, 61001, 69481]
  have hbigP : ∀ p ∈ bigP, p.Prime := pratt_all_prime
  let certs : List (ℕ × ℕ × List ℕ × List ℕ) := [
    (6, 13, [], []), (10, 7, [41], [13]), (11, 3, [683], [683]),
    (13, 3, [2731, 683], [2731, 683]), (14, 3, [29], [113]), (17, 3, [], [43691]),
    (22, 7, [2113], [13]), (26, 3, [53], [53]), (29, 3, [], [59]),
    (34, 3, [953], [953]), (37, 7, [1777], [13]), (38, 229, [], [457]),
    (41, 3, [], [83]), (46, 13, [1013], [1013]), (47, 3, [283, 71], [283, 71]),
    (53, 3, [107], [107]), (59, 13, [], [2833]), (62, 13, [], [49477]),
    (73, 3, [], [1753, 877, 439, 11]), (74, 3, [593], [593]), (82, 3, [10169], [10169]),
    (83, 3, [], [1163]), (86, 3, [173], [173, 29]), (89, 3, [179], [179]),
    (94, 3, [3761], [3761]), (97, 3, [971], [971]), (107, 7, [643], [13]),
    (113, 3, [], [227]), (118, 7, [3541], [13]), (122, 3, [1709], [1709]),
    (131, 3, [], [1049]), (134, 3, [269], [269]), (137, 3, [1097], [1097]),
    (146, 7, [293], [293]), (149, 3, [], [1193]), (157, 13, [], [15073, 7537, 3769]),
    (158, 3, [317, 53], [317, 53])
  ]
  let checkCert : (ℕ × ℕ × List ℕ × List ℕ) → Bool := fun c =>
    let d := c.1; let q := c.2.1; let l1 := c.2.2.1; let l2 := c.2.2.2
    decide (d < 4096) && ((decide (2 ≤ q) && decide (q < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (q ≤ d) || (q % d != 0))) || bigP.contains q) && (q != 2) && (q != 5) &&
    (l1.foldl (fun (acc : Bool × ℕ) y =>
      (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != 5) &&
        (if acc.2 == 0 then
           ((13 % y == 0) ||
            (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % y) 1 + 1) % y == 0))
         else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
    (l2.foldl (fun (acc : Bool × ℕ) y =>
      (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != 5) &&
        (if acc.2 == 0 then
           ((13 % y == 0) ||
            (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % y) 1 + 1) % y == 0))
         else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
    (match l1.getLast?, l2.getLast? with
     | none, none =>
         (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % (q * q)) 1 + 1) % (q * q) == 0) ||
         ((13 % q == 0) && (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % q) 1 + 1) % q == 0))
     | some a, none =>
         ((a + 1) % q == 0) &&
         ((13 % q == 0) || (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % q) 1 + 1) % q == 0))
     | none, some b =>
         ((b + 1) % q == 0) &&
         ((13 % q == 0) || (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % q) 1 + 1) % q == 0))
     | some a, some b =>
         if a == b then (a + 1) % (q * q) == 0 else ((a + 1) % q == 0) && ((b + 1) % q == 0))
  have hAll : certs.all checkCert = true := by decide
  have hCov : ([6, 10, 11, 13, 14, 17, 22, 26, 29, 34, 37, 38, 41, 46, 47, 53, 59, 62, 73, 74, 82, 83, 86, 89, 94, 97, 107, 113, 118, 122, 131, 134, 137, 146, 149, 157, 158] : List ℕ).all (fun d0 => certs.any (fun c => c.1 == d0)) = true := by decide
  intro d hd hmod
  have hdl : d ∈ ([6, 10, 11, 13, 14, 17, 22, 26, 29, 34, 37, 38, 41, 46, 47, 53, 59, 62, 73, 74, 82, 83, 86, 89, 94, 97, 107, 113, 118, 122, 131, 134, 137, 146, 149, 157, 158] : List ℕ) := by simpa using hd
  have hcov := List.all_eq_true.mp hCov d hdl
  simp only [List.any_eq_true, beq_iff_eq] at hcov
  obtain ⟨⟨d0, q, l1, l2⟩, hmem, heq⟩ := hcov
  dsimp only at heq; subst heq
  have hok := List.all_eq_true.mp hAll (d0, q, l1, l2) hmem
  have hAB : (1 + 2 ^ d0) * 13 ∣ (2 ^ m + 1) * (1 + 5 ^ e) := mul_dvd_mul (by simpa [add_comm 1 (2 ^ d0)] using tpd hmod) hextra
  exact kill_of_z5_cert hbigP hP E hAB hok


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem kill_a_e4_table {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) (hextra : 313 ∣ 1 + 5 ^ e) :
    ∀ d ∈ ({11, 13, 14, 17, 26, 29, 30, 34, 38, 41, 46, 47, 50, 53, 59, 62, 66, 73, 74, 82, 83, 86, 89, 94, 97, 107, 110, 113, 118, 122, 131, 134, 137, 146, 149, 157, 158} : Finset ℕ), m % (2 * d) ≠ d := by
  let bigP : List ℕ := [2389, 2731, 2833, 2953, 3061, 3257, 3541, 3761, 3769, 7537, 8681, 9029, 9293, 9547, 9769, 10169, 12409, 15073, 18233, 18797, 19403, 20369, 25253, 25997, 28867, 28961, 29683, 37171, 40849, 41081, 43691, 49477, 51169, 61001, 69481]
  have hbigP : ∀ p ∈ bigP, p.Prime := pratt_all_prime
  let certs : List (ℕ × ℕ × List ℕ × List ℕ) := [
    (11, 3, [683], [683]), (13, 3, [2731, 683], [2731, 683]), (14, 3, [29], [113]),
    (17, 3, [], [43691]), (26, 3, [53], [53]), (29, 3, [], [59]),
    (30, 7, [13], [41]), (34, 3, [953], [953]), (38, 229, [], [457]),
    (41, 3, [], [83]), (46, 13, [1013], [1013]), (47, 3, [283, 71], [283, 71]),
    (50, 3, [41], [101]), (53, 3, [107], [107]), (59, 3, [], [37171, 9293]),
    (62, 3, [8681], [49477, 11]), (66, 7, [13], [2113]), (73, 3, [], [1753, 877, 439, 11]),
    (74, 3, [593], [593]), (82, 3, [10169], [10169]), (83, 3, [], [1163]),
    (86, 3, [173], [173, 29]), (89, 3, [179], [179]), (94, 3, [3761], [3761]),
    (97, 3, [971], [971]), (107, 3, [], [643, 23]), (110, 7, [41], [2113]),
    (113, 3, [], [227]), (118, 3, [1181, 197], [1181, 197]), (122, 3, [1709], [1709]),
    (131, 3, [], [1049]), (134, 3, [269], [269]), (137, 3, [1097], [1097]),
    (146, 7, [293], [293]), (149, 3, [], [1193]), (157, 3, [], [15073, 7537, 3769, 29]),
    (158, 3, [317, 53], [317, 53])
  ]
  let checkCert : (ℕ × ℕ × List ℕ × List ℕ) → Bool := fun c =>
    let d := c.1; let q := c.2.1; let l1 := c.2.2.1; let l2 := c.2.2.2
    decide (d < 4096) && ((decide (2 ≤ q) && decide (q < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (q ≤ d) || (q % d != 0))) || bigP.contains q) && (q != 2) && (q != 5) &&
    (l1.foldl (fun (acc : Bool × ℕ) y =>
      (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != 5) &&
        (if acc.2 == 0 then
           ((313 % y == 0) ||
            (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % y) 1 + 1) % y == 0))
         else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
    (l2.foldl (fun (acc : Bool × ℕ) y =>
      (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != 5) &&
        (if acc.2 == 0 then
           ((313 % y == 0) ||
            (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % y) 1 + 1) % y == 0))
         else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
    (match l1.getLast?, l2.getLast? with
     | none, none =>
         (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % (q * q)) 1 + 1) % (q * q) == 0) ||
         ((313 % q == 0) && (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % q) 1 + 1) % q == 0))
     | some a, none =>
         ((a + 1) % q == 0) &&
         ((313 % q == 0) || (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % q) 1 + 1) % q == 0))
     | none, some b =>
         ((b + 1) % q == 0) &&
         ((313 % q == 0) || (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % q) 1 + 1) % q == 0))
     | some a, some b =>
         if a == b then (a + 1) % (q * q) == 0 else ((a + 1) % q == 0) && ((b + 1) % q == 0))
  have hAll : certs.all checkCert = true := by decide
  have hCov : ([11, 13, 14, 17, 26, 29, 30, 34, 38, 41, 46, 47, 50, 53, 59, 62, 66, 73, 74, 82, 83, 86, 89, 94, 97, 107, 110, 113, 118, 122, 131, 134, 137, 146, 149, 157, 158] : List ℕ).all (fun d0 => certs.any (fun c => c.1 == d0)) = true := by decide
  intro d hd hmod
  have hdl : d ∈ ([11, 13, 14, 17, 26, 29, 30, 34, 38, 41, 46, 47, 50, 53, 59, 62, 66, 73, 74, 82, 83, 86, 89, 94, 97, 107, 110, 113, 118, 122, 131, 134, 137, 146, 149, 157, 158] : List ℕ) := by simpa using hd
  have hcov := List.all_eq_true.mp hCov d hdl
  simp only [List.any_eq_true, beq_iff_eq] at hcov
  obtain ⟨⟨d0, q, l1, l2⟩, hmem, heq⟩ := hcov
  dsimp only at heq; subst heq
  have hok := List.all_eq_true.mp hAll (d0, q, l1, l2) hmem
  have hAB : (1 + 2 ^ d0) * 313 ∣ (2 ^ m + 1) * (1 + 5 ^ e) := mul_dvd_mul (by simpa [add_comm 1 (2 ^ d0)] using tpd hmod) hextra
  exact kill_of_z5_cert hbigP hP E hAB hok


theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max A1 (max A2 A3), fun n hn hs he41 hmod6 _ _ _ _ _ _ hne8 hl => ?_⟩
  obtain ⟨hP, E⟩ := setup5 hn hs
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
  have hPn : ∀ p ∈ P, p ∣ n := fun p hp =>
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  obtain ⟨F1, -, -, -, -, -, F7, -⟩ := facts hP (prime_dvd_prime_pow Nat.prime_five) E
  rcases Nat.even_or_odd (n.factorization 5) with he_ev | he_odd
  · by_cases he42 : n.factorization 5 % 4 = 2
    · have hzd2 : 1 + 5 ^ 2 ∣ 1 + 5 ^ n.factorization 5 :=
        one_add_pow_dvd_of_odd_mul (z := 5) (by omega : n.factorization 5 % (2 * 2) = 2)
      have h13d : 13 ∣ 1 + 5 ^ n.factorization 5 := (by norm_num : 13 ∣ 1 + 5 ^ 2).trans hzd2
      have h13P : 13 ∈ P := F7 13 (by norm_num) (by norm_num) (by decide) h13d
      have h7P : 7 ∈ P := F1 7 (by norm_num) (by norm_num) (by decide) 13 h13P (by decide)
      exact (hA2 n hn hs (by omega) he42 (hPn 7 h7P) (hPn 13 h13P)
        (kill_e2_table hP E) (kill_a_e2_table hP E h13d) hl).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · have he84 : n.factorization 5 % 8 = 4 := by rcases he_ev with ⟨k, hk⟩; omega
      have hzd4 : 1 + 5 ^ 4 ∣ 1 + 5 ^ n.factorization 5 :=
        one_add_pow_dvd_of_odd_mul (z := 5) (by omega : n.factorization 5 % (2 * 4) = 4)
      have h313d : 313 ∣ 1 + 5 ^ n.factorization 5 := (by norm_num : 313 ∣ 1 + 5 ^ 4).trans hzd4
      have h313P : 313 ∈ P := F7 313 (by norm_num) (by norm_num) (by decide) h313d
      have h157P : 157 ∈ P := F1 157 (by norm_num) (by norm_num) (by decide) 313 h313P (by decide)
      have h79P : 79 ∈ P := F1 79 (by norm_num) (by norm_num) (by decide) 157 h157P (by decide)
      exact (hA3 n hn hs (by omega) he84 (hPn 79 h79P) (hPn 157 h157P) (hPn 313 h313P)
        (kill_e4_table hP E) (kill_a_e4_table hP E h313d) hl).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  · have he61 : n.factorization 5 % 6 = 1 := hmod6 he_odd
    have hzd1 : 1 + 5 ^ 1 ∣ 1 + 5 ^ n.factorization 5 :=
      one_add_pow_dvd_of_odd_mul (z := 5) (by rcases he_odd with ⟨k, hk⟩; omega)
    have h3P : 3 ∈ P := F7 3 Nat.prime_three (by norm_num) (by decide) ((by norm_num : 3 ∣ 1 + 5 ^ 1).trans hzd1)
    exact (hA1 n hn hs (by omega) he_odd he61 (hPn 3 h3P)
      (kill_eo_table hP E) (kill_a_gen_table hP E) hl).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H2_R1
