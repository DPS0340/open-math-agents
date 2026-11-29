import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H4_R1

/-! The exponent-eleven case of Erdős #1052 with 37 present and first residual primes 23 and 47.

RGerhardt-Pressmind's reduction #50486 gives the exact residual equation. The finite
successor search here extends the 37-present census, credited under #43647. The
individual path and Mersenne bounds follow the earlier work of studer and MatriX-,
including #42675. The normalizations use #35627 and #41536 and the source rules by
adammcarter and Dugongue. All numerical exclusions are ordinary kernel deductions.
-/

namespace Core243Event
def products (H : Nat) : List Nat → List Nat
  | [] => if 1 ≤ H then [1] else []
  | c :: cs =>
    let rest := products H cs
    rest ++ (rest.map (fun d => c*d)).filter (fun d => decide (d ≤ H))
theorem products_filter_complete (H : Nat) (slots : List Nat) (f : Nat → Bool)
    (hp : ∀ c ∈ slots, 0 < c) (hH : (slots.filter f).prod ≤ H) :
    (slots.filter f).prod ∈ products H slots := by
  induction slots with
  | nil =>
    have h1 : 1 ≤ H := by simpa using hH
    simp [products,h1]
  | cons c cs ih =>
    have hc : 0 < c := hp c (by simp)
    have hcs : ∀ d ∈ cs, 0 < d := fun d hd => hp d (by simp [hd])
    by_cases hf : f c = true
    · have hprod : c * (cs.filter f).prod ≤ H := by
        simpa [hf] using hH
      have htail : (cs.filter f).prod ≤ H := by
        calc
          (cs.filter f).prod = 1 * (cs.filter f).prod := by simp
          _ ≤ c * (cs.filter f).prod := Nat.mul_le_mul_right _ (by omega)
          _ ≤ H := hprod
      have hm := ih hcs htail
      have hfilter : (c::cs).filter f = c :: cs.filter f := by simp [hf]
      rw [hfilter,List.prod_cons,products,List.mem_append]
      right
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,hm,rfl⟩,decide_eq_true_eq.mpr hprod⟩
    · have hf' : f c = false := by cases hfc : f c <;> simp_all
      have htail : (cs.filter f).prod ≤ H := by simpa [hf'] using hH
      have hfilter : (c::cs).filter f = cs.filter f := by simp [hf']
      rw [hfilter,products,List.mem_append]
      exact Or.inl (ih hcs htail)
def doubles (H : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, z => if z ≤ H then z :: doubles H fuel (2*z) else []
theorem doubles_complete (H fuel z k : Nat) (hk : k < fuel)
    (hH : z*2^k ≤ H) : z*2^k ∈ doubles H fuel z := by
  induction fuel generalizing z k with
  | zero => omega
  | succ n ih =>
    have hz : z ≤ H := calc
      z = z*1 := by simp
      _ ≤ z*2^k := Nat.mul_le_mul_left _ (by
        have h : 0 < (2:Nat)^k := by positivity
        omega)
      _ ≤ H := hH
    rw [doubles, if_pos hz]
    cases k with
    | zero => simp
    | succ k =>
      have hval : z*2^(k+1) = (2*z)*2^k := by rw [pow_succ]; ac_rfl
      rw [hval] at hH ⊢
      exact List.mem_cons_of_mem _ (ih (2*z) k (by omega) hH)
def shifts (K b hi : Nat) (slots : List Nat) : List Nat :=
  (products (hi+1) slots).flatMap fun d =>
    (List.range (b+1)).flatMap fun j =>
      doubles (hi+1) K (2*(3^j*d))
def candidates (K b lo hi : Nat) (slots : List Nat) : List Nat :=
  ((shifts K b hi slots).map (fun z => z-1)).filter
    (fun p => decide (lo < p ∧ p ≤ hi))
theorem candidate_of_form {K b lo hi p k j : Nat} {slots : List Nat}
    (f : Nat → Bool) (hslots : ∀ c ∈ slots, 0 < c)
    (hk : 1 ≤ k) (hkK : k ≤ K) (hjb : j ≤ b)
    (hlo : lo < p) (hhi : p ≤ hi)
    (hform : p+1 = 2^k*3^j*(slots.filter f).prod) :
    p ∈ candidates K b lo hi slots := by
  let d := (slots.filter f).prod
  have hd : d ≤ hi+1 := by
    have hpow : 1 ≤ 2^k*3^j := by
      have hpos : 0 < (2:Nat)^k*3^j := by positivity
      omega
    calc
      d = 1*d := by simp
      _ ≤ (2^k*3^j)*d := Nat.mul_le_mul_right _ hpow
      _ = p+1 := hform.symm
      _ ≤ hi+1 := by omega
  have hdm : d ∈ products (hi+1) slots := products_filter_complete _ _ f hslots hd
  obtain ⟨r,hr⟩ : ∃ r : Nat, k = r+1 := ⟨k-1,by omega⟩
  have hshift : p+1 = (2*(3^j*d))*2^r := by
    rw [hform,hr,pow_succ]
    change (2^r*2)*3^j*d = _
    ac_rfl
  have hm : p+1 ∈ shifts K b hi slots := by
    unfold shifts
    apply List.mem_flatMap.mpr
    refine ⟨d,hdm,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨j,List.mem_range.mpr (by omega),?_⟩
    rw [hshift]
    exact doubles_complete _ _ _ _ (by omega) (by rw [← hshift]; omega)
  unfold candidates
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p+1,hm,by omega⟩,
    decide_eq_true_eq.mpr ⟨hlo,hhi⟩⟩

def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h
def divisorReject (p a : Nat) : Bool := decide (1<a ∧ a<p ∧ p%a=0)
theorem divisorReject_sound {p a : Nat} (h : divisorReject p a = true) : ¬ p.Prime := by
  intro hp
  unfold divisorReject at h
  obtain ⟨ha,hap,hd⟩ := decide_eq_true_eq.mp h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h1 | h2 <;> omega
def fermatReject (fuel p a : Nat) : Bool :=
  decide (1<a ∧ a<p ∧ p-1<2^fuel) && !(modPow p a fuel (p-1) == 1)
theorem fermatReject_sound {fuel p a : Nat} (h : fermatReject fuel p a = true) :
    ¬ p.Prime := by
  intro hp
  unfold fermatReject at h
  obtain ⟨hguard,hbad⟩ := (Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp h
  obtain ⟨ha,hap,hfuel⟩ := decide_eq_true_eq.mp hguard
  have hn : ¬ p ∣ a := fun hd => by
    have hle := Nat.le_of_dvd (by omega : 0<a) hd
    omega
  have hc : a.Coprime p := ((hp.coprime_iff_not_dvd).mpr hn).symm
  have hf := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  change a^(p-1)%p = 1%p at hf
  have hmod : modPow p a fuel (p-1) = 1 := by
    rw [modPow_correct _ _ _ _ hp.pos hfuel,hf,Nat.mod_eq_of_lt hp.one_lt]
  simp [hmod] at hbad
def trialBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]
def fermatBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37]
def trialReject (p : Nat) : Bool := trialBases.any (divisorReject p)

theorem trialReject_sound {p : Nat} (h : trialReject p = true) : ¬ p.Prime := by
  unfold trialReject at h
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp h
  exact divisorReject_sound ha

end Core243Event

namespace Core243Large

structure Frac where
  n : Nat
  d : Nat
  deriving DecidableEq, Repr
def Frac.mul (a b : Frac) : Frac := ⟨a.n*b.n, a.d*b.d⟩
def Frac.pow (a : Frac) (k : Nat) : Frac := ⟨a.n^k,a.d^k⟩
def Frac.val (a : Frac) : ℚ := (a.n : ℚ)/a.d
def aWeight (p : Nat) : Frac := ⟨p+1,p⟩
def bWeight (p : Nat) : Frac := ⟨p+1,p-1⟩

def mExponents : List Nat := [2, 3, 5, 7, 13, 17, 19, 31, 61]
def mValues : List Nat := [3, 7, 31, 127, 8191, 131071, 524287, 2147483647, 2305843009213693951]
def mDivisors : List Nat := [0, 0, 0, 0, 3, 0, 3, 0, 3, 7, 3, 23, 3, 0, 3, 7, 3, 0, 3, 0, 3, 7, 3, 47, 3, 31, 3, 7, 3, 233, 3, 0, 3, 7, 3, 31, 3, 223, 3, 7, 3, 13367, 3, 431, 3, 7, 3, 2351, 3, 127, 3, 7, 3, 6361, 3, 31, 3, 7, 3, 179951, 3, 0]
def mDiv (k : Nat) : Nat := mDivisors[k]?.getD 0
def mCheck (k : Nat) : Bool :=
  decide (k < 2) || mExponents.contains k ||
    Core243Event.divisorReject (2^k-1) (mDiv k)
private theorem mCheck_all : (List.range 62).all mCheck = true := by decide
private theorem mExp_allowed {q k : Nat} (hq : q.Prime)
    (hk : q+1=2^k) (h62 : k<62) : k ∈ mExponents := by
  have hm := (List.all_eq_true.mp mCheck_all) k (List.mem_range.mpr h62)
  have heq : 2^k-1=q := by omega
  simp only [mCheck, Bool.or_eq_true, decide_eq_true_eq, or_assoc] at hm
  rcases hm with hlt | hmem | h
  · have hp := hq.two_le
    interval_cases k <;> norm_num at hk <;> omega
  · simpa using hmem
  · rw [heq] at h
    exact False.elim (Core243Event.divisorReject_sound h hq)
private theorem mValues_map :
    mExponents.map (fun k => 2^k-1) = mValues := by decide
private theorem mValues_nodup : mValues.Nodup := by decide
private theorem mValues_ge (p : Nat) (hp : p ∈ mValues) : 2 ≤ p := by
  simp only [mValues,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h|h <;> omega
private theorem mSmall {q k : Nat} (hq : q.Prime) (hk : q+1=2^k)
    (hsmall : q<2^62-1) : q ∈ mValues := by
  have hk62 : k<62 := by
    by_contra! hn
    have hp : 2^62 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
    omega
  rw [← mValues_map]
  exact List.mem_map.mpr ⟨k,mExp_allowed hq hk hk62,by omega⟩
def mt (x : Nat) : Frac :=
  mValues.foldl (fun acc p => acc.mul (if x<p then bWeight p else ⟨1,1⟩))
    ⟨2^60,2^60-1⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
private def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private theorem aw_ge (p : Nat) : 1 ≤ AW p := by
  unfold AW
  exact le_add_of_nonneg_right (by positivity)
private theorem aw_pos (p : Nat) : 0 < AW p := by
  have := aw_ge p
  linarith
private theorem bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p :=
  (aw_ge p).trans (one_add_le_B hp)
private theorem bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by
  have := bw_ge hp
  linarith

private theorem val_mul (a b : Frac) : (a.mul b).val = a.val * b.val := by
  simp only [Frac.mul, Frac.val, Nat.cast_mul, div_mul_div_comm]

private theorem val_b {p : Nat} (hp : 2 ≤ p) : (bWeight p).val = BW p := by
  simp [bWeight, Frac.val, BW, Nat.cast_sub (by omega : 1 ≤ p)]

private theorem fold_val (l : List Nat) (f : Nat → Frac) (a : Frac) :
    (l.foldl (fun acc p => acc.mul (f p)) a).val =
      a.val * (l.map (fun p => (f p).val)).prod := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons, ih, val_mul, List.map_cons, List.prod_cons, mul_assoc]

private def MB (x p : Nat) : ℚ := if x < p then BW p else 1
private theorem mb_ge (x : Nat) {p : Nat} (hp : 2 ≤ p) : 1 ≤ MB x p := by
  unfold MB
  split <;> first | exact bw_ge hp | exact le_rfl
private theorem mt_val (x : Nat) :
    (mt x).val = (∏ p ∈ mValues.toFinset, MB x p) *
      ((2^60 : ℚ)/(2^60-1)) := by
  unfold mt
  rw [fold_val,List.prod_toFinset _ mValues_nodup]
  have hm : mValues.map (fun p => (if x<p then bWeight p else ⟨1,1⟩ : Frac).val) =
      mValues.map (MB x) := by
    apply List.map_congr_left
    intro p hp
    by_cases hxp : x<p
    · simp only [MB,if_pos hxp]
      exact val_b (mValues_ge p hp)
    · simp [MB,hxp,Frac.val]
  rw [hm]
  change ((2^60 : Nat) : ℚ) / (((2^60 : Nat)-1 : Nat) : ℚ) *
    (mValues.map (MB x)).prod = _
  norm_num
  ring
theorem mersenne_large (x : Nat) (R : Finset Nat)
    (hp : ∀ p ∈ R, p.Prime)
    (hm : ∀ p ∈ R, ∃ k : Nat, p+1=2^k)
    (hx : ∀ p ∈ R, x<p) :
    ∏ p ∈ R, BW p ≤ (mt x).val := by
  classical
  let S := R.filter (fun p => p<2^62-1)
  let Q := R.filter (fun p => ¬p<2^62-1)
  have hS : S ⊆ R := Finset.filter_subset _ _
  have hQ : Q ⊆ R := Finset.filter_subset _ _
  have hsub : S ⊆ mValues.toFinset := by
    intro p hps
    obtain ⟨k,hk⟩ := hm p (hS hps)
    exact List.mem_toFinset.mpr (mSmall (hp p (hS hps)) hk (Finset.mem_filter.mp hps).2)
  have hB : (∏ p ∈ S, BW p) = ∏ p ∈ S, MB x p :=
    Finset.prod_congr rfl (fun p hps => (if_pos (hx p (hS hps))).symm)
  have hsmall : (∏ p ∈ S, BW p) ≤ ∏ p ∈ mValues.toFinset, MB x p := by
    rw [hB]
    apply Finset.prod_le_prod_of_subset_of_one_le hsub
    · intro p hps
      exact le_trans (by norm_num) (mb_ge x (hp p (hS hps)).two_le)
    · intro p hpm _
      exact mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))
  have htail : (∏ p ∈ Q, BW p) ≤ (2^60 : ℚ)/(2^60-1) := by
    have ht := tail_bound Q.card Q (2^62-1) rfl (by norm_num)
      (fun p hpq => by have hh := (Finset.mem_filter.mp hpq).2; omega)
      (fun p hpq p' hpq' hlt => by
        obtain ⟨k,hk⟩ := hm p (hQ hpq)
        obtain ⟨k',hk'⟩ := hm p' (hQ hpq')
        have hkk : k<k' := by
          by_contra! hn
          have hh : 2^k' ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
          omega
        have hh : 2^(k+1) ≤ 2^k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at hh
        omega)
    convert ht using 1 <;> norm_num [BW]
  have hsplit : (∏ p ∈ R, BW p) = (∏ p ∈ S, BW p) * ∏ p ∈ Q, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => p<2^62-1) BW).symm
  rw [hsplit,mt_val]
  exact mul_le_mul hsmall htail
    (Finset.prod_nonneg (fun p hpq => (bw_pos (hp p (hQ hpq)).two_le).le))
    (Finset.prod_nonneg (fun p hpm => (le_trans (by norm_num) (mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))))))

end Core243Large

/-
# Transporting the exponent-eleven balance through the two finite searches

The initial cancellations are those of the R3 census. The remaining positive
three-adic valuations determine its initial partition. Erasing a chosen prime
updates that same partition and the exact integer balance.
-/
namespace OMA.ElevenPartitionStart
open Finset

def balance (a : ℕ) (T : Finset ℕ) : Prop :=
  (2^a+1)*2^21*(∏ p ∈ T, (p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T, p)

theorem present_root {a : ℕ} {T : Finset ℕ} (bal : balance a T)
    (cost : ∑ p ∈ T, (p+1).factorization 3 = 5) (h : 37 ∈ T) :
    let S := T.erase 37
    (2^a+1)*2^22*(∏ p ∈ S, (p+1)) = 2^(a+1)*2310687*(∏ p ∈ S, p) ∧
    ∑ p ∈ S, (p+1).factorization 3 = 5 := by
  classical
  dsimp only
  unfold balance at bal
  rw [← mul_prod_erase T (fun p : ℕ => p+1) h, ← mul_prod_erase T (fun p : ℕ => p) h] at bal
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 19)
    calc
      19 * ((2^a+1)*2^22*(∏ p ∈ T.erase 37, (p+1))) =
          (2^a+1)*2^21*((37+1)*(∏ p ∈ T.erase 37, (p+1))) := by ring
      _ = 2^(a+1)*(3^5*257*19)*(37*(∏ p ∈ T.erase 37, p)) := bal
      _ = 19*(2^(a+1)*2310687*(∏ p ∈ T.erase 37, p)) := by ring
  · rw [← add_sum_erase T (fun p : ℕ => (p+1).factorization 3) h] at cost
    simpa only [show (37+1 : ℕ).factorization 3 = 0 by decide +kernel, zero_add] using cost

theorem absent_root {a : ℕ} {T : Finset ℕ} (bal : balance a T)
    (cost : ∑ p ∈ T, (p+1).factorization 3 = 5) (h23 : 23 ∈ T) (h31 : 31 ∈ T) :
    let S := (T.erase 23).erase 31
    (2^a+1)*2^29*(∏ p ∈ S, (p+1)) = 2^(a+1)*282007899*(∏ p ∈ S, p) ∧
    ∑ p ∈ S, (p+1).factorization 3 = 4 := by
  classical
  dsimp only
  have still31 : 31 ∈ T.erase 23 := mem_erase.mpr ⟨by decide,h31⟩
  unfold balance at bal
  rw [← mul_prod_erase T (fun p : ℕ => p+1) h23, ← mul_prod_erase T (fun p : ℕ => p) h23,
    ← mul_prod_erase (T.erase 23) (fun p : ℕ => p+1) still31,
    ← mul_prod_erase (T.erase 23) (fun p : ℕ => p) still31] at bal
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    calc
      3*((2^a+1)*2^29*(∏ p ∈ (T.erase 23).erase 31, (p+1))) =
          (2^a+1)*2^21*((23+1)*((31+1)*(∏ p ∈ (T.erase 23).erase 31, (p+1)))) := by ring
      _ = 2^(a+1)*(3^5*257*19)*(23*(31*(∏ p ∈ (T.erase 23).erase 31, p))) := bal
      _ = 3*(2^(a+1)*282007899*(∏ p ∈ (T.erase 23).erase 31, p)) := by ring
  · rw [← add_sum_erase T (fun p : ℕ => (p+1).factorization 3) h23,
      ← add_sum_erase (T.erase 23) (fun p : ℕ => (p+1).factorization 3) still31] at cost
    simp only [show (23+1 : ℕ).factorization 3 = 1 by decide +kernel,
      show (31+1 : ℕ).factorization 3 = 0 by decide +kernel, zero_add] at cost
    omega
end OMA.ElevenPartitionStart

namespace OMA.ElevenPartitionBridge
open Finset

abbrev cost (p : ℕ) := (p+1).factorization 3

def count (S : Finset ℕ) (j : ℕ) := (S.filter (fun p => cost p = j)).card

structure Pattern where
  ones : ℕ
  twos : ℕ
  threes : ℕ
  fours : ℕ
  fives : ℕ
deriving DecidableEq

def partition (S : Finset ℕ) : Pattern :=
  ⟨count S 1,count S 2,count S 3,count S 4,count S 5⟩

def value (p : Pattern) := p.ones + 2*p.twos + 3*p.threes + 4*p.fours + 5*p.fives

/-- The entries count parts of size one through five, in that order. -/
def presentPatterns : List Pattern :=
  [⟨0,0,0,0,1⟩, ⟨1,0,0,1,0⟩, ⟨0,1,1,0,0⟩, ⟨2,0,1,0,0⟩,
   ⟨1,2,0,0,0⟩, ⟨3,1,0,0,0⟩, ⟨5,0,0,0,0⟩]

def absentPatterns : List Pattern :=
  [⟨0,0,0,1,0⟩, ⟨1,0,1,0,0⟩, ⟨0,2,0,0,0⟩, ⟨2,1,0,0,0⟩, ⟨4,0,0,0,0⟩]

theorem count_insert {p : ℕ} {S : Finset ℕ} (hp : p ∉ S) (j : ℕ) :
    count (insert p S) j = count S j + if cost p = j then 1 else 0 := by
  classical
  by_cases e : cost p = j <;> simp [count,filter_insert,e,hp]

theorem partition_value (S : Finset ℕ) (small : ∀ p ∈ S, cost p ≤ 5) :
    value (partition S) = ∑ p ∈ S,cost p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [value,partition,count]
  | @insert p S hp ih =>
    have ih' := ih (fun q hq => small q (mem_insert_of_mem hq))
    have ple := small p (mem_insert_self _ _)
    have cases : cost p = 0 ∨ cost p = 1 ∨ cost p = 2 ∨ cost p = 3 ∨ cost p = 4 ∨ cost p = 5 := by omega
    simp only [value,partition] at ih' ⊢
    rw [sum_insert hp, ← ih']
    simp only [count_insert hp]
    rcases cases with h|h|h|h|h|h <;> simp [h] <;> omega

private theorem five {p : Pattern} (hv : value p = 5) : p ∈ presentPatterns := by
  rcases p with ⟨u,v,w,x,y⟩
  change u+2*v+3*w+4*x+5*y = 5 at hv
  simp only [presentPatterns,List.mem_cons,List.not_mem_nil,or_false,Pattern.mk.injEq]
  by_cases hy : 0 < y
  · left; omega
  by_cases hx : 0 < x
  · right; left; omega
  by_cases hw : 0 < w
  · by_cases h : 0 < v
    · right; right; left; omega
    · right; right; right; left; omega
  by_cases hv2 : v = 2
  · right; right; right; right; left; omega
  by_cases hv1 : v = 1
  · right; right; right; right; right; left; omega
  · right; right; right; right; right; right; omega

private theorem four {p : Pattern} (hv : value p = 4) : p ∈ absentPatterns := by
  rcases p with ⟨u,v,w,x,y⟩
  change u+2*v+3*w+4*x+5*y = 4 at hv
  simp only [absentPatterns,List.mem_cons,List.not_mem_nil,or_false,Pattern.mk.injEq]
  by_cases hx : 0 < x
  · left; omega
  by_cases hw : 0 < w
  · right; left; omega
  by_cases hv2 : v = 2
  · right; right; left; omega
  by_cases hv1 : v = 1
  · right; right; right; left; omega
  · right; right; right; right; omega

theorem bounded_cost {S : Finset ℕ} (h : ∑ p∈S,cost p ≤ 5) :
    ∀ p ∈ S, cost p ≤ 5 := by
  intro p hp
  exact (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hp).trans h

/-- Every actual normalized solution starts in one of the seven 37-present jobs. -/
theorem present {a : ℕ} {T : Finset ℕ} (bal : ElevenPartitionStart.balance a T)
    (budget : ∑ p ∈ T,cost p = 5) (h : 37 ∈ T) :
    let S := T.erase 37
    (2^a+1)*2^22*(∏ p∈S,(p+1)) = 2^(a+1)*2310687*(∏ p∈S,p) ∧
    partition S ∈ presentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.present_root bal budget h
  exact ⟨eq,five ((partition_value _ (bounded_cost sum.le)).trans sum)⟩

/-- Every actual normalized solution in the 37-absent case starts in one of the five jobs. -/
theorem absent {a : ℕ} {T : Finset ℕ} (bal : ElevenPartitionStart.balance a T)
    (budget : ∑ p ∈ T,cost p = 5) (h23 : 23 ∈ T) (h31 : 31 ∈ T) :
    let S := (T.erase 23).erase 31
    (2^a+1)*2^29*(∏ p∈S,(p+1)) = 2^(a+1)*282007899*(∏ p∈S,p) ∧
    partition S ∈ absentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.absent_root bal budget h23 h31
  exact ⟨eq,four ((partition_value _ (bounded_cost (sum.le.trans (by decide)))).trans sum)⟩

/-- An actual positive cost is always admitted by its partition slot. -/
theorem count_pos {S : Finset ℕ} {p : ℕ} (hp : p∈S) : 0 < count S (cost p) := by
  exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩

/-- Erasing one prime updates every slot exactly, including repeated costs. -/
theorem erase_count {S : Finset ℕ} {p : ℕ} (hp : p∈S) (j : ℕ) :
    count (S.erase p) j = count S j - if cost p=j then 1 else 0 := by
  have he := count_insert (Finset.notMem_erase p S) j
  rw [Finset.insert_erase hp] at he
  omega

/-- This is the exact integer update in the C++ visit loop, conditional on
the independently verified successor shape and positive odd divisor. -/
theorem erase_balance {S : Finset ℕ} {p a z k D d : ℕ} (hp : p∈S)
    (shape : p+1 = 2^k*d) (dpos : 0<d) (div : d∣D)
    (bal : (2^a+1)*2^z*(∏ q∈S,(q+1)) = 2^(a+1)*D*(∏ q∈S,q)) :
    (2^a+1)*2^(z+k)*(∏ q∈S.erase p,(q+1)) =
      2^(a+1)*((D/d)*p)*(∏ q∈S.erase p,q) := by
  rw [← mul_prod_erase S (fun q : ℕ => q+1) hp, ← mul_prod_erase S (fun q : ℕ => q) hp] at bal
  have D_eq := Nat.div_mul_cancel div
  apply Nat.eq_of_mul_eq_mul_left dpos
  calc
    d*((2^a+1)*2^(z+k)*(∏ q∈S.erase p,(q+1))) =
      (2^a+1)*2^z*((p+1)*(∏ q∈S.erase p,(q+1))) := by rw [shape,pow_add]; ring
    _ = 2^(a+1)*D*(p*(∏ q∈S.erase p,q)) := bal
    _ = 2^(a+1)*((D/d)*d)*(p*(∏ q∈S.erase p,q)) := by rw [D_eq]
    _ = d*(2^(a+1)*((D/d)*p)*(∏ q∈S.erase p,q)) := by ring


end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

/-- The simple factors consumed by this successor. -/
def used (p : ℕ) := ((p+1).primeFactors.erase 2).erase 3

theorem used_iff {p c : ℕ} : c ∈ used p ↔ c.Prime ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ∣ p+1 := by
  simp only [used,mem_erase,Nat.mem_primeFactors]
  have : p+1 ≠ 0 := by omega
  tauto

/-- The search can preload 37, or 19,23,31, before starting at 4. No order
assumption between already open primes and future primes is required. -/
theorem least_consumes_open {O S : Finset ℕ} {p : ℕ} (hp : p∈S)
    (least : ∀ q∈S,p≤q) (pr : p.Prime) (p5 : 5≤p)
    (children : ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∈O∪S) :
    used p ⊆ O := by
  intro c hc
  obtain ⟨prime,c2,c3,div⟩ := used_iff.mp hc
  rcases mem_union.mp (children p hp c prime c2 c3 div) with old|future
  · exact old
  · have small := two_mul_le prime c2 pr (by omega) div
    have := least c future
    omega

/-- Squarefreeness of the odd factors other than 3 gives the exact
candidate shape, including the case with no simple factors. -/
theorem candidate_shape {p : ℕ}
    (square : ∀ c, c.Prime → c≠2 → c≠3 → ¬ c*c ∣ p+1) :
    p+1 = 2^(p+1).factorization 2 * 3^(cost p) * ∏ c∈used p,c := by
  classical
  let f := fun c : ℕ => c^(p+1).factorization c
  have all : (p+1).primeFactors ⊆ insert 2 (insert 3 (used p)) := by
    intro c hc
    by_cases e : c=2
    · simp [e]
    by_cases t : c=3
    · simp [t]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨t,mem_erase.mpr ⟨e,hc⟩⟩))
  have same : ∏ c∈(p+1).primeFactors,f c = ∏ c∈insert 2 (insert 3 (used p)),f c := by
    apply Finset.prod_subset all
    intro c _ hn
    have zero : (p+1).factorization c=0 := Finsupp.notMem_support_iff.mp hn
    simp [f,zero]
  have first : 2 ∉ insert 3 (used p) := by simp [used]
  have second : 3 ∉ used p := by simp [used]
  have unweighted : ∏ c∈used p,f c = ∏ c∈used p,c := by
    apply prod_congr rfl
    intro c hc
    obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
    have positive := pr.factorization_pos_of_dvd (by omega : p+1≠0) dv
    have less : (p+1).factorization c < 2 := by
      by_contra! h
      have dbl := (pr.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mpr h
      exact square c pr c2 c3 (by simpa only [pow_two] using dbl)
    simp [f,show (p+1).factorization c=1 by omega]
  calc
    p+1 = ∏ c∈(p+1).primeFactors,f c := Nat.prod_primeFactors_pow_factorization (by omega)
    _ = ∏ c∈insert 2 (insert 3 (used p)),f c := same
    _ = _ := by rw [prod_insert first,prod_insert second,unweighted]; simp [f,cost,mul_assoc]

/-- Erasing a chosen supplier removes each simple factor it consumed from
the open set. Unique supply prevents any remaining successor from using it. -/
theorem remaining_children {O S : Finset ℕ} {p : ℕ} (hp : p∈S)
    (children : ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∈O∪S)
    (unique : ∀ q∈S, ∀ r∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∣r+1 → q=r) :
    ∀ q∈S.erase p, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 →
      c∈insert p (O \ used p) ∪ S.erase p := by
  intro q hq c prime c2 c3 dv
  obtain ⟨ne,hs⟩ := mem_erase.mp hq
  rcases mem_union.mp (children q hs c prime c2 c3 dv) with old|future
  · refine mem_union_left _ (mem_insert_of_mem (mem_sdiff.mpr ⟨old,?_⟩))
    intro hu
    exact ne (unique q hs p hp c prime c2 c3 dv (used_iff.mp hu).2.2.2)
  · by_cases e : c=p
    · exact mem_union_left _ (mem_insert.mpr (Or.inl e))
    · exact mem_union_right _ (mem_erase.mpr ⟨e,future⟩)

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

def denominator (b : ℕ) (O : Finset ℕ) := 257*3^b*(∏ c∈O,c)
def oddPart (p : ℕ) := 3^(cost p)*(∏ c∈used p,c)

theorem oddPart_pos (p : ℕ) : 0 < oddPart p :=
  Nat.mul_pos (by positivity) (Finset.prod_pos fun c hc => (used_iff.mp hc).1.pos)

/-- The exact division in the implementation is justified by the product
of the current open primes and the remaining three-adic budget. -/
theorem denominator_step {O : Finset ℕ} {p b : ℕ} (sub : used p ⊆ O)
    (fresh : p ∉ O) (budget : cost p ≤ b) :
    oddPart p ∣ denominator b O ∧
    (denominator b O / oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) := by
  have hp : 3^b = 3^(b-cost p)*3^(cost p) := by rw [←pow_add,Nat.sub_add_cancel budget]
  have hs : (∏ c∈O \ used p,c)*(∏ c∈used p,c) = ∏ c∈O,c := Finset.prod_sdiff sub
  have eq : denominator b O = denominator (b-cost p) (O \ used p)*oddPart p := by
    unfold denominator oddPart
    rw [←hs,hp]
    ring
  refine ⟨⟨_,eq.trans (Nat.mul_comm _ _)⟩,?_⟩
  rw [eq,Nat.mul_div_cancel _ (oddPart_pos p)]
  have fn : p∉O \ used p := fun h => fresh (mem_sdiff.mp h).1
  simp only [denominator,prod_insert fn]
  ring

def recipients (x : Pattern) := x.ones+x.twos+x.threes+x.fours+x.fives

/-- This identifies the number of paths charged by the C++ horizon to the
number of positive three-adic recipients in the actual remaining set. -/
theorem recipient_count (S : Finset ℕ) (small : ∀ p∈S,cost p ≤ 5) :
    recipients (partition S) = (S.filter (fun p => 3∣p+1)).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [recipients,partition,count]
  | @insert p S hp ih =>
    have ih' := ih (fun q hq => small q (mem_insert_of_mem hq))
    have ple := small p (mem_insert_self _ _)
    have cases : cost p = 0 ∨ cost p = 1 ∨ cost p = 2 ∨ cost p = 3 ∨ cost p = 4 ∨ cost p = 5 := by omega
    have hd : 3∣p+1 ↔ 0<cost p := ⟨Nat.prime_three.factorization_pos_of_dvd (by omega),
      fun v => Nat.dvd_of_factorization_pos v.ne'⟩
    simp only [recipients,partition] at ih' ⊢
    simp only [count_insert hp,filter_insert]
    by_cases v : 3∣p+1
    · have pos := hd.mp v
      simp [v,hp,←ih']
      rcases cases with h|h|h|h|h|h <;> simp [h] at * <;> omega
    · have zero : cost p=0 := by have hn := mt hd.mpr v; omega
      simp [v,zero,ih']

theorem listed_once : presentPatterns.Nodup ∧ absentPatterns.Nodup := by decide

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

/-- Every state records the unexpanded actual prime set. The integer equation,
rather than the output of an external program, constrains each transition. -/
structure State (a z b : ℕ) (O S : Finset ℕ) : Prop where
  old : ∀ r∈O,r.Prime ∧ 5≤r
  future : ∀ r∈S,r.Prime ∧ 5≤r
  disjoint : Disjoint O S
  no257 : ∀ r∈S,¬257∣r+1
  total : ∑ r∈S,cost r = b
  balance : (2^a+1)*2^z*(∏ r∈S,(r+1)) = 2^(a+1)*denominator b O*(∏ r∈S,r)

private theorem ordinary_budget {a z b c : ℕ} {O S : Finset ℕ}
    (state : State a z b O S) (pr : c.Prime) (c2 : c≠2) (c3 : c≠3) (c257 : c≠257) :
    ∑ r∈S,(r+1).factorization c ≤ if c∈O∪S then 1 else 0 := by
  let P := O∪S
  have primes (r : ℕ) (hr : r∈P) : r.Prime := by
    rcases mem_union.mp hr with ho|hs
    · exact (state.old r ho).1
    · exact (state.future r hs).1
  have prodpos : (∏ r∈P,r) ≠ 0 := (Finset.prod_pos (fun r hr => (primes r hr).pos)).ne'
  have incpos : (∏ r∈S,(r+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have countP : (∏ r∈P,r).factorization c = if c∈P then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun r hr => (primes r hr).ne_zero)]
    calc
      _ = ∑ r∈P, if r=c then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro r hr
        simp [(primes r hr).factorization,Finsupp.single_apply,eq_comm]
      _ = _ := by simp
  have nodiv : ¬c ∣ 2^(a+1)*257*3^b := by
    intro dv
    rcases pr.dvd_mul.mp dv with v|v
    · rcases pr.dvd_mul.mp v with t|t
      · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow t))
      · exact c257 ((Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 257)).mp t)
    · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow v))
  have eq : (2^a+1)*2^z*(∏ r∈S,(r+1)) = (2^(a+1)*257*3^b)*(∏ r∈P,r) := by
    rw [state.balance,show (∏r∈P,r)=(∏r∈O,r)*(∏r∈S,r) from prod_union state.disjoint]
    unfold denominator
    ring
  have valuations := congrArg (fun x : ℕ => x.factorization c) eq
  rw [Nat.factorization_mul (by positivity : (2^a+1)*2^z≠0) incpos,
    Nat.factorization_mul (by positivity : 2^(a+1)*257*3^b≠0) prodpos,
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nodiv,
    zero_add,countP,Nat.factorization_prod_apply (fun _ _ => by omega)] at valuations
  change _ ≤ if c∈P then 1 else 0
  omega

/-- The right side of the exact state equation contains every open or future
ordinary prime just once. This rules out both repeated use and squares. -/
theorem graph {a z b : ℕ} {O S : Finset ℕ} (state : State a z b O S) :
    (∀ p∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣p+1 → c∈O∪S) ∧
    (∀ p∈S, ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣p+1 → c∣q+1 → p=q) ∧
    (∀ p∈S, ∀ c, c.Prime → c≠2 → c≠3 → ¬ c*c∣p+1) := by
  have one {c p : ℕ} (hp : p∈S) (pr : c.Prime) (c2 : c≠2) (c3 : c≠3) (dv : c∣p+1) :=
    ordinary_budget state pr c2 c3 (fun he => state.no257 p hp (he ▸ dv))
  have bound {c p : ℕ} (hp : p∈S) : (p+1).factorization c ≤ ∑ r∈S,(r+1).factorization c :=
    Finset.single_le_sum (f := fun r => (r+1).factorization c) (fun _ _ => Nat.zero_le _) hp
  refine ⟨?_,?_,?_⟩
  · intro p hp c pr c2 c3 dv
    by_contra hn
    have l := one hp pr c2 c3 dv
    have h := bound (c:=c) hp
    have pos := pr.factorization_pos_of_dvd (by omega : p+1≠0) dv
    rw [if_neg hn] at l
    omega
  · intro p hp q hq c pr c2 c3 vp vq
    by_contra hn
    have l := one hp pr c2 c3 vp
    have ppos := pr.factorization_pos_of_dvd (by omega : p+1≠0) vp
    have qpos := pr.factorization_pos_of_dvd (by omega : q+1≠0) vq
    have erased := Finset.single_le_sum (f := fun r => (r+1).factorization c)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨Ne.symm hn,hq⟩ : q ∈ S.erase p)
    rw [← add_sum_erase S (fun r => (r+1).factorization c) hp] at l
    split at l <;> omega
  · intro p hp c pr c2 c3 sq
    have l := one hp pr c2 c3 ((dvd_mul_right c c).trans sq)
    have h := bound (c:=c) hp
    have high := (pr.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mp
      (show c^2 ∣ p+1 by simpa only [pow_two] using sq)
    split at l <;> omega

theorem advance {a z b p : ℕ} {O S : Finset ℕ} (state : State a z b O S)
    (hp : p∈S) (least : ∀ q∈S,p≤q) :
    0<(p+1).factorization 2 ∧
    used p ⊆ O ∧
    p+1 = 2^(p+1).factorization 2 * oddPart p ∧
    oddPart p ∣ denominator b O ∧
    (denominator b O / oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) ∧
    State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) := by
  obtain ⟨closure,_,sq⟩ := graph state
  obtain ⟨pr,p5⟩ := state.future p hp
  have odd := (pr.eq_two_or_odd).resolve_left (by omega)
  have even : 2∣p+1 := by omega
  have two := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have sub := least_consumes_open hp least pr p5 closure
  have shape : p+1 = 2^(p+1).factorization 2 * oddPart p := by
    simpa only [oddPart,mul_assoc] using candidate_shape (sq p hp)
  have cb := (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hp).trans state.total.le
  obtain ⟨div,dstep⟩ := denominator_step sub (fun ho => Finset.disjoint_left.mp state.disjoint ho hp) cb
  have next := erase_balance hp shape (oddPart_pos p) div state.balance
  rw [dstep] at next
  refine ⟨two,sub,shape,div,dstep,?_,?_,?_,?_,?_,next⟩
  · intro q hq
    rcases mem_insert.mp hq with rfl|ho
    · exact state.future _ hp
    · exact state.old _ (mem_sdiff.mp ho).1
  · exact fun q hq => state.future q (mem_of_mem_erase hq)
  · apply Finset.disjoint_left.mpr
    intro q old future
    rcases mem_insert.mp old with rfl|ho
    · exact (mem_erase.mp future).1 rfl
    · exact Finset.disjoint_left.mp state.disjoint (mem_sdiff.mp ho).1 (mem_of_mem_erase future)
  · exact fun q hq => state.no257 q (mem_of_mem_erase hq)
  · have h := state.total
    rw [← add_sum_erase S cost hp] at h
    omega

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

abbrev InitialPrime (T : Finset ℕ) :=
  ∀ p∈T,p.Prime ∧ p≠2 ∧ p∉({3,5,7,11,17,19,43,67,83,257,331,661}:Finset ℕ)

private theorem initial_prime {T : Finset ℕ} (h : InitialPrime T) {p : ℕ} (hp : p∈T) :
    p.Prime ∧ 5 ≤ p := by
  obtain ⟨pr,n2,excluded⟩ := h p hp
  have n3 : p≠3 := fun he => excluded (by rw [he]; decide)
  have n4 : p≠4 := fun he => (by have hh : (4:ℕ).Prime := he ▸ pr; norm_num at hh)
  exact ⟨pr,by have := pr.two_le; omega⟩

theorem present_state {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀ p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T) :
    State a 22 5 {37} (T.erase 37) ∧ partition (T.erase 37) ∈ presentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.present_root bal budget h37
  refine ⟨⟨?_,fun p hp => initial_prime h (mem_of_mem_erase hp),?_,
    fun p hp => no257 p (mem_of_mem_erase hp),sum,?_⟩,(present bal budget h37).2⟩
  · intro p hp
    have := mem_singleton.mp hp
    subst p; decide
  · simp
  · simpa only [show denominator 5 {37}=2310687 by decide] using eq

theorem absent_state {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀ p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h23 : 23∈T) (h31 : 31∈T) :
    let S := (T.erase 23).erase 31
    State a 29 4 {19,23,31} S ∧ partition S ∈ absentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.absent_root bal budget h23 h31
  let S := (T.erase 23).erase 31
  have inc : S⊆T := fun _ hp => mem_of_mem_erase (mem_of_mem_erase hp)
  refine ⟨⟨?_,fun _ hp => initial_prime h (inc hp),?_,fun p hp => no257 p (inc hp),sum,?_⟩,
    (absent bal budget h23 h31).2⟩
  · intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> decide
  · apply Finset.disjoint_left.mpr
    intro p ho hf
    simp only [mem_insert,mem_singleton] at ho
    rcases ho with rfl|rfl|rfl
    · exact (h 19 (inc hf)).2.2 (by decide)
    · exact (mem_erase.mp (mem_of_mem_erase hf)).1 rfl
    · exact (mem_erase.mp hf).1 rfl
  · simpa only [show denominator 4 {19,23,31}=282007899 by decide] using eq

/-- An empty actual remainder necessarily triggers the recorded exact-terminal
condition. The census requires the count of such terminal hits to be zero. -/
theorem terminal {a z b : ℕ} {O : Finset ℕ} (ha : 0<a) (state : State a z b O ∅) :
    b=0 ∧ z=a+1 ∧ denominator b O=2^a+1 ∧ 2*denominator b O-2^z=2 := by
  have bzero : b=0 := by simpa using state.total.symm
  have nodvd : ¬2 ∣ denominator b O := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with v|v
    · rcases Nat.prime_two.dvd_mul.mp v with w|w
      · exact (by decide : ¬2∣257) w
      · exact (by decide : ¬2∣3) (Nat.prime_two.dvd_of_dvd_pow w)
    · obtain ⟨p,hp,dv⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp v
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (state.old p hp).1).mp dv
      have := (state.old p hp).2
      omega
  have E : (2^a+1)*2^z=2^(a+1)*denominator b O := by simpa using state.balance
  have nodvd1 : ¬2∣2^a+1 := by
    have even : 2∣(2:ℕ)^a := dvd_pow_self _ (by omega)
    omega
  have hd : denominator b O≠0 := fun he => nodvd (by simp [he])
  have val := congrArg (fun n : ℕ => n.factorization 2) E
  simp [Nat.factorization_mul (show 2^a+1≠0 by omega) (show (2:ℕ)^z≠0 by positivity),
    Nat.factorization_mul (show (2:ℕ)^(a+1)≠0 by positivity) hd,
    Nat.factorization_eq_zero_of_not_dvd nodvd1,Nat.factorization_eq_zero_of_not_dvd nodvd,
    Nat.factorization_pow,Nat.prime_two.factorization] at val
  have zeq : z=a+1 := val
  rw [zeq,mul_comm (2^a+1)] at E
  have deq : denominator b O = 2^a+1 := (Nat.eq_of_mul_eq_mul_left (by positivity) E).symm
  refine ⟨bzero,zeq,deq,?_⟩
  rw [zeq,deq,pow_succ]
  omega

end OMA.ElevenPartitionBridge

namespace ElevenCensusState

def W (p : ℕ) : ℚ := ((p:ℚ)+1)/p
theorem lower_prime (N D p : ℕ) (upper : N*(p+1)<2*D*p) :
    N/(2*D-N)<p := by
  have same : N<2*D := by
    by_contra! rev
    have := Nat.mul_le_mul_right p rev
    nlinarith
  apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt same)).mpr
  rw [Nat.mul_sub]
  have bound : p*N+N<p*(2*D) := by nlinarith only [upper]
  omega
theorem from_integer_balance (H V N D : ℕ) (T : Finset ℕ) (le : H≤V) (hd : 0<D)
    (positive : ∀ p∈T, 0<p)
    (balance : (V+1)*N*(∏ p∈T, (p+1)) = 2*V*D*(∏ p∈T, p)) :
    2*(D:ℚ)*(H:ℚ)/((H:ℚ)+1) ≤ (N:ℚ)*∏ p∈T, W p ∧
    (N:ℚ)*∏ p∈T, W p < 2*D := by
  let A : ℚ := ∏p∈T, ((p:ℚ)+1)
  let B : ℚ := ∏p∈T, (p:ℚ)
  have hB : 0<B := Finset.prod_pos (fun p hp => by exact_mod_cast positive p hp)
  have bal : ((V:ℚ)+1)*N*A = 2*V*D*B := by
    have cast := congrArg (Nat.cast : ℕ → ℚ) balance
    push_cast at cast
    exact cast
  have exact : (N:ℚ)*∏p∈T, W p = 2*(V:ℚ)*D/((V:ℚ)+1) := by
    change (N:ℚ)*∏p∈T, (((p:ℚ)+1)/(p:ℚ)) = _
    rw [Finset.prod_div_distrib]
    change (N:ℚ)*(A/B) = _
    apply (eq_div_iff (by positivity : (V:ℚ)+1≠0)).mpr
    apply (mul_left_inj' (ne_of_gt hB)).mp
    field_simp [ne_of_gt hB]
    linarith only [bal,show (N:ℚ)*A*((V:ℚ)+1) = ((V:ℚ)+1)*N*A by ring]
  rw [exact]
  have hD : (0:ℚ)<D := by exact_mod_cast hd
  have hle : (H:ℚ)≤V := by exact_mod_cast le
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hle hD.le]
  · apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
end ElevenCensusState

/- Candidate-specific path inequality for the exponent-eleven census. The underlying
finite path argument is adapted from MatriX- (PR #42675), using @studer's path_bound.
The open set need not be a prefix of the complete ordered support. -/
namespace ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private theorem aw_ge (p : Nat) : 1 ≤ AW p := by
  unfold AW
  exact le_add_of_nonneg_right (by positivity)
private theorem aw_pos (p : Nat) : 0 < AW p := by
  have := aw_ge p
  linarith
private theorem bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p :=
  (aw_ge p).trans (one_add_le_B hp)
private theorem bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by
  have := bw_ge hp
  linarith
private theorem child_lt {p c : Nat} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p+1) : c < p := by
  have hh := two_mul_le hc hc2 hp hp2 hd
  have hc' := hc.two_le
  omega

/-- Once every possible supplier of an open prime r has been proved at least L r,
its remaining path costs at most BW (L r). All other paths start at Mersenne
primes or primes with successor supported on two and three. -/
theorem weight_by_roots (O T : Finset ℕ) (L : ℕ → ℕ) (smooth mers : ℚ)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p)
    (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 →
        c ∣ p+1 → c ∣ p'+1 → p = p')
    (hL : ∀ r ∈ O, 2 ≤ L r)
    (hsupplier : ∀ r ∈ O, ∀ p ∈ T, r ∣ p+1 → L r ≤ p)
    (hsmooth : ∀ R ⊆ T, (∀ p ∈ R, 3 ∣ p+1 ∧ ∃ k j : ℕ, p+1 = 2^k*3^j) →
        ∏ p ∈ R, BW p ≤ smooth)
    (hmers : ∀ R ⊆ T, (∀ p ∈ R, ∃ k : ℕ, p+1 = 2^k) →
        ∏ p ∈ R, BW p ≤ mers) :
    (∏ p ∈ T, AW p) ≤ (∏ r ∈ O, BW (L r)) * (smooth * mers) := by
  classical
  have hnot : ∀ p ∈ T, p ∉ O := fun p hp ho => Finset.disjoint_left.mp hdis ho hp
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset Nat)
  let f : Nat → Nat := fun p => if p ∈ O then 1 else g p
  let β : Nat → ℚ := fun p => if p ∈ O then AW p * BW (L p) else BW p
  have hmem : ∀ p ∈ O ∪ T, 5 ≤ p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (hO p hp).2
    · exact (hT p hp).2
  have hone : 1 ∉ O ∪ T := fun hh => by have := hmem 1 hh; omega
  have hf : ∀ p ∈ T, f p = g p := fun p hp => if_neg (hnot p hp)
  have hchild : ∀ p ∈ T, g p ≠ 1 → g p ∈ O ∪ T := by
    intro p hp hne
    obtain ⟨hpr,h2,h3⟩ := (hg p).2.2.1 hne
    exact hchildren p hp _ hpr h2 (by simpa using h3) (hg p).1
  have hβ : ∀ p ∈ O ∪ T, AW p ≤ β p := by
    intro p hp
    by_cases ho : p ∈ O
    · change AW p ≤ if p ∈ O then AW p * BW (L p) else BW p
      rw [if_pos ho]
      have hb := bw_ge (hL p ho)
      nlinarith [mul_nonneg (aw_pos p).le (sub_nonneg.mpr hb)]
    · simpa [β,ho,AW,BW] using (one_add_le_B (p := p) (by have := hmem p hp; omega))
  have hpath := path_bound f β (O ∪ T).card (O ∪ T) rfl
    (fun p hp => by have := hmem p hp; omega)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun he => hone (by simpa [f,ho,he] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      rw [hf p ht]
      exact child_lt (hT p ht).1 (by have := hmem p hp; omega) hc hc2 (hg p).1)
    (fun p hp p' hp' hfp he => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ho' : p' ∉ O := by
        intro ho'
        have hfp' : f p' ∈ O ∪ T := he ▸ hfp
        exact hone (by simpa [f,ho'] using hfp')
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have ht' := (Finset.mem_union.mp hp').resolve_left ho'
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,hc3⟩ := (hg p).2.2.1 hne
      have he' : g p = g p' := by simpa [f,ho,ho'] using he
      exact hunique p ht p' ht' _ hc hc2 (by simpa using hc3) (hg p).1 (by rw [he']; exact (hg p').1))
    (fun p hp => hβ p hp)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      have hd := two_mul_le hc hc2 (hT p ht).1 (by have := hmem p hp; omega) (hg p).1
      rw [hf p ht]
      change AW (g p) * β p ≤ β (g p)
      rw [show β p = BW p from if_neg ho]
      by_cases hco : g p ∈ O
      · rw [show β (g p) = AW (g p) * BW (L (g p)) from if_pos hco]
        have hmax : L (g p) ≤ p := hsupplier _ hco _ ht (hg p).1
        exact mul_le_mul_of_nonneg_left (B_anti (hL _ hco) hmax) (aw_pos _).le
      · rw [show β (g p) = BW (g p) from if_neg hco]
        exact B_step hc.two_le hd)
  let R := T.filter (fun p => g p = 1)
  have hroot : (O ∪ T).filter (fun p => f p ∉ O ∪ T) = O ∪ R := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
      apply Finset.mem_union.mpr
      rcases Finset.mem_union.mp hp with ho | ht
      · exact Or.inl ho
      · right
        apply Finset.mem_filter.mpr
        refine ⟨ht,?_⟩
        by_contra he
        exact hn (by rw [hf p ht]; exact hchild p ht he)
    · intro hp
      apply Finset.mem_filter.mpr
      rcases Finset.mem_union.mp hp with ho | hr
      · exact ⟨Finset.mem_union.mpr (Or.inl ho),by simpa [f,ho] using hone⟩
      · obtain ⟨ht,hg1⟩ := Finset.mem_filter.mp hr
        exact ⟨Finset.mem_union.mpr (Or.inr ht),by rw [hf p ht,hg1]; exact hone⟩
  have hR : R ⊆ T := Finset.filter_subset _ _
  have hdisR : Disjoint O R := Finset.disjoint_left.mpr (fun p hp hr =>
    Finset.disjoint_left.mp hdis hp (hR hr))
  have hBO : (∏ p ∈ O, β p) =
      (∏ p ∈ O, AW p) * ∏ p ∈ O, BW (L p) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp => if_pos hp)
  have hBR : (∏ p ∈ R, β p) = ∏ p ∈ R, BW p := by
    exact Finset.prod_congr rfl (fun p hp => if_neg (hnot p (hR hp)))
  change (∏ p ∈ O ∪ T, AW p) ≤ ∏ p ∈ (O ∪ T).filter (fun p => f p ∉ O ∪ T), β p at hpath
  rw [hroot, Finset.prod_union hdis, Finset.prod_union hdisR, hBO,hBR] at hpath
  have hOpos : 0 < ∏ p ∈ O, AW p := Finset.prod_pos (fun p _ => aw_pos p)
  have hTbound : (∏ p ∈ T, AW p) ≤
      (∏ p ∈ O, BW (L p)) * ∏ p ∈ R, BW p := by
    apply le_of_mul_le_mul_left _ hOpos
    rwa [← mul_assoc]
  let R3 := R.filter (fun p => 3 ∣ p+1)
  let RM := R.filter (fun p => ¬ 3 ∣ p+1)
  have hR3 : R3 ⊆ T := (Finset.filter_subset _ _).trans hR
  have hRM : RM ⊆ T := (Finset.filter_subset _ _).trans hR

  have hb3 : (∏ p ∈ R3, BW p) ≤ smooth := by
    apply hsmooth R3 hR3
    intro p hp
    have hr := (Finset.mem_filter.mp hp).1
    have hg1 := (Finset.mem_filter.mp hr).2
    refine ⟨(Finset.mem_filter.mp hp).2, two_pow_mul_pow_of_odd_primes_eq (by omega) ?_⟩
    intro c hc hc2 hd
    simpa using (hg p).2.1 hg1 c hc hc2 hd
  have hbM : (∏ p ∈ RM, BW p) ≤ mers := by
    apply hmers RM hRM
    intro p hp
    have hr := (Finset.mem_filter.mp hp).1
    have hg1 := (Finset.mem_filter.mp hr).2
    have h3 := (Finset.mem_filter.mp hp).2
    apply two_pow_of_no_odd_prime
    intro c hc hc2 hd
    have hc3 : c = 3 := by simpa using (hg p).2.1 hg1 c hc hc2 hd
    exact h3 (hc3 ▸ hd)
  have hsplit : (∏ p ∈ R, BW p) =
      (∏ p ∈ R3, BW p) * ∏ p ∈ RM, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => 3 ∣ p+1) BW).symm
  have hRMnonneg : 0 ≤ ∏ p ∈ RM, BW p :=
    Finset.prod_nonneg (fun p hp => (bw_pos (by have := (hT p (hRM hp)).2; omega)).le)
  have hsmoothnonneg : 0 ≤ smooth := by
    apply le_trans _ hb3
    exact Finset.prod_nonneg (fun p hp => (bw_pos (by have := (hT p (hR3 hp)).2; omega)).le)
  have hRcap : (∏ p ∈ R, BW p) ≤ smooth * mers := by
    rw [hsplit]
    exact mul_le_mul hb3 hbM hRMnonneg hsmoothnonneg
  exact hTbound.trans (mul_le_mul_of_nonneg_left hRcap
    (Finset.prod_nonneg (fun p hp => (bw_pos (hL p hp)).le)))

/-- Bound the contribution of at most this many distinct roots in one valuation class,
using its smallest eligible candidate values and a common bound for the rest. -/
def rootCap (floor : ℕ) : ℕ → List ℕ → ℚ
  | 0, _ => 1
  | b+1, [] => BW floor ^ (b+1)
  | b+1, y::ys => BW y * rootCap floor b ys

private theorem rootCap_one {floor : ℕ} (hf : 2 ≤ floor) (b : ℕ) (es : List ℕ)
    (he : ∀ p ∈ es, 2 ≤ p) : 1 ≤ rootCap floor b es := by
  induction b generalizing es with
  | zero => simp [rootCap]
  | succ b ih =>
    cases es with
    | nil => exact one_le_pow₀ (bw_ge hf)
    | cons y ys =>
      exact one_le_mul_of_one_le_of_one_le (bw_ge (he y (by simp)))
        (ih ys (fun p hp => he p (by simp [hp])))

theorem rootCap_sound {floor : ℕ} (hf : 2 ≤ floor) (b : ℕ) (es : List ℕ) (R : Finset ℕ)
    (he : ∀ p ∈ es, 2 ≤ p ∧ p ≤ floor) (horder : es.Pairwise (· ≤ ·))
    (hcard : R.card ≤ b) (hcover : ∀ p ∈ R, p ∈ es ∨ floor ≤ p) :
    ∏ p ∈ R, BW p ≤ rootCap floor b es := by
  classical
  induction b generalizing es R with
  | zero =>
    have hr : R = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hr,rootCap]
  | succ b ih =>
    cases es with
    | nil =>
      apply prod_le_pow_of_card (bw_ge hf) _ hcard
      intro q hq
      have hh : floor ≤ q := by simpa using hcover q hq
      exact ⟨(bw_pos (hf.trans hh)).le, B_anti hf hh⟩
    | cons y ys =>
      have hy := he y (by simp)
      have hys : ∀ t ∈ ys, 2 ≤ t ∧ t ≤ floor := fun t ht => he t (by simp [ht])
      obtain ⟨hord,htail⟩ := List.pairwise_cons.mp horder
      by_cases hnon : R.Nonempty
      · obtain ⟨q,hq,hpick⟩ : ∃ q ∈ R, y ∈ R → q = y := by
          by_cases h : y ∈ R
          · exact ⟨y,h,fun _ => rfl⟩
          · obtain ⟨q,hq⟩ := hnon
            exact ⟨q,hq,fun hyR => (h hyR).elim⟩
        have hyq : y ≤ q := by
          rcases hcover q hq with h | hfar
          · rcases List.mem_cons.mp h with eq | ht
            · exact le_of_eq eq.symm
            · exact hord _ ht
          · exact hy.2.trans hfar
        have hnext := ih ys (R.erase q) hys htail (by
          rw [Finset.card_erase_of_mem hq]; omega) (by
          intro p hp
          obtain ⟨hne,hpr⟩ := Finset.mem_erase.mp hp
          rcases hcover p hpr with hi | hfar
          · rcases List.mem_cons.mp hi with hy' | ht
            · subst p
              exact (hne (hpick hpr).symm).elim
            · exact Or.inl ht
          · exact Or.inr hfar)
        rw [← Finset.mul_prod_erase R BW hq]
        apply mul_le_mul (B_anti hy.1 hyq) hnext _ (bw_pos hy.1).le
        apply Finset.prod_nonneg
        intro p hp
        rcases hcover p (Finset.mem_of_mem_erase hp) with hh | hh
        · exact (bw_pos (he p hh).1).le
        · exact (bw_pos (hf.trans hh)).le
      · have hr : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnon
        rw [hr, Finset.prod_empty]
        exact rootCap_one hf _ _ fun p hp => (he p hp).1


end ElevenForest

namespace ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem geometric_far_weight (O T : Finset ℕ) (C b : ℕ) (c4 : 4≤C)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∣ p'+1 → p=p')
    (hcost : (T.filter (fun p => 3 ∣ p+1)).card ≤ b) (far : ∀ p ∈ T, C<p) :
    (∏ p ∈ T, AW p) ≤ (((C:ℚ)+2)/(C:ℚ))^(O.card+b) * (((C:ℚ)+1)/((C:ℚ)-3)) := by
  classical
  let X := C+1
  let M := ((C:ℚ)+1)/((C:ℚ)-3)
  have x2 : 2≤X := by dsimp [X]; omega
  have graph := weight_by_roots O T (fun _ => X) ((BW X)^b) M hO hT hdis hchildren hunique
    (fun _ _ => x2) (fun _ _ p hp _ => by have := far p hp; dsimp [X]; omega) (by
      intro R hr smooth
      apply prod_le_pow_of_card (bw_ge x2)
      · intro p hp
        have hle : X≤p := by have := far p (hr hp); dsimp [X]; omega
        exact ⟨(bw_pos (x2.trans hle)).le,B_anti x2 hle⟩
      · refine (Finset.card_le_card ?_).trans hcost
        intro p hp
        exact Finset.mem_filter.mpr ⟨hr hp,(smooth p hp).1⟩) (by
      intro R hr mers
      apply tail_bound R.card R C rfl c4 (fun p hp => (far p (hr hp)).le)
      intro p hp q hq lt
      obtain ⟨k,hk⟩ := mers p hp
      obtain ⟨l,hl⟩ := mers q hq
      have kl : k<l := by
        by_contra! hn
        have := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hn
        omega
      have pw := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : k+1≤l)
      rw [pow_succ] at pw
      omega)
  have bval : BW X = ((C:ℚ)+2)/(C:ℚ) := by
    unfold BW X
    push_cast
    congr 1 <;> ring
  simpa only [Finset.prod_const, bval, ←mul_assoc, ←pow_add, M] using graph

end ElevenForest

/- The integer horizon in the exponent-eleven partition search. -/
namespace ElevenHorizon

def horizon (H D N h : ℕ) : ℕ :=
  let G := 2*H*D - (H+1)*N
  let A := (2*h+4)*(2*H*D)
  (A+G-1)/G+1

theorem horizon_mul (H D N h : ℕ) (hg : (H+1)*N < 2*H*D) :
    (2*h+4)*(2*H*D) < (horizon H D N h + 1)*(2*H*D - (H+1)*N) := by
  let G := 2*H*D - (H+1)*N
  let A := (2*h+4)*(2*H*D)
  have pos : 0<G := Nat.sub_pos_of_lt hg
  have hle : A ≤ A+G-1 := by omega
  have hdiv : A/G ≤ (A+G-1)/G := Nat.div_le_div_right hle
  have hlt : A < G*(A/G+1) := Nat.lt_mul_div_succ _ pos
  change A < ((A+G-1)/G+1+1)*G
  rw [Nat.mul_comm _ G]
  exact hlt.trans_le (Nat.mul_le_mul_left G (by omega))

theorem path_cap (X : ℚ) (h : ℕ) (hx : 4<X) :
    (X-(2*(h:ℚ)+4))*((X+1)/(X-1))^h ≤ X-4 := by
  have step (A : ℚ) (ha : 0≤A) : (X-A-2)*((X+1)/(X-1)) ≤ X-A := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by linarith : 0<X-1)).mpr
    nlinarith
  have hp : 0≤(X+1)/(X-1) := div_nonneg (by linarith) (by linarith)
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.cast_succ, pow_succ]
    calc
      _ = ((X-(2*(h:ℚ)+4)-2)*((X+1)/(X-1)))*((X+1)/(X-1))^h := by ring
      _ ≤ (X-(2*(h:ℚ)+4))*((X+1)/(X-1))^h :=
        mul_le_mul_of_nonneg_right (step _ (by positivity)) (pow_nonneg hp _)
      _ ≤ X-4 := ih

theorem no_solution_beyond (H D N h : ℕ) (hd : 0<D) (hH : 0<H) (hn : 0<N)
    (gap : (H+1)*N < 2*H*D) (W : ℚ)
    (hcap : let X : ℚ := horizon H D N h+1
        W ≤ ((X+1)/(X-1))^h * (X/(X-4))) :
    (N:ℚ)*W < 2*D*(H:ℚ)/((H:ℚ)+1) := by
  let X : ℚ := (horizon H D N h : ℚ)+1
  let A : ℚ := 2*(h:ℚ)+4
  let B : ℚ := 2*(H:ℚ)*(D:ℚ)
  let Y : ℚ := ((H:ℚ)+1)*(N:ℚ)
  have hx : 0<X := by dsimp [X]; positivity
  have hy : 0<Y := by dsimp [Y]; positivity
  have hb : 0<B := by dsimp [B]; positivity
  have hh := horizon_mul H D N h gap
  have cast : (2*(h:ℚ)+4)*(2*(H:ℚ)*D) < ((horizon H D N h:ℚ)+1)*((2*(H:ℚ)*D)-((H:ℚ)+1)*N) := by
    have hh' : (((2*h+4)*(2*H*D) : ℕ) : ℚ) <
      (((horizon H D N h+1)*(2*H*D-(H+1)*N) : ℕ) : ℚ) := by exact_mod_cast hh
    push_cast [Nat.cast_sub gap.le] at hh'
    exact hh'
  have gap' : A*B < X*(B-Y) := cast
  have xy : X*Y>0 := mul_pos hx hy
  have hab : A*B < X*B := by nlinarith only [gap',xy]
  have xa : A < X := (mul_lt_mul_iff_left₀ hb).mp hab
  have ax4 : 4≤A := by dsimp [A]; linarith [show (0:ℚ) ≤ (h:ℚ) by positivity]
  have x4 : 4<X := ax4.trans_lt xa
  have cp : (X-A)*((X+1)/(X-1))^h ≤ X-4 := path_cap X h x4
  have wpre : W ≤ ((X+1)/(X-1))^h * (X/(X-4)) := hcap
  have wp : (X-A)*W ≤ X := calc
    _ ≤ (X-A)*(((X+1)/(X-1))^h*(X/(X-4))) := mul_le_mul_of_nonneg_left wpre (sub_nonneg.mpr xa.le)
    _ = ((X-A)*((X+1)/(X-1))^h)*(X/(X-4)) := (mul_assoc _ _ _).symm
    _ ≤ (X-4)*(X/(X-4)) := mul_le_mul_of_nonneg_right cp (div_nonneg hx.le (by linarith))
    _ = X := by field_simp [ne_of_gt (sub_pos.mpr x4)]
  have help := mul_le_mul_of_nonneg_left wp hy.le
  have cmp : (Y*W)*(X-A) < B*(X-A) := by nlinarith only [gap',help]
  have final : Y*W < B := (mul_lt_mul_iff_left₀ (sub_pos.mpr xa)).mp cmp
  apply (lt_div_iff₀ (by positivity : 0<(H:ℚ)+1)).mpr
  dsimp [Y,B] at final
  linarith only [final,show (N:ℚ)*W*((H:ℚ)+1) = ((H:ℚ)+1)*N*W by ring,
    show 2*(D:ℚ)*(H:ℚ) = 2*(H:ℚ)*D by ring]

end ElevenHorizon

/- The dyadic Mersenne tail used in the whole-branch integer census. -/
namespace Core243Large
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def dyadicCeiling (x : ℕ) := 2^((x+1).log2+1)

def mtDynamic (x : ℕ) : Frac :=
  if x<2^61-1 then mt x else ⟨dyadicCeiling x,dyadicCeiling x-4⟩

private theorem ceiling_ge {x : ℕ} (h : ¬x<2^61-1) : 8≤dyadicCeiling x := by
  have hx : 2^3≤x+1 := by omega
  have ht : 3≤(x+1).log2 := (Nat.le_log2 (by omega)).mpr hx
  exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 3≤(x+1).log2+1)

theorem dynamic_tail {x : ℕ} (large : ¬x<2^61-1) {R : Finset ℕ}
    (mers : ∀ p∈R, ∃ k : ℕ, p+1=2^k) (future : ∀ p∈R, x<p) :
    ∏ p∈R, (((p:ℚ)+1)/((p:ℚ)-1)) ≤ (dyadicCeiling x : ℚ)/((dyadicCeiling x : ℚ)-4) := by
  let n := dyadicCeiling x
  have n8 : 8≤n := ceiling_ge large
  have ge (p : ℕ) (hp : p∈R) : n-1≤p := by
    obtain ⟨k,hk⟩ := mers p hp
    have lt : x+1<2^k := by have := future p hp; omega
    have kl := (Nat.log2_lt (by omega : x+1≠0)).mpr lt
    have dv : n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have sparse (p : ℕ) (hp : p∈R) (q : ℕ) (hq : q∈R) (lt : p<q) : 2*p+1≤q := by
    obtain ⟨k,hk⟩ := mers p hp
    obtain ⟨l,hl⟩ := mers q hq
    have order : k<l := by
      by_contra! bo
      have := Nat.pow_le_pow_right (by decide : 0<2) bo
      omega
    have pw : 2^(k+1)≤2^l := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at pw
    omega
  have ht := tail_bound R.card R (n-1) rfl (by omega) ge sparse
  rw [Nat.cast_sub (by omega : 1≤n), Nat.cast_one] at ht
  convert ht using 1
  ring

theorem mersenne_dynamic (x : ℕ) (R : Finset ℕ) (hp : ∀p∈R,p.Prime)
    (hm : ∀p∈R,∃k : ℕ,p+1=2^k) (hx : ∀p∈R,x<p) :
    ∏p∈R, (((p:ℚ)+1)/((p:ℚ)-1)) ≤ (mtDynamic x).val := by
  by_cases h : x<2^61-1
  · rw [mtDynamic,if_pos h]
    exact mersenne_large x R hp hm hx
  · rw [mtDynamic,if_neg h]
    change _ ≤ (dyadicCeiling x : ℚ)/((dyadicCeiling x-4 : ℕ) : ℚ)
    rw [Nat.cast_sub (by have := ceiling_ge h; omega : 4≤dyadicCeiling x), Nat.cast_ofNat]
    exact dynamic_tail h hm hx

end Core243Large

/- A computational replay of the exponent-eleven census. No external primality oracle is used. -/
namespace OMA.ElevenCensusReplay

structure Node where
  openPrimes : List ℕ
  parts : List ℕ
  denominator : ℕ
  twos : ℕ
  first : ℕ
  deriving DecidableEq

structure Ratio where
  numerator : ℕ
  denominator : ℕ

def threshold : ℕ := 2^64

def includePath (v : Ratio) (p : ℕ) : Ratio :=
  ⟨v.numerator*(p+1),v.denominator*(p-1)⟩

def mersennes : List ℕ := [3,7,31,127,8191,131071,524287,2147483647,2305843009213693951]

def mersenneTail (first : ℕ) : Ratio :=
  if first>2305843009213693951 then
    let z := 2^(first.log2+1)
    ⟨z,z-4⟩
  else
    (mersennes.filter (fun p => first≤p)).foldl includePath ⟨2^60,2^60-1⟩

def valuation (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => if n%p=0 then 1+valuation p k (n/p) else 0

theorem valuation_correct {p : ℕ} (hp : p.Prime) (fuel n : ℕ) (hn : 0<n)
    (bound : n<p^fuel) : valuation p fuel n = n.factorization p := by
  induction fuel generalizing n with
  | zero => simp at bound; omega
  | succ k ih =>
    by_cases h : n%p=0
    · have d : p∣n := Nat.dvd_of_mod_eq_zero h
      have pos : 0<n/p := Nat.div_pos (Nat.le_of_dvd hn d) hp.pos
      have smaller : n/p<p^k := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_succ] using bound)
      have shape : p*(n/p)=n := Nat.mul_div_cancel' d
      have factor : n.factorization p = 1+(n/p).factorization p := by
        conv_lhs => rw [←shape,Nat.factorization_mul hp.ne_zero pos.ne',Finsupp.add_apply]
        simp [hp.factorization]
      rw [valuation,if_pos h,ih _ pos smaller,factor]
    · rw [valuation,if_neg h,Nat.factorization_eq_zero_of_not_dvd (fun d => h (Nat.mod_eq_zero_of_dvd d))]

def ceiling (s : Node) : ℕ :=
  let N := 2^s.twos
  let G := threshold*(2*s.denominator-N)-N
  let A := (2*(s.openPrimes.length+s.parts.length)+4)*2*threshold*s.denominator
  (A+G-1)/G+1

def floor (s : Node) : ℕ :=
  let N := 2^s.twos
  max s.first (N/(2*s.denominator-N)+1)

def excluded (present : Bool) : List ℕ :=
  [5,7,11,13,19,23,31,37,43,137,257,547]

def validShape (parts : List ℕ) (p : ℕ) : Bool :=
  let j := valuation 3 128 (p+1)
  j==0 || parts.contains j


section
open Core243Event

def scan (lo hi : ℕ) (accept : ℕ → Bool) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, z =>
    if z ≤ hi+1 then
      let tail := scan lo hi accept k (2*z)
      let p := z-1
      if lo < p && accept p then p :: tail else tail
    else []

private theorem scan_eq (lo hi : ℕ) (accept : ℕ → Bool) (k z : ℕ) :
    scan lo hi accept k z = ((doubles (hi+1) k z).map (fun z => z-1)).filter
      (fun p => decide (lo < p ∧ p ≤ hi) && accept p) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    by_cases h : z ≤ hi+1
    · have hle : z-1 ≤ hi := by omega
      simp only [scan, doubles, h, if_true, List.map_cons, List.filter_cons, hle, and_true, ih]
    · simp only [scan, doubles, h, if_false, List.map_nil, List.filter_nil]

private theorem doubles_mono {H1 H2 : ℕ} (hle : H1 ≤ H2) :
    ∀ k z x, x ∈ doubles H1 k z → x ∈ doubles H2 k z := by
  intro k
  induction k with
  | zero => intro _ _ h; simp [doubles] at h
  | succ k ih =>
    intro z x hx
    by_cases h1 : z ≤ H1
    · have h2 : z ≤ H2 := h1.trans hle
      simp only [doubles, h1, h2, if_true, List.mem_cons] at hx ⊢
      rcases hx with rfl | htail
      · exact Or.inl rfl
      · exact Or.inr (ih (2*z) x htail)
    · simp only [doubles, h1, if_false, List.not_mem_nil] at hx

private theorem doubles_le {H k z x : ℕ} (hx : x ∈ doubles H k z) : z ≤ x ∧ x ≤ H := by
  induction k generalizing z with
  | zero => simp [doubles] at hx
  | succ k ih =>
    by_cases h : z ≤ H
    · simp only [doubles, h, if_true, List.mem_cons] at hx
      rcases hx with rfl | htail
      · exact ⟨le_rfl, h⟩
      · obtain ⟨a, b⟩ := ih htail; omega
    · simp only [doubles, h, if_false, List.not_mem_nil] at hx

namespace RowCache

inductive Cache where
  | nil
  | node (d hi : Nat) (keep : List Nat) (left right : Cache)

def lookup (d : Nat) : Cache → Option (Nat × List Nat)
  | .nil => none
  | .node v hi ps left right =>
    if d < v then lookup d left else if v < d then lookup d right else some (hi, ps)

private def R (d k : Nat) (exps : List Nat) (left right : Cache) : Cache :=
  .node d (2^(k+1)*d-2) (exps.map (fun j => 2^j*d-1)) left right

private def L (d k : Nat) (exps : List Nat) : Cache := R d k exps .nil .nil

private def tinyReject (p : Nat) : Bool :=
  Core243Event.divisorReject p 3 || Core243Event.divisorReject p 5 ||
  Core243Event.divisorReject p 7 || Core243Event.divisorReject p 11 ||
  Core243Event.divisorReject p 13 || Core243Event.divisorReject p 17 ||
  Core243Event.divisorReject p 19 || Core243Event.divisorReject p 23 ||
  Core243Event.divisorReject p 29 || Core243Event.divisorReject p 31

private theorem tinyReject_sound {p : Nat} (h : tinyReject p = true) : ¬ p.Prime := by
  simp only [tinyReject, Bool.or_eq_true] at h
  rcases h with (((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h) <;> exact Core243Event.divisorReject_sound h

def checkKeep : Nat → Nat → Nat → List Nat → List Nat → Bool
  | _, _, 0, ps, _ => ps.isEmpty
  | z, hi, fuel + 1, ps, ws =>
    if z ≤ hi + 1 then
      let p := z - 1
      match ps with
      | q :: qs =>
        if q == p then checkKeep (2*z) hi fuel qs ws
        else if tinyReject p then checkKeep (2*z) hi fuel (q :: qs) ws
        else
          match ws with
          | [] => false
          | w :: ws' =>
            if 1 < w && w < p && p % w == 0 then checkKeep (2*z) hi fuel (q :: qs) ws'
            else false
      | [] =>
        if tinyReject p then checkKeep (2*z) hi fuel [] ws
        else
          match ws with
          | [] => false
          | w :: ws' =>
            if 1 < w && w < p && p % w == 0 then checkKeep (2*z) hi fuel [] ws'
            else false
    else ps.isEmpty

private theorem checkKeep_sound :
    ∀ (fuel z hi : Nat) (ps ws : List Nat),
      checkKeep z hi fuel ps ws = true →
      ∀ p, p ∈ (doubles (hi+1) fuel z).map (fun x => x - 1) → p.Prime → p ∈ ps := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ p hp _
    simp [doubles] at hp
  | succ fuel ih =>
    intro z hi ps ws hok p hp hpr
    by_cases hz : z ≤ hi + 1
    · simp only [doubles, hz, if_true, List.map_cons, List.mem_cons] at hp
      unfold checkKeep at hok
      simp only [hz, if_true] at hok
      cases ps with
      | nil =>
        dsimp only at hok
        split at hok
        · rename_i ht
          rcases hp with rfl | htail
          · exact absurd hpr (tinyReject_sound ht)
          · exact ih (2*z) hi [] ws hok p htail hpr
        · cases ws with
          | nil => simp at hok
          | cons w ws' =>
            dsimp only at hok
            split at hok
            · rename_i hdiv
              rcases hp with rfl | htail
              · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdiv
                exact absurd hpr (Core243Event.divisorReject_sound (a := w) (by simp [Core243Event.divisorReject, hdiv.1.1, hdiv.1.2, hdiv.2]))
              · exact ih (2*z) hi [] ws' hok p htail hpr
            · simp at hok
      | cons q qs =>
        dsimp only at hok
        by_cases hq : q = z - 1
        · subst hq
          simp only [beq_self_eq_true, if_true] at hok
          rcases hp with rfl | htail
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (ih (2*z) hi qs ws hok p htail hpr)
        · have hne : (q == z - 1) = false := by simp [hq]
          simp only [hne, Bool.false_eq_true, if_false] at hok
          split at hok
          · rename_i ht
            rcases hp with rfl | htail
            · exact absurd hpr (tinyReject_sound ht)
            · exact ih (2*z) hi (q :: qs) ws hok p htail hpr
          · cases ws with
            | nil => simp at hok
            | cons w ws' =>
              dsimp only at hok
              split at hok
              · rename_i hdiv
                rcases hp with rfl | htail
                · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdiv
                  exact absurd hpr (Core243Event.divisorReject_sound (a := w) (by simp [Core243Event.divisorReject, hdiv.1.1, hdiv.1.2, hdiv.2]))
                · exact ih (2*z) hi (q :: qs) ws' hok p htail hpr
              · simp at hok
    · simp only [doubles, hz, if_false, List.map_nil, List.not_mem_nil] at hp

def validateWith : Cache → List (List Nat) → Option (List (List Nat))
  | .nil, wss => some wss
  | .node d hi ps l r, ws :: wss =>
    if 0 < d && checkKeep (2*d) hi 128 ps ws then
      match validateWith l wss with
      | some wss1 => validateWith r wss1
      | none => none
    else none
  | .node _ _ _ _ _, [] => none

def Valid (t : Cache) : Prop :=
  ∀ d hi ps, lookup d t = some (hi, ps) →
    ∀ p, p ∈ (doubles (hi+1) 128 (2*d)).map (fun x => x - 1) → p.Prime → p ∈ ps

private theorem valid_of_validateWith :
    ∀ (t : Cache) (wss rem : List (List Nat)),
      validateWith t wss = some rem → Valid t := by
  intro t
  induction t with
  | nil =>
    intro _ _ _ d _ _ hl
    simp [lookup] at hl
  | node v hi ps l r ihl ihr =>
    intro wss rem hv
    cases wss with
    | nil => simp [validateWith] at hv
    | cons ws wss' =>
      unfold validateWith at hv
      split at hv
      · rename_i hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        cases hvl : validateWith l wss' with
        | none => simp [hvl] at hv
        | some wss1 =>
          simp only [hvl] at hv
          have vl := ihl wss' wss1 hvl
          have vr := ihr wss1 rem hv
          intro d hi' ps' hl
          unfold lookup at hl
          split at hl
          · exact vl d hi' ps' hl
          · split at hl
            · exact vr d hi' ps' hl
            · have hdv : d = v := by omega
              subst hdv
              simp only [Option.some.injEq, Prod.mk.injEq] at hl
              rcases hl with ⟨rfl, rfl⟩
              exact checkKeep_sound 128 (2*d) hi ps ws hchk.2
      · simp at hv

private theorem valid_node {d k : Nat} {exps ws : List Nat} {l r : Cache}
    (ok : (0 < d && checkKeep (2*d) (2^(k+1)*d-2) 128 (exps.map (fun j => 2^j*d-1)) ws) = true)
    (vl : Valid l) (vr : Valid r) : Valid (R d k exps l r) := by
  intro x hi' ps' hl
  unfold R lookup at hl
  split at hl
  · exact vl x hi' ps' hl
  · split at hl
    · exact vr x hi' ps' hl
    · have hxd : x = d := by omega
      subst hxd
      simp only [Option.some.injEq, Prod.mk.injEq] at hl
      rcases hl with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      exact checkKeep_sound 128 (2*x) (2^(k+1)*x-2) (exps.map (fun j => 2^j*x-1)) ws ok.2

private def rowTree128 : Cache := (R 311 8 [] (R 113 17 [8,14] (R 39 33 [3,24] (R 13 52 [3,7,23] (R 3 37 [1,2,3,4,6,7,11,18,34] (L 1 57 [1,2,3,5,7,13,17,19,31]) (L 9 9 [1,3,7])) (R 31 11 [1,5,7,11] (L 19 40 [1,3,5,21]) .nil)) (R 61 43 [3,5,9,13,17,19,25,39] (R 57 8 [1,2,4,5,8] (L 47 40 [4,14]) .nil) (R 103 34 [3,7,11,19] (L 93 6 [3,4]) .nil))) (R 191 36 [] (R 151 39 [5] (R 127 43 [25] (L 117 4 [1,2,4]) (L 141 25 [1,2,7,10,11,13])) (R 183 24 [4,11,22] (L 171 4 [2,3]) .nil)) (R 279 2 [1] (R 247 14 [] (L 227 18 [2,4,8,12,14]) .nil) (R 309 20 [1,4,5,7,8] (L 281 23 [2]) .nil)))) (R 617 10 [2,4,8] (R 549 3 [1,3] (R 403 3 [] (R 381 28 [1,2,7,9,11,17,21,27] (L 339 4 [1,3]) (L 383 29 [2,8,12,16])) (R 487 34 [5,29] (L 453 25 [2,3,4,11,15]) .nil)) (R 589 3 [] (R 573 4 [3] (L 563 32 [2,4,14,16,18,20]) .nil) (R 611 36 [6,10,18,22,34] (L 607 34 [1,5,21,25]) .nil))) (R 823 40 [11] (R 751 36 [3,13,21,31] (R 741 3 [1,2,3] (L 681 2 [1]) (L 743 3 [2])) (R 793 19 [3,7,15,19] (L 761 20 []) .nil)) (R 911 5 [2] (R 907 18 [5,9] (L 893 20 [2,20]) .nil) (R 991 22 [3,11] (L 927 2 []) .nil)))))
private def wsTree128 : List (List Nat) := [[],[251],[67,41,83,3121,211],[79,229,367,3326593,67,28099],[37,197,421,71,6563,1223,47,15683,431,101,53],[47,233,223,13367,431,10610063,127,6361],[],[59],[71,167,317,509,109,151,83],[37,991,103,353,47,1187,2157709,37],[],[53,3659,1171,264553,787,43],[6091,19571,47],[],[131,3209],[53,43,2585813],[113],[],[641,37,1697],[59,79,47,43,73,67],[],[],[139],[73,191,83,97],[43,67,79,13669],[59,877],[],[],[],[73,37,73,109,149],[],[127,173,131,127,29959,77617],[47,23911],[53,89,131,107,1009,37,71,109,419],[],[89],[137,101,43,1019,43,367,2531,257443],[1117],[21521],[643,113,29669,1402309],[97,89,59,79559,16061],[],[],[],[],[113,37],[],[],[67,83,61,599],[67,37,227],[]]
private def rowTree129 : Cache := (R 2467 8 [1] (R 1663 41 [11,15,35] (R 1457 4 [2,4] (R 1209 1 [1] (R 1149 2 [1] (L 1143 2 []) (L 1159 8 [5])) (R 1359 1 [] (L 1213 35 [19,31]) .nil)) (R 1523 20 [2,14] (R 1469 13 [8] (L 1461 25 [2,5,6]) .nil) (R 1651 28 [1,19] (L 1531 31 [1,5,7,11,21,25]) .nil))) (R 1957 22 [9,17] (R 1823 3 [] (R 1811 27 [2,6,14] (L 1767 1 [1]) (L 1821 5 [2,5])) (R 1951 35 [3,7,11,17,21,23,27,29,33] (L 1833 21 [2,4,12,14,16]) .nil)) (R 2253 17 [2,7,12] (R 2251 19 [5] (L 1963 21 [7,11,15]) .nil) (R 2413 17 [] (L 2379 6 [3]) .nil)))) (R 3623 26 [6,20,26] (R 3061 34 [1,33] (R 2867 22 [2,6,14,18,20] (R 2483 26 [2,4,10,22] (L 2469 9 [1,3,4,7]) (L 2679 2 [])) (R 2951 3 [] (L 2927 21 [4]) .nil)) (R 3477 1 [] (R 3301 31 [3] (L 3193 3 []) .nil) (R 3571 8 [7] (L 3503 1 []) .nil))) (R 3967 4 [1] (R 3639 9 [5] (R 3631 8 [5,7] (L 3629 15 [8,12]) .nil) (R 3937 4 [1] (L 3653 4 []) .nil)) (R 4841 23 [6,14] (R 4831 37 [1,5] (L 4681 3 [3]) .nil) (R 4937 4 [] (L 4933 5 []) .nil)))))
private def wsTree129 : List (List Nat) := [[89],[53,10939,331],[],[],[],[],[73],[],[139,37,3761],[107,67],[89],[43,73,59,113,45389,37,43,127,1571],[47,887,1069,37,1039],[37,563,67,547,2099,1598827],[],[],[53,761],[],[],[47,149,967,3109,7417,255361],[73,37,73,53,1801],[67,83,1697,571,37],[101,139],[41],[97,73,439,4999],[67,269],[43,1429,487],[47,661,83,887,43,157],[],[367,1667,41,73,1303,71413],[41],[],[],[163,59,41],[],[73,701,709,191,41,4229],[],[37,229],[],[],[43,379,103],[53],[],[],[211],[],[47,1571,1613,137,197,192617],[],[],[]]
private def rowTree64 : Cache := R 1123 22 [7,19] rowTree128 rowTree129
private def rowTree130 : Cache := (R 7319 8 [] (R 6007 33 [13,29] (R 5853 16 [7,14,16] (R 5311 11 [3,5,7,9] (R 4979 6 [] (L 4953 25 [3,6,14,20,23]) (L 4989 21 [4,15,16,17])) (R 5843 14 [2,4,6,10,12] (L 5339 6 []) .nil)) (R 5909 1 [] (R 5889 7 [1,3] (L 5871 1 []) .nil) (R 5969 28 [28] (L 5921 3 []) .nil))) (R 6893 8 [] (R 6283 24 [3,11,15] (R 6121 36 [1,7,11,19,33,35] (L 6091 25 [5,11,19,23]) (L 6143 26 [2,8,12,14])) (R 6343 19 [] (L 6331 30 [3,5,7,9]) .nil)) (R 7247 30 [6,12,16,28] (R 7243 21 [3] (L 7097 25 [2,8,12,24]) .nil) (R 7283 3 [2] (L 7277 2 []) .nil)))) (R 9253 17 [] (R 8191 36 [1,5,7] (R 7891 23 [3] (R 7747 25 [1,13] (L 7331 15 []) (L 7873 3 [3])) (R 7933 5 [3] (L 7927 6 []) .nil)) (R 9007 21 [1,13] (R 8977 18 [] (L 8601 7 [2]) .nil) (R 9211 23 [5,9,19,21] (L 9011 34 [6,18]) .nil))) (R 9903 21 [6,18,19] (R 9871 24 [7,11] (R 9763 22 [] (L 9661 34 []) .nil) (R 9893 13 [6,10] (L 9887 14 [10]) .nil)) (R 10697 1 [] (R 10669 2 [] (L 9931 21 [1,7,9,15,21]) .nil) (R 11609 1 [] (L 11467 26 []) .nil)))))
private def wsTree130 : List (List Nat) := [[],[41,53,37],[41,37,83],[37],[],[43,1063,67,2852743],[107,199,211,71,691,67,83],[109,127],[],[],[59,149],[59],[43,37,8819,432713],[],[79,37],[2129],[379,233,11813,21227,59],[],[839,797],[523],[59,71,2113,2089,1759,6659,163],[127,41,1723],[103,19373,97],[2729,73,107,8317,37],[],[],[79,107,43,101],[1531,33601,503,587],[43,541,83,1987,43,103],[157,41,2137,10369,727],[797],[],[],[83],[53,59],[83,41,541],[103,83,71],[571,491],[701,73,613,67],[227,37,1097,97,137,307],[73,26591,181,47],[83,149,103],[139,173,71,79,101,271,283,3571,59],[],[71,53,89],[],[],[53,1621,3049,149],[],[83,859]]
private def rowTree131 : Cache := (R 18849 5 [3,4] (R 15493 22 [7] (R 14269 19 [1,5,11,15] (R 13081 2 [1] (R 11791 7 [1,3] (L 11777 15 [4,8]) (L 12241 28 [1,3,5,7,13,17,19])) (R 13847 6 [] (L 13183 30 []) .nil)) (R 14523 7 [4] (R 14493 18 [10,18] (L 14351 10 []) .nil) (R 14617 1 [] (L 14599 8 [3]) .nil))) (R 17141 1 [] (R 15637 30 [25] (R 15583 30 [7] (L 15553 8 []) (L 15607 30 [5])) (R 16381 31 [11] (L 15769 9 [3,5]) .nil)) (R 18013 37 [3] (R 18001 6 [5] (L 17907 18 [13]) .nil) (R 18047 25 [4,10,16,22] (L 18021 22 [3,5,6,14,15,17,18]) .nil)))) (R 23241 9 [5] (R 19799 15 [4] (R 19423 34 [3,15] (R 19029 3 [3] (L 18993 20 []) (L 19177 23 [])) (R 19751 5 [] (L 19673 11 [2]) .nil)) (R 21291 6 [3,5] (R 19903 3 [3] (L 19861 22 [9]) .nil) (R 22889 28 [] (L 21337 1 []) .nil))) (R 23581 19 [1,9] (R 23371 4 [] (R 23363 8 [6] (L 23281 1 []) .nil) (R 23543 4 [4] (L 23381 1 []) .nil)) (R 24571 31 [5,23] (R 24481 34 [9,13,15] (L 24257 20 [4,12]) .nil) (R 25363 19 [] (L 24573 18 [3,16]) .nil)))))
private def wsTree131 : List (List Nat) := [[],[41,79],[211,37,1279],[],[],[41],[1307,47,53,37],[97],[263,71,25097],[223,239,89],[67,1451,761,239],[137,149],[],[463],[],[137,557],[139,89],[73],[59,89,16661,5119],[181,233,1381,7247,18719,559201],[89],[1231,59,37],[],[59,41,191,199,131,1117],[37],[311,193,71,29567,61],[53],[41,167],[2693,27823,6373,5023],[],[409,953,571,41,53,137,7919],[157,163,43],[199],[53],[],[],[59,83,107,37,373],[1381,53],[139],[71,617,6131,577],[43],[113,179],[101],[],[],[157,2213,47,8039,3491,277],[151,37,22147,233,59,151],[53],[331,163,37],[227,61,787,1201,6761,103,30431]]
private def rowTree65 : Cache := R 11651 17 [] rowTree130 rowTree131
private def rowTree32 : Cache := R 4943 16 [4,16] rowTree64 rowTree65
private def rowTree132 : Cache := (R 38051 5 [2] (R 29263 11 [3,7,11] (R 28841 7 [2] (R 28529 22 [8] (R 27633 4 [] (L 26407 34 [1,9,21]) (L 28387 20 [1])) (R 28829 3 [] (L 28537 19 [1,5,17]) .nil)) (R 28983 23 [2,6,10] (R 28943 1 [] (L 28927 24 [1,5,9]) .nil) (R 29089 6 [3,5] (L 29023 21 [7]) .nil))) (R 34403 6 [4] (R 31369 7 [3] (R 29327 6 [2] (L 29289 6 [4]) (L 31231 30 [])) (R 34401 14 [3,5,9,10] (L 34343 13 []) .nil)) (R 37027 23 [9] (R 35767 13 [] (L 35687 4 [4]) .nil) (R 37271 13 [6,10] (L 37069 27 [3,27]) .nil)))) (R 45811 29 [1,7,11,21] (R 39551 7 [] (R 39497 1 [] (R 39103 16 [11] (L 38681 17 [2]) (L 39449 16 [8])) (R 39549 14 [3] (L 39503 10 []) .nil)) (R 39793 10 [7] (R 39727 30 [] (L 39623 22 [4]) .nil) (R 42629 1 [] (L 42487 7 []) .nil))) (R 46831 19 [13,19] (R 46749 5 [1] (R 46479 18 [1,3,7,13,15] (L 46421 5 [2]) (L 46659 4 [])) (R 46821 22 [19,22] (L 46751 19 [2,14]) .nil)) (R 47161 5 [1,3] (R 47111 4 [2] (L 47099 8 [4]) .nil) (R 48641 3 [] (L 47177 6 [2]) .nil)))))
private def wsTree132 : List (List Nat) := [[],[],[],[2347,443],[107,43],[83,59,46103],[],[],[53],[37,163,3041,823,439,37717,53],[],[89],[],[661],[241,661],[43],[],[37],[97,149,1571],[107,37,67,13183,43],[37,67],[73,59,379],[787],[],[],[8009,49921,89],[9851,53,36683,337,43283],[281],[],[313],[83],[],[191,61,167,43,173,107],[479],[],[47],[1783,61,107,37,47],[],[],[229,41,157,743],[61],[37,43,433,109,179],[],[],[463,199,41,419,349,103,6547,59],[829],[],[],[],[53],[47]]
private def rowTree133 : Cache := (R 71581 3 [] (R 57853 17 [] (R 52813 27 [11,15,27] (R 50203 18 [] (R 49143 13 [3] (L 48991 25 [9,21]) (L 50161 14 [3,5,11])) (R 50647 25 [1] (L 50263 19 []) .nil)) (R 57011 16 [10] (R 56773 14 [3] (L 55327 4 []) .nil) (R 57531 4 [1,2,3] (L 57073 9 [7]) .nil))) (R 62803 23 [7,11] (R 61849 25 [] (R 58111 10 [5,9] (L 57943 13 []) (L 58159 19 [3,11])) (R 62719 7 [] (L 62521 16 [3,5,15]) .nil)) (R 68667 16 [2] (R 68503 3 [] (L 63127 22 [17]) .nil) (R 71501 25 [6,14] (L 69043 7 []) .nil)))) (R 79087 18 [5] (R 77089 21 [11,15] (R 73993 10 [7] (R 72031 6 [1] (L 71957 16 [6,8]) (L 73537 23 [1])) (R 76089 5 [4] (L 75959 10 []) .nil)) (R 78091 23 [3,7,11,15,23] (R 77597 19 [4] (L 77353 22 [3,11,15]) .nil) (R 78691 8 [] (L 78161 19 [2]) .nil))) (R 79859 17 [4] (R 79221 11 [3,9] (R 79183 16 [3,7,11] (L 79103 11 [6,8,10]) .nil) (R 79823 18 [12] (L 79573 11 [11]) .nil)) (R 85161 11 [2,6,11] (R 85117 13 [] (L 85013 14 [4,8,14]) .nil) (R 91621 28 [3,25] (L 89609 4 [4]) .nil)))))
private def wsTree133 : List (List Nat) := [[239,41],[131,137],[191,839],[223,47],[37,41],[349,53,104891,193],[431,137],[47,61,570967],[811,971],[457],[1621],[],[],[83],[37,19319,2017],[37,227,281],[397],[],[41,733,52201,53],[53,193],[97],[43,6353],[],[251,967,37],[113,43,515839],[103],[61,7193],[53,149,41,73,541,5857,37,71],[],[],[89,59],[439],[43,127,67],[],[47,317,59,22807],[41,2411],[43],[227],[373,59,1553,54881],[6197,4201,173],[2113,337],[4003],[],[839,977,101],[53],[181,179,83],[157],[],[47,25153,83,339223],[]]
private def rowTree66 : Cache := R 48767 36 [6,26] rowTree132 rowTree133
private def rowTree134 : Cache := (R 114133 27 [3,11] (R 94321 4 [] (R 93487 8 [] (R 93017 14 [2,8,14] (R 92903 11 [10] (L 92261 16 []) (L 92957 6 [6])) (R 93421 7 [1] (L 93391 4 []) .nil)) (R 93693 9 [2,3,7] (R 93503 10 [] (L 93497 5 [2]) .nil) (R 94211 20 [18] (L 94159 16 [1]) .nil))) (R 101443 21 [7] (R 98047 23 [] (R 95377 23 [1] (L 94327 4 [1]) (L 97927 18 [9])) (R 101293 23 [3,23] (L 100711 12 [3,7,9]) .nil)) (R 106483 16 [3] (R 104521 14 [11] (L 101503 20 []) .nil) (R 113401 25 [25] (L 110471 12 [6]) .nil)))) (R 117091 10 [1] (R 115937 22 [2,4,6,22] (R 115669 4 [] (R 115189 3 [] (L 115061 2 []) (L 115363 10 [7])) (R 115931 27 [6] (L 115903 26 [11,15]) .nil)) (R 116447 3 [] (R 116299 26 [1,11,25] (L 116191 4 [1,3]) .nil) (R 116791 10 [5] (L 116701 10 [3]) .nil))) (R 120289 4 [] (R 117309 4 [] (R 117307 7 [1,5] (L 117143 4 []) .nil) (R 119743 6 [] (L 119377 1 []) .nil)) (R 125593 21 [3,7] (R 124939 16 [9] (L 124273 5 [3]) .nil) (R 126151 12 [3,11] (L 125857 15 []) .nil)))))
private def wsTree134 : List (List Nat) := [[359,151],[41],[181],[67],[83,1117,53],[107,389],[71],[523,239],[],[373,103],[503],[509],[191,43],[467,47,43,10867],[173,277,4129],[157,53,97973],[281,107227],[],[],[37,38039,11113],[],[14639,89],[71,61],[107,3449,1051,2069],[337,131,1931,47,79],[],[1031,1381],[10253,11287,113,3557,4253],[73],[53],[],[109],[19597],[],[],[107,43,56489],[],[37,73,3049,2549],[],[113],[53,971],[],[1123],[],[257],[181],[79,233,83,71,107],[],[877,43],[43]]
private def rowTree135 : Cache := (R 158439 13 [7] (R 147073 21 [3] (R 143743 13 [3] (R 137569 10 [7,9] (R 137311 3 [] (L 136847 1 []) (L 137433 6 [3,6])) (R 143441 17 [2] (L 142621 14 [3]) .nil)) (R 144103 21 [7,11] (R 144061 15 [] (L 143867 6 []) .nil) (R 144383 7 [2] (L 144167 21 [4,6,16]) .nil))) (R 154723 30 [3] (R 151941 9 [6] (R 149641 5 [1] (L 149071 3 []) (L 150789 2 [1])) (R 154591 35 [3] (L 154051 27 [1,15]) .nil)) (R 155629 15 [5,9] (R 155383 32 [15] (L 155147 16 [4,8,10,16]) .nil) (R 157693 22 [11] (L 157193 14 [8]) .nil)))) (R 186521 12 [] (R 170563 4 [] (R 170319 11 [3] (R 169951 10 [] (L 159133 13 []) (L 170281 9 [3])) (R 170477 8 [] (L 170327 3 []) .nil)) (R 185497 1 [] (R 183487 21 [1,9,17,21] (L 170567 2 []) .nil) (R 185683 3 [] (L 185547 18 []) .nil))) (R 187003 8 [7] (R 186721 1 [] (R 186563 6 [4] (L 186533 20 [18]) .nil) (R 186841 10 [5,9] (L 186821 7 [2]) .nil)) (R 188653 4 [] (R 188409 14 [5] (L 188317 10 [1]) .nil) (R 188707 4 [] (L 188689 3 []) .nil)))))
private def wsTree135 : List (List Nat) := [[59,37],[397,14447,113],[],[73,463,89],[47],[],[],[41],[2063,2423],[],[67,37],[37],[71],[2551,230959],[2687],[37,61,739],[],[281],[],[41,151,37,97,101,20681,523,157,151],[6637,61,107,409],[353,733,1567,659],[89,37,47],[131,59],[347],[],[67],[],[1429],[151,1889],[137],[109],[353,53],[],[],[1499],[823],[],[719,53,2357,5153,593,71,163],[],[37],[809],[263,61,241,941],[],[41],[97],[53,8191],[2113],[53],[1049]]
private def rowTree67 : Cache := R 131071 29 [5,9,19,23] rowTree134 rowTree135
private def rowTree33 : Cache := R 91697 11 [2] rowTree66 rowTree67
private def rowTree16 : Cache := R 25513 1 [] rowTree32 rowTree33
private def rowTree136 : Cache := (R 232481 4 [] (R 210943 30 [] (R 200953 21 [11] (R 195071 22 [6,22] (R 194437 3 [] (L 190753 24 [23]) (L 194911 18 [7])) (R 196583 17 [4,12] (L 195967 24 []) .nil)) (R 202579 25 [1,3,11] (R 201409 13 [1,13] (L 201361 8 [3,5]) .nil) (R 202891 20 [1,5,7,17] (L 202591 15 []) .nil))) (R 229997 2 [] (R 221003 9 [2] (R 212953 11 [7] (L 211201 31 [3,5,15]) (L 220611 3 [3])) (R 229973 5 [4] (L 227057 23 [8]) .nil)) (R 231871 14 [1,7] (R 231683 2 [] (L 231263 13 [2,8]) .nil) (R 232367 3 [] (L 232321 10 [7,9]) .nil)))) (R 249727 23 [9,13] (R 234181 8 [7] (R 232791 14 [1,2,6] (R 232597 10 [] (L 232579 7 []) (L 232711 3 [])) (R 234169 14 [9] (L 234103 14 []) .nil)) (R 234613 13 [] (R 234611 12 [6,10] (L 234273 16 [6]) .nil) (R 249301 12 [] (L 247777 24 [5]) .nil))) (R 274621 2 [] (R 251263 12 [3,11] (R 250951 3 [] (L 250477 14 [1]) (L 251113 19 [7])) (R 262111 27 [1,21] (L 252499 20 [7,9]) .nil)) (R 275091 2 [1] (R 274863 15 [8] (L 274667 14 [2,14]) .nil) (R 276783 1 [] (L 275207 13 [10]) .nil)))))
private def wsTree136 : List (List Nat) := [[313],[157,47,97],[593,157],[],[],[59,7841,53197],[457,113,313,1777,7741],[61,55163],[],[73,41,79,431,349,181,144611,73],[499,101,179],[71],[449,37,83],[277,73,3823],[],[59,1061],[509,409],[89,227,647,109,1399,455263,521],[41],[],[227,619,41,593,479,8731],[83],[],[313,12853],[],[229,71],[59],[53,443],[397,37,43,313,9001,107],[647,227],[83],[],[101,277,359,61,79],[263,367],[1549],[],[7211,1009,73,15667],[41,83,71,4441],[277,353,110321,4951],[],[],[83],[107,3821],[9227],[137,761,41,5197,71,131,28627,61],[41],[],[587,337,103],[1409,3083],[],[]]
private def rowTree137 : Cache := (R 312643 15 [3] (R 295609 14 [5,9] (R 288751 14 [] (R 287687 3 [] (R 286277 12 [2,8] (L 286131 6 [2]) (L 287633 19 [2,8])) (R 288721 21 [5] (L 288383 20 [2,20]) .nil)) (R 294691 25 [3,5,11,19] (R 294601 16 [] (L 288767 16 [12]) .nil) (R 295301 12 [2,6] (L 294751 16 [3,9]) .nil))) (R 301481 12 [6] (R 297557 24 [] (R 296533 10 [] (L 296077 14 []) (L 296551 5 [5])) (R 299281 4 [] (L 298121 4 [2]) .nil)) (R 308101 27 [5,13,15] (R 304329 14 [8] (L 301523 3 []) .nil) (R 311239 26 [1,9,15,23] (L 309823 21 []) .nil)))) (R 340203 10 [2,10] (R 317633 14 [2,8] (R 316391 9 [] (R 315283 16 [3,7] (L 315209 5 []) (L 315341 14 [2,6])) (R 316991 9 [] (L 316783 7 []) .nil)) (R 319449 7 [3] (R 319423 22 [] (L 318253 4 []) .nil) (R 339901 12 [3,9] (L 323971 2 []) .nil))) (R 366427 25 [5] (R 340853 1 [] (R 340643 9 [] (L 340609 21 [15,17]) .nil) (R 365737 14 [] (L 364109 9 [8]) .nil)) (R 369031 11 [7,9,11] (R 366973 15 [7] (L 366787 14 [5]) .nil) (R 371551 3 [] (L 370877 9 [2,4,6]) .nil)))))
private def wsTree137 : List (List Nat) := [[54851],[43,8501,73],[271,1097,359,7433],[],[179,1381,6917],[857],[41,239,443,18671,1423],[97,839,479,13417,1193,181,59,263],[2251,67,9433],[1123,1721,563,35923,37,47],[53,79,43],[71,2297,1321],[223],[2221,227],[179,1697],[353,37,269,113,29879,3617],[557],[43,149,109,101],[433],[113],[],[101,239,191,353,709,557,2351,904093],[181,227,293],[653],[1747,743,53,41,35111],[],[509,359,499],[43],[],[47,101],[71],[59,421],[313],[853],[71],[173,83,10651],[89],[131],[],[509],[],[],[79,73,2371,2087,18671,1459,53],[43,647,7523],[],[461,179,73],[389,59,107],[53],[953],[59]]
private def rowTree68 : Cache := R 285877 11 [] rowTree136 rowTree137
private def rowTree138 : Cache := (R 405157 16 [] (R 376633 23 [15] (R 373951 9 [] (R 373169 3 [] (R 372067 8 [] (L 371831 4 []) (L 372641 3 [])) (R 373787 2 [] (L 373381 6 []) .nil)) (R 374783 11 [4,6] (R 374771 7 [] (L 374723 17 [6,12]) .nil) (R 376063 6 [] (L 376051 13 [9]) .nil))) (R 391711 25 [1,11,17] (R 384977 23 [8,12,16] (R 377299 11 [1] (L 376779 15 [8,9,15]) (L 377359 7 [1,7])) (R 388747 13 [] (L 388111 27 [1,3,9,11,15]) .nil)) (R 400801 3 [] (R 393213 15 [10] (L 393143 7 []) .nil) (R 402817 9 [1] (L 401287 15 [1]) .nil)))) (R 460883 8 [4] (R 442067 3 [] (R 441219 2 [] (R 406003 9 [3] (L 405781 19 [1,11]) (L 434891 2 [])) (R 441977 6 [2] (L 441823 5 []) .nil)) (R 455857 22 [] (R 454183 12 [] (L 454067 16 []) .nil) (R 460121 17 [] (L 456607 16 [5]) .nil))) (R 464383 10 [] (R 463747 8 [] (R 463741 24 [5,13,17] (L 461137 1 []) .nil) (R 463807 22 [17] (L 463773 15 []) .nil)) (R 464971 7 [1,7] (R 464689 9 [7] (L 464579 19 []) .nil) (R 465271 24 [15] (L 465139 5 [1,5]) .nil)))))
private def wsTree138 : List (List Nat) := [[1223,16057],[71],[61,107],[],[149],[],[739],[41],[479,3307],[59,71],[41],[337,43,79,347,83],[127],[743],[577,113,53,44699,37,73351,2246581],[167,1607,43,311,67,43,83],[397,71,1721,113],[337,47],[613],[199],[907,311,41,37,561083,53,61,1049],[],[1873,233,97,1823],[1019,2027],[101],[37,199],[97],[37],[101],[1087],[127,191,1289,127],[],[],[],[461,1619,6217],[977,89],[1193,37,587,4943],[353],[],[61],[],[67,233,1637,215393,14683],[],[10069],[83,281,61,503,191],[],[397,67],[37,167,18289],[79,47,44059,82723],[877]]
private def rowTree139 : Cache := (R 576703 28 [23] (R 524221 33 [19,27] (R 499651 27 [13,17,25,27] (R 498451 18 [13] (R 467303 1 [] (L 465581 8 []) (L 497593 19 [11])) (R 499561 18 [17] (L 499423 29 [7]) .nil)) (R 500953 5 [3] (R 500167 20 [1] (L 499711 29 [7,27]) .nil) (R 504607 5 [5] (L 501733 1 []) .nil))) (R 552331 2 [1] (R 548231 8 [6] (R 546901 11 [5,7] (L 524287 33 [1,5,29]) (L 547597 1 [])) (R 549671 28 [] (L 549427 5 []) .nil)) (R 573763 28 [7] (R 572259 14 [4,7] (L 553519 10 [7]) .nil) (R 576671 9 [] (L 575327 5 []) .nil)))) (R 618073 9 [] (R 607737 2 [2] (R 595543 7 [] (R 589321 19 [1,9,11,17,19] (L 577531 8 [1]) (L 590731 19 [1,13])) (R 603107 2 [] (L 602859 9 [1,5]) .nil)) (R 608673 15 [4,6] (R 607773 7 [] (L 607763 10 [4]) .nil) (R 613537 30 [5,25] (L 608803 1 []) .nil))) (R 625663 18 [11,15] (R 619601 19 [2] (R 618823 30 [] (L 618721 20 [1,5,13,17]) .nil) (R 624727 14 [13] (L 622477 10 [1]) .nil)) (R 632729 17 [12] (R 630491 4 [] (L 630463 16 []) .nil) (R 633151 6 [1] (L 632829 8 [1]) .nil)))))
private def wsTree139 : List (List Nat) := [[283],[41,1447,43,37,73,1423,41,5779,2617067],[181,53,5821,491,2797,1201,59,283],[79],[],[],[101],[191,1249,37,89,307],[41],[],[59,61,2647],[53,317,9013,53281,54493,43],[211],[],[],[],[59,43,1447,317],[59,20897,67],[],[401,109,1237,41],[],[101,859,137],[89,673,24907,149],[199],[1423,43],[],[9397],[],[47],[37,1151],[1201],[599],[311],[41,43],[277,1171,89,26711],[257,37,227],[2347],[79,11897,4236803],[],[],[401,131],[67,131],[457,1913,191,23357,83,223],[37,7639,421],[],[457],[727],[367],[179],[2341]]
private def rowTree69 : Cache := R 465441 2 [] rowTree138 rowTree139
private def rowTree34 : Cache := R 371729 2 [] rowTree68 rowTree69
private def rowTree140 : Cache := (R 749181 8 [1] (R 732401 20 [2,14,18] (R 674497 4 [] (R 633967 21 [1,17] (R 633767 23 [2,8] (L 633603 14 [8,14]) (L 633791 10 [2,6])) (R 638859 2 [] (L 633971 29 []) .nil)) (R 681171 13 [1] (R 681157 1 [] (L 679807 4 []) .nil) (R 730991 2 [] (L 716759 3 []) .nil))) (R 743711 4 [] (R 738049 5 [3] (R 733529 12 [] (L 732967 15 []) (L 734939 9 [4])) (R 743331 1 [] (L 742061 7 [2,6]) .nil)) (R 746701 9 [] (R 745597 16 [5] (L 744241 8 [1]) .nil) (R 747283 12 [7] (L 747233 5 []) .nil)))) (R 777367 12 [1,9] (R 754597 8 [] (R 753259 2 [] (R 749543 7 [6] (L 749183 6 []) (L 752089 11 [])) (R 753583 6 [] (L 753339 1 []) .nil)) (R 769907 21 [2,8,12,14,16,20] (R 762889 23 [5,7,13,23] (L 754813 9 [3]) .nil) (R 776221 20 [7,9] (L 770047 26 [17,21]) .nil))) (R 786431 16 [] (R 783487 24 [] (R 780287 19 [8,18] (L 780161 16 [2,6]) (L 783421 16 [3])) (R 786333 15 [7,15] (L 786271 25 [11,17,25]) .nil)) (R 804163 19 [3] (R 804037 16 [13] (L 802573 19 []) .nil) (R 805633 6 [] (L 805561 10 []) .nil)))))
private def wsTree140 : List (List Nat) := [[73,5431],[277,2273],[],[7577,46441],[59,211,11593,139],[43,53,2297],[],[],[1601,643,197,761],[1489,13469],[],[317],[],[],[],[],[1367,31973],[293,43],[],[],[],[67],[],[41,1091],[73],[],[],[1091],[61],[],[41,37],[],[],[37],[43,37,2521,43],[109,41],[547],[103,41,1447,269,37,47],[271,367,577],[1289,211],[373,97,43],[937],[35731],[1777,176779,4909],[53,79],[89,9941,137,89],[59,271,421],[53,1777,181],[1013],[47],[347,251,43]]
private def rowTree141 : Cache := (R 925663 12 [3] (R 901319 12 [4] (R 851863 19 [11] (R 811561 22 [21] (R 810343 24 [7] (L 809881 7 [3]) (L 810367 16 [1,5,13])) (R 843673 20 [3] (L 815593 12 [7]) .nil)) (R 883803 9 [3] (R 882293 7 [] (L 875411 1 []) .nil) (R 892671 12 [6,10] (L 884011 11 [7]) .nil))) (R 919861 5 [3] (R 913063 18 [11] (R 910963 17 [3] (L 907057 16 [5]) (L 912881 15 [6])) (R 919741 3 [] (L 913183 13 [7]) .nil)) (R 924631 2 [] (R 922721 11 [10] (L 920369 17 []) .nil) (R 925583 2 [] (L 925051 9 [7]) .nil)))) (R 936269 9 [] (R 929941 4 [1,3] (R 929317 15 [] (R 927743 8 [] (L 927593 16 [6,12,16]) (L 929023 6 [])) (R 929791 9 [9] (L 929513 1 []) .nil)) (R 931037 8 [] (R 930829 3 [3] (L 930277 6 []) .nil) (R 933607 7 [1] (L 931163 7 []) .nil))) (R 995083 4 [] (R 955981 12 [1,5,11] (R 953059 3 [1,3] (L 936403 2 []) .nil) (R 962293 19 [] (L 957793 10 []) .nil)) (R 1000333 17 [3] (R 999241 16 [5,9] (L 998299 19 []) .nil) (R 1002157 13 [1] (L 1001983 19 [3,7]) .nil)))))
private def wsTree141 : List (List Nat) := [[7577],[193],[953,283,569263],[43,1373,1069,43],[367,47],[53],[43],[53,1997],[61],[1433,271,97],[37],[],[467,337,79,83,67],[719,271],[],[37,941],[43],[],[317,73],[1069],[],[281],[10093],[2239,271],[37],[41],[],[],[109,571],[127,101],[227],[],[79],[],[83,157],[],[59],[],[251],[227],[53,21401],[],[],[109,113,97,15299],[],[1307],[37,47],[113,97,229,151,349],[193],[1621,281]]
private def rowTree70 : Cache := R 805687 13 [] rowTree140 rowTree141
private def rowTree142 : Cache := (R 1153343 12 [6] (R 1106981 8 [] (R 1098667 11 [1] (R 1040257 23 [17] (R 1009207 4 [1] (L 1004743 18 [3]) (L 1009441 21 [])) (R 1048573 32 [11,23] (L 1048447 29 [1,13,17]) .nil)) (R 1099463 3 [] (R 1099281 1 [] (L 1098793 12 []) .nil) (R 1105169 1 [] (L 1100867 8 [8]) .nil))) (R 1145107 8 [1] (R 1143889 9 [1] (R 1140967 9 [9] (L 1140079 10 []) (L 1143773 7 [])) (R 1144523 4 [] (L 1144397 17 [4]) .nil)) (R 1149943 11 [3] (R 1149781 1 [] (L 1147337 12 [10]) .nil) (R 1150607 6 [] (L 1150531 7 [5]) .nil)))) (R 1184257 12 [9] (R 1175131 8 [] (R 1155061 11 [7] (R 1154837 19 [12,18] (L 1153531 19 [19]) (L 1154931 6 [])) (R 1169797 14 [] (L 1155071 10 [2]) .nil)) (R 1181101 2 [] (R 1178641 26 [3,7,21] (L 1176583 17 [7]) .nil) (R 1181461 16 [] (L 1181203 4 [3]) .nil))) (R 1215331 1 [] (R 1205717 4 [4] (R 1191073 15 [3] (L 1184803 25 [15]) .nil) (R 1209221 7 [] (L 1207739 7 []) .nil)) (R 1226947 27 [] (R 1215539 5 [] (L 1215461 1 []) .nil) (R 1236841 19 [] (L 1236727 24 [1]) .nil)))))
private def wsTree142 : List (List Nat) := [[877],[],[113],[71,887],[],[67,109,103],[41,131,39671,3499,1867,109,1129,41],[],[149,308813],[79],[239],[439],[],[233,557],[3761],[269,151],[199],[41,353],[181],[43],[197,6689],[],[],[241,53],[59],[],[83],[401,43,89,2011],[1609,19937],[41,2659,2971,211,33617],[5197,107],[97,89],[863,67,37],[2381],[],[53,401,5924701],[],[1907,41],[],[43],[],[],[67,1361,43649],[89,223],[617],[120349],[1381],[],[181,59,1129,113,73],[1723,67,127]]
private def rowTree143 : Cache := (R 1362199 7 [5,7] (R 1265657 6 [] (R 1260013 15 [15] (R 1241551 21 [19] (R 1239901 15 [1,13] (L 1237783 12 []) (L 1241129 6 [])) (R 1248913 25 [7] (L 1244953 15 [7]) .nil)) (R 1261363 11 [] (R 1261237 13 [1] (L 1260823 15 []) .nil) (R 1265543 9 [2,4,6] (L 1263487 9 []) .nil))) (R 1359569 12 [] (R 1271167 19 [] (R 1267933 16 [] (L 1266301 8 [1,5,7]) (L 1270531 20 [1,5,9,13])) (R 1277743 21 [] (L 1273051 8 [1]) .nil)) (R 1360207 13 [] (R 1360061 6 [6] (L 1360057 8 [5]) .nil) (R 1360811 17 [] (L 1360661 8 []) .nil)))) (R 1493341 8 [5,7] (R 1474213 2 [] (R 1465201 14 [1,3] (R 1362341 8 [] (L 1362201 4 [1]) (L 1362551 4 [])) (R 1469707 13 [13] (L 1467857 11 []) .nil)) (R 1483729 2 [] (R 1483507 10 [] (L 1479677 10 []) .nil) (R 1490707 22 [5] (L 1488481 4 []) .nil))) (R 1498831 24 [5,7,21] (R 1495679 8 [] (R 1495353 14 [2,3,6] (L 1495129 1 []) .nil) (R 1498361 5 [] (L 1498269 8 [1]) .nil)) (R 1507103 3 [] (R 1499133 8 [] (L 1498953 3 []) .nil) (R 1554607 19 [1] (L 1507181 16 []) .nil)))))
private def wsTree143 : List (List Nat) := [[],[1847],[67],[769,109,1033,89,67,338993,433],[577,43,1567,41,53],[397],[41],[724573,37],[37,1489],[97,2053],[],[59],[],[1439],[],[],[3253,89],[],[61,13417,14387],[163,53,193],[619,73],[191,9461],[691],[],[257],[229],[],[],[269,109,887,107,127],[97],[103],[],[41,251],[67,2039,331,61],[41],[3923],[317,199,135721],[769,59,5669],[],[3371,21269,67,184553,47],[],[463,70289],[401],[881],[47,4621],[79],[1453],[],[311,149],[24251]]
private def rowTree71 : Cache := R 1237441 18 [1,7,15] rowTree142 rowTree143
private def rowTree35 : Cache := R 1003447 2 [] rowTree70 rowTree71
private def rowTree17 : Cache := R 633463 9 [] rowTree34 rowTree35
private def rowTree8 : Cache := R 189281 14 [] rowTree16 rowTree17
private def rowTree144 : Cache := (R 1816831 11 [1,3] (R 1610887 13 [] (R 1605049 14 [3,7] (R 1572607 17 [13] (R 1566847 27 [] (L 1564481 13 []) (L 1568767 7 [5])) (R 1572861 17 [1,9,11] (L 1572663 14 []) .nil)) (R 1607521 13 [5,9,13] (R 1605673 25 [3,7,19,23] (L 1605151 20 [1,7,13]) .nil) (R 1610827 14 [5] (L 1607587 11 []) .nil))) (R 1731517 1 [] (R 1687243 19 [15] (R 1620733 23 [3,15] (L 1620631 13 [3,13]) (L 1685503 22 [])) (R 1703923 22 [3,11,15] (L 1689607 23 []) .nil)) (R 1767907 4 [] (R 1767323 1 [] (L 1764547 4 []) .nil) (R 1770403 10 [] (L 1767963 11 [8,10]) .nil)))) (R 1867213 10 [7] (R 1858803 1 [] (R 1854991 17 [3] (R 1854073 1 [] (L 1840611 11 [3]) (L 1854911 13 [])) (R 1858027 18 [] (L 1857103 11 []) .nil)) (R 1859551 8 [5] (R 1858897 1 [] (L 1858841 1 []) .nil) (R 1864733 1 [] (L 1860613 2 []) .nil))) (R 1876989 6 [] (R 1873339 14 [5] (R 1868659 3 [3] (L 1867549 8 [3]) (L 1872793 2 [])) (R 1876979 2 [] (L 1874181 6 [1]) .nil)) (R 1924567 5 [1,5] (R 1911961 8 [] (L 1911949 9 [5]) .nil) (R 1982089 18 [] (L 1979041 16 []) .nil)))))
private def wsTree144 : List (List Nat) := [[139,41],[53,17551,6067],[12197,53,59],[761,12277],[79,71,59],[11369,61],[],[47,211,113],[3089,163],[347],[23447,113],[479],[71],[43],[],[101,269,12959],[1451,139],[47,103,113,53,131],[101],[],[251,59,109,47],[],[],[109],[],[89,149],[],[],[419],[],[53,41,83,3491],[12577],[283,37],[103,79],[283],[907],[],[],[],[499,709,773],[2287,89],[],[53],[],[],[1567],[],[29383],[1259,21019],[103,881],[1249,137,71]]
private def rowTree145 : Cache := (R 2291969 9 [8] (R 2080387 17 [5,13] (R 2004313 9 [] (R 2000671 21 [5,11] (R 1994623 21 [7,11] (L 1990633 5 []) (L 2000569 18 [3])) (R 2003707 4 [1] (L 2002663 2 []) .nil)) (R 2017219 23 [7] (R 2010103 12 [] (L 2009683 20 [3,15]) .nil) (R 2029567 6 [5] (L 2019979 8 [1,3,5,7]) .nil))) (R 2201057 5 [] (R 2197333 5 [] (R 2190197 6 [] (L 2096893 29 []) (L 2197297 12 [])) (R 2198901 10 [5] (L 2198177 4 []) .nil)) (R 2287777 7 [1] (R 2287651 22 [3,7] (L 2209363 5 []) .nil) (R 2290213 7 [] (L 2288667 15 [9]) .nil)))) (R 2357567 8 [6] (R 2310141 10 [1,5] (R 2301671 6 [] (R 2298811 16 [3] (L 2292049 8 [3]) (L 2300681 8 [])) (R 2306671 10 [] (L 2302577 17 [12,14]) .nil)) (R 2353033 7 [3] (R 2352697 21 [] (L 2339443 9 []) .nil) (R 2357527 10 [] (L 2356657 18 [9]) .nil))) (R 2385331 6 [3,5] (R 2362361 13 [] (R 2359541 1 [] (L 2358007 8 [1]) .nil) (R 2380409 5 [] (L 2366563 9 [3,7]) .nil)) (R 2431101 7 [5] (R 2412111 13 [] (L 2385343 5 []) .nil) (R 2473453 34 [] (L 2466721 23 [7,9,19,21]) .nil)))))
private def wsTree145 : List (List Nat) := [[],[113],[1171],[2381],[113],[],[857],[],[],[373,571,457,1861,269],[47],[643],[],[],[1051],[],[],[21407],[90793],[59,37,139],[37],[],[739,151,107],[103],[101,37],[97,43,89,727,4157,22037],[73],[1709,131,8243],[53],[83,19739],[],[1427],[53,1433],[2027,16487],[],[20849],[47],[21317],[109],[],[1237],[],[199],[],[],[1153,59],[47,307,101,149],[433],[139,127,1013,83,59,3779],[173,3803,107,37,3163,419]]
private def rowTree72 : Cache := R 1983103 13 [] rowTree144 rowTree145
private def rowTree146 : Cache := (R 2555591 4 [] (R 2522347 15 [9] (R 2482351 6 [] (R 2479789 9 [3,9] (R 2478403 20 [] (L 2474881 18 []) (L 2479051 10 [5])) (R 2482211 2 [2] (L 2479801 14 []) .nil)) (R 2517953 12 [2] (R 2501143 18 [7] (L 2490349 16 []) .nil) (R 2522263 10 [] (L 2519203 3 []) .nil))) (R 2535923 5 [2] (R 2532601 10 [] (R 2530783 18 [7] (L 2522473 9 []) (L 2530813 8 [7])) (R 2535067 12 [1] (L 2533843 6 [3]) .nil)) (R 2546101 7 [] (R 2542591 10 [] (L 2541061 20 [13,19]) .nil) (R 2555589 6 [1] (L 2555579 5 [4]) .nil)))) (R 2930401 11 [] (R 2724401 3 [2] (R 2719963 3 [] (R 2719207 5 [] (L 2719091 11 [6]) (L 2719853 2 [])) (R 2721171 13 [] (L 2720873 1 []) .nil)) (R 2923861 2 [] (R 2906903 19 [12,16] (L 2725379 2 []) .nil) (R 2929603 13 [] (L 2925409 17 []) .nil))) (R 2968243 7 [] (R 2939737 1 [1] (R 2939311 4 [] (L 2938487 11 [2,4]) .nil) (R 2959163 11 [] (L 2951741 18 []) .nil)) (R 2980927 4 [] (R 2976353 16 [16] (L 2974787 9 [6,8]) .nil) (R 2986981 13 [3,9] (L 2980937 4 [4]) .nil)))))
private def wsTree146 : List (List Nat) := [[79],[149],[199,6067],[1213],[97],[181,641,17957,61,263],[397],[],[163,37,41,257],[53,61,84869],[41],[1747,41,103],[],[],[],[9511],[47],[],[],[131,47],[],[67,79,443],[587,347],[47,887,73,613,563,3469],[10589],[],[211,2729],[],[],[881],[],[61],[47,22279,4561,3557,43],[],[],[1637],[],[311],[7727,7853],[541],[],[],[71,61,739],[3529],[191],[],[691,61,41],[],[167],[]]
private def rowTree147 : Cache := (R 3221101 12 [] (R 3120517 22 [1] (R 3014323 5 [3] (R 2994787 12 [] (R 2989649 1 [] (L 2989369 7 [1,5]) (L 2991641 14 [])) (R 3014229 4 [1] (L 2996537 15 [2,8,14]) .nil)) (R 3104887 22 [1] (R 3079627 15 [] (L 3014911 10 [3,9]) .nil) (R 3109213 17 [] (L 3109087 27 []) .nil))) (R 3145327 12 [9] (R 3128771 10 [] (R 3120771 11 [3,11] (L 3120643 13 []) (L 3121087 16 [])) (R 3137153 11 [6,10] (L 3135487 20 [5]) .nil)) (R 3145721 13 [6] (R 3145719 11 [1,11] (L 3145341 12 [1,7]) .nil) (R 3216793 14 [] (L 3210301 6 [3,5]) .nil)))) (R 3570197 1 [] (R 3407443 22 [] (R 3246451 20 [13] (R 3241471 16 [] (L 3221593 4 [3]) (L 3244513 8 [])) (R 3405823 25 [23] (L 3248023 11 [7]) .nil)) (R 3529103 2 [] (R 3529033 6 [3] (L 3456239 16 [12,16]) .nil) (R 3535923 12 [4] (L 3529289 3 []) .nil))) (R 3633661 7 [] (R 3623183 9 [6] (R 3605149 11 [1] (L 3570671 7 []) .nil) (R 3628081 20 [] (L 3624199 9 [5,9]) .nil)) (R 3680841 12 [11] (R 3673729 11 [11] (L 3646249 13 [1,13]) .nil) (R 3698477 2 [] (L 3685921 8 [5]) .nil)))))
private def wsTree147 : List (List Nat) := [[277],[103,6091,127703],[],[16883],[],[211],[179,367],[],[751],[41,101],[127,3571],[4073],[37],[],[22613],[461,83],[829,37],[1999],[1597],[71,151],[461,107,251],[227],[53,967,47,349],[113,5821,1319,3929,47],[2803],[],[],[53,631],[61,191,181,83,28579],[619,67,43,239],[],[103],[43,499507],[109],[],[],[199],[3041,5861,3709,419],[],[127,3463,523],[5153],[271,149],[3169],[43,151,41,67],[59],[311,4259,313,41,103],[113,73,173],[67,1321,5689],[41],[41]]
private def rowTree73 : Cache := R 2988451 5 [] rowTree146 rowTree147
private def rowTree36 : Cache := R 2473531 10 [3,5] rowTree72 rowTree73
private def rowTree148 : Cache := (R 3995647 18 [] (R 3746739 2 [] (R 3717089 11 [] (R 3714943 19 [7,11] (R 3710221 18 [] (L 3710181 5 []) (L 3710523 2 [])) (R 3716401 4 [] (L 3715447 7 [1]) .nil)) (R 3724653 4 [] (R 3719167 4 [] (L 3718487 4 []) .nil) (R 3745663 4 [] (L 3737311 10 [3,9]) .nil))) (R 3842917 7 [1] (R 3813781 4 [3] (R 3753763 3 [] (L 3748361 6 [2]) (L 3753971 6 [2,6])) (R 3831763 1 [] (L 3830983 4 []) .nil)) (R 3975913 9 [] (R 3966337 17 [9] (L 3849133 4 []) .nil) (R 3989017 18 [17] (L 3987457 19 [9,17]) .nil)))) (R 4427917 14 [9] (R 4361561 6 [] (R 4020223 13 [11] (R 4007413 3 [3] (L 4005313 3 []) (L 4007917 11 [])) (R 4194271 25 [3,15] (L 4039957 12 []) .nil)) (R 4394641 2 [1] (R 4385567 5 [2] (L 4371799 3 [1,3]) .nil) (R 4418713 3 [] (L 4395603 6 [6]) .nil))) (R 4605247 10 [] (R 4596871 5 [1,5] (R 4575553 8 [7] (L 4574341 9 []) (L 4576063 15 [])) (R 4603061 9 [] (L 4602569 1 []) .nil)) (R 4620283 10 [] (R 4620281 9 [] (L 4613393 8 [4]) .nil) (R 4704907 5 [] (L 4702429 9 [9]) .nil)))))
private def wsTree148 : List (List Nat) := [[2647,659,643],[179],[73],[47],[89,1627,183349,79,41],[199,41],[],[113],[],[1163],[],[],[1733],[],[151],[397],[],[],[],[],[43],[],[],[],[136861],[2351],[],[103],[],[],[257],[67,463],[229,43,20333,31013],[47],[],[],[],[],[2473],[101,271,14423],[1499],[1777],[101],[37],[269],[],[],[3533],[97],[1277],[223]]
private def rowTree149 : Cache := (R 5045443 7 [] (R 4836871 3 [] (R 4763551 1 [1] (R 4744813 2 [] (R 4716031 16 [1,7] (L 4716013 7 []) (L 4733417 6 [])) (R 4760771 2 [] (L 4754581 6 [1,5]) .nil)) (R 4787521 10 [] (R 4770649 11 [3,9] (L 4770641 11 []) .nil) (R 4824307 10 [5,9] (L 4807177 3 []) .nil))) (R 4980109 7 [1,5,7] (R 4943761 22 [] (R 4862199 8 [] (L 4861363 5 []) (L 4869203 7 [6])) (R 4971937 11 [1] (L 4966081 5 []) .nil)) (R 5037583 27 [] (R 5004701 10 [] (L 4980127 7 []) .nil) (R 5045329 23 [] (L 5043737 6 []) .nil)))) (R 5442497 6 [] (R 5084671 8 [3] (R 5062171 5 [3] (R 5049089 3 [] (L 5046073 12 [11]) (L 5053711 3 [1,3])) (R 5070133 19 [11] (L 5068821 9 [3]) .nil)) (R 5185793 6 [] (R 5111177 6 [2] (L 5092243 15 []) .nil) (R 5439493 3 [3] (L 5192137 7 []) .nil))) (R 5450567 3 [] (R 5448757 8 [5] (R 5448349 5 [] (L 5447441 10 [10]) .nil) (R 5450303 11 [2] (L 5449039 4 []) .nil)) (R 5817997 10 [1] (R 5743699 1 [] (L 5457863 8 [4]) .nil) (R 5863807 17 [13] (L 5847619 6 []) .nil)))))
private def wsTree149 : List (List Nat) := [[],[179],[],[],[97,197,4861],[37963],[53,37,241],[],[],[],[],[1109,61],[],[],[],[43,491,149],[137,4793,41,18287],[4507],[53],[71],[73],[127,53,41],[1601,5749],[43],[809,41,491,57947,479,89],[1129,6481],[73],[7237],[59],[],[383],[],[67],[733,4903,37],[127],[],[67,105899],[],[139,2393],[6841],[],[181,151],[],[103,89],[],[79,37],[1193],[],[67,1063,21599],[4051]]
private def rowTree74 : Cache := R 4715881 6 [1] rowTree148 rowTree149
private def rowTree150 : Cache := (R 6029087 4 [] (R 5977481 15 [6] (R 5949309 5 [] (R 5934031 7 [5] (R 5904553 6 [] (L 5904379 6 [5]) (L 5926141 7 [3])) (R 5946267 14 [5,6,10,12] (L 5937377 11 [2,8]) .nil)) (R 5965121 10 [] (R 5961367 6 [1] (L 5949311 14 []) .nil) (R 5973547 11 [] (L 5968289 10 [4,8]) .nil))) (R 5991697 2 [1] (R 5980867 11 [] (R 5978737 9 [] (L 5978111 8 []) (L 5978911 7 [7])) (R 5990377 11 [] (L 5983231 5 []) .nil)) (R 6028117 4 [] (R 6025049 13 [4] (L 5996527 10 [5,9]) .nil) (R 6028711 3 [] (L 6028633 5 [3]) .nil)))) (R 6290681 7 [] (R 6221857 3 [] (R 6152191 28 [3,5,11,17,23,27] (R 6038503 14 [3,7] (L 6029491 12 [7,9]) (L 6151441 23 [3])) (R 6209773 23 [15] (L 6160337 21 [8]) .nil)) (R 6267367 21 [5] (R 6241033 20 [] (L 6233351 3 []) .nil) (R 6290679 8 [1] (L 6273923 15 [4,12]) .nil))) (R 6443551 3 [1,3] (R 6432169 16 [] (R 6420121 20 [1] (L 6291437 14 [6,10]) .nil) (R 6440251 4 [1,3] (L 6433303 8 []) .nil)) (R 6492511 9 [] (R 6492499 6 [] (L 6479047 5 []) .nil) (R 6496243 8 [] (L 6495463 5 []) .nil)))))
private def wsTree150 : List (List Nat) := [[113],[541,107],[421,157],[89,67,643],[],[347],[],[383,67,77711],[157,2939],[],[],[237901],[89,457],[],[],[223],[59],[53],[],[71,36107],[941],[],[46279],[881],[353],[],[227,71],[],[1123,337,1187,881],[],[],[541,571,37],[809,5527],[487,109,494341],[449,1987],[97],[],[7681],[157,173],[],[5939,137,8563],[6043,463,131],[43,449],[],[271],[43,47,101],[137,139,79],[5849],[103],[]]
private def rowTree151 : Cache := (R 7292497 13 [] (R 7070423 9 [2,8] (R 6960469 5 [1] (R 6815731 20 [7,9,19] (R 6758431 23 [] (L 6749383 27 [3]) (L 6814873 25 [])) (R 6949003 8 [7] (L 6912431 16 [2,10]) .nil)) (R 7069971 11 [9] (R 7059401 12 [2,6] (L 7058091 10 [7]) .nil) (R 7070143 3 [] (L 7070083 7 [7]) .nil))) (R 7210171 6 [5] (R 7089437 3 [] (R 7071791 5 [] (L 7071481 8 [3]) (L 7072157 5 [])) (R 7142551 1 [1] (L 7141227 2 []) .nil)) (R 7265777 16 [2,14,16] (R 7255411 16 [] (L 7210297 13 []) .nil) (R 7287703 16 [] (L 7286491 21 [9]) .nil)))) (R 7430287 7 [] (R 7374127 4 [] (R 7352021 7 [2] (R 7303423 11 [] (L 7303001 22 [18]) (L 7347331 8 [7])) (R 7374109 5 [] (L 7357613 3 []) .nil)) (R 7419967 21 [9,21] (R 7419583 24 [3] (L 7405303 16 [15]) .nil) (R 7420593 6 [3] (L 7420359 5 [1]) .nil))) (R 7661173 5 [] (R 7458181 5 [5] (R 7442509 7 [3] (L 7430893 18 []) .nil) (R 7624453 1 [] (L 7496723 4 []) .nil)) (R 7928863 11 [] (R 7685833 15 [7] (L 7679503 1 []) .nil) (R 7975981 9 [1,7] (L 7974763 15 [3,7]) .nil)))))
private def wsTree151 : List (List Nat) := [[37,131,233],[],[3041],[557,4519,37],[2113,823,97,83,71,72229,39227],[7879,53,881],[271],[],[],[1213,709,293,11587,52489],[207017],[283,2521,7949,9181],[],[],[2693],[],[43],[],[313,89],[],[89],[59],[2351,47],[4253],[887,12553,42487,5813],[4591,25069691,647],[53],[],[389],[],[769,73,1061],[37,67],[43],[],[97],[163,59],[409,83],[181,53,39679],[67,109],[],[101],[61],[],[],[],[71,113],[],[],[2161],[997,61]]
private def rowTree75 : Cache := R 6741193 5 [] rowTree150 rowTree151
private def rowTree37 : Cache := R 5902871 8 [] rowTree74 rowTree75
private def rowTree18 : Cache := R 3709793 19 [10] rowTree36 rowTree37
private def rowTree152 : Cache := (R 9226687 15 [5] (R 8790283 8 [] (R 8033953 26 [] (R 8002663 12 [] (R 7995391 21 [1,5,11,19,21] (L 7995331 21 [5]) (L 8002081 14 [])) (R 8017129 7 [7] (L 8015863 14 []) .nil)) (R 8720709 9 [8] (R 8038783 13 [11] (L 8037943 12 [11]) .nil) (R 8789141 1 [] (L 8749901 6 []) .nil))) (R 9193741 5 [] (R 9160817 7 [4] (R 9148661 5 [2] (L 8855223 8 [3]) (L 9156143 14 [6,10])) (R 9192991 9 [7,9] (L 9168337 4 []) .nil)) (R 9199543 10 [] (R 9198493 8 [] (L 9196717 18 [5,17]) .nil) (R 9224191 15 [9] (L 9210449 10 []) .nil)))) (R 9438103 1 [] (R 9429127 17 [] (R 9339199 13 [] (R 9239071 10 [9] (L 9228287 10 []) (L 9239401 4 [])) (R 9425281 7 [] (L 9404251 5 []) .nil)) (R 9431761 9 [1,3] (R 9430111 20 [1] (L 9430051 14 []) .nil) (R 9437341 16 [3] (L 9432061 13 [1,3,9]) .nil))) (R 9489037 5 [1,5] (R 9471103 4 [] (R 9459001 10 [1,3] (L 9458881 14 []) (L 9459487 16 [1])) (R 9478363 18 [] (L 9473449 7 [1]) .nil)) (R 9521777 8 [4,6] (R 9521213 13 [] (L 9509161 8 []) .nil) (R 9528583 6 [] (L 9528571 7 [3]) .nil)))))
private def wsTree152 : List (List Nat) := [[79,53],[21821],[113,45823],[],[619,101,53],[223,10267,74381,1103],[257,113,5179,643,79,2963],[271],[89,17393],[41,3067],[41],[],[],[113,4451],[],[],[],[29147,193,179],[37,6143,41],[131,59],[71],[163],[11909],[3911],[359,39367],[43],[],[4817,163],[59,7741,3253],[2879,157],[733,2447,275399],[317],[733,181,313],[691],[211,41],[43,983,6959,199,233,43],[1531,47],[6263,2557],[157],[],[],[],[139,2129,241,101,20123,47],[73,695377],[359,71,829,173],[23819],[109,37],[151,277],[],[],[953,313]]
private def rowTree153 : Cache := (R 10124287 5 [] (R 9960217 9 [] (R 9914321 17 [] (R 9724413 4 [] (R 9672307 1 [] (L 9646793 3 []) (L 9673577 4 [])) (R 9900433 20 [11] (L 9859231 20 [5,11]) .nil)) (R 9943267 13 [1,5,9,13] (R 9935683 22 [3,7] (L 9917557 11 [1,5,9]) .nil) (R 9960199 7 [] (L 9943873 23 [7]) .nil))) (R 10074343 1 [] (R 10008791 3 [] (R 9989641 21 [5] (L 9961453 13 [7,11]) (L 9995647 14 [])) (R 10071811 6 [1] (L 10010611 11 [9]) .nil)) (R 10098841 1 [] (R 10090873 8 [7] (L 10086481 10 [3]) .nil) (R 10113881 6 [] (L 10104361 8 [5]) .nil)))) (R 10222329 11 [8] (R 10168831 11 [] (R 10137521 11 [] (R 10130431 3 [] (L 10129333 6 []) (L 10135423 6 [])) (R 10143731 5 [] (L 10142093 7 [2]) .nil)) (R 10215809 12 [] (R 10185331 6 [3] (L 10184473 6 []) .nil) (R 10221523 9 [] (L 10217469 10 [7,8]) .nil))) (R 11635243 4 [] (R 10878677 6 [] (R 10796651 7 [] (L 10223603 5 []) .nil) (R 11487337 3 [1] (L 10931213 1 []) .nil)) (R 11635993 11 [7] (R 11635933 9 [7] (L 11635867 19 []) .nil) (R 11717147 6 [] (L 11702833 14 []) .nil)))))
private def wsTree153 : List (List Nat) := [[107],[149],[15377,5783,297023],[4603],[97],[],[73],[43],[18049],[],[2797],[],[6151],[113,81869,1627],[],[],[157,41,71,61],[],[43],[],[61,401],[],[1013],[149,37,101,58711],[107],[83],[5843,48121,37,173],[73,53],[41],[71],[919],[],[109],[],[],[587],[919],[37],[971,34589],[],[389,37],[647,653],[709,18701],[],[],[],[],[3677,67,1481,79],[467],[79,59]]
private def rowTree76 : Cache := R 9535877 3 [] rowTree152 rowTree153
private def rowTree154 : Cache := (R 11991563 4 [4] (R 11874881 3 [] (R 11757637 11 [] (R 11737169 11 [4] (R 11721607 17 [] (L 11720857 14 [5]) (L 11725663 25 [])) (R 11753947 8 [] (L 11737183 12 [11]) .nil)) (R 11813159 7 [] (R 11809361 5 [] (L 11759023 10 [7]) .nil) (R 11872849 1 [] (L 11867453 1 []) .nil))) (R 11962371 4 [] (R 11922733 6 [] (R 11883541 4 [] (L 11876927 3 []) (L 11899331 6 [])) (R 11942071 22 [7,11] (L 11938009 3 []) .nil)) (R 11967051 2 [2] (R 11966077 16 [] (L 11964797 12 [2,10]) .nil) (R 11986147 16 [9] (L 11984993 4 []) .nil)))) (R 12540421 8 [3] (R 12436729 7 [] (R 12073471 5 [5] (R 12055627 5 [] (L 12033619 5 [1,5]) (L 12057257 7 [])) (R 12319217 20 [8] (L 12302131 20 []) .nil)) (R 12484543 24 [] (R 12474367 19 [17] (L 12465941 3 []) .nil) (R 12535807 19 [9] (L 12534271 23 [13,17]) .nil))) (R 12844561 10 [] (R 12824809 6 [3] (R 12582813 10 [7,8] (L 12581357 14 []) .nil) (R 12840391 14 [11] (L 12840241 29 [1,7]) .nil)) (R 12864211 9 [] (R 12860209 9 [] (L 12845383 7 []) .nil) (R 12867583 16 [7] (L 12867523 9 []) .nil)))))
private def wsTree154 : List (List Nat) := [[71],[227],[3823,1559],[],[43,131],[6917,1319],[1877,41],[],[61],[137],[],[13877],[97],[],[1933],[1979],[2027],[],[],[2027,6761,151],[],[43],[],[131,53,43],[571],[389],[59],[199,2423],[113],[349],[],[5059],[607,409,2029,317],[2731,997,167,353,1319],[137],[941,107,449],[89],[],[89,1009,1693,503,89],[107,4799],[41],[2707,41,3037],[61,1201,971,163,2237],[37,43],[37,5427251],[37,229,1543],[313,107],[],[41],[97]]
private def rowTree155 : Cache := (R 14284309 4 [] (R 13631383 27 [7] (R 13481563 21 [] (R 12965863 20 [] (R 12891007 5 [] (L 12890881 10 [3,9]) (L 12965047 15 [])) (R 12990133 4 [] (L 12984703 17 []) .nil)) (R 13523341 9 [1] (R 13520383 18 [3] (L 13500313 15 [11]) .nil) (R 13629811 17 [3,9,11] (L 13621633 25 [3,23]) .nil))) (R 13915619 6 [] (R 13893623 8 [] (R 13824469 8 [] (L 13631449 17 [5,15]) (L 13850477 6 [])) (R 13909471 15 [1,3,9] (L 13897519 2 []) .nil)) (R 14169607 3 [] (R 14116537 1 [] (L 13920937 5 []) .nil) (R 14282671 4 [] (L 14278093 6 []) .nil)))) (R 14821027 3 [] (R 14630893 4 [] (R 14534647 9 [5] (R 14421103 9 [] (L 14285041 2 []) (L 14494891 4 [])) (R 14611423 14 [7] (L 14586673 19 [15]) .nil)) (R 14724887 8 [] (R 14723999 9 [] (L 14723237 12 [6,12]) .nil) (R 14810623 15 [] (L 14748199 8 [3]) .nil))) (R 14840831 8 [] (R 14839711 8 [1] (R 14833901 4 [2] (L 14824699 6 []) .nil) (R 14840717 5 [2] (L 14839927 19 []) .nil)) (R 14859967 9 [] (R 14848333 14 [3] (L 14843903 12 [8,12]) .nil) (R 14869049 4 [] (L 14864383 3 []) .nil)))))
private def wsTree155 : List (List Nat) := [[],[647,43,193],[101],[2897,83],[37],[59,1091],[181,2719],[83],[],[79,3691],[43],[],[6803,277,179897],[],[],[1373],[5879,47713],[59,1367,37,85363],[71],[37],[587],[],[],[883],[],[283],[],[109],[],[71],[],[53],[8849],[1051],[1871,113],[],[],[],[],[167],[47,11933],[],[],[],[69431],[41,2243],[107],[61],[],[1777]]
private def rowTree77 : Cache := R 12883261 11 [7] rowTree154 rowTree155
private def rowTree38 : Cache := R 11719657 16 [] rowTree76 rowTree77
private def rowTree156 : Cache := (R 15988771 20 [] (R 15015923 3 [] (R 14985293 13 [10] (R 14915611 4 [] (R 14886253 4 [] (L 14884999 3 []) (L 14898577 2 [])) (R 14949259 1 [] (L 14940391 5 [3]) .nil)) (R 15012881 4 [] (R 14993459 1 [] (L 14993443 6 []) .nil) (R 15015883 4 [] (L 15015103 7 []) .nil))) (R 15922873 13 [] (R 15322333 14 [11] (R 15295579 9 [1,5] (L 15248887 1 []) (L 15317893 11 [])) (R 15396517 3 [] (L 15326953 9 []) .nil)) (R 15951961 8 [] (R 15950311 13 [3] (L 15947131 2 []) .nil) (R 15985129 7 [] (L 15980641 5 []) .nil)))) (R 16159831 6 [3] (R 16029787 1 [] (R 16004551 15 [15] (R 15990979 4 [] (L 15990781 22 []) (L 16004449 16 [3])) (R 16029049 5 [1] (L 16021177 5 []) .nil)) (R 16077451 11 [5,11] (R 16075903 15 [3] (L 16066243 16 []) .nil) (R 16078933 6 [] (L 16077463 10 []) .nil))) (R 17500831 9 [] (R 16777183 25 [] (R 16646017 19 [1,9] (L 16233571 2 []) .nil) (R 17499709 7 [1] (L 17499611 4 []) .nil)) (R 17555977 5 [] (R 17542857 4 [] (L 17542267 3 []) .nil) (R 17582489 1 [] (L 17580461 3 []) .nil)))))
private def wsTree156 : List (List Nat) := [[79,353,163,37],[37],[79,163],[],[],[461,61],[479],[],[],[],[],[9157],[],[97,547],[71],[179,113],[101,59],[281],[563,1021],[691],[47],[151,41],[61,263,71,233],[],[47,337],[97,1429],[],[],[1777,197,149,12107],[41],[467,43,47,71,48121,223,281],[241,491,53,1447],[],[607],[1459,73,41],[],[],[],[],[79,743,16843],[33773,47],[],[],[223],[1459],[],[241],[],[],[]]
private def rowTree157 : Cache := (R 18678271 13 [9] (R 18301207 13 [5] (R 17710433 2 [] (R 17613811 5 [] (R 17611981 6 [] (L 17608831 3 [1]) (L 17613311 8 [])) (R 17709331 3 [3] (L 17674397 1 []) .nil)) (R 18255361 4 [] (R 18241217 9 [4] (L 18217007 10 [2]) .nil) (R 18301081 12 [] (L 18295747 8 [1]) .nil))) (R 18420991 5 [5] (R 18390487 9 [] (R 18385231 19 [9] (L 18310351 10 [3]) (L 18387427 7 [])) (R 18410417 8 [8] (L 18395863 8 []) .nil)) (R 18452821 13 [] (R 18445183 16 [7] (L 18437941 1 []) .nil) (R 18480127 14 [] (L 18456573 4 []) .nil)))) (R 18932503 9 [7] (R 18899203 6 [] (R 18860489 8 [8] (R 18848611 8 [] (L 18824263 4 []) (L 18860221 9 [])) (R 18899161 13 [] (L 18864121 13 [3]) .nil)) (R 18918001 9 [9] (R 18902179 11 [7] (L 18899263 7 []) .nil) (R 18931291 15 [] (L 18918973 10 []) .nil))) (R 19047613 8 [] (R 18957823 11 [] (R 18957217 7 [] (L 18946897 8 [5]) .nil) (R 19042379 3 [] (L 18978073 4 []) .nil)) (R 19294783 4 [] (R 19291487 5 [2] (L 19071707 3 []) .nil) (R 19346963 5 [] (L 19296507 3 [2]) .nil)))))
private def wsTree157 : List (List Nat) := [[229,41539,67,163],[54421],[2377],[1453,739],[41],[641],[233],[631],[],[109],[191],[409],[227,113,101],[59],[],[43],[109,353],[167,71],[317],[],[19507],[1229,1801,41,53],[347],[],[],[197],[],[],[],[179,677,113],[],[151,9817,167],[17021,859],[41,39181,293],[191],[101],[107],[37,26111,41,2731],[239],[],[179,53,62939],[43,20753],[],[],[2539],[11677],[],[107],[509],[41]]
private def rowTree78 : Cache := R 17591363 1 [] rowTree156 rowTree157
private def rowTree158 : Cache := (R 20248687 6 [] (R 19838311 7 [] (R 19788247 10 [] (R 19633183 14 [] (R 19375613 6 [] (L 19375381 3 []) (L 19633057 25 [])) (R 19764883 1 [] (L 19733641 15 []) .nil)) (R 19829107 12 [9] (R 19799071 18 [17] (L 19791721 11 [5,7]) .nil) (R 19835113 9 [] (L 19831657 16 []) .nil))) (R 20147863 9 [] (R 19922887 20 [13] (R 19886533 19 [7] (L 19870153 13 []) (L 19920493 10 [3,7])) (R 20143621 6 [1] (L 19963511 6 []) .nil)) (R 20184601 6 [1,3] (R 20183173 8 [3,7] (L 20181823 7 [3]) .nil) (R 20227379 4 [] (L 20209891 6 [1]) .nil)))) (R 21763361 9 [2,6] (R 20444619 10 [8] (R 20356783 14 [] (R 20278043 3 [] (L 20275293 5 [3]) (L 20280191 7 [2])) (R 20443891 4 [] (L 20369011 18 [1]) .nil)) (R 21753211 8 [] (R 21583777 3 [] (L 20447193 10 [3]) .nil) (R 21763327 9 [5,9] (L 21759553 10 []) .nil))) (R 21812029 7 [] (R 21796273 5 [] (R 21796109 2 [] (L 21769217 7 []) .nil) (R 21799403 2 [] (L 21798929 16 []) .nil)) (R 23386871 4 [] (R 23302849 3 [3] (L 22974613 4 []) .nil) (R 23454481 17 [] (L 23427197 8 [2,8]) .nil)))))
private def wsTree158 : List (List Nat) := [[179],[571],[],[131,173],[241],[691],[919,18457,11519,422339,1087],[],[7213,36943],[53],[53,1009,65141,43],[26993],[73],[449,41,4363],[61],[419],[43],[41],[],[401],[73],[],[],[],[],[5749],[],[157,2153,61,821,127],[97,205619],[],[13267,67],[],[59],[101,479,35617,461,1237],[],[],[479],[47],[],[59],[],[],[113],[41],[5851],[211],[],[367],[1609,43],[137,593]]
private def rowTree159 : Cache := (R 24038687 6 [] (R 23858617 8 [1,5] (R 23736127 3 [] (R 23507849 8 [] (R 23485951 7 [7] (L 23483597 3 []) (L 23486417 9 [2])) (R 23674771 21 [7] (L 23618803 5 []) .nil)) (R 23766791 5 [2] (R 23749529 2 [] (L 23749507 7 []) .nil) (R 23857573 4 [] (L 23812351 7 []) .nil))) (R 23924289 5 [5] (R 23894371 13 [3] (R 23879633 3 [] (L 23859103 10 [3]) (L 23894317 12 [1])) (R 23916259 2 [1] (L 23895847 18 [1]) .nil)) (R 23985993 3 [] (R 23982271 20 [1,9,17] (L 23927943 7 [6]) .nil) (R 23986173 4 [2] (L 23986111 5 [3]) .nil)))) (R 25034561 15 [] (R 24641489 16 [] (R 24116349 6 [5] (R 24114289 3 [3] (L 24067237 4 []) (L 24114883 3 [])) (R 24638387 18 [] (L 24412447 22 [9]) .nil)) (R 24952831 9 [] (R 24948607 9 [5] (L 24948263 5 [2]) .nil) (R 24966167 8 [4] (L 24966041 2 []) .nil))) (R 25680481 11 [7,11] (R 25083391 21 [5] (R 25079311 11 [] (L 25072651 8 [1,3]) .nil) (R 25161727 16 [] (L 25100287 14 [1]) .nil)) (R 25720033 3 [] (R 25719931 2 [] (L 25703113 10 []) .nil) (R 25727533 11 [] (L 25721881 3 []) .nil)))))
private def wsTree159 : List (List Nat) := [[41],[],[],[167,25457],[43],[3613],[4801,3527],[197,599,103,9161,151],[1481],[],[],[223],[],[4643,1051],[7919],[283,4597],[3637],[61],[41,461],[],[1493,81041],[],[673,89,103,241,421,37],[991],[601],[],[37],[37,79,373],[5651,223],[193],[157],[41],[167,103,2477,773],[71,83],[],[1499],[],[157],[],[1129],[12823,613,967,2113],[41,2027,79,1621],[],[197,5059,229,923453],[569],[41],[],[2477],[41,59],[53,269]]
private def rowTree79 : Cache := R 23472881 1 [] rowTree158 rowTree159
private def rowTree39 : Cache := R 19347049 4 [] rowTree78 rowTree79
private def rowTree19 : Cache := R 14870557 1 [] rowTree38 rowTree39
private def rowTree9 : Cache := R 7977547 13 [] rowTree18 rowTree19
private def rowTree4 : Cache := R 1554733 13 [7] rowTree8 rowTree9
private def rowTree160 : Cache := (R 28565331 1 [] (R 27046681 9 [5] (R 25954441 15 [] (R 25914529 4 [] (R 25767157 12 [1] (L 25764859 8 [1,7]) (L 25780339 8 [5])) (R 25931743 13 [] (L 25930099 12 [1,3]) .nil)) (R 26997433 8 [] (R 25985023 4 [] (L 25970047 9 [1,5]) .nil) (R 27045031 3 [] (L 27038491 13 []) .nil))) (R 28232263 3 [3] (R 27807277 4 [] (R 27257983 5 [] (L 27241603 13 []) (L 27259609 13 [9])) (R 28067381 1 [] (L 27818941 7 []) .nil)) (R 28326517 3 [] (R 28323433 6 [] (L 28287381 7 [2,5]) .nil) (R 28565329 1 [1] (L 28564861 5 []) .nil)))) (R 29678591 18 [2,6] (R 29408083 5 [] (R 29063107 13 [5] (R 29019817 15 [1] (L 28836239 16 []) (L 29025823 19 [])) (R 29222911 20 [] (L 29069311 14 [1]) .nil)) (R 29671423 9 [] (R 29666753 1 [] (L 29626199 6 []) .nil) (R 29678153 8 [2] (L 29676833 12 [2]) .nil))) (R 29732107 4 [] (R 29684033 9 [4] (R 29679487 9 [] (L 29679421 14 []) (L 29683711 18 [11,13])) (R 29731081 7 [] (L 29695453 19 []) .nil)) (R 29737537 11 [9] (R 29737087 3 [] (L 29736613 14 []) .nil) (R 29739463 7 [7] (L 29738263 8 [7]) .nil)))))
private def wsTree160 : List (List Nat) := [[],[37],[71,107],[53],[],[],[11731],[29347,71],[367,89113],[137],[],[37],[211,73],[277,71],[],[1039],[2503],[313,37],[1307,229,61,261379,181],[],[751],[79],[],[97,883],[],[491],[37,8779,239],[2777],[],[],[59,307],[59,337],[1049,131,61,2273,59],[103,1997],[6473,79],[],[],[47,17627],[69827],[449],[79,967],[691,421],[37,111119],[1039,163,127,112331],[],[47,5233],[],[],[587,571],[],[761]]
private def rowTree161 : Cache := (R 31715329 11 [] (R 30473221 8 [1,7] (R 29796637 1 [] (R 29770093 3 [3] (R 29752671 9 [] (L 29745311 4 [2]) (L 29753117 1 [])) (R 29795851 6 [] (L 29795597 5 [2]) .nil)) (R 29968923 7 [6,7] (R 29898487 7 [5] (L 29834977 18 []) .nil) (R 30405511 1 [1] (L 30031833 4 [2]) .nil))) (R 30591241 6 [1] (R 30510187 1 [] (R 30507787 17 [] (L 30495931 2 []) (L 30509641 9 [5])) (R 30591157 3 [] (L 30585061 13 [3]) .nil)) (R 30647851 2 [1] (R 30643033 5 [] (L 30591391 7 [5,7]) .nil) (R 30742849 6 [5] (L 30742729 7 [3,5,7]) .nil)))) (R 32154889 30 [3] (R 31981567 19 [] (R 31975711 13 [7] (R 31910401 3 [] (L 31891351 12 [1,3]) (L 31959331 19 [1,5,11,13,15,19])) (R 31981507 24 [5] (L 31977481 17 [5,11]) .nil)) (R 32058097 5 [] (R 32031691 10 [] (L 32024557 12 []) .nil) (R 32142463 15 [3] (L 32067373 12 [3]) .nil))) (R 33554167 24 [5] (R 33288097 15 [] (R 32319871 13 [] (L 32300449 16 [1,11]) .nil) (R 33548287 20 [] (L 33292033 19 []) .nil)) (R 34907799 7 [1,7] (R 34907601 8 [7] (L 34882709 7 []) .nil) (R 34999543 12 [] (L 34999417 6 []) .nil)))))
private def wsTree161 : List (List Nat) := [[2143,2477],[],[37],[],[131,28711,5021],[],[],[],[],[53,5167],[],[53,59],[],[67],[],[2357],[1747],[],[1049],[],[71,743,3539,127,67],[],[],[179],[],[],[137,419,39679,1249,71,67,8689],[],[97,71,127,73],[79],[1123],[],[47,5171],[4861,42017,31531],[251,83207],[263,37,3457],[2879,503],[],[],[79,73523],[61,251],[389,270583,107,79],[157,47,53,311],[397,1483,677,401],[163],[47],[83],[61],[257],[257]]
private def rowTree80 : Cache := R 29740987 1 [] rowTree160 rowTree161
private def rowTree162 : Cache := (R 37425757 6 [] (R 36671377 1 [] (R 35349553 3 [] (R 35178883 9 [3,7] (R 35164821 5 [1] (L 35162571 1 []) (L 35170081 6 [3])) (R 35348183 5 [] (L 35226623 6 [4]) .nil)) (R 36482387 4 [] (R 36433823 16 [] (L 35349691 1 [1]) .nil) (R 36624641 11 [2,6] (L 36624017 5 []) .nil))) (R 36896767 16 [] (R 36792241 1 [] (R 36673489 5 [5] (L 36673409 8 []) (L 36768847 18 [9])) (R 36830951 2 [] (L 36820787 2 []) .nil)) (R 36954737 12 [] (R 36906393 3 [] (L 36901001 11 [2]) .nil) (R 36962257 5 [] (L 36957651 7 [7]) .nil)))) (R 38087249 7 [] (R 37867289 7 [] (R 37720931 13 [10] (R 37601779 1 [] (L 37542343 3 []) (L 37708777 6 [])) (R 37789739 7 [] (L 37741981 9 []) .nil)) (R 37897837 9 [] (R 37894273 7 [] (L 37883203 7 []) .nil) (R 38084839 5 [] (L 38035897 6 []) .nil))) (R 38596469 5 [] (R 38165443 3 [] (R 38165191 7 [1,5] (L 38095213 6 []) .nil) (R 38587159 2 [] (L 38165503 2 []) .nil)) (R 38748811 2 [] (R 38694881 4 [] (L 38692589 12 [4]) .nil) (R 38897589 1 [] (L 38891333 8 []) .nil)))))
private def wsTree162 : List (List Nat) := [[],[],[],[],[],[],[3593],[337,1861],[1231],[],[3469,277,1499,599],[],[],[3359],[47],[43],[],[67,149],[719],[],[],[71,53,2797],[173],[],[223],[127],[],[],[43],[],[14771],[127,19727],[],[941,383],[],[],[],[41,19477],[5233],[1117],[],[37],[],[],[],[59],[593],[17041,47],[],[751,2953]]
private def rowTree163 : Cache := (R 40566721 13 [] (R 40319593 1 [] (R 39840967 9 [5,9] (R 39578761 17 [5] (R 39527353 2 [] (L 38955071 6 []) (L 39570721 24 [7])) (R 39662563 8 [] (L 39652631 4 []) .nil)) (R 40037561 12 [] (R 40035151 1 [] (L 39845887 24 [17]) .nil) (R 40287241 6 [] (L 40241407 7 []) .nil))) (R 40419769 13 [7] (R 40356223 14 [] (R 40346233 13 [] (L 40339391 7 [2]) (L 40353163 18 [])) (R 40369201 9 [1] (L 40363531 5 []) .nil)) (R 40488113 1 [] (R 40429117 9 [] (L 40419781 6 []) .nil) (R 40562623 5 [3] (L 40561149 3 []) .nil)))) (R 40894373 1 [] (R 40738021 5 [1] (R 40656991 19 [11] (R 40568371 7 [] (L 40568359 4 []) (L 40574131 8 [3])) (R 40711903 24 [19,23] (L 40677367 11 [1]) .nil)) (R 40889251 2 [] (R 40864899 5 [] (L 40861573 5 []) .nil) (R 40894347 4 [2] (L 40889433 1 []) .nil))) (R 43512817 4 [1] (R 43257343 11 [] (R 43167427 4 [] (L 41544941 1 []) .nil) (R 43508701 6 [5] (L 43506161 3 []) .nil)) (R 43677409 8 [7] (R 43545833 9 [4,6] (L 43532141 18 []) .nil) (R 44931107 7 [2] (L 43677899 6 [4]) .nil)))))
private def wsTree163 : List (List Nat) := [[73,131,41,71,67,114859],[],[103],[38557,3457,1831,3733,283],[],[],[769,229],[],[2957],[9887],[2999],[113,7853],[3767],[307],[43,10429],[191,27791],[],[],[41,74873],[139,28411],[263],[],[127,67],[53],[],[379],[],[2693],[4133,71],[],[97],[1657,14177,47],[101],[683],[],[1453,61],[],[],[],[],[37],[],[],[401],[],[67],[],[47,43],[],[]]
private def rowTree81 : Cache := R 38954109 3 [] rowTree162 rowTree163
private def rowTree40 : Cache := R 35043059 7 [4] rowTree80 rowTree81
private def rowTree164 : Cache := (R 47748889 13 [] (R 47101379 1 [] (R 46972543 8 [7] (R 46866937 4 [] (R 46536229 10 [3] (L 46448599 5 []) (L 46605571 7 [3,5])) (R 46964327 5 [] (L 46920053 7 []) .nil)) (R 47015651 7 [] (R 46972927 9 [] (L 46972867 7 []) .nil) (R 47030521 3 [1] (L 47015791 6 []) .nil))) (R 47409127 4 [1] (R 47237593 1 [] (R 47222921 5 [2] (L 47165053 4 []) (L 47235967 4 [])) (R 47408377 10 [9] (L 47349481 11 []) .nil)) (R 47699563 9 [] (R 47589821 10 [2] (L 47491777 1 []) .nil) (R 47717233 8 [] (L 47702623 7 [3,7]) .nil)))) (R 47850933 8 [3] (R 47788681 3 [] (R 47773027 5 [5] (R 47762009 4 [] (L 47758477 6 []) (L 47762431 3 [])) (R 47788633 5 [] (L 47786911 4 []) .nil)) (R 47814661 10 [1,3] (R 47792707 1 [] (L 47791693 13 []) .nil) (R 47832391 12 [5] (L 47823077 1 []) .nil))) (R 47938021 16 [1] (R 47916973 4 [] (R 47855883 3 [3] (L 47851637 6 [2]) (L 47859187 5 [1,5])) (R 47922997 4 [] (L 47922913 9 []) .nil)) (R 47964541 13 [13] (R 47962591 10 [5] (L 47962531 10 []) .nil) (R 47972343 5 [2,3] (L 47972291 2 []) .nil)))))
private def wsTree164 : List (List Nat) := [[37,4241,499,43711,14759,53],[],[2713],[719],[137,47,227,571],[],[],[],[1303,1613,15971],[53,223],[1307,401],[],[],[97,541],[],[],[],[],[],[61],[241,74161],[37,991],[113],[],[],[],[],[],[4289],[],[],[37],[3767],[],[163],[],[37],[167,5849,523,43],[],[409,577,2767,11213],[56431],[],[],[],[83],[29287],[907,137],[631,9403],[14401,163],[9403],[]]
private def rowTree165 : Cache := (R 51440569 7 [3] (R 49747297 11 [] (R 49203337 18 [] (R 48300811 2 [] (R 48232873 5 [] (L 48227709 12 [4]) (L 48294259 8 [3])) (R 48892079 13 [8] (L 48308023 18 [7]) .nil)) (R 49217527 21 [1] (R 49211527 13 [] (L 49209343 21 []) .nil) (R 49282931 14 [] (L 49277009 12 []) .nil))) (R 50142241 8 [] (R 50063201 7 [] (R 49938051 7 [6] (L 49930303 8 []) (L 49938431 20 [])) (R 50138623 14 [] (L 50137111 4 [3]) .nil)) (R 50200573 20 [] (R 50200193 1 [] (L 50145301 13 [3,9]) .nil) (R 50331549 12 [1] (L 50317313 10 []) .nil)))) (R 51937153 7 [] (R 51534187 6 [1] (R 51470233 12 [11] (R 51454939 6 [3,5] (L 51440671 6 []) (L 51464053 2 [])) (R 51529717 10 [5] (L 51518707 10 [9]) .nil)) (R 51562381 2 [] (R 51546463 8 [] (L 51534313 8 []) .nil) (R 51860197 21 [5] (L 51857221 7 []) .nil))) (R 54001561 9 [1] (R 51963643 1 [] (R 51943411 9 [1,3] (L 51940093 8 []) .nil) (R 53995063 18 [] (L 53994763 14 []) .nil)) (R 54493183 27 [23] (R 54073681 3 [3] (L 54001663 19 [19]) .nil) (R 55299401 11 [10] (L 54525523 13 [3]) .nil)))))
private def wsTree165 : List (List Nat) := [[1493,37],[4451,59],[4603,569],[97],[],[71,43,37,53,191,283],[541,251,18077],[43],[317],[],[73,61,233],[607,137,103],[83],[103,53,455557],[43],[1487,109],[53,101],[3673],[53],[163],[33751],[5179],[],[379,61,41],[2551,113,59,53],[953],[2377,1693],[163],[83],[],[41],[],[43],[337],[],[37],[7211,113],[37,109],[37,47,1181],[53,131,37,4733],[],[86389],[311],[53],[191],[79,179,151,5483],[],[2198003],[409],[461]]
private def rowTree82 : Cache := R 48198729 8 [5,8] rowTree164 rowTree165
private def rowTree166 : Cache := (R 58845151 12 [1,7] (R 57130943 8 [] (R 56571847 7 [] (R 55662457 1 [] (R 55568743 1 [] (L 55397077 1 []) (L 55582771 2 [1])) (R 56559341 5 [] (L 56465443 1 []) .nil)) (R 56876581 2 [] (R 56583173 8 [6,8] (L 56574767 6 []) .nil) (R 57112409 1 [] (L 56877217 1 []) .nil))) (R 58126169 18 [16] (R 57893839 6 [3] (R 57666509 4 [] (L 57131401 6 [1,3]) (L 57681241 5 [3])) (R 58039633 13 [] (L 58033627 12 [1]) .nil)) (R 58138621 6 [] (R 58131527 7 [] (L 58126591 13 [13]) .nil) (R 58424383 7 [7] (L 58379263 9 [3]) .nil)))) (R 59360177 7 [] (R 59284061 6 [2] (R 58992853 3 [] (R 58899549 5 [4] (L 58895107 12 [1]) (L 58903489 14 [5])) (R 59220611 5 [] (L 59203327 6 []) .nil)) (R 59347523 4 [] (R 59327413 2 [] (L 59295097 7 []) .nil) (R 59356663 14 [] (L 59348363 2 []) .nil))) (R 59446649 1 [] (R 59365951 15 [5,7] (R 59364743 3 [2] (L 59364741 4 []) .nil) (R 59426083 2 [] (L 59375163 5 []) .nil)) (R 59480521 1 [] (R 59460913 3 [] (L 59453803 7 []) .nil) (R 59494971 1 [] (L 59487321 9 []) .nil)))))
private def wsTree166 : List (List Nat) := [[2791],[269],[],[],[],[59],[],[],[],[97],[],[37,11197],[],[],[41,109,251],[59],[3347],[61],[],[41],[53],[16519],[66593],[1871,16693,79,421],[37],[],[1601,73],[3061],[],[61],[5653],[167,139],[],[197,61],[],[],[1949],[6569,3457],[113],[],[43],[],[],[],[157,229],[61],[],[2903],[],[167,113,6133,16619,787]]
private def rowTree167 : Cache := (R 63918661 12 [9] (R 61289323 5 [] (R 60063653 1 [] (R 59655517 1 [] (R 59516147 1 [] (L 59514529 11 [5,9]) (L 59540071 5 [1,3,5])) (R 59947073 4 [2] (L 59946847 6 []) .nil)) (R 61163791 1 [] (R 60946441 8 [3,7] (L 60063679 1 []) .nil) (R 61182481 13 [9] (L 61182367 5 []) .nil))) (R 63463297 16 [] (R 61575901 4 [1,3] (R 61435537 3 [] (L 61434811 1 []) (L 61484851 3 [])) (R 63455677 11 [] (L 63426721 20 []) .nil)) (R 63782701 7 [] (R 63687073 6 [] (L 63463423 18 [3,15]) .nil) (R 63831577 13 [5] (L 63798103 8 []) .nil)))) (R 66584449 24 [23] (R 64062169 1 [] (R 63963007 25 [1,5,21] (R 63955267 17 [] (L 63926143 22 [7]) (L 63962953 17 [3])) (R 64021471 11 [] (L 63968767 13 []) .nil)) (R 64635181 1 [] (R 64600897 23 [5] (L 64323583 6 []) .nil) (R 66576067 13 [5] (L 66572383 17 []) .nil))) (R 70296913 3 [] (R 69808217 3 [2] (R 69456427 3 [] (L 67108351 26 [3,15]) .nil) (R 70003327 5 [] (L 70002841 3 []) .nil)) (R 70364831 10 [] (R 70329641 7 [2] (L 70300981 2 []) .nil) (R 70365391 1 [1] (L 70364927 13 []) .nil)))))
private def wsTree167 : List (List Nat) := [[47,37,113],[],[],[],[],[],[],[],[557],[],[107],[],[1693,191],[881,67],[193],[],[],[],[41],[1123,1117],[701,53],[1429,43,1151,163],[61],[37],[349,211],[],[109,61,181],[],[482093,1907377,71],[],[338777],[79],[613,1811],[2609,43,36529],[],[11587,199,719],[41],[181],[191,34883,42612151],[],[],[2549],[761,18583,47],[433],[71],[6689],[191],[37],[],[263,73,44633,787]]
private def rowTree83 : Cache := R 59505339 6 [1,3] rowTree166 rowTree167
private def rowTree41 : Cache := R 55330477 8 [] rowTree82 rowTree83
private def rowTree20 : Cache := R 45877429 2 [] rowTree40 rowTree41
private def rowTree168 : Cache := (R 75440347 3 [1] (R 73543177 4 [] (R 73241281 21 [7,13,17] (R 72868027 12 [] (R 70841783 7 [] (L 70837507 1 []) (L 72867901 18 [5])) (R 73237341 6 [] (L 73237217 2 [2]) .nil)) (R 73346437 1 [] (R 73286911 5 [1] (L 73249151 6 []) .nil) (R 73531687 14 [] (L 73441663 27 []) .nil))) (R 73924467 6 [5] (R 73809101 16 [] (R 73785343 4 [3] (L 73634047 7 []) (L 73792973 4 [])) (R 73915161 6 [1,2] (L 73814287 4 [1]) .nil)) (R 75281473 1 [] (R 74843767 3 [] (L 73924511 5 []) .nil) (R 75437303 4 [] (L 75412873 10 []) .nil)))) (R 76183693 7 [3] (R 75671521 10 [1] (R 75456487 15 [5] (R 75447301 6 [] (L 75442097 14 []) (L 75456361 8 [1])) (R 75498727 8 [] (L 75483901 3 []) .nil)) (R 76071043 3 [3] (R 75917293 10 [3] (L 75672007 7 []) .nil) (R 76174451 6 [] (L 76169657 4 []) .nil))) (R 77294577 6 [1] (R 76330381 7 [5] (R 76228753 4 [] (L 76228567 5 []) (L 76229491 1 [])) (R 77185901 3 [] (L 76910203 1 []) .nil)) (R 77497771 2 [1] (R 77304473 7 [] (L 77301471 8 []) .nil) (R 77507377 3 [] (L 77502391 3 [1]) .nil)))))
private def wsTree168 : List (List Nat) := [[],[],[73,67,59],[],[1607,353],[227],[139,7879],[151,41],[],[],[4013,151],[61,5563],[101,5939,179],[3797,97,601,107],[61,1259],[53,41],[],[],[5209],[9419],[],[],[],[37],[113],[3391],[9631],[71],[37],[79,7549],[79,61,431,59],[],[1367,1187],[613,1201],[],[],[571],[9007,15107],[],[509,431],[131],[],[],[37],[],[],[],[761],[43,79],[431],[]]
private def rowTree169 : Cache := (R 80691847 6 [1,5] (R 79314841 11 [5] (R 79152991 9 [1,7] (R 79054579 3 [3] (R 77910141 7 [1] (L 77908223 12 [2]) (L 78495271 2 [])) (R 79136611 10 [] (L 79133251 12 []) .nil)) (R 79190281 2 [] (R 79167337 12 [] (L 79157371 8 []) .nil) (R 79300421 9 [2] (L 79218641 6 [2,6]) .nil))) (R 79682047 5 [] (R 79459201 9 [1,3,9] (R 79329631 13 [] (L 79314943 14 []) (L 79340329 1 [])) (R 79560097 17 [5] (L 79485463 8 []) .nil)) (R 79978483 13 [] (R 79968733 3 [] (L 79691149 8 [7]) .nil) (R 80084381 5 [] (L 80082943 9 []) .nil)))) (R 81120763 7 [3] (R 80853361 1 [] (R 80727049 2 [] (R 80692681 13 [1,3,5,9] (L 80692363 7 []) (L 80693143 2 [])) (R 80791169 4 [] (L 80738401 6 []) .nil)) (R 80985913 3 [] (R 80984417 1 [] (L 80983169 1 []) .nil) (R 81108871 2 [] (L 81099521 5 [2]) .nil))) (R 81476041 6 [3,5] (R 81314047 9 [1,5] (R 81149951 6 [] (L 81133429 7 [1]) .nil) (R 81475771 2 [] (L 81354733 16 [7]) .nil)) (R 86508717 6 [1,2] (R 82972627 7 [5] (L 81778827 3 [2]) .nil) (R 87025633 3 [] (L 87016627 1 []) .nil)))))
private def wsTree169 : List (List Nat) := [[],[],[22907],[229],[],[139],[],[557,3593],[],[],[109],[397,47],[],[],[4801],[],[293,491,149],[],[],[59],[],[103],[139],[9967],[],[281],[],[],[],[43,109,313],[67,2953],[],[],[],[],[],[],[],[],[41],[71],[],[37,11731,353],[127],[379],[293],[],[],[],[107]]
private def rowTree84 : Cache := R 77782003 1 [] rowTree168 rowTree169
private def rowTree170 : Cache := (R 93945343 11 [] (R 93014927 10 [8] (R 87185057 4 [] (R 87068687 2 [] (R 87055271 1 [] (L 87053443 6 []) (L 87064181 13 [2])) (R 87184577 3 [2] (L 87077321 1 []) .nil)) (R 89861603 1 [] (R 87325807 5 [] (L 87283841 5 [2]) .nil) (R 91755183 5 [3] (L 89862167 2 [2]) .nil))) (R 93751249 16 [5] (R 93708787 5 [] (R 93086809 8 [3] (L 93066451 6 []) (L 93607081 4 [])) (R 93747281 7 [] (L 93733861 7 []) .nil)) (R 93916861 14 [7,9] (R 93829189 5 [] (L 93820927 17 [17]) .nil) (R 93931459 17 [13] (L 93926197 5 [1,5]) .nil)))) (R 95515303 4 [] (R 94944499 3 [] (R 94474841 2 [] (R 94031537 5 [4] (L 93945667 11 [5]) (L 94320343 2 [])) (R 94518607 1 [] (L 94475113 9 []) .nil)) (R 95433341 2 [] (R 95389793 4 [] (L 95383543 1 []) .nil) (R 95444801 12 [] (L 95435929 8 [5]) .nil))) (R 95652223 7 [] (R 95577667 10 [9] (R 95530447 6 [1] (L 95518307 1 []) .nil) (R 95644343 4 [] (L 95629321 8 []) .nil)) (R 95702591 5 [] (R 95702441 2 [] (L 95698817 9 [8]) .nil) (R 95718373 4 [] (L 95714077 17 [5,9]) .nil)))))
private def wsTree170 : List (List Nat) := [[],[557],[5573],[37],[],[],[83],[],[],[],[],[],[13421],[],[71,3527,37,97],[89],[367],[67,389],[15053],[4373,37],[83,37],[149,18797,37],[6067,937],[89],[59,3517,251],[],[257],[83],[67],[],[],[],[],[59],[],[47],[],[],[127],[79],[83],[],[],[],[],[],[],[337],[47],[]]
private def rowTree171 : Cache := (R 99876737 8 [] (R 97795969 8 [1,7] (R 96455423 5 [] (R 95932443 5 [2] (R 95877993 2 [] (L 95876041 4 []) (L 95929027 5 [1])) (R 96400783 8 [] (L 96268939 9 [5,9]) .nil)) (R 96601609 2 [] (R 96593731 2 [] (L 96459571 1 []) .nil) (R 97778189 5 [] (L 97649791 15 []) .nil))) (R 99356671 14 [7] (R 98553971 18 [14] (R 98434321 12 [7] (L 98400667 18 []) (L 98435053 21 [])) (R 99356287 15 [] (L 98554111 10 [1,5,9]) .nil)) (R 99856417 14 [] (R 99502849 12 [5] (L 99494467 7 []) .nil) (R 99876099 3 [] (L 99864291 8 [3,6]) .nil)))) (R 100662501 7 [1,3] (R 100335583 17 [11] (R 100268101 17 [7] (R 100138817 9 [] (L 100126211 14 [2,10]) (L 100266031 15 [])) (R 100323367 5 [] (L 100278271 13 [9]) .nil)) (R 100644861 3 [] (R 100628483 10 [] (L 100382767 8 []) .nil) (R 100650623 11 [4,6] (L 100646911 13 [7]) .nil))) (R 102916609 5 [] (R 102729727 3 [] (R 102729241 3 [] (L 100663097 11 [8]) .nil) (R 102913561 14 [9] (L 102815683 1 []) .nil)) (R 103066027 16 [1] (R 103038163 8 [] (L 102921823 4 []) .nil) (R 103068373 6 [] (L 103068247 15 [9]) .nil)))))
private def wsTree171 : List (List Nat) := [[43],[],[],[],[5701],[],[],[23167,16097],[36017],[271],[269],[],[],[83,41,37],[1699,223],[149,1153,43],[5351,881],[103,311],[103,281,373],[139],[],[3109,22787,319279],[4789,7873,43],[],[97],[],[97],[],[677,89,95929,211],[],[],[6599,66701,2243,83],[36131],[331,191,74713,67],[],[157,79,1223],[],[1321,7019,59],[79,167,292661],[43,97],[67],[73],[43,197,109],[5827,101,271501],[],[],[],[],[],[2099]]
private def rowTree85 : Cache := R 95861251 1 [] rowTree170 rowTree171
private def rowTree42 : Cache := R 87043153 6 [] rowTree84 rowTree85
private def rowTree172 : Cache := (R 112930001 12 [10] (R 108003121 7 [] (R 103940083 4 [] (R 103723903 11 [] (R 103127047 12 [1] (L 103093531 6 [1]) (L 103580311 4 [1,3])) (R 103904683 2 [] (L 103886821 8 [7]) .nil)) (R 107981953 5 [] (R 107871433 11 [] (L 104395903 6 []) .nil) (R 108003019 14 [] (L 107990041 10 [7]) .nil))) (R 110576759 14 [12] (R 108973063 21 [7] (R 108163063 20 [] (L 108161023 15 [11]) (L 108186601 10 [])) (R 109051903 23 [15] (L 109038487 19 []) .nil)) (R 111275767 6 [5] (R 110782687 1 [1] (L 110764123 2 []) .nil) (R 112269397 1 [] (L 112215799 4 [3]) .nil)))) (R 115787071 5 [1] (R 113369217 5 [] (R 113149913 3 [] (R 113149523 7 [6] (L 113103929 8 [4]) (L 113149571 3 [])) (R 113154451 4 [] (L 113153407 5 [1]) .nil)) (R 114262801 8 [1] (R 114261747 1 [] (L 114238973 1 []) .nil) (R 115692301 7 [] (L 115196239 9 []) .nil))) (R 116097841 14 [3] (R 115974241 5 [] (R 115959001 7 [3] (L 115935887 1 []) .nil) (R 116067253 5 [] (L 115974367 4 []) .nil)) (R 116673961 11 [1] (R 116277097 6 [5] (L 116252291 8 []) .nil) (R 116877379 4 [1] (L 116692633 10 []) .nil)))))
private def wsTree172 : List (List Nat) := [[],[],[47],[32789,223],[79],[5039],[],[],[4919,257],[181],[264959,55823],[],[271,71,155773,97,101],[149,67],[5639],[67,821,83,137],[41],[43],[137,61,131],[547,421,21841],[3229,53,37],[47],[],[],[],[],[191],[61,15319],[],[],[],[181],[1499],[97],[],[],[],[43],[2357],[103,2953,8369],[103,487,281],[809],[],[],[10957],[433,349,383,113],[4903],[1291],[181],[89]]
private def rowTree173 : Cache := (R 118946801 11 [2] (R 118707331 14 [5] (R 117949471 4 [] (R 117690301 6 [] (R 117185567 4 [] (L 116891629 3 [1]) (L 117559201 2 [])) (R 117804311 8 [] (L 117790213 5 [3]) .nil)) (R 118343791 1 [] (R 118051943 1 [] (L 117985591 8 [7]) .nil) (R 118702501 13 [1] (L 118596769 1 []) .nil))) (R 118786663 10 [] (R 118726921 7 [] (R 118713107 4 [] (L 118712611 14 [7]) (L 118714363 15 [])) (R 118751081 7 [2] (L 118736283 2 [2]) .nil)) (R 118893107 3 [] (R 118888183 9 [] (L 118881397 1 []) .nil) (R 118931011 9 [3] (L 118906163 2 [2]) .nil)))) (R 120127487 5 [] (R 119109631 13 [] (R 119032247 4 [] (R 118987689 2 [1] (L 118951969 10 [1,5]) (L 119010677 6 [])) (R 119080141 5 [1,3] (L 119079973 2 []) .nil)) (R 119501777 5 [4] (R 119501633 4 [2] (L 119182387 2 []) .nil) (R 119894527 5 [5] (L 119508883 3 []) .nil))) (R 122365417 3 [] (R 121982299 3 [1] (R 121639711 2 [] (L 121409587 3 []) .nil) (R 122365081 1 [] (L 122034709 6 []) .nil)) (R 122590663 1 [] (R 122578651 3 [] (L 122528653 2 []) .nil) (R 122967013 4 [] (L 122965453 10 [3]) .nil)))))
private def wsTree173 : List (List Nat) := [[25444229],[2053,455047],[107,6367],[101,67],[67],[],[],[37],[],[],[],[6571,181],[599,4079,3929,241],[],[1153],[97,389,26111],[],[61,499],[4817,67,1471],[],[],[],[],[],[37,2393],[],[],[6563],[37],[],[79],[41],[],[],[37],[],[1181],[],[18913],[],[4703],[],[4297],[],[37,4049],[],[37],[],[],[11059]]
private def rowTree86 : Cache := R 116887423 7 [] rowTree172 rowTree173
private def rowTree174 : Cache := (R 139530709 4 [3] (R 127910473 11 [7] (R 127602487 10 [9] (R 127360963 12 [3,7] (R 126903163 2 [] (L 123151801 3 []) (L 126903607 4 [])) (R 127602361 7 [5,7] (L 127572217 12 [5]) .nil)) (R 127836937 17 [] (R 127648057 16 [] (L 127640353 8 []) .nil) (R 127880209 3 [] (L 127860223 15 [7]) .nil))) (R 128620543 12 [7] (R 128199007 10 [1] (R 128035591 16 [7,15] (L 127926013 19 [7]) (L 128042401 7 [3])) (R 128607223 11 [] (L 128253823 7 [3]) .nil)) (R 129279487 13 [] (R 129270349 1 [] (L 128631313 5 []) .nil) (R 133168771 23 [11] (L 133152769 20 [5,11]) .nil)))) (R 146664299 8 [] (R 146378161 2 [] (R 142150031 1 [] (R 139996697 2 [2] (L 139546711 5 []) (L 140586587 1 [])) (R 146042761 1 [] (L 145711799 5 [4]) .nil)) (R 146498321 12 [6] (R 146482807 10 [1] (L 146474561 1 []) .nil) (R 146498563 17 [] (L 146498437 12 []) .nil))) (R 147192733 3 [] (R 146694143 7 [] (R 146694017 3 [2] (L 146692747 4 []) .nil) (R 147078977 8 [2] (L 147057367 5 []) .nil)) (R 147587071 6 [1] (R 147543667 1 [1] (L 147367889 4 []) .nil) (R 147604003 5 [] (L 147597997 16 [5]) .nil)))))
private def wsTree174 : List (List Nat) := [[],[2423],[139,47],[],[],[233],[],[6269],[557,43],[281,977],[23789,5743,229],[419],[],[853],[],[],[47,136813,61,349],[97,227431],[],[53,157],[67],[],[109],[],[131,62591,811],[41,331,61,193],[6829,22861],[],[],[],[359,11351],[],[],[],[823],[173],[],[101],[],[53],[97,83],[],[],[109013,1543],[],[239],[],[],[],[593,3571]]
private def rowTree175 : Cache := (R 152348431 5 [5] (R 150876961 17 [5,15,17] (R 149687407 16 [] (R 147848793 4 [2,4] (R 147830369 3 [] (L 147830321 6 []) (L 147831027 4 [])) (R 149426041 1 [] (L 147848887 1 []) .nil)) (R 150469981 6 [3,5] (R 150400639 3 [] (L 150045187 5 []) .nil) (R 150866047 11 [5] (L 150779227 11 [9]) .nil))) (R 151169461 10 [9] (R 150912721 6 [] (R 150884147 1 [] (L 150880633 17 []) (L 150912511 11 [7])) (R 150967741 10 [7] (L 150912967 9 [9]) .nil)) (R 151351807 6 [1] (R 151343041 10 [5] (L 151189271 2 []) .nil) (R 152136829 3 [] (L 151573393 1 []) .nil)))) (R 154602939 3 [] (R 154377763 5 [] (R 153819793 10 [] (R 152365723 15 [3,7,15] (L 152349137 5 []) (L 152380891 5 [])) (R 154374833 1 [] (L 154325051 6 []) .nil)) (R 154589131 2 [] (R 154556121 7 [7] (L 154377823 10 []) .nil) (R 154589153 5 [2] (L 154589151 6 []) .nil))) (R 155778263 4 [] (R 155004721 5 [] (R 154995529 2 [1] (L 154775513 9 [6]) .nil) (R 155559001 4 [] (L 155030467 3 []) .nil)) (R 157064329 6 [1] (R 155820281 5 [2] (L 155820279 6 []) .nil) (R 157878271 15 [5] (L 157078807 9 []) .nil)))))
private def wsTree175 : List (List Nat) := [[4507],[41,109,797],[15377,397,167],[],[],[],[2237,563],[],[],[],[109],[],[],[],[47,8713,1847],[131],[],[3821,89],[37223],[131,233],[137],[],[599,163,61],[],[61],[],[],[],[],[59],[1657],[2803,67],[],[28597],[],[491,36383],[4201,131],[103],[197,89,20857],[],[119243],[],[887,157],[139,607],[],[],[],[10993,673],[109,137,47],[859,37]]
private def rowTree87 : Cache := R 147628029 7 [] rowTree174 rowTree175
private def rowTree43 : Cache := R 122973331 11 [3,9] rowTree86 rowTree87
private def rowTree21 : Cache := R 103075219 6 [] rowTree42 rowTree43
private def rowTree10 : Cache := R 70441781 1 [] rowTree20 rowTree21
private def rowTree176 : Cache := (R 161373103 2 [] (R 159093793 19 [3] (R 158418943 7 [] (R 158334523 12 [] (R 158305981 7 [7] (L 158256841 4 []) (L 158315497 14 [])) (R 158418193 8 [] (L 158392447 13 [9]) .nil)) (R 158870527 10 [] (R 158626849 10 [] (L 158611951 5 []) .nil) (R 158989123 13 [] (L 158918401 6 [1]) .nil))) (R 160073681 5 [] (R 159363943 5 [] (R 159353983 5 [] (L 159101377 13 []) (L 159354367 13 [5])) (R 159930367 10 [9] (L 159860863 18 []) .nil)) (R 161280841 5 [] (R 160169983 10 [] (L 160149821 17 [6]) .nil) (R 161357563 5 [3] (L 161357437 9 []) .nil)))) (R 162202367 3 [] (R 161476807 3 [] (R 161438209 3 [3] (R 161385241 11 [7,9] (L 161383693 7 []) (L 161385361 14 [11])) (R 161465383 11 [3] (L 161454583 4 []) .nil)) (R 162004683 1 [] (R 161978521 10 [3] (L 161677477 1 []) .nil) (R 162166783 6 [3] (L 162166771 8 []) .nil))) (R 162965491 1 [] (R 162273361 10 [3,5] (R 162244351 11 [7] (L 162218201 1 []) (L 162266857 14 [])) (R 162681451 4 [1] (L 162628093 6 []) .nil)) (R 163557641 4 [] (R 163479551 6 [] (L 163479549 6 [1]) .nil) (R 165925631 1 [] (L 163577543 4 []) .nil)))))
private def wsTree176 : List (List Nat) := [[],[84499,22441,181399],[],[50423],[16529],[],[43],[2467],[223,353021],[127],[16097],[15391],[53,41],[],[],[],[61],[3677],[],[151],[101],[907],[977],[163,47309],[],[53],[37],[557],[47],[14221],[211,1979],[449,1427],[31321],[],[],[47,811,25013,653],[],[],[151,101],[991],[571],[1559,359,389,61,641],[],[41,17351],[],[317],[],[263,3041],[73,37],[],[47,6569]]
private def rowTree177 : Cache := (R 188062561 10 [7] (R 174381341 6 [] (R 174183181 4 [] (R 174021823 6 [3] (R 173017307 1 [] (L 172746289 6 [1]) (L 173017433 6 [4])) (R 174100881 7 [] (L 174023593 5 []) .nil)) (R 174360223 3 [3] (R 174352067 11 [] (L 174341161 4 []) .nil) (R 174380387 4 [2] (L 174379773 11 []) .nil))) (R 187604617 8 [] (R 186080527 3 [] (R 179718097 2 [] (L 174495109 3 []) (L 179724427 5 [])) (R 187483799 2 [] (L 187474339 5 [5]) .nil)) (R 187840927 3 [] (R 187795409 5 [] (L 187794703 3 []) .nil) (R 187857247 5 [] (L 187852393 4 []) .nil)))) (R 190855031 1 [] (R 189626749 3 [] (R 188950411 4 [] (R 188698513 3 [3] (L 188108227 4 [1]) (L 188891683 3 [])) (R 189398107 14 [1] (L 188950481 4 []) .nil)) (R 190359283 5 [] (R 190280543 2 [2] (L 189888991 3 [3]) .nil) (R 190763257 2 [] (L 190751503 2 []) .nil))) (R 191279009 2 [] (R 191060893 6 [] (R 191045287 10 [9] (L 190872823 11 []) .nil) (R 191164951 9 [] (L 191154967 12 [5]) .nil)) (R 191406547 4 [] (R 191394309 2 [] (L 191371529 7 []) .nil) (R 191423531 1 [] (L 191411987 5 []) .nil)))))
private def wsTree177 : List (List Nat) := [[],[42323],[],[],[],[61],[71],[49891,977,9181],[],[],[14669,22907,2089],[],[271],[15919,797,919],[499],[],[1483],[113,181],[4919],[],[1321],[6073],[],[],[24439],[],[],[83],[47,5501],[],[],[],[59,96907,110501],[37],[],[],[],[61],[],[],[103],[739],[137],[79,269,101],[367],[],[8627],[10111],[],[659]]
private def rowTree88 : Cache := R 172665263 4 [2] rowTree176 rowTree177
private def rowTree178 : Cache := (R 199005823 13 [] (R 192916243 1 [] (R 192538099 6 [] (R 191864947 5 [] (R 191852033 1 [] (L 191850367 6 []) (L 191858053 4 [])) (R 191888863 6 [] (L 191888859 4 []) .nil)) (R 192803231 1 [] (R 192793253 12 [10] (L 192538111 5 [1,5]) .nil) (R 192910847 3 [] (L 192889813 5 []) .nil))) (R 197096191 17 [9,15] (R 195591937 17 [1] (R 192930803 2 [] (L 192919037 1 []) (L 193231747 2 [])) (R 196870111 20 [9,15] (L 196845361 15 [9]) .nil)) (R 198689087 1 [] (R 197130737 16 [] (L 197108221 6 []) .nil) (R 198989569 17 [7,9] (L 198712831 20 [1]) .nil)))) (R 200777791 9 [3] (R 200519821 1 [] (R 199753347 9 [2] (R 199721089 9 [5] (L 199466471 2 []) (L 199728201 6 [1])) (R 200277443 14 [4] (L 200253377 12 []) .nil)) (R 200555743 12 [3] (R 200548351 18 [] (L 200523871 15 [7,15]) .nil) (R 200669701 8 [] (L 200581207 12 []) .nil))) (R 205430689 2 [] (R 201325001 6 [2] (R 201261061 17 [17] (L 200801921 1 []) .nil) (R 201326143 9 [] (L 201325053 6 [2]) .nil)) (R 205459327 10 [5] (R 205446271 5 [1] (L 205446169 13 [5]) .nil) (R 205820137 5 [] (L 205526143 6 []) .nil)))))
private def wsTree178 : List (List Nat) := [[67],[],[79],[43],[],[],[113],[41549],[53],[],[53,9619],[],[5147],[509],[59,4889,1235327],[],[],[],[],[7607,89,331],[409,2339,5477,1559],[],[37,941,311,1051,53,67,73],[1543,71],[73,109,41,10457],[71,79,109],[],[3463],[233,239,73,113,151],[6329,89],[],[],[43,56957],[3191],[73613,41],[2879,461,3259,236507,379,107,41],[1607,2719,41],[7019,53],[],[],[2837],[53,257,2226943,37],[],[],[71,73,47],[46807],[],[3433,37,10169,11549],[409],[]]
private def rowTree179 : Cache := (R 226306813 4 [] (R 216299737 7 [] (R 207748333 1 [] (R 206254093 11 [] (R 206132053 16 [] (L 205881343 11 []) (L 206187061 7 [5,7])) (R 207440791 16 [9] (L 207160621 3 []) .nil)) (R 215717353 12 [] (R 207880153 4 [] (L 207755203 18 [11]) .nil) (R 215979979 13 [5] (L 215950723 16 []) .nil))) (R 222421189 6 [] (R 221245351 1 [] (R 217971073 18 [3] (L 216398221 10 []) (L 218103379 15 [3])) (R 222353827 4 [] (L 222002359 1 []) .nil)) (R 226238619 1 [1] (R 225874009 6 [5] (L 222673483 12 []) .nil) (R 226297373 1 [] (L 226249973 1 []) .nil)))) (R 233744383 5 [] (R 231383851 10 [3] (R 228523353 3 [] (R 226742429 1 [] (L 226611523 4 []) (L 226899349 12 [3,5])) (R 231383389 10 [3] (L 230737537 2 [1]) .nil)) (R 232517917 5 [] (R 231883711 3 [3] (L 231574141 4 []) .nil) (R 233681039 2 [] (L 233347921 14 []) .nil))) (R 235583857 8 [1] (R 235442093 1 [] (R 233754757 3 [1] (L 233746567 4 [1]) .nil) (R 235583377 5 [] (L 235573697 4 []) .nil)) (R 237136051 3 [3] (R 236941057 5 [1] (L 236777533 5 []) .nil) (R 237136243 5 [] (L 237136241 13 []) .nil)))))
private def wsTree179 : List (List Nat) := [[],[20231,8573],[],[181,149],[298847],[617],[103],[359,2437,907],[],[43,193,53],[28643],[2969],[9007,107,53],[457,41],[3229,57917],[241],[89,73],[863,653,71],[199],[],[],[],[4831],[23909,19219],[],[],[53],[37,20879,241],[53],[],[],[151],[277,4583,79],[],[],[],[73],[],[991,47,67,89],[12979],[],[],[],[659],[83],[2767],[33023],[],[],[73063]]
private def rowTree89 : Cache := R 205833091 6 [] rowTree178 rowTree179
private def rowTree44 : Cache := R 191724433 5 [] rowTree88 rowTree89
private def rowTree180 : Cache := (R 240241651 8 [1] (R 237903937 11 [9] (R 237502011 6 [2] (R 237399753 5 [2] (R 237369343 7 [] (L 237178723 1 []) (L 237369581 2 [])) (R 237463657 6 [5] (L 237405001 10 []) .nil)) (R 237768577 6 [5] (R 237756943 6 [3] (L 237707971 2 []) .nil) (R 237891373 9 [] (L 237786023 7 [2]) .nil))) (R 238180351 5 [1] (R 238015361 9 [] (R 237914053 6 [] (L 237913601 11 []) (L 237915691 8 [1,3])) (R 238180333 9 [3] (L 238160281 5 []) .nil)) (R 239749721 3 [] (R 239044609 1 [] (L 238542383 3 []) .nil) (R 239886673 6 [] (L 239787379 5 [1]) .nil)))) (R 255229741 10 [5] (R 245946649 1 [] (R 245930299 1 [1] (R 243671371 1 [] (L 242820553 6 []) (L 244680487 5 [])) (R 245941831 4 [] (L 245934013 5 []) .nil)) (R 254765659 3 [] (R 253790833 2 [] (L 253317121 12 [11]) .nil) (R 255130807 5 [] (L 255130657 11 [5]) .nil))) (R 255658267 9 [] (R 255295627 8 [1] (R 255265123 2 [] (L 255231379 8 []) (L 255283081 1 [])) (R 255327769 13 [5] (L 255311743 20 [7]) .nil)) (R 255813121 2 [] (R 255721471 23 [1] (L 255719521 11 []) .nil) (R 255850591 15 [1,5] (L 255850531 19 [7]) .nil)))))
private def wsTree180 : List (List Nat) := [[293,37,1493],[13487],[859],[211],[37],[],[],[],[37573,15731],[],[],[],[],[139,593],[89],[],[47],[733],[73],[397],[3389],[],[47],[],[89],[3037],[211,313],[],[],[661],[9239],[619],[],[163],[163],[],[83],[],[73,37],[367,47],[3371],[],[607],[],[1503781],[768983,71],[],[199,1879,47,41,463],[263],[103,43,937,1283],[53,1523,83,227,38317]]
private def rowTree181 : Cache := (R 281360647 4 [1] (R 257292373 3 [] (R 256507903 10 [] (R 256186813 16 [7,11] (R 256053409 14 [1,7] (L 255873859 17 []) (L 256149697 16 [9])) (R 256505947 2 [1] (L 256398013 6 []) .nil)) (R 257084833 8 [] (R 256538983 9 [] (L 256537333 1 []) .nil) (R 257239111 5 [1,3] (L 257139703 11 []) .nil))) (R 279260427 1 [] (R 279056719 5 [] (R 258401929 9 [3] (L 258204031 15 []) (L 266305411 21 [1,17,19])) (R 279199353 4 [] (L 279139843 3 [3]) .nil)) (R 281269817 4 [] (R 281253747 8 [] (L 280696579 2 []) .nil) (R 281337293 1 [] (L 281313817 2 []) .nil)))) (R 294294943 12 [] (R 292943369 13 [4] (R 291859331 1 [] (R 283386077 4 [] (L 281431063 10 []) (L 291471361 17 [11])) (R 292819327 9 [] (L 291859471 11 []) .nil)) (R 293328551 10 [6] (R 292965613 10 [] (L 292949373 3 [3]) .nil) (R 294174961 2 [] (L 293387907 3 [2]) .nil))) (R 295253983 8 [] (R 295122943 14 [] (R 295040821 1 [] (L 294566249 1 []) .nil) (R 295174141 7 [3,7] (L 295173581 13 [2,6]) .nil)) (R 295697539 4 [] (R 295660643 4 [] (L 295256063 10 []) .nil) (R 299405929 1 [] (L 298792519 12 [11]) .nil)))))
private def wsTree181 : List (List Nat) := [[],[239],[67],[],[109,316499],[5653,89,331,2939],[193,1259],[],[4357],[3823],[],[],[43],[1277],[],[67],[339151],[43,223],[2267,186469,37],[71,83,7937],[],[41],[139,43],[],[],[],[37,59],[1013],[],[],[67],[2903,179,1699,6781,909071,3259],[109],[4817,109],[130447],[],[],[2131],[],[37],[2179,569],[167],[],[149,43],[269],[],[],[701],[],[383,997]]
private def rowTree90 : Cache := R 255852511 16 [1] rowTree180 rowTree181
private def rowTree182 : Cache := (R 315740287 15 [] (R 304272907 2 [] (R 302703613 10 [7] (R 301745687 3 [] (R 301722691 2 [] (L 301607041 14 [1]) (L 301732351 5 [])) (R 302668609 5 [] (L 301929841 6 []) .nil)) (R 303152233 11 [11] (R 303149761 12 [5] (L 303134761 9 [5]) .nil) (R 304236529 6 [3] (L 303324577 5 []) .nil))) (R 309560003 3 [] (R 307659043 4 [] (R 304741531 9 [7] (L 304697881 8 []) (L 305323421 3 [])) (R 309493963 3 [3] (L 308743591 2 []) .nil)) (R 314128531 7 [] (R 310057873 5 [3] (L 310010287 2 []) .nil) (R 315495391 16 [] (L 314128657 8 [1]) .nil)))) (R 318184543 11 [3] (R 317247691 2 [] (R 317201683 6 [] (R 316874563 5 [] (L 316630843 9 [3]) (L 317201581 6 [3])) (R 317222239 5 [] (L 317221001 7 []) .nil)) (R 317836801 7 [] (R 317361823 9 [] (L 317361811 6 [5]) .nil) (R 318168163 10 [] (L 317940643 11 [3]) .nil))) (R 320299031 7 [] (R 318766477 11 [1] (R 318242209 12 [1,3,7] (L 318202147 10 []) .nil) (R 320146303 12 [7] (L 319668511 6 [1]) .nil)) (R 322714937 15 [] (R 322714747 13 [] (L 320339357 10 [4]) .nil) (R 322909057 3 [] (L 322733023 13 []) .nil)))))
private def wsTree182 : List (List Nat) := [[97,661,61],[],[],[71],[],[4787,241],[73],[104059,773],[311,73],[1187,367],[227,58897],[37,521],[419],[233],[59113],[],[769],[653,239,227],[13709],[],[43],[71,193,375931],[],[41],[59,463,83,421,269],[],[103],[],[],[],[],[461],[829,797,3923],[107],[43,53],[61],[167],[],[293,257],[10459],[2791],[1453],[41507],[2297],[33937],[26119,37,163,151],[1249,1789,113],[113171,152617],[],[181]]
private def rowTree183 : Cache := (R 346034867 4 [] (R 326917529 2 [] (R 324403073 11 [] (R 323940223 16 [] (R 322955263 7 [7] (L 322955161 5 []) (L 323339551 4 [])) (R 324386803 1 [] (L 324136993 5 []) .nil)) (R 325362901 3 [] (R 324593047 8 [] (L 324551993 4 []) .nil) (R 325419007 9 [] (L 325403857 1 []) .nil))) (R 331730277 4 [] (R 326959103 8 [6] (R 326955007 19 [] (L 326919189 3 [3]) (L 326959097 9 [4,6])) (R 327155709 4 [] (L 327102451 5 []) .nil)) (R 332294957 9 [4] (R 332293901 2 [] (L 331791847 4 []) .nil) (R 345492577 6 [1] (L 345324557 2 []) .nil)))) (R 372159103 7 [] (R 349135363 3 [] (R 348269491 10 [1,7,9] (R 348201759 3 [] (L 348049241 9 []) (L 348256723 11 [])) (R 348898829 8 [] (L 348274141 12 []) .nil)) (R 349797923 2 [2] (R 349419253 4 [] (L 349418521 6 [3]) .nil) (R 372059581 3 [] (L 371526943 3 []) .nil))) (R 375066673 14 [3,7] (R 372844567 5 [] (R 372289831 6 [] (L 372160927 4 []) .nil) (R 375012889 5 [] (L 374871107 4 [4]) .nil)) (R 375282961 8 [3] (R 375237901 14 [7] (L 375067423 13 [7]) .nil) (R 375780557 2 [] (L 375283651 10 []) .nil)))))
private def wsTree183 : List (List Nat) := [[53],[],[193,647,12197],[4993,8111,311],[],[433,487],[41],[],[3931],[],[43],[2797,877],[],[149],[],[],[47,2971],[],[],[137,37],[371549,65407],[],[],[97],[41],[937],[],[],[2099],[53,71],[],[137,1153,439],[109],[43,4549,6863],[],[],[449],[521],[],[],[3329],[2551],[],[3637,89977,7243],[],[349],[22619,47,73,311,227,181],[37397],[1471],[47,617]]
private def rowTree91 : Cache := R 322953733 1 [] rowTree182 rowTree183
private def rowTree45 : Cache := R 301569421 5 [1,3] rowTree90 rowTree91
private def rowTree22 : Cache := R 237165431 4 [] rowTree44 rowTree45
private def rowTree184 : Cache := (R 382639129 4 [] (R 380678503 5 [] (R 378796153 17 [11] (R 377901043 2 [] (R 376216453 3 [] (L 376097807 9 [8]) (L 377822801 1 [])) (R 378019627 5 [] (L 377996831 4 []) .nil)) (R 379999769 10 [] (R 379203889 1 [] (L 378796213 4 []) .nil) (R 380561087 9 [] (L 380271361 1 []) .nil))) (R 382074967 10 [] (R 381558169 2 [1] (R 380972993 13 [4,12] (L 380755967 6 []) (L 381487423 2 [])) (R 382017773 1 [] (L 381620983 4 []) .nil)) (R 382332037 1 [] (R 382309387 10 [] (L 382298671 1 []) .nil) (R 382558783 11 [] (L 382517287 3 [1]) .nil)))) (R 385861629 3 [1] (R 382991897 6 [] (R 382893697 3 [] (R 382807461 2 [] (L 382795117 4 []) (L 382807463 8 [])) (R 382944171 7 [1] (L 382913977 4 []) .nil)) (R 385076221 4 [] (R 383777657 1 [] (L 383729771 3 []) .nil) (R 385821683 4 [] (L 385601473 1 []) .nil))) (R 397353917 1 [] (R 391183873 12 [] (R 386354071 10 [1,3,5] (L 385888243 5 []) (L 391112629 2 [])) (R 393739537 16 [] (L 393689971 12 [9]) .nil)) (R 399450497 1 [] (R 397425661 15 [13] (L 397425151 14 [3,5,11]) .nil) (R 399456529 3 [] (L 399456401 8 []) .nil)))))
private def wsTree184 : List (List Nat) := [[107],[],[257],[],[101],[73],[],[],[],[],[],[],[],[2531],[2089],[],[157],[4673],[],[],[],[],[641,18757],[37],[137,1487],[],[],[61],[],[2207],[379],[7937,1867],[113963,113,971],[],[],[],[83],[23561],[],[],[47,58153],[1627],[1361],[],[641,167],[101,677,127,266477],[],[47,14557,41,35771],[],[2819],[]]
private def rowTree185 : Cache := (R 412264291 15 [11] (R 402650111 6 [] (R 401208331 14 [5,11] (R 400506563 7 [4,6] (R 399506313 4 [3,4] (L 399458671 5 [1]) (L 399506567 2 [])) (R 401162407 21 [1] (L 401023261 12 []) .nil)) (R 401603459 1 [] (R 401291941 7 [] (L 401285281 3 []) .nil) (R 402603647 7 [] (L 402497551 1 []) .nil))) (R 411551743 4 [] (R 411500281 7 [] (R 410892541 5 [] (L 410868751 1 []) (L 411025129 3 [])) (R 411551641 3 [3] (L 411524551 5 [3]) .nil)) (R 411712363 3 [] (R 411704233 6 [] (L 411666817 8 [1]) .nil) (R 412134049 9 [1,9] (L 411718273 5 []) .nil)))) (R 432591283 12 [7] (R 415746943 5 [] (R 414881791 10 [] (R 414849577 12 [] (L 412498921 4 []) (L 414857281 3 [])) (R 415547287 10 [] (L 415296001 6 []) .nil)) (R 432009913 12 [] (R 431488201 8 [] (L 431433883 5 []) .nil) (R 432573067 2 [] (L 432539521 12 [11]) .nil))) (R 436204171 11 [] (R 432796429 6 [1] (R 432745261 8 [] (L 432665371 3 []) .nil) (R 436127731 1 [] (L 435890593 16 []) .nil)) (R 438942353 1 [] (R 436206367 16 [] (L 436204183 12 [3]) .nil) (R 443212397 3 [] (L 442580071 8 [7]) .nil)))))
private def wsTree185 : List (List Nat) := [[401,389,2593,89,37],[311],[53,265003],[],[],[383],[53],[41,67,97],[37,233,811,139],[],[],[],[137,3109],[],[],[41,43],[677],[],[],[],[],[],[],[],[14767,1153],[],[61],[],[71,37,61,43],[53,12487],[19979],[269],[107,46549],[],[887,2267],[97],[691],[],[487,383],[269,503],[],[313],[],[],[41],[],[157,67],[],[],[5791,41]]
private def rowTree92 : Cache := R 399458307 5 [] rowTree184 rowTree185
private def rowTree186 : Cache := (R 471137987 5 [4] (R 452598527 3 [] (R 451801663 5 [] (R 444842317 1 [] (R 444573047 1 [] (L 444567407 2 []) (L 444692071 3 [])) (R 451661411 1 [] (L 445376959 1 []) .nil)) (R 452577379 3 [] (R 452477087 8 [8] (L 452337681 9 []) .nil) (R 452598141 5 [] (L 452594563 6 []) .nil))) (R 463150711 3 [] (R 457097169 5 [] (R 453508383 1 [] (L 452617987 4 [1]) (L 457051207 3 [])) (R 463073623 5 [] (L 460766287 9 []) .nil)) (R 467362031 3 [] (R 467333549 5 [] (L 465108703 5 []) .nil) (R 467566591 5 [1,3] (L 467418529 6 [5]) .nil)))) (R 475003871 5 [2] (R 473873923 2 [] (R 471797761 10 [] (R 471167713 5 [3] (L 471143711 4 []) (L 471198067 7 [])) (R 473607103 17 [] (L 473374973 4 []) .nil)) (R 474939391 10 [] (R 474870233 1 [] (L 473882113 4 []) .nil) (R 474944527 8 [5] (L 474944377 4 []) .nil))) (R 475684003 9 [3] (R 475512703 10 [] (R 475494463 7 [3,7] (L 475004323 10 [3]) .nil) (R 475627363 4 [] (L 475576609 15 []) .nil)) (R 475831381 7 [] (R 475787203 8 [] (L 475686691 4 []) .nil) (R 476360701 5 [] (L 476078651 1 []) .nil)))))
private def wsTree186 : List (List Nat) := [[67],[],[73],[],[],[1187],[],[],[47],[577],[],[3301,71,151,43,1693],[62137],[],[419],[29851],[],[],[],[],[221729],[4283],[],[163],[],[4297],[],[],[],[],[83],[],[3137,129361],[],[853,73,12239],[],[],[8513],[],[],[41],[],[88513],[],[157,2003,41,479],[431,37],[109],[],[1999,349],[]]
private def rowTree187 : Cache := (R 511378561 9 [1,7] (R 489462121 6 [] (R 480483301 6 [5] (R 479791101 1 [] (R 479580929 8 [] (L 479574757 4 []) (L 479713013 1 [])) (R 480449463 3 [] (L 480411581 1 []) .nil)) (R 487571527 8 [] (R 487161811 4 [] (L 480509949 3 []) .nil) (R 489458527 4 [] (L 489300667 2 []) .nil))) (R 507707383 11 [7] (R 504940951 2 [] (R 491878201 15 [1,11,15] (L 490314523 4 []) (L 491892769 2 [])) (R 507447169 7 [3] (L 506605159 7 []) .nil)) (R 510591253 10 [] (R 510568321 4 [] (L 510304891 1 []) .nil) (R 510655051 10 [5,9] (L 510593689 13 []) .nil)))) (R 514478221 5 [1] (R 512106817 14 [] (R 511701181 12 [] (R 511595011 9 [] (L 511442941 13 []) (L 511611391 4 [])) (R 511705021 20 [1,9] (L 511703623 16 []) .nil)) (R 513074539 5 [1] (R 512919283 2 [] (L 512371963 10 []) .nil) (R 514419373 3 [] (L 514279273 7 [3]) .nil))) (R 558063511 7 [] (R 532610821 15 [5,13] (R 519568417 1 [] (L 514478431 5 []) .nil) (R 536866807 24 [17] (L 532672417 18 []) .nil)) (R 562675651 7 [7] (R 562345459 6 [5] (L 560688943 2 []) .nil) (R 565613113 2 [] (L 563583331 4 []) .nil)))))
private def wsTree187 : List (List Nat) := [[53],[41],[302167],[149],[],[],[],[4651,101],[],[1187],[37907],[7937],[],[1783],[],[],[3371,1109,53,44279,183497],[109],[],[1511],[137],[],[41],[1301],[],[61],[47,157],[149,191],[9007,239,37,211],[223,61],[23039,227,71],[],[3833,2143,1153,1571,107],[],[59],[],[47,109],[3167],[],[15319,251],[53],[],[331,149],[59,2297],[131,43],[20563],[12889],[],[],[67,877]]
private def rowTree93 : Cache := R 476380369 2 [1] rowTree186 rowTree187
private def rowTree46 : Cache := R 443215217 9 [] rowTree92 rowTree93
private def rowTree188 : Cache := (R 603651967 12 [] (R 588700183 1 [] (R 586775811 2 [2] (R 585993151 10 [] (R 585638623 10 [7] (L 582941971 10 [7]) (L 585900911 1 [])) (R 586775687 1 [] (L 586295249 6 []) .nil)) (R 588315907 14 [] (R 588247489 5 [] (L 586775941 1 []) .nil) (R 588398737 2 [1] (L 588349171 1 []) .nil))) (R 602732323 2 [] (R 590512127 8 [4] (R 590348287 8 [] (L 588968329 10 []) (L 590489521 9 [3,7])) (R 602341567 10 [1] (L 598935937 8 []) .nil)) (R 603342697 1 [] (R 603214081 16 [13] (L 603138841 4 [3]) .nil) (R 603527167 10 [] (L 603498377 7 []) .nil)))) (R 608015167 3 [] (R 605872423 3 [] (R 604776401 11 [] (R 604635337 4 [] (L 603926413 8 []) (L 604773581 2 [])) (R 605871407 3 [2] (L 605800099 13 []) .nil)) (R 606599713 6 [] (R 606539287 6 [] (L 606339583 3 []) .nil) (R 607338343 3 [] (L 607227289 13 [5,11]) .nil))) (R 609395561 3 [] (R 609342049 2 [] (R 608585617 2 [] (L 608467051 3 []) .nil) (R 609368101 3 [3] (L 609357209 5 []) .nil)) (R 609966493 3 [] (R 609482311 11 [3] (L 609469543 4 []) .nil) (R 615275341 4 [1] (L 610643059 2 []) .nil)))))
private def wsTree188 : List (List Nat) := [[271],[],[],[97,3823],[79],[113,211,353],[],[],[71],[1697,73],[521],[97],[],[],[],[61],[173],[61,5867,101,13751,193],[],[709],[],[43],[257863],[],[43,163,401],[97,41],[],[1439],[2699,17011,61],[],[],[36877],[],[167,419,2473],[],[14713],[],[],[101],[199],[107],[9103],[409],[],[139],[],[41,1171,73],[283],[],[47]]
private def rowTree189 : Cache := (R 639337021 8 [7] (R 633675673 2 [] (R 631435999 4 [] (R 623164349 3 [] (R 619081423 9 [] (L 618254773 1 []) (L 619120961 2 [2])) (R 628257313 8 [7] (L 623194273 4 []) .nil)) (R 633335071 10 [] (R 633334921 13 [1] (L 633204001 17 [5]) .nil) (R 633633461 3 [2] (L 633598423 2 []) .nil))) (R 636452863 19 [] (R 635960131 15 [9] (R 635673607 10 [1] (L 635597027 3 []) (L 635880073 8 [3])) (R 636407329 8 [3] (L 635961343 18 []) .nil)) (R 637417453 10 [7] (R 636484417 9 [] (L 636483811 11 []) .nil) (R 637532953 8 [] (L 637529173 5 []) .nil)))) (R 645753217 1 [] (R 640678103 5 [] (R 639827851 3 [3] (R 639749113 2 [] (L 639721459 8 [3]) (L 639749851 1 [])) (R 640675001 5 [] (L 640601117 7 []) .nil)) (R 645538801 6 [] (R 645428593 9 [] (L 644809801 2 []) .nil) (R 645696523 3 [] (L 645541447 14 [5]) .nil))) (R 648966103 6 [] (R 646714861 6 [1,3] (R 646469767 1 [] (L 646214069 2 []) .nil) (R 648846397 10 [] (L 647801617 2 []) .nil)) (R 650511871 12 [1,3] (R 649199603 16 [2,6,14,16] (L 649093939 2 []) .nil) (R 653830193 4 [] (L 650512193 12 []) .nil)))))
private def wsTree189 : List (List Nat) := [[3709],[],[89],[],[331],[],[],[37],[71],[157,71],[359,263,317,353],[239,37,61,1399,263,83],[],[],[3623,97],[4787,107,37,197],[21991],[],[],[71,709],[193],[],[53],[53,163,61],[103],[],[],[17713],[181],[],[7699,10499,109],[37],[],[89],[53],[41],[347],[37],[37783,37],[293],[],[103],[],[63367,79,853],[191],[401,1522841],[4801,149],[],[1511],[71,409,1499]]
private def rowTree94 : Cache := R 615680543 2 [] rowTree188 rowTree189
private def rowTree190 : Cache := (R 751566847 4 [] (R 698608093 14 [] (R 696099281 9 [] (R 690985513 6 [] (R 654311423 8 [] (L 654310137 5 [5]) (L 690985153 7 [])) (R 692069689 3 [] (L 691992139 1 []) .nil)) (R 696733327 7 [1] (R 696538981 6 [] (L 696426463 4 []) .nil) (R 697519057 3 [] (L 697476569 3 []) .nil))) (R 750467611 13 [1,5,9,13] (R 744694471 7 [3] (R 718892213 3 [] (L 698614297 2 []) (L 734041461 2 [])) (R 750429991 1 [] (L 748375031 5 []) .nil)) (R 751450849 3 [] (R 751334281 1 [] (L 751126687 3 []) .nil) (R 751566707 11 [6] (L 751549609 4 []) .nil)))) (R 764616613 6 [] (R 755802073 1 [] (R 755113421 5 [] (R 753621457 10 [] (L 752252569 5 []) (L 754437151 6 [])) (R 755645683 9 [] (L 755567441 4 []) .nil)) (R 761557123 8 [3] (R 759936161 2 [] (L 759399383 1 []) .nil) (R 764590531 9 [3,7] (L 763426753 5 []) .nil))) (R 765888341 14 [] (R 765647341 2 [] (R 765590083 11 [3,11] (L 765181223 6 []) .nil) (R 765886881 5 [] (L 765745357 5 []) .nil)) (R 766710097 1 [] (R 765983307 6 [1,2] (L 765968383 7 []) .nil) (R 766889881 5 [1] (L 766768237 3 []) .nil)))))
private def wsTree190 : List (List Nat) := [[],[53,383693],[],[],[311,7477],[37,43],[7549],[41,139],[],[7577],[73,1213],[],[],[],[149,1657,223],[599,37],[],[],[],[41],[73],[61],[],[],[733,61],[],[],[],[],[18637],[37,191,337],[229,281],[127],[],[],[],[],[409,193,523],[5861],[],[],[59],[17387,79],[13687,709],[5683],[37],[4003,4091],[101,673],[67],[]]
private def rowTree191 : Cache := (R 799014911 8 [] (R 787343497 13 [9] (R 771723257 2 [2] (R 771254499 2 [] (R 771170003 5 [] (L 767551593 2 []) (L 771212317 5 [5])) (R 771617521 6 [] (L 771598369 7 [1]) .nil)) (R 781233007 4 [1] (R 772928383 14 [11] (L 771774847 11 []) .nil) (R 782362799 3 [] (L 781328257 19 []) .nil))) (R 798355423 4 [3] (R 794851327 16 [9] (R 787478323 13 [3] (L 787383697 13 [1,13]) (L 788527601 14 [2])) (R 798353461 6 [] (L 795955609 4 []) .nil)) (R 798917341 5 [1] (R 798916233 1 [] (L 798914327 8 []) .nil) (R 799013387 5 [] (L 799012499 4 []) .nil)))) (R 805203967 13 [] (R 802324813 4 [] (R 802224127 14 [] (R 802120057 1 [] (L 801105761 4 []) (L 802193407 18 [])) (R 802321771 15 [9] (L 802285591 8 []) .nil)) (R 802668511 10 [5] (R 802582351 5 [3] (L 802521571 4 [3]) .nil) (R 805169153 8 [2] (L 802683397 4 []) .nil))) (R 822838609 1 [] (R 805300211 4 [] (R 805300007 4 [] (L 805300003 4 []) .nil) (R 822375343 2 [] (L 805304831 8 [6]) .nil)) (R 823519093 3 [3] (R 823333633 10 [] (L 823050751 4 []) .nil) (R 824268097 4 [] (L 823525273 5 [3]) .nil)))))
private def wsTree191 : List (List Nat) := [[71],[8377,251],[],[1163],[],[],[41],[43,271,37],[35393,503,379],[],[],[257,71],[],[63709,173],[],[59167],[1607],[61],[211],[58153,113,463],[],[53],[],[4423,137],[],[269],[],[41],[5059],[],[],[103],[709,1381,28229,172243,1218277],[619],[73],[],[],[113,31469],[241],[1117],[],[293],[193],[],[],[],[101],[],[43],[]]
private def rowTree95 : Cache := R 767113471 3 [3] rowTree190 rowTree191
private def rowTree47 : Cache := R 653918207 5 [2] rowTree94 rowTree95
private def rowTree23 : Cache := R 566773357 2 [] rowTree46 rowTree47
private def rowTree11 : Cache := R 375783377 7 [] rowTree22 rowTree23
private def rowTree5 : Cache := R 158109031 8 [3] rowTree10 rowTree11
private def rowTree2 : Cache := R 25729057 8 [] rowTree4 rowTree5
private def rowTree192 : Cache := (R 885150481 8 [] (R 862871881 2 [] (R 830919613 4 [] (R 829690963 3 [] (R 825022861 1 [] (L 824970847 4 []) (L 829648507 9 [])) (R 830540449 17 [] (L 829810501 1 []) .nil)) (R 831041503 4 [3] (R 831039487 10 [9] (L 831019393 18 []) .nil) (R 831519091 3 [] (L 831411073 3 []) .nil))) (R 865599487 14 [] (R 865493791 5 [] (R 865129753 2 [] (L 862975579 15 []) (L 865488871 4 [1,3])) (R 865597837 7 [] (L 865592857 7 [5]) .nil)) (R 872408563 13 [7] (R 871889281 17 [3] (L 871779523 11 []) .nil) (R 877878737 7 [] (L 872413567 15 [5]) .nil)))) (R 909332731 1 [] (R 905197053 2 [] (R 889191731 3 [] (R 886430387 3 [2] (L 885159391 2 []) (L 889146047 1 [])) (R 896377557 3 [] (L 889787053 7 []) .nil)) (R 906291697 2 [] (R 905235973 3 [] (L 905235547 3 []) .nil) (R 906851921 3 [] (L 906349837 2 []) .nil))) (R 926147119 3 [] (R 922759601 3 [] (R 921437197 2 [] (L 914416511 1 []) (L 921527743 1 [])) (R 925538281 9 [5] (L 925384357 6 [1]) .nil)) (R 928628137 9 [5] (R 927672007 4 [] (L 927481127 1 []) .nil) (R 928782727 12 [] (L 928781977 3 []) .nil)))))
private def wsTree192 : List (List Nat) := [[43,73],[],[],[],[],[73],[],[3911,467,239],[41],[],[71,1361],[],[],[53],[73,829],[47],[],[6581,20509,421,43],[],[7529,257],[13729],[3313,233341],[37,233],[45757,644431],[53,12641],[239],[22123],[43],[283],[],[],[],[67],[367],[113],[],[8017],[293],[],[],[],[5783],[],[],[59,40739],[],[],[],[],[23039,61,100279],[]]
private def rowTree193 : Cache := (R 951144091 8 [1,7] (R 942287167 9 [] (R 935019013 2 [] (R 933897191 2 [] (R 930210887 2 [] (L 930019423 9 []) (L 933385681 11 [])) (R 934977517 9 [1] (L 934067011 1 []) .nil)) (R 940473481 7 [1] (R 935133181 5 [] (L 935133013 1 []) .nil) (R 942287041 17 [3] (L 941613781 6 [1]) .nil))) (R 949599011 3 [] (R 948609131 3 [] (R 943723411 10 [] (L 942395983 8 []) (L 947261851 3 [])) (R 949590821 4 [] (L 949361473 8 []) .nil)) (R 950008043 5 [] (R 949871537 3 [2] (L 949652513 9 [4]) .nil) (R 951099343 1 [] (L 951076129 7 []) .nil)))) (R 960897093 1 [] (R 952760719 2 [1] (R 951666717 2 [] (R 951552193 3 [] (L 951448087 8 []) (L 951624313 1 [])) (R 952085469 8 [3] (L 952085433 1 []) .nil)) (R 959005533 2 [] (R 954168781 6 [3] (L 954167869 13 []) .nil) (R 959584993 2 [] (L 959057089 17 [5]) .nil))) (R 976308511 4 [] (R 972973051 4 [] (R 971295253 2 [] (L 961018071 2 [1]) .nil) (R 976271389 3 [] (L 976100791 4 []) .nil)) (R 983723623 11 [] (R 983716681 9 [] (L 980040823 2 []) .nil) (R 983756401 4 [] (L 983736091 2 []) .nil)))))
private def wsTree193 : List (List Nat) := [[],[9311,98443,79],[],[157],[113],[],[43],[],[],[67,211],[2269,113,67],[],[631,157,47,131],[331,43],[],[],[53],[41],[6101],[],[41],[],[],[653,70891,487],[],[43,587],[],[],[4987,10333],[9473],[],[],[1201,151,41,359],[],[43],[73],[193,9091],[],[1303,65099,401],[37],[],[],[],[1601],[],[401,15139],[1637,149],[],[677],[43]]
private def rowTree96 : Cache := R 928980841 9 [1,5] rowTree192 rowTree193
private def rowTree194 : Cache := (R 1026030583 5 [] (R 1020925441 2 [] (R 1019065633 18 [7,11] (R 1015407037 1 [] (R 985223089 2 [] (L 983786623 10 []) (L 1013148469 3 [])) (R 1018887703 8 [] (L 1015414657 7 [5]) .nil)) (R 1020523081 3 [] (R 1020312031 17 [] (L 1019070463 8 []) .nil) (R 1020818761 2 [] (L 1020769663 5 []) .nil))) (R 1023408163 17 [] (R 1022757121 11 [11] (R 1022698591 19 [7,11] (L 1021186891 7 [3]) (L 1022755171 4 [])) (R 1023279391 9 [7] (L 1022883937 9 []) .nil)) (R 1024218919 2 [] (R 1023410041 13 [5,7,9] (L 1023408223 10 [3]) .nil) (R 1025591449 8 [1,5,7] (L 1024339207 5 [1]) .nil)))) (R 1121377841 3 [2] (R 1116226829 1 [] (R 1034083387 2 [] (R 1026149077 4 [1] (L 1026031597 1 []) (L 1028956441 4 [1])) (R 1073733343 19 [15] (L 1073602561 16 [1]) .nil)) (R 1116931411 2 [] (R 1116373627 1 [] (L 1116365941 1 []) .nil) (R 1121354999 3 [] (L 1119520957 2 []) .nil))) (R 1168341961 1 [] (R 1125038667 1 [] (R 1124613321 1 [] (L 1122776807 1 []) .nil) (R 1167509857 2 [] (L 1127166737 2 [2]) .nil)) (R 1171797503 6 [4] (R 1171472383 7 [] (L 1171472257 4 []) .nil) (R 1174925231 3 [] (L 1172584529 2 []) .nil)))))
private def wsTree194 : List (List Nat) := [[],[],[29179,65579],[105667],[],[37],[],[],[],[283],[16073,79],[1949,173],[],[3209],[103],[19603,379],[71,137,2437],[],[],[167,3449],[307],[137],[41,137],[],[],[],[],[],[],[],[47],[],[],[53,619,3833,13553],[],[],[137],[],[103],[],[],[167],[],[],[],[47],[97],[],[163],[]]
private def rowTree195 : Cache := (R 1206608383 12 [] (R 1182728191 7 [] (R 1178941957 10 [] (R 1178590151 1 [] (R 1177173769 3 [] (L 1176702097 3 []) (L 1177547479 2 [])) (R 1178919377 15 [12] (L 1178727617 1 []) .nil)) (R 1180694323 8 [] (R 1180556497 4 [] (L 1180347673 8 []) .nil) (R 1182601169 7 [] (L 1181080781 13 [6]) .nil))) (R 1201354849 1 [] (R 1197833647 2 [] (R 1197616477 1 [] (L 1182789631 5 [1]) (L 1197624163 4 [])) (R 1201277887 2 [] (L 1197871747 4 []) .nil)) (R 1204683133 11 [] (R 1203759847 3 [] (L 1203752101 2 []) .nil) (R 1206431137 2 [] (L 1205391799 1 [1]) .nil)))) (R 1210736161 9 [] (R 1207304041 6 [3] (R 1207248271 2 [1] (R 1206982261 1 [] (L 1206929407 11 []) (L 1207124671 8 [])) (R 1207297837 1 [] (L 1207294981 1 []) .nil)) (R 1208046311 1 [] (R 1207743331 1 [] (L 1207743289 1 []) .nil) (R 1209265679 1 [] (L 1209194051 6 []) .nil))) (R 1218791921 1 [] (R 1217093881 3 [] (R 1214454559 8 [] (L 1213078513 3 []) .nil) (R 1218766237 4 [] (L 1218714653 2 []) .nil)) (R 1221293671 1 [] (R 1218925783 6 [] (L 1218924121 2 []) .nil) (R 1230488503 2 [] (L 1228339507 3 []) .nil)))))
private def wsTree195 : List (List Nat) := [[],[514889],[439],[],[21871],[],[67],[10429,73],[],[37],[587],[30097],[],[],[],[],[7297],[],[],[53],[],[233,71,1493],[1187],[89],[36599],[],[53,359,6689],[96457,127],[],[],[2659],[79,659],[],[],[],[],[],[],[],[],[163],[],[47],[29347],[],[41],[47],[317],[],[]]
private def rowTree97 : Cache := R 1175068481 10 [] rowTree194 rowTree195
private def rowTree48 : Cache := R 983784931 2 [1] rowTree96 rowTree97
private def rowTree196 : Cache := (R 1272742153 11 [] (R 1266520351 10 [5] (R 1262871871 5 [1] (R 1244516513 3 [] (R 1236869617 3 [] (L 1235012173 4 []) (L 1240185577 3 [])) (R 1262794909 5 [1,3] (L 1261831741 1 []) .nil)) (R 1266254881 12 [1] (R 1264872247 6 [] (L 1262961151 11 [3,11]) .nil) (R 1266276931 8 [1,5] (L 1266258241 13 []) .nil))) (R 1271194007 4 [] (R 1268684407 12 [5] (R 1267119493 1 [] (L 1266669841 9 []) (L 1267134601 14 [9])) (R 1269447283 3 [] (L 1268894857 7 []) .nil)) (R 1271766211 12 [3] (R 1271347597 2 [] (L 1271347213 7 []) .nil) (R 1271919049 15 [] (L 1271767423 8 []) .nil)))) (R 1290860321 6 [] (R 1275065983 8 [] (R 1272971263 13 [] (R 1272814051 7 [] (L 1272750343 14 []) (L 1272815743 16 [11])) (R 1275058669 13 [1,9] (L 1274910943 4 []) .nil)) (R 1281203443 4 [] (R 1281201623 2 [] (L 1279655689 8 [5]) .nil) (R 1290855523 9 [] (L 1281357823 11 []) .nil))) (R 1293801841 1 [] (R 1291631731 3 [1] (R 1291441537 4 [] (L 1291182103 1 []) (L 1291441663 6 [])) (R 1293429721 5 [5] (L 1291723063 7 []) .nil)) (R 1297407743 5 [] (R 1295828167 15 [] (L 1295822849 8 []) .nil) (R 1297996113 1 [] (L 1297618563 2 []) .nil)))))
private def wsTree196 : List (List Nat) := [[227,71],[47,2731],[461],[],[],[],[],[],[],[173,647,233],[],[12239,37],[761],[8563,103,24943],[1321,773],[],[],[313],[3779,757],[],[239],[59,14293],[53],[69779],[37,79,106121,461,263,67],[613,199],[],[10627,1021],[4729],[59,151,342347,433],[43],[53,239,241],[677,15331,43,2221],[263],[22091],[],[43],[47,4591],[22003],[],[227],[47],[],[],[17551,173],[],[47],[419],[317197],[],[73]]
private def rowTree197 : Cache := (R 1437497867 7 [4] (R 1392855103 3 [] (R 1308409843 4 [] (R 1307568673 3 [3] (R 1298235783 4 [] (L 1298186887 9 []) (L 1301023741 13 [3,5])) (R 1307834753 1 [] (L 1307580563 2 []) .nil)) (R 1392174583 4 [] (R 1329525017 1 [] (L 1308458099 2 []) .nil) (R 1392852841 7 [] (L 1392179083 8 []) .nil))) (R 1394873191 1 [] (R 1393471337 1 [] (R 1393229737 7 [] (L 1393019501 12 []) (L 1393466653 10 [7])) (R 1394811151 3 [] (L 1394556881 3 []) .nil)) (R 1395134417 3 [] (R 1395033377 3 [] (L 1394956081 1 [1]) .nil) (R 1397674027 4 [1] (L 1397664239 5 []) .nil)))) (R 1502942017 8 [] (R 1497961873 9 [] (R 1489159201 2 [] (R 1468090013 6 [2] (L 1437788327 1 []) (L 1488644089 1 [])) (R 1489407103 9 [] (L 1489159267 4 []) .nil)) (R 1502252767 5 [1] (R 1500935221 11 [1,9] (L 1500110089 8 [3,7]) .nil) (R 1502941607 3 [] (L 1502858417 1 []) .nil))) (R 1508435791 5 [1] (R 1503133649 3 [] (R 1503130829 3 [] (L 1502991157 2 []) .nil) (R 1505154943 4 [] (L 1504390621 1 []) .nil)) (R 1519691779 5 [] (R 1514931469 1 [1] (L 1509271933 2 []) .nil) (R 1519968511 3 [] (L 1519753141 1 []) .nil)))))
private def wsTree197 : List (List Nat) := [[],[13127],[],[],[223],[97],[4723,67,97],[],[],[37657],[],[],[37,1061],[197],[239],[],[1597],[223],[],[1151,43],[],[139],[],[],[],[151],[37,1783],[1987],[101],[],[],[14753],[283],[],[40939],[757],[3361],[],[],[],[],[],[],[107],[12637],[317,107],[],[],[83],[]]
private def rowTree98 : Cache := R 1298133421 1 [] rowTree196 rowTree197
private def rowTree198 : Cache := (R 1562466013 3 [] (R 1534014721 5 [] (R 1529334271 3 [] (R 1528395769 1 [1] (R 1526982169 5 [] (L 1523023871 3 [2]) (L 1527119681 11 [6])) (R 1528733803 10 [7] (L 1528585087 7 [5]) .nil)) (R 1531966613 4 [] (R 1531773759 8 [] (L 1530636511 8 []) .nil) (R 1533785593 6 [] (L 1533779761 5 [5]) .nil))) (R 1542587159 5 [] (R 1534865407 5 [] (R 1534802911 8 [] (L 1534588049 2 []) (L 1534865347 10 [5])) (R 1542359327 3 [] (L 1535110869 2 []) .nil)) (R 1543352737 1 [] (R 1543286719 7 [1] (L 1543196737 6 [1]) .nil) (R 1562457823 6 [] (L 1562370637 2 []) .nil)))) (R 1597834681 6 [1,3] (R 1576769489 9 [] (R 1574766643 10 [3] (R 1564725551 7 [] (L 1564540559 2 []) (L 1574500777 9 [])) (R 1574961151 13 [7] (L 1574767393 9 [3]) .nil)) (R 1577046271 6 [1,5] (R 1577045849 9 [] (L 1576865791 6 [5]) .nil) (R 1597832339 4 [] (L 1591852417 5 []) .nil))) (R 1604640481 2 [] (R 1604440111 10 [1] (R 1604381431 2 [] (L 1598017251 3 [3]) .nil) (R 1604452351 14 [] (L 1604445943 12 []) .nil)) (R 1605172357 4 [] (R 1605165697 1 [1] (L 1604842507 9 []) .nil) (R 1606107907 6 [5] (L 1605365263 11 []) .nil)))))
private def wsTree198 : List (List Nat) := [[],[59],[41],[],[51991],[],[21019,167],[47],[239],[59],[313,59],[6211],[],[],[],[193],[239,181,1873],[],[47],[],[],[14369],[],[269],[79],[],[],[2633],[307],[37],[],[47],[43,17209,227],[41],[139],[709,41],[167],[311],[251],[],[],[67],[],[89,263,121421,330427],[41],[1087],[],[3463],[281],[111581]]
private def rowTree199 : Cache := (R 1730977741 3 [] (R 1659324589 1 [] (R 1646560969 2 [] (R 1610600063 3 [] (R 1610283007 11 [] (L 1610147873 5 []) (L 1610409967 11 [])) (R 1643550847 15 [13] (L 1610600421 4 []) .nil)) (R 1648950943 12 [] (R 1647050443 9 [] (L 1646664601 2 []) .nil) (R 1649057407 4 [] (L 1649057281 10 []) .nil))) (R 1727834113 6 [] (R 1662570073 1 [] (R 1659424741 12 [] (L 1659422881 2 []) (L 1662182899 8 [])) (R 1725742939 1 [] (L 1663038169 7 [1]) .nil)) (R 1729947391 11 [] (R 1728049849 10 [] (L 1727908993 9 []) .nil) (R 1730671387 12 [] (L 1730576383 16 []) .nil)))) (R 1772849527 3 [] (R 1744615423 8 [] (R 1743567361 17 [5,9] (R 1731185641 12 [9] (L 1730985997 7 []) (L 1731194023 8 [])) (R 1743776899 18 [5,15] (L 1743768583 14 []) .nil)) (R 1770208837 8 [] (R 1744827031 8 [] (L 1744817023 8 []) .nil) (R 1770575203 10 [] (L 1770575113 2 []) .nil))) (R 1810452953 5 [] (R 1806877627 9 [1] (R 1806646271 6 [] (L 1780510541 1 []) .nil) (R 1809908197 7 [] (L 1809662863 7 []) .nil)) (R 1842864733 7 [3] (R 1820070457 1 [] (L 1815194791 6 []) .nil) (R 1851067111 7 [5] (L 1850768713 6 []) .nil)))))
private def wsTree199 : List (List Nat) := [[83],[37],[],[],[223],[],[73,67,167],[61],[691,6203],[313,107],[127,307537],[59],[],[47,101359],[],[],[12611,47,1721],[],[59,227,337],[],[157733,40031],[137,97,1601],[2081],[],[73,541],[251,79,467],[],[61],[53,67],[59,359],[41023],[55793,37],[47,733517],[211],[],[59,47],[167],[491],[],[127],[],[907,1123],[],[541],[],[29269],[56369],[149,59],[58579],[]]
private def rowTree99 : Cache := R 1606222327 6 [] rowTree198 rowTree199
private def rowTree49 : Cache := R 1521087157 1 [1] rowTree98 rowTree99
private def rowTree24 : Cache := R 1230550681 3 [] rowTree48 rowTree49
private def rowTree200 : Cache := (R 1899279743 2 [] (R 1884580931 9 [] (R 1870266007 1 [] (R 1869953023 8 [] (R 1857961681 8 [1] (L 1852507471 4 []) (L 1869612673 13 [3])) (R 1870262143 8 [] (L 1869955033 11 []) .nil)) (R 1880949121 3 [] (R 1880946961 6 [1] (L 1872756689 1 []) .nil) (R 1883227561 6 [] (L 1883035171 5 []) .nil))) (R 1893500327 1 [] (R 1884911647 14 [] (R 1884670729 11 [5] (L 1884643297 1 []) (L 1884785537 1 [])) (R 1887769453 8 [] (L 1885738291 6 []) .nil)) (R 1897428661 1 [] (R 1894522171 1 [] (L 1894217203 6 [3]) .nil) (R 1899163997 1 [] (L 1898469973 2 []) .nil)))) (R 1904308513 2 [] (R 1902055543 3 [] (R 1900015483 3 [] (R 1899491801 7 [] (L 1899429823 11 []) (L 1899710431 9 [])) (R 1902043303 11 [] (L 1902036121 3 [1]) .nil)) (R 1903240609 6 [] (R 1903132211 5 [2] (L 1902288181 8 []) .nil) (R 1903325527 6 [] (L 1903242689 6 []) .nil))) (R 1917478349 10 [] (R 1907023859 1 [] (R 1905093919 12 [5,11] (L 1904464927 4 []) (L 1905442663 7 [])) (R 1912026701 4 [] (L 1908336811 2 []) .nil)) (R 1918322053 2 [] (R 1918011063 1 [] (L 1918009409 1 []) .nil) (R 1945372411 4 [1] (L 1921794173 1 []) .nil)))))
private def wsTree200 : List (List Nat) := [[],[],[],[],[73,53],[23143],[631],[57119],[59],[],[9733],[],[9887,227],[71],[],[83],[61,151],[179],[],[577],[3347,67,16229],[],[61],[],[],[],[],[601],[2543],[191],[569],[9277,151],[8803,23099],[],[37,59],[],[89,1087,947],[179],[1877],[953],[],[2909,7043],[53],[307,701],[],[],[],[],[],[],[]]
private def rowTree201 : Cache := (R 2046445507 8 [] (R 2030829187 9 [1] (R 1961258611 1 [] (R 1960129951 7 [3] (R 1957848601 4 [] (L 1949922973 2 []) (L 1960079983 2 [])) (R 1960690243 5 [] (L 1960690153 2 []) .nil)) (R 2030573917 1 [] (R 1970327389 3 [] (L 1967413939 4 []) .nil) (R 2030814013 1 [] (L 2030764543 8 [7]) .nil))) (R 2042609977 2 [1] (R 2041639681 8 [5] (R 2040412861 5 [] (L 2037973153 1 []) (L 2041577833 4 [])) (R 2042479393 3 [] (L 2041836277 2 []) .nil)) (R 2045625097 13 [] (R 2045520097 10 [] (L 2042610463 7 []) .nil) (R 2045765923 11 [11] (L 2045763583 21 [15]) .nil)))) (R 2056866583 6 [] (R 2049493291 5 [] (R 2046820351 16 [13] (R 2046804187 18 [] (L 2046625759 2 []) (L 2046816223 18 [11])) (R 2048678413 5 [] (L 2048414089 2 []) .nil)) (R 2052298153 4 [3] (R 2052057361 2 [] (L 2049557227 7 []) .nil) (R 2056677001 1 [1] (L 2052417523 7 [7]) .nil))) (R 2147074051 12 [1] (R 2067228703 12 [7] (R 2067215431 9 [] (L 2057912881 4 [1]) .nil) (R 2130702241 15 [] (L 2130434143 13 []) .nil)) (R 2147483647 26 [] (R 2147477503 22 [15] (L 2147205121 13 [7]) .nil) (R 2242709951 2 [] (L 2233579331 3 [2]) .nil)))))
private def wsTree201 : List (List Nat) := [[79],[],[],[83,32381],[887],[],[],[],[],[],[103],[4999],[],[35081],[],[1321],[46219,601],[],[],[113],[2087],[83,53,132151],[234457,61,1277],[15017,95231],[],[3109],[],[89],[241,10289],[26141],[],[271],[],[],[],[],[],[],[9349],[139,19427,419],[103],[113],[],[3931,43,353,42643,521],[193,107],[9241],[1511,1381],[67,373,929],[],[]]
private def rowTree100 : Cache := R 1946523031 2 [] rowTree200 rowTree201
private def rowTree202 : Cache := (R 2361882221 13 [] (R 2342538241 9 [] (R 2263311453 3 [] (R 2253927569 1 [] (R 2250961061 4 [] (L 2250399287 6 []) (L 2251402833 1 [])) (R 2262434431 10 [9] (L 2262024241 1 []) .nil)) (R 2331770137 5 [5] (R 2267093503 5 [] (L 2266937049 7 [3,5]) .nil) (R 2335018963 6 [3] (L 2331772831 13 [1,9]) .nil))) (R 2353007977 7 [5] (R 2343977023 7 [] (R 2343602893 1 [] (L 2343508267 2 [1]) (L 2343936337 1 [])) (R 2347106257 14 [13] (L 2346976129 2 []) .nil)) (R 2360833777 1 [1] (R 2360551243 1 [] (L 2356001903 2 [2]) .nil) (R 2361393127 4 [] (L 2360983423 8 []) .nil)))) (R 2412854377 2 [] (R 2395743367 6 [] (R 2365290497 2 [] (R 2362145153 4 [2] (L 2362048511 7 []) (L 2362179583 15 [])) (R 2395078363 4 [] (L 2365579261 5 []) .nil)) (R 2407643521 1 [] (R 2404273957 6 [] (L 2402709571 1 []) .nil) (R 2412612547 3 [] (L 2408991553 1 []) .nil))) (R 2421333289 5 [3] (R 2414607583 8 [] (R 2414305441 2 [] (L 2414103841 14 []) .nil) (R 2419478911 5 [] (L 2414607931 4 []) .nil)) (R 2425357729 2 [] (R 2425166707 1 [] (L 2425062481 6 []) .nil) (R 2456675953 3 [] (L 2433892231 3 []) .nil)))))
private def wsTree202 : List (List Nat) := [[1019],[43],[149],[],[75709],[113,2521],[],[37,53,569],[2999],[],[37],[1381,103,1012481],[],[13729,156329,61,1471],[47],[13913,61],[],[],[],[131],[61],[],[],[],[5749],[],[761],[],[],[],[21517],[166457,389],[],[125899,487],[37],[41],[],[],[],[],[151],[2837],[191,347,67],[1493,42797],[],[],[281],[571],[37],[239]]
private def rowTree203 : Cache := (R 2538074911 6 [] (R 2526052351 8 [] (R 2513548567 1 [] (R 2480046817 1 [] (R 2470173913 7 [3] (L 2461272241 9 []) (L 2473737283 3 [3])) (R 2493124509 2 [] (L 2492952113 1 []) .nil)) (R 2525589691 1 [1] (R 2523963391 15 [] (L 2523655291 8 [5]) .nil) (R 2525743741 4 [] (L 2525589817 4 [1]) .nil))) (R 2533046743 11 [] (R 2532511651 8 [7] (R 2532355171 7 [5] (L 2532254371 6 []) (L 2532509761 6 [3,5])) (R 2532830497 18 [1,17] (L 2532553861 16 [11]) .nil)) (R 2534703103 9 [] (R 2533354633 13 [7] (L 2533340287 4 []) .nil) (R 2537767961 5 [] (L 2537612647 3 []) .nil)))) (R 2557773073 8 [] (R 2545792033 11 [] (R 2545328923 10 [3] (R 2543525143 4 [] (L 2542695181 3 [1]) (L 2543531209 13 [1,9])) (R 2545476343 9 [] (L 2545476223 9 []) .nil)) (R 2545937671 11 [] (R 2545923103 6 [] (L 2545922497 7 [1]) .nil) (R 2550117337 13 [] (L 2549823103 3 []) .nil))) (R 2582153263 1 [] (R 2559311443 11 [] (R 2558989693 2 [] (L 2558885887 6 []) .nil) (R 2580505801 8 [] (L 2562719743 5 []) .nil)) (R 2583589273 1 [] (R 2582393153 2 [] (L 2582165791 10 []) .nil) (R 2586864397 5 [5] (L 2585311441 6 []) .nil)))))
private def wsTree203 : List (List Nat) := [[199],[59,111833],[],[],[],[251],[],[499],[],[],[1429,107,53,59,787,43,37],[127,787,331],[71,41],[],[137],[349],[131,37],[173],[109],[163],[233,32233,523],[5021,449],[79],[383],[],[14851],[6091,983],[109,71],[],[719],[37],[1933,109],[47],[953],[79,593],[4201],[307],[101,211,79],[18593],[],[467],[],[701],[173,117773],[521],[],[],[1031,229,71],[6199],[17477]]
private def rowTree101 : Cache := R 2461120213 3 [] rowTree202 rowTree203
private def rowTree50 : Cache := R 2249797397 1 [] rowTree100 rowTree101
private def rowTree204 : Cache := (R 2789928319 2 [] (R 2654822257 3 [] (R 2615245441 1 [] (R 2596466613 3 [3] (R 2591657983 10 [] (L 2591657881 6 []) (L 2596012031 3 [])) (R 2596798461 4 [] (L 2596793511 3 []) .nil)) (R 2616393793 1 [] (R 2615667843 1 [] (L 2615338569 1 []) .nil) (R 2617240701 4 [] (L 2616916223 3 []) .nil))) (R 2768463983 7 [] (R 2762657797 1 [] (R 2655451443 2 [] (L 2655125453 5 [4]) (L 2655460601 12 [])) (R 2763946847 2 [] (L 2763942529 1 [1]) .nil)) (R 2786068163 7 [2] (R 2786054543 2 [2] (L 2786052193 16 []) .nil) (R 2789922193 6 [] (L 2786933311 4 []) .nil)))) (R 3000084119 4 [] (R 2993500021 6 [5] (R 2940750961 1 [1] (R 2936177281 1 [] (L 2875576607 7 []) (L 2940122469 1 [])) (R 2978719087 6 [] (L 2977082071 8 []) .nil)) (R 2996117017 1 [1] (R 2994580207 9 [] (L 2994195157 3 []) .nil) (R 3000039967 18 [] (L 3000033961 12 [7]) .nil))) (R 3001769923 11 [3,11] (R 3000862927 1 [] (R 3000730897 3 [1] (L 3000533383 9 []) .nil) (R 3001763977 2 [] (L 3001403557 12 [1]) .nil)) (R 3002269147 10 [] (R 3002263687 6 [] (L 3001903147 7 []) .nil) (R 3005626837 8 [1] (L 3004505533 5 []) .nil)))))
private def wsTree204 : List (List Nat) := [[],[307],[],[463],[137],[],[8101],[53],[211,733],[],[],[],[1097,79],[59],[149],[],[],[13513],[97],[3089],[],[],[],[],[53],[],[],[],[],[67],[9377,1861],[],[43],[37,97],[],[107],[43],[41,307,157,79],[5651,691],[67],[59],[],[65699],[20107],[73,13649],[],[],[39863,109],[],[]]
private def rowTree205 : Cache := (R 3124724893 1 [] (R 3054239171 2 [] (R 3022577953 4 [] (R 3009959917 2 [] (R 3009009137 4 [] (L 3006261329 6 []) (L 3009945667 1 [])) (R 3020444023 2 [] (L 3016871581 4 []) .nil)) (R 3045748417 1 [] (R 3039383071 6 [] (L 3030370687 10 [1]) .nil) (R 3053753761 7 [1,3] (L 3045748483 1 []) .nil))) (R 3069724673 5 [2] (R 3063933227 4 [] (R 3062850463 6 [] (L 3058456969 5 []) (L 3062871139 7 [])) (R 3068070881 3 [] (L 3067069963 8 []) .nil)) (R 3086573437 6 [] (R 3084850033 2 [] (L 3080606047 4 []) .nil) (R 3090832567 11 [] (L 3087099391 3 [3]) .nil)))) (R 3179401207 12 [] (R 3153731551 8 [3] (R 3149392009 10 [1] (R 3129469103 9 [] (L 3129075149 1 []) (L 3148995547 10 [])) (R 3153539071 6 [3] (L 3149897521 10 []) .nil)) (R 3154110403 11 [7] (R 3154092541 7 [3] (L 3154092497 7 []) .nil) (R 3179389247 2 [2] (L 3179017201 7 [5]) .nil))) (R 3204441953 12 [10] (R 3193438207 5 [1] (R 3193030111 6 [] (L 3184091167 6 []) .nil) (R 3195669361 6 [5] (L 3195539329 8 []) .nil)) (R 3208880221 9 [1] (R 3208749151 8 [1] (L 3208504801 10 []) .nil) (R 3209296267 10 [] (L 3209166847 10 [1,5]) .nil)))))
private def wsTree205 : List (List Nat) := [[],[73],[],[41],[1307],[37],[],[],[59],[439],[1277],[43],[],[],[137],[173],[],[281],[71,17291],[199819],[67,133717],[199],[],[47],[5639],[101],[347,593],[239,1193,67],[79],[709,59,11329],[],[857],[55373],[2381,41],[8089],[11927,2221],[53],[],[127,479],[73,173],[],[73],[27647,73],[163],[12211,653,431],[829],[47,787],[4817],[],[277]]
private def rowTree102 : Cache := R 3005700547 2 [] rowTree204 rowTree205
private def rowTree206 : Cache := (R 3326076337 6 [1,5] (R 3293331361 2 [] (R 3221219327 7 [2,6] (R 3220676611 12 [1,9] (R 3210739711 21 [3,5] (L 3210343183 10 [7]) (L 3220545541 3 [])) (R 3220807683 1 [] (L 3220695041 5 []) .nil)) (R 3288416353 7 [] (R 3287124769 8 [] (L 3286949521 5 []) .nil) (R 3293122573 5 [] (L 3291811093 6 []) .nil))) (R 3298195969 2 [] (R 3294101401 7 [3] (R 3293680543 5 [] (L 3293498233 6 [3]) (L 3293698843 9 [])) (R 3296214007 7 [1] (L 3294101443 7 []) .nil)) (R 3319260997 6 [] (R 3319052659 11 [11] (L 3318843151 3 []) .nil) (R 3324379123 9 [3] (L 3324084163 10 []) .nil)))) (R 3489654271 11 [5,11] (R 3461191897 13 [] (R 3455473561 9 [5] (R 3455409313 5 [] (L 3451885033 3 []) (L 3455457283 9 [])) (R 3459683581 5 [] (L 3456079201 8 []) .nil)) (R 3487133059 17 [] (R 3461970343 5 [] (L 3461339473 2 []) .nil) (R 3489634303 10 [] (L 3489633463 7 []) .nil))) (R 3613755253 5 [] (R 3548521117 4 [] (R 3540417613 2 [] (L 3511414639 4 [1]) .nil) (R 3556561487 3 [] (L 3551446039 4 []) .nil)) (R 3621323011 1 [] (R 3621322921 13 [1,11] (L 3619825149 3 []) .nil) (R 3656298711 2 [] (L 3630386269 1 []) .nil)))))
private def wsTree206 : List (List Nat) := [[],[],[],[277,109,67,113],[617,137,79,37,109],[73],[],[],[],[211,37],[163,463],[41,61],[307],[37],[],[37],[35081],[],[],[],[149],[197],[89,41,167,357667],[193],[],[1259],[50647,33479,41],[79],[95467],[],[],[],[105019],[43,257],[53,167,73,257,139,1151],[],[],[311197],[],[53],[1039],[],[],[43],[],[],[18379,2099],[],[859],[]]
private def rowTree207 : Cache := (R 3798966271 10 [1] (R 3769566497 7 [] (R 3730683391 5 [] (R 3704995519 10 [] (R 3686279521 7 [] (L 3686279497 15 []) (L 3691802497 4 [])) (R 3720097057 10 [] (L 3719420717 4 []) .nil)) (R 3769125431 1 [] (R 3761893921 7 [3] (L 3749937953 1 []) .nil) (R 3769286467 1 [1] (L 3769181057 10 [4]) .nil))) (R 3798327803 9 [] (R 3789042079 7 [5] (R 3771322531 12 [9] (L 3769831297 2 []) (L 3787191241 1 [])) (R 3797909503 15 [11] (L 3789042811 1 [1]) .nil)) (R 3798634591 11 [] (R 3798475201 12 [1,11] (L 3798455461 14 [11]) .nil) (R 3798830793 1 [] (L 3798828031 8 []) .nil)))) (R 3806267041 5 [1] (R 3799507889 1 [] (R 3799248161 4 [] (R 3799023103 6 [] (L 3798990847 6 []) (L 3799043137 9 [])) (R 3799420927 4 [] (L 3799420777 5 []) .nil)) (R 3803345731 7 [3,7] (R 3800039167 6 [] (L 3800034583 5 []) .nil) (R 3805366589 1 [] (L 3803955703 4 [3]) .nil))) (R 3813271163 1 [] (R 3808263797 7 [4] (R 3808239769 4 [1] (L 3806463007 6 [5]) .nil) (R 3811034761 11 [] (L 3810801133 2 []) .nil)) (R 3838328819 6 [] (R 3836598259 6 [] (L 3814047697 1 []) .nil) (R 3890744821 2 [] (L 3890744761 1 []) .nil)))))
private def wsTree207 : List (List Nat) := [[1601,3187],[163],[67],[181],[4751,397,107],[59,103,89],[463],[167],[773],[],[461],[],[],[37],[],[1009],[3793,947],[],[53],[149,37],[],[13229,194017,69439,79],[797,185123,118147],[83,167,181,6903419],[],[883,41113],[61],[],[],[],[73,103],[2281],[139],[61,127],[139],[59],[37],[],[],[],[6961],[],[],[349,15217,307],[],[60521],[101],[89],[],[]]
private def rowTree103 : Cache := R 3656777349 2 [] rowTree206 rowTree207
private def rowTree51 : Cache := R 3209681953 7 [3] rowTree102 rowTree103
private def rowTree25 : Cache := R 2587297681 2 [] rowTree50 rowTree51
private def rowTree12 : Cache := R 1851070807 6 [] rowTree24 rowTree25
private def rowTree208 : Cache := (R 4102157023 4 [] (R 4083672541 2 [] (R 4061659009 8 [] (R 4059577351 5 [] (R 3920891533 2 [] (L 3914887321 1 []) (L 3940654717 17 [1])) (R 4061658373 11 [11] (L 4061651389 6 []) .nil)) (R 4082310943 3 [] (R 4082284537 3 [] (L 4082092801 8 []) .nil) (R 4083670903 1 [] (L 4083310591 7 [3]) .nil))) (R 4093132801 11 [] (R 4091038243 2 [] (R 4090766377 8 [5] (L 4084987903 17 [11]) (L 4090773793 8 [7])) (R 4092891007 4 [] (L 4091543551 20 [5,17]) .nil)) (R 4093609411 9 [1] (R 4093478401 2 [1] (L 4093140991 10 []) .nil) (R 4097374207 6 [] (L 4097145889 2 []) .nil)))) (R 4482185039 1 [] (R 4260888607 18 [] (R 4115825761 3 [1] (R 4104623731 5 [] (L 4103619601 1 []) (L 4114234183 4 [])) (R 4260632449 10 [] (L 4131263299 6 []) .nil)) (R 4294148101 13 [5,13] (R 4261412863 20 [] (L 4261379209 15 [1,11]) .nil) (R 4479941443 12 [] (L 4294434817 15 []) .nil))) (R 4663545661 9 [1] (R 4524640133 3 [] (R 4498773127 1 [1] (L 4489088231 5 [2]) (L 4502895821 5 [])) (R 4663539523 7 [] (L 4662759547 1 []) .nil)) (R 4686427127 3 [] (R 4685889409 4 [] (L 4669824193 6 []) .nil) (R 4687093903 10 [3] (L 4687015783 6 [3]) .nil)))))
private def wsTree208 : List (List Nat) := [[6007],[],[73],[61],[],[],[12263,2617,32561],[79],[271,431,661],[],[],[491,379],[],[433,499],[31643,677],[],[],[11311],[],[],[191089,1979],[97,112997,157483],[],[1249,251,109,55147],[127],[],[],[821,379,281],[],[37],[],[2371],[3079,647891,109537],[47],[61,383753,4591,661],[],[74887,4093,179,116741],[11173,109],[1447,7817],[577],[983],[],[],[],[557],[],[59],[1171],[43],[],[]]
private def rowTree209 : Cache := (R 4829216617 5 [1] (R 4723916167 6 [5] (R 4722253009 2 [] (R 4711716173 5 [2] (R 4706009947 1 [] (L 4699692733 6 []) (L 4706406409 2 [])) (R 4721658547 2 [] (L 4715772401 1 []) .nil)) (R 4723135903 9 [] (R 4723129897 7 [1] (L 4722785791 7 [5]) .nil) (R 4723774273 10 [] (L 4723755431 1 []) .nil))) (R 4825706803 2 [] (R 4730404817 3 [2] (R 4729538701 1 [] (L 4724097023 5 []) (L 4730212351 4 [])) (R 4808532307 3 [] (L 4730579281 6 [1]) .nil)) (R 4827971809 6 [3] (R 4827713503 9 [] (L 4827707971 5 [1]) .nil) (R 4829215231 5 [5] (L 4828062751 9 []) .nil)))) (R 4922253541 1 [] (R 4852766473 1 [] (R 4846971209 2 [] (R 4839268351 4 [] (L 4829216767 5 []) (L 4842977311 7 [5])) (R 4850923117 1 [] (L 4846979371 1 []) .nil)) (R 4858707949 2 [] (R 4853202337 9 [] (L 4853165917 6 []) .nil) (R 4875858487 10 [] (L 4867730401 8 []) .nil))) (R 5051179633 3 [] (R 4978274223 2 [] (R 4947294131 4 [] (L 4946852829 2 []) .nil) (R 5047943167 9 [5] (L 5025481567 9 [1]) .nil)) (R 5065047457 13 [] (R 5064499081 10 [] (L 5052104671 12 []) .nil) (R 5065136707 8 [] (L 5065052287 7 []) .nil)))))
private def wsTree209 : List (List Nat) := [[6101],[43],[431],[191],[],[],[63067],[],[],[601],[],[269,67],[],[],[],[],[],[],[],[],[],[],[37951],[787],[53],[47],[],[],[],[37],[],[],[43],[],[],[653],[],[8893,61,53],[197,59],[],[97607],[],[],[],[84551],[37,83,137],[9319,1949,47],[107,197,59119,397,71],[43],[2161,241]]
private def rowTree104 : Cache := R 4693251599 4 [] rowTree208 rowTree209
private def rowTree210 : Cache := (R 5163427081 2 [] (R 5087062417 9 [] (R 5069405281 2 [] (R 5068562329 8 [3] (R 5066679217 3 [] (L 5065660993 14 []) (L 5067943711 7 [])) (R 5068786633 3 [] (L 5068562431 10 [1]) .nil)) (R 5084770247 4 [] (R 5075581681 1 [] (L 5075210563 4 []) .nil) (R 5087040583 7 [] (L 5085390349 5 []) .nil))) (R 5099339743 11 [7,11] (R 5091258631 5 [3] (R 5090952703 5 [] (L 5087650723 10 []) (L 5090981953 8 [])) (R 5091844993 7 [3] (L 5091590143 12 []) .nil)) (R 5124808889 1 [] (R 5124805633 3 [] (L 5117771671 6 [1]) .nil) (R 5125439441 10 [2] (L 5125429711 11 [9]) .nil)))) (R 5204094967 11 [5] (R 5178306689 1 [] (R 5170411681 16 [] (R 5164278169 4 [] (L 5163437857 7 []) (L 5166025609 3 [1])) (R 5173730431 7 [7] (L 5173718887 3 [1]) .nil)) (R 5192933213 5 [2] (R 5192747551 6 [] (L 5192014161 2 []) .nil) (R 5193596927 5 [] (L 5192933223 2 []) .nil))) (R 5528581907 3 [] (R 5234481093 2 [] (R 5231345551 9 [] (L 5230702083 1 []) .nil) (R 5316719311 8 [] (L 5307710047 7 []) .nil)) (R 5579244557 8 [4] (R 5572051151 3 [] (L 5571411817 4 [1]) .nil) (R 5772060583 3 [] (L 5750950717 1 []) .nil)))))
private def wsTree210 : List (List Nat) := [[],[103,3259],[],[397099],[],[199],[1741,197,37],[],[15511,149,349],[],[3359],[43],[157,431],[131],[],[5701],[],[],[2411],[],[281,137,89],[],[],[389],[],[89,331,45263],[743],[],[38287,736639],[],[1049],[151],[3389],[],[1153],[757],[2617,315437],[79,16103],[],[],[],[101,37,2411],[],[197],[103,197],[71,233],[],[],[37],[]]
private def rowTree211 : Cache := (R 6116958943 7 [] (R 6045165521 3 [] (R 6002807113 4 [] (R 5957555767 5 [] (R 5956637251 1 [] (L 5880389853 2 []) (L 5957406943 2 [])) (R 5999458679 10 [] (L 5999096591 3 []) .nil)) (R 6011253673 5 [] (R 6004538641 11 [3] (L 6004538233 13 [11]) .nil) (R 6019913113 4 [3] (L 6012522611 5 []) .nil))) (R 6095567887 4 [1] (R 6088977407 4 [] (R 6060741373 7 [] (L 6060733507 1 []) (L 6088128667 9 [1])) (R 6092456983 7 [] (L 6091496707 4 []) .nil)) (R 6107507521 7 [1,7] (R 6105541003 3 [3] (L 6104032513 1 []) .nil) (R 6116724247 8 [] (L 6113436943 7 [7]) .nil)))) (R 6172480417 1 [] (R 6124919043 4 [2] (R 6121238583 1 [] (R 6117335137 1 [] (L 6116962351 5 [1]) (L 6121185139 10 [7])) (R 6124720663 6 [3] (L 6122198689 4 [1]) .nil)) (R 6136907263 11 [] (R 6135118921 3 [1] (L 6133370893 1 []) .nil) (R 6169625173 9 [] (L 6139461571 2 []) .nil))) (R 6249586561 11 [] (R 6181665139 6 [] (R 6174212083 4 [3] (L 6172776433 9 [7]) .nil) (R 6248823799 4 [] (L 6183426943 4 []) .nil)) (R 6250625929 15 [1,7] (R 6249863929 2 [] (L 6249586687 15 []) .nil) (R 6258932237 2 [2] (L 6258180143 4 []) .nil)))))
private def wsTree211 : List (List Nat) := [[],[17959],[],[],[],[],[],[],[],[],[173,3571],[],[],[859],[],[16883],[383],[1657],[167,433],[97],[113],[43],[],[],[366917],[373],[],[5839],[],[],[47,6359],[41,73,397],[],[],[],[],[],[25111],[33629],[41,89,192121],[2833,59],[],[],[],[],[17093,41,167,19541],[157],[47,373,71],[],[191]]
private def rowTree105 : Cache := R 5872360051 4 [1] rowTree210 rowTree211
private def rowTree52 : Cache := R 5065656163 16 [7] rowTree104 rowTree105
private def rowTree212 : Cache := (R 6421428901 9 [1] (R 6392106723 1 [] (R 6386858143 3 [] (R 6307454977 3 [1] (R 6298784017 11 [1,5] (L 6298778011 13 [13]) (L 6299826583 10 [])) (R 6358026211 7 [3,7] (L 6357646291 4 [1]) .nil)) (R 6391302429 1 [] (R 6391074847 5 [] (L 6386876413 5 []) .nil) (R 6391939457 8 [8] (L 6391330817 6 []) .nil))) (R 6417797167 9 [] (R 6416989261 5 [] (R 6408845897 1 [] (L 6407722817 5 []) (L 6416617891 4 [])) (R 6417760441 10 [5,7] (L 6417498301 10 [5,9]) .nil)) (R 6418333183 9 [] (R 6418315333 9 [] (L 6417809407 12 []) .nil) (R 6418589473 7 [] (L 6418333693 12 [7]) .nil)))) (R 6584392729 7 [5,7] (R 6441656321 3 [] (R 6441353221 16 [3,9] (R 6440345761 3 [] (L 6440329381 7 []) (L 6440609921 3 [])) (R 6441639871 8 [1] (L 6441383939 2 []) .nil)) (R 6574277407 7 [5] (R 6442450941 6 [5] (L 6442431487 4 [1]) .nil) (R 6580157413 1 [] (L 6574698463 10 [3]) .nil))) (R 6592428013 6 [] (R 6588021673 1 [] (R 6586245019 14 [11] (L 6584426521 6 []) (L 6587392501 1 [])) (R 6588189721 3 [] (L 6588184159 3 []) .nil)) (R 6637686289 6 [3] (R 6597946843 12 [] (L 6596391811 1 []) .nil) (R 6638515663 1 [] (L 6638352937 7 [5]) .nil)))))
private def wsTree212 : List (List Nat) := [[22721,81331],[],[],[],[],[37],[27737],[179,97],[],[],[73,4721],[],[251,43],[238879],[69427,41],[83,709],[],[37],[107,401],[1471],[227],[89],[127],[131,137],[43,83],[],[193],[],[41,431],[345577],[5003,28933,59],[761],[151],[],[6079],[109,1667,1627],[],[],[],[61],[],[83,13267],[1427],[],[151],[],[8893,71],[37],[397],[],[23957]]
private def rowTree213 : Cache := (R 7240852561 6 [] (R 6924741421 4 [] (R 6920634241 18 [7] (R 6911359327 7 [] (R 6648758233 1 [] (L 6647921293 1 []) (L 6652152673 8 [3])) (R 6912160153 5 [] (L 6911675521 5 []) .nil)) (R 6921843793 4 [] (R 6921565177 11 [] (L 6920634367 10 [5,9]) .nil) (R 6923940673 2 [] (L 6922252723 1 []) .nil))) (R 7078329343 6 [] (R 6979268491 19 [1,5] (R 6975114247 11 [] (L 6975072673 9 []) (L 6978463231 6 [5])) (R 7063047751 1 [] (L 7026970579 1 []) .nil)) (R 7113122927 3 [] (R 7081274377 7 [] (L 7081194187 2 []) .nil) (R 7185235089 1 [] (L 7113534929 1 []) .nil)))) (R 7431846577 4 [] (R 7371033391 4 [] (R 7255629761 1 [] (R 7242645841 8 [3] (L 7242645691 6 [5]) (L 7250684453 5 [4])) (R 7370270629 2 [] (L 7260779167 4 []) .nil)) (R 7429019089 3 [] (R 7404282481 4 [] (L 7382077057 6 [1]) .nil) (R 7430610793 6 [] (L 7429703887 1 []) .nil))) (R 7479861607 1 [] (R 7462607683 9 [3] (R 7461697933 1 [] (L 7440544957 2 []) .nil) (R 7479679267 1 [] (L 7478432671 1 []) .nil)) (R 7538296201 5 [] (R 7538279953 5 [] (L 7532179327 6 [5]) .nil) (R 7538939297 8 [8] (L 7538296327 11 [9]) .nil)))))
private def wsTree213 : List (List Nat) := [[293,79],[31139],[193,191,61,1425607,281,71,30113429],[59],[],[],[2411],[113],[647,27617],[],[101],[73],[],[],[],[3469,37,283,89],[41491],[28387],[569],[],[],[1049],[53],[],[],[],[191],[],[],[67],[],[673],[],[127],[1021],[503],[509],[],[],[65729],[397],[],[110339],[],[],[],[],[157],[159161,179],[1619]]
private def rowTree106 : Cache := R 6647356843 6 [] rowTree212 rowTree213
private def rowTree214 : Cache := (R 7770175087 2 [] (R 7608202753 5 [] (R 7597264417 5 [] (R 7595824781 1 [] (R 7588873001 5 [] (L 7542620581 7 [5]) (L 7593901621 1 [])) (R 7597213961 4 [] (L 7596950401 15 [11,15]) .nil)) (R 7598095409 6 [] (R 7597932541 8 [1,5] (L 7597914263 2 []) .nil) (R 7599008531 4 [] (L 7598841727 12 [5]) .nil))) (R 7613302099 5 [] (R 7610268599 5 [] (R 7609234849 1 [1] (L 7608203263 12 [3,11]) (L 7609992769 4 [])) (R 7612534081 4 [] (L 7612528843 3 []) .nil)) (R 7626542279 4 [] (R 7622958289 2 [] (L 7616683751 6 []) .nil) (R 7676657651 1 [] (L 7648106791 10 [5]) .nil)))) (R 8123295031 4 [] (R 7869783529 5 [] (R 7810171051 10 [] (R 7794026287 1 [] (L 7779324757 3 []) (L 7794117337 3 [])) (R 7869682801 6 [] (L 7841783053 1 []) .nil)) (R 8118620161 10 [] (R 7881714721 1 [] (L 7881309433 6 []) .nil) (R 8122778491 3 [1,3] (L 8122318909 5 [1]) .nil))) (R 8168935843 6 [] (R 8164181023 5 [] (R 8162491417 10 [5] (L 8123301889 17 []) .nil) (R 8167351711 7 [5] (L 8167345069 2 []) .nil)) (R 8170488121 6 [5] (R 8169964321 2 [] (L 8169495127 5 []) .nil) (R 8181517147 5 [] (L 8170488607 9 []) .nil)))))
private def wsTree214 : List (List Nat) := [[],[107],[113],[],[131],[23917,421,1193],[],[757],[61,401,139],[131],[1721,57737],[],[],[97],[37],[691],[],[1559],[24407],[47161],[],[523],[433],[43,223],[],[619,4001],[59],[59,67],[149,43],[],[],[],[],[],[37,5171],[53],[],[],[157],[9161],[53],[41],[62143,3137,3797,622529,193,151],[307,109],[],[59,1171],[],[37],[],[]]
private def rowTree215 : Cache := (R 9003477817 10 [] (R 8273887219 10 [5,7] (R 8187218911 7 [] (R 8185765891 4 [] (R 8183022721 2 [] (L 8182547209 11 []) (L 8183308741 1 [])) (R 8187218821 11 [] (L 8185988641 8 [5]) .nil)) (R 8204313919 9 [] (R 8197976803 12 [3] (L 8187265783 10 []) .nil) (R 8228470633 2 [] (L 8206872481 4 [1]) .nil))) (R 8588877823 14 [] (R 8522760703 12 [] (R 8522758417 12 [] (L 8274182143 7 []) (L 8522760577 17 [])) (R 8588861443 16 [] (L 8588345347 9 []) .nil)) (R 8982585471 1 [] (R 8971022681 5 [] (L 8936345729 4 []) .nil) (R 9001596397 5 [5] (L 9000119901 5 [1,5]) .nil)))) (R 9413237521 5 [] (R 9375891793 7 [] (R 9373755827 4 [4] (R 9327091321 6 [3] (L 9327091201 5 []) (L 9338524249 7 [1])) (R 9375890431 4 [] (L 9374883967 16 [5]) .nil)) (R 9398984513 3 [] (R 9398811703 1 [] (L 9375892543 9 []) .nil) (R 9412049929 6 [] (L 9400547657 6 []) .nil))) (R 9448128511 9 [] (R 9443981731 4 [] (R 9431355391 6 [] (L 9413238271 7 [3]) .nil) (R 9446650249 4 [] (L 9446259793 5 []) .nil)) (R 9459269867 1 [] (R 9448691303 10 [] (L 9448176027 3 [1]) .nil) (R 9461807489 5 [4] (L 9461158561 5 []) .nil)))))
private def wsTree215 : List (List Nat) := [[4861,53],[281,103,47],[101,89],[43],[231607],[9931,991,139],[37],[4133,9829,1901],[3301],[4271,1021807],[839999],[827],[],[313],[172348123],[],[41,2293],[],[61,514639],[151],[263],[41],[],[],[2633],[71],[103177],[73,6961],[],[47],[],[3299,1847],[8689],[],[],[],[43,47],[71],[288661],[227,601],[47,229717],[223,1414321],[1847,206383],[163],[103],[],[41],[23789],[],[127,1459]]
private def rowTree107 : Cache := R 8182546303 17 [] rowTree214 rowTree215
private def rowTree53 : Cache := R 7539475753 1 [] rowTree106 rowTree107
private def rowTree26 : Cache := R 6298021129 11 [5] rowTree52 rowTree53
private def rowTree216 : Cache := (R 9956548433 2 [] (R 9693942371 5 [] (R 9655415941 5 [] (R 9643118809 1 [1] (R 9582973849 3 [] (L 9582957847 1 []) (L 9582976873 1 [])) (R 9652847593 7 [] (L 9645277711 7 [5]) .nil)) (R 9658405903 1 [] (R 9657245317 1 [] (L 9656588369 5 []) .nil) (R 9676370329 2 [1] (L 9658433233 4 []) .nil))) (R 9717415879 4 [] (R 9704721373 12 [] (R 9700312351 4 [] (L 9700292929 2 []) (L 9700792351 10 [3,5])) (R 9706404067 1 [] (L 9705886753 8 []) .nil)) (R 9844507021 6 [] (R 9828324433 12 [] (L 9751512643 6 []) .nil) (R 9956529453 1 [] (L 9891201569 9 []) .nil)))) (R 10133361001 6 [] (R 10104132319 4 [] (R 10054251799 3 [] (R 10049922877 4 [] (L 9957782991 1 []) (L 10050963133 9 [7])) (R 10103689207 10 [1] (L 10095853567 11 [9]) .nil)) (R 10130030857 1 [1] (R 10129046467 10 [] (L 10124816521 6 []) .nil) (R 10130263753 9 [] (L 10130090083 5 []) .nil))) (R 10174129687 10 [] (R 10151529601 5 [] (R 10135879231 3 [3] (L 10135268701 5 []) (L 10137124861 11 [3])) (R 10157267341 3 [] (L 10153807633 3 []) .nil)) (R 10183750081 10 [7] (R 10183226401 15 [5,7] (L 10181944483 8 []) .nil) (R 10200469333 6 [] (L 10198679551 7 [3]) .nil)))))
private def wsTree216 : List (List Nat) := [[223],[],[3253,37],[],[],[983],[],[14969],[41161,37],[],[181],[],[],[],[50287],[701],[18911],[45181],[53],[],[1231],[314707,157],[67],[161221],[],[167],[103567],[],[157],[],[601],[],[331],[],[],[83299],[35803],[859],[],[947],[47,193],[2351],[2473,708647],[37],[101],[683],[13627],[47,37,193,163],[],[491],[131]]
private def rowTree217 : Cache := (R 10428913651 9 [7] (R 10334565049 6 [] (R 10316963863 4 [] (R 10244640431 1 [] (R 10235543341 8 [] (L 10231093633 11 [11]) (L 10235988061 1 [1])) (R 10250858813 3 [2] (L 10249588543 5 []) .nil)) (R 10328661913 3 [] (R 10327614403 2 [] (L 10326883969 2 []) .nil) (R 10333305373 5 [] (L 10332051091 2 [1]) .nil))) (R 10387193843 2 [2] (R 10385624153 4 [4] (R 10366631833 4 [] (L 10349220337 4 []) (L 10383632383 7 [])) (R 10387174031 1 [] (L 10385886251 2 []) .nil)) (R 10412127157 1 [1] (R 10408189951 4 [] (L 10408189927 8 []) .nil) (R 10414456831 5 [] (L 10413405823 8 []) .nil)))) (R 11981700361 2 [] (R 11164812907 2 [] (R 11144262991 3 [] (R 11057150987 1 [] (L 10468962803 2 []) (L 11144198749 14 [5])) (R 11161075711 5 [] (L 11144272651 11 []) .nil)) (R 11906408623 4 [] (R 11745452051 3 [] (L 11447494633 6 []) .nil) (R 11915257729 8 [] (L 11906674687 4 []) .nil))) (R 12000880711 5 [] (R 11999651921 8 [6] (R 11999642401 1 [] (L 11998339351 2 []) .nil) (R 12000405143 7 [2] (L 11999657983 10 []) .nil)) (R 12009076531 9 [5] (R 12008856091 3 [] (L 12002924641 6 [1]) .nil) (R 12017417983 3 [3] (L 12009076771 7 []) .nil)))))
private def wsTree217 : List (List Nat) := [[64853],[53,277],[179],[],[83],[40063,26083],[],[],[],[8093],[],[],[47],[],[],[],[857],[449],[5101],[],[2503],[],[89,6247],[47],[61,1747],[251],[],[],[],[],[],[4993,113,67],[173,2269],[844601,113],[],[],[],[139],[],[],[],[59],[139033],[97],[3931],[223],[257],[73],[],[14983,30307]]
private def rowTree108 : Cache := R 10229846383 12 [11] rowTree216 rowTree217
private def rowTree218 : Cache := (R 12496884709 4 [] (R 12215611417 1 [1] (R 12121482691 6 [1,3] (R 12072165781 5 [] (R 12025068017 10 [2] (L 12023986591 2 []) (L 12065748493 5 [])) (R 12119450089 5 [] (L 12117434533 2 []) .nil)) (R 12178436609 8 [] (R 12176257333 7 [3] (L 12176255383 2 []) .nil) (R 12215015041 5 [5] (L 12213624457 2 [1]) .nil))) (R 12273828617 1 [] (R 12233924701 4 [] (R 12226374463 9 [3] (L 12223839769 5 [1]) (L 12233900323 5 [])) (R 12268291993 7 [] (L 12245482849 2 []) .nil)) (R 12338766529 13 [] (R 12278922751 13 [9] (L 12276924721 11 []) .nil) (R 12363330271 7 [] (L 12341510143 8 []) .nil)))) (R 12599687167 19 [] (R 12596036251 10 [] (R 12516354317 1 [] (R 12501251731 14 [] (L 12499172863 11 [7]) (L 12501251857 7 [5])) (R 12516372223 8 [] (L 12516372097 3 [1]) .nil)) (R 12598139143 13 [] (R 12598133143 5 [] (L 12597568033 14 [7]) .nil) (R 12599664433 12 [] (L 12599593087 7 []) .nil))) (R 12782629121 3 [] (R 12717621247 14 [1] (R 12717604831 10 [] (L 12614156287 4 []) .nil) (R 12782157697 6 [] (L 12735340417 2 []) .nil)) (R 12833454301 3 [] (R 12817695041 10 [] (L 12784238589 5 []) .nil) (R 12834316927 10 [9] (L 12834039727 5 []) .nil)))))
private def wsTree218 : List (List Nat) := [[58733],[],[],[937],[37,97],[],[],[89,71],[],[],[],[],[131],[],[],[463,26951],[],[],[],[],[],[3163,156041,71,223],[929],[179,171271,139],[37,79],[],[37,394039,43],[181],[],[13807,41],[81817],[],[227],[],[],[],[],[331613,23743],[61],[359],[37],[491,853],[101],[293],[],[],[1181],[839,179,373],[1213,163],[359]]
private def rowTree219 : Cache := (R 13847887849 9 [] (R 13174485193 1 [] (R 12881223937 4 [] (R 12842857801 5 [] (R 12838663531 5 [] (L 12835582093 2 []) (L 12838666591 7 [])) (R 12880634191 10 [] (L 12851118337 5 []) .nil)) (R 12883279741 8 [3] (R 12882804607 5 [5] (L 12882255877 4 []) .nil) (R 12884877307 6 [] (L 12884862973 4 []) .nil))) (R 13821676801 8 [1,3] (R 13296335233 7 [7] (R 13194283957 1 [1] (L 13176379339 3 []) (L 13275135817 5 [])) (R 13807621609 6 [5] (L 13304099713 1 []) .nil)) (R 13839579001 4 [] (R 13839570937 3 [] (L 13823337859 5 []) .nil) (R 13844846809 3 [] (L 13843103947 5 []) .nil)))) (R 14231557657 9 [1] (R 14156438599 1 [] (R 13958533459 4 [3] (R 13948552063 13 [] (L 13849591681 16 []) (L 13956919807 4 [])) (R 14043248393 7 [] (L 13958536981 10 []) .nil)) (R 14195536429 1 [] (R 14163782011 2 [] (L 14156754943 4 []) .nil) (R 14227069811 4 [] (L 14217399541 3 []) .nil))) (R 14764154113 9 [] (R 14482474597 2 [1] (R 14342110127 3 [] (L 14234223181 3 []) .nil) (R 14745118441 1 [] (L 14742917863 4 []) .nil)) (R 14881649621 3 [] (R 14858032171 10 [3,5] (L 14818355329 3 []) .nil) (R 14954673521 4 [] (L 14922484903 3 []) .nil)))))
private def wsTree219 : List (List Nat) := [[173,167,158993,146203,37],[],[20399],[167],[101,233],[],[113,1993,857],[101,500009,223],[],[617],[41],[569],[10667,239],[1567],[49921],[],[],[101],[37,257],[146647,193],[],[],[],[114769],[89,1117],[37,47],[],[],[173],[149,131],[1987,3181,929,137],[],[36847,59],[15217,47,109],[],[67],[131],[173],[],[37517],[],[],[128437,97],[],[179],[],[883,157],[],[],[]]
private def rowTree109 : Cache := R 12835070047 11 [] rowTree218 rowTree219
private def rowTree54 : Cache := R 12021358207 8 [] rowTree108 rowTree109
private def rowTree220 : Cache := (R 15683665633 2 [] (R 15224069563 7 [7] (R 15194440207 6 [] (R 15076540483 5 [] (R 14956901383 23 [] (L 14956885003 4 []) (L 14959526443 4 [])) (R 15147515281 3 [] (L 15076724101 4 []) .nil)) (R 15197683561 4 [] (R 15195865081 8 [] (L 15195843833 4 []) .nil) (R 15217668001 5 [] (L 15204070723 11 [3]) .nil))) (R 15373165573 2 [] (R 15234462013 4 [] (R 15225190481 10 [] (L 15225048677 9 []) (L 15226665809 3 [])) (R 15243426229 4 [1] (L 15234837001 5 []) .nil)) (R 15619257949 4 [1] (R 15588051967 1 [] (L 15562970077 3 []) .nil) (R 15681039607 4 [] (L 15659546401 1 []) .nil)))) (R 16337956993 1 [] (R 16302203263 5 [] (R 16211303239 2 [] (R 15739758241 2 [] (L 15685517443 2 []) (L 16210324831 1 [])) (R 16246603651 12 [11] (L 16244637817 4 [1]) .nil)) (R 16333117321 2 [1] (R 16332622513 3 [] (L 16323293227 2 []) .nil) (R 16337949601 5 [] (L 16334808961 1 []) .nil))) (R 16366174207 11 [1] (R 16340961631 6 [] (R 16339913059 4 [] (L 16338015769 5 []) .nil) (R 16366108543 9 [] (L 16365078811 6 []) .nil)) (R 16374529663 12 [] (R 16372540543 5 [] (L 16366616659 5 [1]) .nil) (R 16386454873 3 [] (L 16374560767 9 [9]) .nil)))))
private def wsTree220 : List (List Nat) := [[],[199],[17321],[],[103],[],[],[241,67],[59],[113],[137,3209],[61169],[71,89],[13159],[],[],[2143,279551],[1471,607,61],[],[],[37],[],[],[],[],[],[],[1721],[],[],[],[6619],[1583,1087,80447],[],[],[79],[],[443],[],[73,337],[],[173],[59,67,401],[],[67,347],[15641],[],[1319],[109],[2389,151]]
private def rowTree221 : Cache := (R 18885675811 8 [] (R 17042530303 4 [] (R 16454932513 5 [] (R 16418494849 3 [] (R 16396536001 10 [] (L 16395901153 6 []) (L 16400224579 6 [])) (R 16453530913 9 [] (L 16418494963 4 []) .nil)) (R 16466837353 4 [] (R 16463429503 7 [] (L 16461357133 5 []) .nil) (R 16548626419 3 [] (L 16535653021 1 [1]) .nil))) (R 18135496391 5 [] (R 17870902393 3 [] (R 17176674313 11 [11] (L 17043546271 12 []) (L 17779753021 11 [9])) (R 18098435659 3 [] (L 17956352923 3 [3]) .nil)) (R 18773027263 4 [] (R 18748760061 2 [] (L 18677048497 9 []) .nil) (R 18825649663 11 [7] (L 18801095123 5 []) .nil)))) (R 19350446821 8 [3,5] (R 19161374047 5 [] (R 18896352051 3 [] (R 18890996021 7 [6] (L 18887945449 9 []) (L 18895102823 3 [])) (R 19148961829 2 [] (L 18918148661 2 []) .nil)) (R 19270941127 4 [] (R 19260157507 1 [] (L 19165946809 2 []) .nil) (R 19323870847 3 [] (L 19316827963 3 []) .nil))) (R 19473504349 1 [] (R 19412811169 2 [] (R 19412774749 4 [] (L 19409256577 1 []) .nil) (R 19431273247 7 [] (L 19431273229 7 []) .nil)) (R 19502812543 8 [] (R 19501431157 4 [] (L 19499444177 3 []) .nil) (R 19656490151 1 [] (L 19651990381 8 []) .nil)))))
private def wsTree221 : List (List Nat) := [[110849],[],[],[173],[113,251,37,108917],[599],[],[743],[67],[],[251],[47],[],[],[23291],[],[],[41,67,877,5939,43],[131,5107],[523],[],[131],[58067,41],[37,1289],[],[],[193],[68791],[173,22027],[],[59,181,173],[],[],[15541],[],[163],[97],[],[283],[],[47],[20369],[],[43],[1033,653],[131],[],[67],[],[107,21617,443]]
private def rowTree110 : Cache := R 16388555647 9 [] rowTree220 rowTree221
private def rowTree222 : Cache := (R 20363810209 7 [] (R 20258083273 7 [] (R 20106068119 2 [] (R 19761391303 4 [] (R 19688961601 5 [1] (L 19658408971 4 [3]) (L 19689989953 1 [])) (R 19913058867 4 [] (L 19840577521 11 [3,7,9]) .nil)) (R 20191705087 13 [] (R 20191618621 6 [] (L 20108484421 3 []) .nil) (R 20207378413 18 [7] (L 20204911711 4 []) .nil))) (R 20279698333 9 [3,7] (R 20262523201 9 [] (R 20260053523 10 [3] (L 20258824987 2 []) (L 20262396961 7 [])) (R 20276086783 6 [] (L 20262528031 12 []) .nil)) (R 20341432163 1 [] (R 20304465911 1 [] (L 20300907673 2 []) .nil) (R 20362631383 11 [] (L 20350722979 11 [3]) .nil)))) (R 20682636929 3 [] (R 20474494963 4 [3] (R 20367379369 2 [] (R 20366205193 10 [7] (L 20363986081 8 []) (L 20366433379 10 [])) (R 20400933517 2 [] (L 20367540223 7 []) .nil)) (R 20640272953 1 [] (R 20501757763 10 [] (L 20501699249 3 []) .nil) (R 20657326303 6 [] (L 20657310847 4 [1]) .nil))) (R 20767276927 5 [] (R 20744872321 1 [] (R 20729643553 5 [] (L 20699706373 2 []) .nil) (R 20763058297 5 [] (L 20761795009 14 []) .nil)) (R 21238177277 3 [] (R 21230860333 12 [] (L 20844492673 4 []) .nil) (R 22114186043 2 [] (L 21271181797 3 [1]) .nil)))))
private def wsTree222 : List (List Nat) := [[28559,11971],[89],[],[4567],[47351],[],[],[41947],[],[349,43,1341581],[],[69997],[79,4691],[97],[],[59,41],[379],[47],[7607,449,43],[],[2557,1871],[],[],[],[97,79],[14561,239,2459,223],[],[],[],[83903],[175211,109],[49459351,107],[19259],[173],[],[28729],[],[59],[],[],[168937],[],[],[],[499,103,67],[],[443],[],[67],[]]
private def rowTree223 : Cache := (R 24242965381 7 [] (R 24014159383 8 [] (R 23964950041 1 [] (R 22322151377 4 [] (R 22289245171 5 [] (L 22286920697 4 []) (L 22315662601 4 [])) (R 23486401523 2 [] (L 22999965871 3 []) .nil)) (R 24001851529 4 [] (R 23989449577 2 [] (L 23968935649 4 []) .nil) (R 24013758961 1 [] (L 24005849281 5 []) .nil))) (R 24050008063 5 [] (R 24018156817 2 [] (R 24015088231 3 [] (L 24014963551 7 [7]) (L 24018111757 10 [1])) (R 24034835863 4 [] (L 24034816543 3 [3]) .nil)) (R 24163542523 3 [] (R 24072007807 4 [] (L 24050135987 2 []) .nil) (R 24242965321 5 [5] (L 24242934211 4 [1]) .nil)))) (R 24457361407 7 [] (R 24433868483 9 [6] (R 24320015897 8 [] (R 24262751449 2 [] (L 24257637199 3 []) (L 24272223121 3 [])) (R 24430030087 5 [5] (L 24337485877 3 []) .nil)) (R 24454346353 3 [] (R 24447679537 4 [] (L 24447679051 4 [3]) .nil) (R 24457359457 5 [] (L 24457355287 3 [1]) .nil))) (R 24677523613 2 [] (R 24536556643 2 [] (R 24500037761 1 [] (L 24498897001 4 []) .nil) (R 24556029601 10 [] (L 24547641627 2 []) .nil)) (R 25002186463 4 [] (R 24692777779 3 [3] (L 24678798601 8 []) .nil) (R 25002504097 13 [] (L 25002316783 5 []) .nil)))))
private def wsTree223 : List (List Nat) := [[79,283],[17623],[],[],[],[45569,47],[59],[],[],[983],[71],[463],[],[7901],[3779],[],[],[7703],[37],[613],[],[],[640477],[271],[8431],[191],[],[2311,151,47],[41,653],[2663],[4177,2801],[76717,839],[61],[41],[],[],[7331],[71],[],[],[],[],[],[3947,57527,461],[41],[2683],[],[67,659],[2861],[]]
private def rowTree111 : Cache := R 22146231171 3 [1] rowTree222 rowTree223
private def rowTree55 : Cache := R 19656657817 2 [1] rowTree110 rowTree111
private def rowTree27 : Cache := R 14956622881 9 [] rowTree54 rowTree55
private def rowTree13 : Cache := R 9563274751 4 [1] rowTree26 rowTree27
private def rowTree6 : Cache := R 3903477211 1 [] rowTree12 rowTree13
private def rowTree224 : Cache := (R 25764487183 11 [] (R 25560154747 1 [] (R 25432129417 6 [] (R 25229852407 6 [] (R 25194985897 8 [] (L 25194763537 6 []) (L 25199179417 10 [1])) (R 25232739929 5 [] (L 25229852671 7 [1]) .nil)) (R 25470664831 10 [7] (R 25469640577 7 [5] (L 25435242493 8 []) .nil) (R 25547304661 3 [] (L 25547179681 1 [1]) .nil))) (R 25677455623 5 [] (R 25667031007 3 [] (R 25567904129 8 [] (L 25564685507 17 [6,8]) (L 25666520707 4 [1])) (R 25668067213 4 [] (L 25667055487 7 [1]) .nil)) (R 25685867173 1 [] (R 25685392351 6 [] (L 25685344417 2 []) .nil) (R 25761391237 11 [] (L 25685917687 7 []) .nil)))) (R 27610224643 7 [] (R 26549227273 9 [] (R 26339110663 3 [] (R 26302529413 9 [] (L 25765406753 2 []) (L 26320829641 1 [])) (R 26352811207 4 [] (L 26344980457 5 []) .nil)) (R 26594926579 17 [11] (R 26592668803 5 [] (L 26550888961 2 []) .nil) (R 26595032983 12 [] (L 26594926591 7 []) .nil))) (R 27689667211 12 [] (R 27648641023 5 [] (R 27643340419 4 [] (L 27610240201 5 []) (L 27648509953 6 [])) (R 27689169331 8 [7] (L 27682326271 8 [3]) .nil)) (R 27900455329 9 [] (R 27897096193 12 [7] (L 27699129133 2 []) .nil) (R 27917207539 6 [] (L 27913852927 16 [1]) .nil)))))
private def wsTree224 : List (List Nat) := [[],[],[],[89],[179],[4271],[1013,37],[103],[1447],[617,443,7741],[6247],[89527],[3677],[],[],[],[47],[],[],[107],[439],[],[229,221623],[67],[131],[367],[],[149],[179],[167,47],[],[],[],[139,5407],[43,83,51539,13343303,43],[],[83773],[11699],[109],[599,719,7433],[725303],[79],[],[],[],[2843,647],[47],[47],[],[173],[5003,101]]
private def rowTree225 : Cache := (R 30533400241 4 [] (R 29914739117 2 [] (R 29727386761 6 [3] (R 29617224991 4 [] (R 28307649817 3 [] (L 27917287411 8 []) (L 29043116653 2 [])) (R 29723649511 7 [3,5] (L 29716100383 4 []) .nil)) (R 29870071201 9 [1] (R 29760588047 1 [] (L 29727386911 4 [1]) .nil) (R 29913284561 6 [] (L 29875038889 3 []) .nil))) (R 30390420211 5 [] (R 30312377701 3 [] (R 30260761081 8 [] (L 30095151367 5 []) (L 30295018321 4 [])) (R 30386607571 1 [] (L 30383478413 3 [2]) .nil)) (R 30446648131 4 [] (R 30432869281 12 [3,9] (L 30426765847 5 [1]) .nil) (R 30512381341 11 [] (L 30486852457 3 []) .nil)))) (R 32649773791 1 [1] (R 31482736933 5 [] (R 31238515837 3 [] (R 30689871053 8 [6] (L 30689826847 9 [1]) (L 31224679999 2 [])) (R 31380137983 3 [] (L 31325430271 5 [1]) .nil)) (R 32426626663 6 [] (R 32424591361 6 [] (L 32422544629 1 []) .nil) (R 32493268897 5 [] (L 32476626817 4 []) .nil))) (R 32733233317 5 [] (R 32681766937 1 [] (R 32679903103 11 [7] (L 32649983329 2 []) .nil) (R 32732348413 18 [] (L 32726209051 7 [3]) .nil)) (R 32748867967 4 [] (R 32747983363 9 [] (L 32744048257 2 []) .nil) (R 32749121311 18 [] (L 32748875227 3 []) .nil)))))
private def wsTree225 : List (List Nat) := [[458897],[181],[],[],[42331],[67,37,47],[],[109],[],[43,127,37,45137],[],[211],[37],[433],[139,181],[37],[61],[40961],[],[983],[],[1201],[179,53,5370637],[],[12457,212909],[],[],[],[],[157],[271],[1579],[],[],[105761],[277],[],[967],[377633],[],[],[9171731],[179],[251,179],[61],[],[],[],[47,3251,131023,37,1069],[788531]]
private def rowTree112 : Cache := R 27917234143 8 [] rowTree224 rowTree225
private def rowTree226 : Cache := (R 38304094207 7 [5] (R 35954629429 4 [] (R 33077362081 1 [1] (R 32817236761 4 [] (R 32791911937 8 [1,5] (L 32774836351 4 []) (L 32791912063 6 [])) (R 33071304379 1 [] (L 32926796461 3 []) .nil)) (R 34355273761 11 [] (R 34355150881 9 [] (L 34226380571 3 []) .nil) (R 35934936077 2 [2] (L 35719225869 1 []) .nil))) (R 37648073569 9 [1] (R 37496751223 6 [] (R 37480613761 6 [] (L 37358059967 1 []) (L 37487044787 6 [])) (R 37602191201 7 [] (L 37497520001 1 []) .nil)) (R 37798648193 1 [] (R 37794575981 12 [] (L 37725420017 4 []) .nil) (R 37842950191 1 [] (L 37842627971 4 []) .nil)))) (R 40383236029 8 [] (R 38823624703 4 [] (R 38625444061 1 [] (R 38605546657 2 [] (L 38601945667 3 [1]) (L 38623774471 4 [])) (R 38823624643 9 [] (L 38625733921 2 []) .nil)) (R 39318853843 3 [] (R 38869552537 5 [] (L 38825545249 3 []) .nil) (R 39681266089 3 [1] (L 39377923201 5 [1]) .nil))) (R 40520852131 6 [] (R 40499289289 4 [] (R 40409436961 1 [1] (L 40409436481 8 []) .nil) (R 40520001601 5 [] (L 40517633593 2 []) .nil)) (R 40541025661 3 [1] (R 40528651231 7 [3,7] (L 40520861791 3 []) .nil) (R 40548498631 7 [5] (L 40543543681 3 []) .nil)))))
private def wsTree226 : List (List Nat) := [[211],[47,103],[],[73],[],[7901],[],[271],[],[347,43],[151,211,281],[1134479],[],[89],[167,41],[],[36713,719],[],[3319],[],[],[],[4651,1723],[409],[],[47],[1571,191,37],[1459],[],[701],[],[37],[181],[503],[88037],[631],[],[],[113],[107,4457],[317],[],[101,269],[43],[],[1931],[673,89],[10937],[1931],[]]
private def rowTree227 : Cache := (R 44228603821 4 [3] (R 40936942111 4 [] (R 40727593513 4 [] (R 40683175889 4 [] (R 40597901023 3 [] (L 40555248913 2 []) (L 40682864279 1 [])) (R 40701204571 9 [1] (L 40694072131 4 []) .nil)) (R 40802072557 9 [1] (R 40735002751 8 [] (L 40727952739 8 [5]) .nil) (R 40924380433 8 [] (L 40802189293 9 []) .nil))) (R 41328213889 1 [] (R 41003202461 1 [] (R 40948982047 3 [] (L 40942096117 3 []) (L 40978726783 7 [])) (R 41314652671 4 [] (L 41003435239 1 []) .nil)) (R 41651653969 7 [3,7] (R 41548774591 4 [1] (L 41523285889 12 []) .nil) (R 41843952001 4 [3] (L 41657745389 2 []) .nil)))) (R 47995783877 2 [] (R 44637374251 6 [] (R 44292611201 2 [] (R 44230815907 1 [] (L 44230225357 2 [1]) (L 44292462339 2 [])) (R 44633668111 3 [] (L 44563564393 2 []) .nil)) (R 47633467471 3 [] (R 46243901761 3 [] (L 44644302847 4 []) .nil) (R 47937870811 3 [] (L 47896084751 2 []) .nil))) (R 48030443137 3 [] (R 48008534143 5 [3] (R 48008533393 10 [] (L 48001620571 6 []) .nil) (R 48030405517 7 [] (L 48027953317 1 []) .nil)) (R 48036177703 7 [] (R 48035699227 9 [] (L 48030451327 8 [1,5]) .nil) (R 48036309127 8 [1] (L 48036218257 3 []) .nil)))))
private def wsTree227 : List (List Nat) := [[],[613,4903],[],[347],[],[],[],[354911,283,67961],[71],[107],[137,1489],[89,61],[127],[],[],[],[],[],[101],[6011],[],[20101],[157],[67],[],[],[],[53,16787],[],[],[],[2357],[],[],[131],[2029],[],[227],[397],[],[],[53],[37,739],[89],[],[2801],[4937,79],[],[],[]]
private def rowTree113 : Cache := R 40554600253 9 [] rowTree226 rowTree227
private def rowTree56 : Cache := R 32771320789 1 [] rowTree112 rowTree113
private def rowTree228 : Cache := (R 50864209687 4 [] (R 49115691103 7 [3] (R 48515273647 9 [1] (R 48269943649 4 [] (R 48100269247 7 [] (L 48085432831 5 []) (L 48100271927 3 [])) (R 48485868421 3 [] (L 48450866179 2 []) .nil)) (R 49005607423 13 [] (R 48980457367 1 [] (L 48935671747 5 []) .nil) (R 49066967017 3 [] (L 49016853401 2 [2]) .nil))) (R 50392596481 7 [1] (R 49379920993 5 [] (R 49355496833 7 [2] (L 49355027803 6 [3]) (L 49365663943 2 [])) (R 49995859633 5 [] (L 49383538339 9 []) .nil)) (R 50456625151 5 [] (R 50398371601 2 [] (L 50398358833 8 []) .nil) (R 50465467121 2 [] (L 50459705341 5 []) .nil)))) (R 51362427397 1 [] (R 51334110973 9 [] (R 51135759491 4 [] (R 50870096881 3 [] (L 50864250643 10 [3]) (L 51130254881 1 [])) (R 51334037533 13 [] (L 51333041413 3 []) .nil)) (R 51342344191 7 [5] (R 51342071311 6 [] (L 51341952481 4 []) .nil) (R 51354957163 10 [] (L 51342474751 5 [5]) .nil))) (R 52605058003 2 [] (R 51404767489 2 [1] (R 51371429677 4 [] (L 51370639843 2 []) (L 51371835391 10 [1])) (R 52597587703 10 [] (L 51539607551 3 []) .nil)) (R 52691743231 5 [] (R 52689987457 1 [] (L 52675411681 3 []) .nil) (R 52770942463 5 [] (L 52705473169 3 []) .nil)))))
private def wsTree228 : List (List Nat) := [[],[198461],[],[],[1627],[],[827],[],[241],[26602759,929],[],[379],[53],[],[3944597],[],[],[],[],[],[71,667503673],[54181,8807],[],[127],[],[41,367],[],[1103,61],[],[83],[],[],[31657,8147],[191],[827],[193],[],[73],[81049],[],[],[],[],[1009,69941],[189593],[],[79],[43],[121171],[],[2137,41183]]
private def rowTree229 : Cache := (R 55800860767 9 [5] (R 55364650879 4 [] (R 55287578623 5 [] (R 53185345921 5 [1] (R 53108276761 5 [] (L 53106603091 4 []) (L 53154679561 6 [])) (R 55230172873 11 [7] (L 53217221383 6 []) .nil)) (R 55297281121 2 [] (R 55293074593 1 [] (L 55290480673 2 []) .nil) (R 55358308321 10 [] (L 55358105311 1 []) .nil))) (R 55397931241 5 [1] (R 55379492863 8 [] (R 55371684223 6 [] (L 55371631411 4 []) (L 55378285849 5 [1])) (R 55391551891 4 [3] (L 55381481083 2 []) .nil)) (R 55790801281 7 [] (R 55398367219 7 [3] (L 55398208609 3 [1]) .nil) (R 55800579721 7 [] (L 55794155551 7 []) .nil)))) (R 59829649361 1 [] (R 59690933059 4 [] (R 59273423137 2 [] (R 56936526541 1 [] (L 56646677953 3 []) (L 57929171873 2 [])) (R 59514137327 4 [] (L 59436317251 3 []) .nil)) (R 59700861463 6 [] (R 59700860251 4 [] (L 59693575273 3 []) .nil) (R 59822260397 1 [] (L 59740142401 4 [1]) .nil))) (R 60398229343 2 [] (R 60309463327 3 [1] (R 60306896911 6 [] (L 60306220201 8 []) .nil) (R 60390113281 1 [1] (L 60317302657 1 []) .nil)) (R 60766436161 7 [] (R 60715083841 3 [3] (L 60710983961 1 []) .nil) (R 60773804353 8 [] (L 60773464751 1 []) .nil)))))
private def wsTree229 : List (List Nat) := [[],[41],[],[],[83],[1553],[43,337],[],[],[306167],[],[],[127,137],[41],[],[227],[],[331],[157],[],[],[1169081],[193373],[],[16061,163],[227,41,885061],[],[79],[73],[109],[367],[1543],[479,1471],[5323,181],[79],[],[],[],[],[],[],[103],[359],[],[11437],[],[8753],[],[167],[]]
private def rowTree114 : Cache := R 53104842739 3 [3] rowTree228 rowTree229
private def rowTree230 : Cache := (R 65490255871 6 [] (R 62960409121 2 [1] (R 60932220739 5 [3] (R 60865626103 7 [] (R 60792111103 6 [] (L 60783460351 5 []) (L 60865230313 8 [])) (R 60903673903 1 [] (L 60893295049 9 [5]) .nil)) (R 60974170093 3 [] (R 60963005407 4 [] (L 60932220751 3 []) .nil) (R 62468531527 2 [] (L 61379653693 10 [7]) .nil))) (R 65359324993 3 [] (R 65316473371 1 [] (R 64945077247 2 [] (L 64845089131 1 []) (L 64986537667 8 [])) (R 65332469791 4 [] (L 65316970273 4 []) .nil)) (R 65459872033 7 [] (R 65452709887 4 [] (L 65452693507 2 [1]) .nil) (R 65490247681 3 [] (L 65459987497 3 []) .nil)))) (R 68182084489 7 [] (R 65806109023 13 [] (R 65554644889 4 [] (R 65497733923 3 [3] (L 65497620481 3 []) (L 65504017219 1 [])) (R 65677360723 7 [] (L 65583814423 11 [7]) .nil)) (R 66100230979 7 [1] (R 65853592909 9 [] (L 65853292543 5 []) .nil) (R 66151319551 4 [] (L 66151300129 11 []) .nil))) (R 72046468301 3 [] (R 68718821377 8 [] (R 68710170691 5 [] (L 68706353251 2 []) .nil) (R 71736020497 4 [] (L 68718952447 16 []) .nil)) (R 74716119743 5 [2] (R 74616859921 4 [] (L 74616571537 2 []) .nil) (R 75203690173 3 [] (L 74992169167 2 [1]) .nil)))))
private def wsTree230 : List (List Nat) := [[277],[],[3559,107],[],[97],[257],[109],[],[61,101,925997,475597],[],[],[],[],[],[41],[],[],[],[61],[],[1511],[449],[20051],[],[4409,47],[59],[569,180751,39503],[],[79,7793],[],[],[],[15173],[],[67,259627],[12539,37,79],[37],[],[8087,1847,103,4241],[],[89],[6337],[],[41],[26627,53],[],[89,1399],[],[],[]]
private def rowTree231 : Cache := (R 79045562369 2 [] (R 77243472451 2 [] (R 76608188287 2 [] (R 75589169983 6 [] (R 75339504133 3 [] (L 75308981521 1 []) (L 75589038913 7 [])) (R 75689268449 4 [] (L 75683301329 2 []) .nil)) (R 76936612573 4 [] (R 76663814833 1 [] (L 76663799809 5 []) .nil) (R 77241752701 7 [7] (L 77227884091 2 []) .nil))) (R 77637770923 3 [] (R 77542411459 9 [] (R 77403004093 5 [] (L 77272224829 4 []) (L 77404253497 4 [])) (R 77637271333 1 [] (L 77606338807 9 [9]) .nil)) (R 77739327469 2 [] (R 77651247043 1 [] (L 77646594313 1 []) .nil) (R 78755846401 4 [] (L 77992962827 6 [6]) .nil)))) (R 81066887857 3 [] (R 80829513601 10 [] (R 80756969311 4 [] (R 80416908127 6 [] (L 79646183941 1 []) (L 80756961121 1 [])) (R 80767090561 7 [3] (L 80766936637 8 [1]) .nil)) (R 81039848611 5 [] (R 80983748941 8 [5] (L 80833520959 1 []) .nil) (R 81050571073 11 [] (L 81050051617 4 []) .nil))) (R 81216940681 3 [1] (R 81096998887 9 [] (R 81096932863 5 [] (L 81096380191 3 []) .nil) (R 81110267269 1 [] (L 81096998911 3 []) .nil)) (R 81402429763 8 [] (R 81402409141 7 [3] (L 81230460313 1 []) .nil) (R 81465286921 7 [] (L 81455031643 3 []) .nil)))))
private def wsTree231 : List (List Nat) := [[],[53],[],[207463],[],[],[53,37],[],[],[],[],[151],[1753,439],[],[],[73,71],[43],[733757],[],[],[],[],[],[],[342553],[27397],[],[2371,61],[],[97],[71537],[],[4519,8933],[],[207469],[],[367],[337,251],[47807],[],[433],[109],[],[],[130811,37],[],[53],[],[1392851],[]]
private def rowTree115 : Cache := R 75302592649 1 [] rowTree230 rowTree231
private def rowTree57 : Cache := R 60775213663 9 [] rowTree114 rowTree115
private def rowTree28 : Cache := R 48069613663 2 [] rowTree56 rowTree57
private def rowTree232 : Cache := (R 89153016229 6 [] (R 82520647123 7 [] (R 81884114143 3 [] (R 81838769401 1 [] (R 81604145113 9 [] (L 81589436407 6 []) (L 81835137409 3 [])) (R 81848747401 6 [] (L 81838770313 1 []) .nil)) (R 81897979153 2 [] (R 81887903737 1 [] (L 81884192221 3 []) .nil) (R 82006870457 2 [] (L 81996924881 2 []) .nil))) (R 83265517567 6 [] (R 82676546053 5 [3] (R 82628693473 5 [] (L 82615007617 1 []) (L 82629085081 3 [])) (R 83095322623 5 [] (L 83094688657 4 []) .nil)) (R 83751862233 2 [] (R 83724281953 2 [] (L 83377952863 2 []) .nil) (R 88590847409 3 [] (L 88457497523 1 []) .nil)))) (R 96072630211 2 [] (R 96007428193 3 [] (R 95309386597 2 [] (R 89451330571 8 [] (L 89267912911 4 [1]) (L 89451332881 3 [])) (R 95986714657 3 [] (L 95792000569 2 []) .nil)) (R 96059762587 6 [] (R 96056621467 3 [] (L 96017244937 2 []) .nil) (R 96072435763 4 [] (L 96071306833 6 []) .nil))) (R 97267819307 2 [] (R 96539890171 1 [] (R 96138725143 3 [] (L 96072630271 5 [3]) (L 96200362481 1 [])) (R 97030547293 5 [] (L 96567949321 1 []) .nil)) (R 97735659583 6 [] (R 97718575393 4 [] (L 97410058663 7 []) .nil) (R 97870924933 5 [] (L 97810995703 10 [7]) .nil)))))
private def wsTree232 : List (List Nat) := [[701,331],[],[],[],[660277],[],[15121],[1439947,41],[],[],[],[],[43],[],[20809],[],[],[47],[1187],[223],[59],[],[],[],[],[],[101],[933349],[3461],[12143,1451],[61],[11969],[11047],[88327],[241,61],[37],[97],[],[],[41],[],[139],[],[],[],[],[1429],[1847],[],[67],[]]
private def rowTree233 : Cache := (R 101882464129 3 [3] (R 100009747021 3 [3] (R 98710130569 2 [] (R 98014136707 3 [] (R 97960914127 2 [] (L 97917116261 1 []) (L 98006210861 2 [])) (R 98161904641 7 [1] (L 98015405569 1 []) .nil)) (R 99996728413 5 [] (R 99992624119 6 [1] (L 98725576513 5 []) .nil) (R 100009318111 3 [] (L 99997729519 1 []) .nil))) (R 100930830337 2 [1] (R 100797496831 14 [] (R 100784824831 7 [5] (L 100780538281 8 [5]) (L 100785192961 5 [])) (R 100913249791 12 [3] (L 100912480397 3 []) .nil)) (R 100931731409 5 [] (R 100931600383 9 [3] (L 100931442641 2 []) .nil) (R 101878562689 6 [] (L 101740062691 2 []) .nil)))) (R 102728884963 1 [] (R 102668213761 9 [5] (R 102273189377 1 [] (R 102189821653 1 [] (L 101882659327 6 []) (L 102260314691 3 [])) (R 102541560137 2 [] (L 102529240063 5 []) .nil)) (R 102692424577 7 [] (R 102680748031 8 [] (L 102671761921 1 []) .nil) (R 102693339103 6 [] (L 102693137143 1 []) .nil))) (R 103057432741 3 [] (R 102743670751 6 [] (R 102742885381 2 [] (L 102730016707 5 []) .nil) (R 103057326241 3 [1] (L 102743670781 8 [7]) .nil)) (R 103066237927 6 [] (R 103062235169 2 [] (L 103058112511 5 [3]) .nil) (R 105337954873 3 [] (L 105337620481 2 []) .nil)))))
private def wsTree233 : List (List Nat) := [[],[1801],[],[],[73],[],[],[193,73,2848399],[],[],[101],[],[83],[],[],[191,61,283,47],[53,47],[59,5333],[59,6983],[61,173],[],[61],[41],[],[],[],[],[149],[],[],[],[179],[],[97],[],[16189,103],[43],[41],[],[577],[146833],[311],[],[1777],[1861,24517],[463],[],[83],[1259],[]]
private def rowTree116 : Cache := R 97871202523 6 [] rowTree232 rowTree233
private def rowTree234 : Cache := (R 111668296063 11 [3] (R 110575153951 4 [] (R 106309175809 10 [] (R 106209684991 5 [] (R 105539462911 1 [] (L 105478637023 6 []) (L 105539672449 7 [5,7])) (R 106216351891 2 [] (L 106212467353 7 []) .nil)) (R 106370691841 5 [] (R 106370480641 11 [] (L 106357702273 2 []) .nil) (R 110573414407 8 [] (L 106373113717 1 []) .nil))) (R 110758114297 4 [] (R 110729938687 10 [] (R 110594672641 6 [] (L 110594534329 4 []) (L 110709872929 6 [])) (R 110756571697 4 [] (L 110745457153 2 []) .nil)) (R 110796523009 3 [] (R 110795889139 2 [1] (L 110795862481 5 []) .nil) (R 111655411699 2 [1] (L 111601187713 12 []) .nil)))) (R 120611547643 1 [] (R 119458403731 2 [1] (R 118864257367 5 [] (R 113308597711 5 [] (L 111668936671 10 [3]) (L 115639234783 1 [])) (R 119401719289 9 [7] (L 119043033359 4 []) .nil)) (R 119637388121 1 [] (R 119494005793 10 [] (L 119479438543 2 []) .nil) (R 120514859587 6 [] (L 119676782209 7 [7]) .nil))) (R 121518152641 1 [] (R 120622882451 15 [] (R 120613169923 2 [] (L 120612420979 8 []) .nil) (R 121313812993 2 [] (L 121179319363 2 []) .nil)) (R 121548489977 1 [] (R 121547509157 5 [] (L 121532756419 1 []) .nil) (R 121562116463 3 [] (L 121550420161 1 []) .nil)))))
private def wsTree234 : List (List Nat) := [[137],[53881,8539],[21139,17443],[113809],[],[157],[53],[3371],[191],[103],[4813,53,1502971],[],[3511],[373],[],[1831],[37],[],[907],[43],[],[],[],[1847],[],[1967107],[],[],[601],[1609],[2557,270553],[],[75541,47],[317],[],[],[],[268013],[66413,37313],[],[73,37,270121],[],[],[],[],[],[1553],[],[43],[]]
private def rowTree235 : Cache := (R 130996127683 7 [] (R 126100950883 5 [] (R 121948340167 7 [] (R 121800250303 10 [] (R 121584245201 6 [] (L 121568407901 1 []) (L 121632565783 9 [])) (R 121947991327 5 [] (L 121862409607 4 [1]) .nil)) (R 124932018487 2 [] (R 122133485569 15 [11,15] (L 121968260107 1 [1]) .nil) (R 125445215683 1 [] (L 125286046999 1 []) .nil))) (R 130928392801 8 [] (R 130904261953 4 [] (R 129973075207 6 [5] (L 129972844321 2 []) (L 130440401023 7 [])) (R 130912137667 4 [] (L 130905419647 5 []) .nil)) (R 130972499971 7 [] (R 130929393631 13 [1,11] (L 130928619649 4 []) .nil) (R 130980487171 5 [3] (L 130979749921 8 [3]) .nil)))) (R 136364134561 9 [9] (R 131269005313 4 [] (R 131092441759 2 [1] (R 130996502467 12 [] (L 130996485247 10 [1,5,9]) (L 131090077759 1 [])) (R 131201795419 2 [] (L 131148644863 7 []) .nil)) (R 132381943213 1 [] (R 132200461957 6 [5] (L 131347959691 4 []) .nil) (R 136348565503 7 [] (L 136347525247 3 [1]) .nil))) (R 137437511683 9 [3] (R 137421389857 4 [1] (R 137420996737 9 [] (L 137412739231 6 [1,5]) .nil) (R 137422045183 13 [3] (L 137421905953 6 []) .nil)) (R 143941698287 2 [] (R 143542352929 1 [] (L 137437872127 15 [13]) .nil) (R 144787733003 3 [] (L 144074815481 7 []) .nil)))))
private def wsTree235 : List (List Nat) := [[89],[],[37],[],[757,24133],[],[9439],[229],[],[151849],[53],[],[],[],[1237,47],[],[3823],[613],[59,251],[16903],[331],[37,829,41],[],[113],[],[83],[145177],[],[],[79,449],[],[],[109],[50221,6163],[],[],[],[],[],[97],[],[4507],[211],[62903],[61],[],[47],[],[],[]]
private def rowTree117 : Cache := R 121562496833 6 [] rowTree234 rowTree235
private def rowTree58 : Cache := R 105403239553 7 [] rowTree116 rowTree117
private def rowTree236 : Cache := (R 162084364963 4 [] (R 154502950177 2 [] (R 151179196013 10 [8,10] (R 150654850147 2 [] (R 150611787871 3 [] (L 150389593693 3 []) (L 150611811601 8 [3])) (R 151165485061 7 [] (L 150903800449 4 []) .nil)) (R 154290072919 1 [1] (R 153873018217 2 [] (L 152994757891 4 []) .nil) (R 154486935241 2 [] (L 154483210711 2 []) .nil))) (R 158724620167 12 [] (R 156011449243 1 [] (R 155294479393 2 [] (L 154803574567 5 []) (L 156005266859 1 [])) (R 158319675917 4 [] (L 156024201601 1 []) .nil)) (R 161667350401 1 [] (R 161533873273 5 [3] (L 160833811423 1 []) .nil) (R 162080470177 9 [] (L 162071774497 8 []) .nil)))) (R 162930418459 5 [] (R 162220998553 3 [] (R 162133734793 4 [] (R 162099948643 15 [3] (L 162099044617 3 []) (L 162100180777 2 [])) (R 162200964229 1 [1] (L 162178992973 6 []) .nil)) (R 162415722883 2 [] (R 162406492301 3 [] (L 162237586663 8 [7]) .nil) (R 162910840201 7 [] (L 162732443521 4 []) .nil))) (R 165239294593 2 [] (R 163768384429 10 [1,3,7] (R 163697493139 11 [1] (L 163208290303 5 []) .nil) (R 165230015107 2 [1] (L 163795933171 5 [1,3]) .nil)) (R 165453149311 1 [] (R 165352622089 2 [] (L 165258512641 2 []) .nil) (R 166195101657 1 [] (L 166169724337 3 []) .nil)))))
private def wsTree236 : List (List Nat) := [[26153],[109],[191,151,77509],[],[37],[],[149],[107,991],[],[],[],[37,173],[269],[],[89,53],[],[],[6793],[],[],[11503],[],[],[],[],[46747],[19001,76423],[67],[1280231],[197],[431],[4283],[],[137],[],[38011],[2423],[],[103],[],[43],[294103,2447],[],[],[],[241],[],[],[],[967]]
private def rowTree237 : Cache := (R 195920915737 1 [1] (R 192113272969 2 [] (R 186738164227 2 [] (R 178535825777 3 [] (R 178198912963 3 [] (L 177158698897 1 [1]) (L 178410257143 1 [])) (R 183260276509 2 [] (L 178555027439 3 []) .nil)) (R 190618773067 3 [] (R 190506795007 3 [] (L 187891211993 3 []) .nil) (R 192088728367 1 [] (L 191979701317 2 []) .nil))) (R 195623065051 2 [1] (R 193943473627 3 [] (R 192383957461 2 [] (L 192145235761 2 []) (L 193920049261 1 [])) (R 195622367497 4 [] (L 194927899069 1 []) .nil)) (R 195743150221 1 [] (R 195735167071 5 [5] (L 195677926783 3 []) .nil) (R 195877829117 2 [] (L 195754722433 2 []) .nil)))) (R 201838436399 1 [] (R 200286404561 2 [] (R 199995458911 2 [] (R 197421987331 7 [] (L 196002201649 1 []) (L 199985248237 6 [5])) (R 200284822823 1 [] (L 200020066177 4 []) .nil)) (R 201561088543 6 [] (R 201559881169 6 [1,5] (L 201524560009 1 []) .nil) (R 201824960747 3 [] (L 201595027327 8 []) .nil))) (R 204546183683 1 [] (R 204505941889 2 [] (R 203765448577 5 [] (L 203481551857 8 []) .nil) (R 204542013857 3 [] (L 204522065809 4 []) .nil)) (R 205359945631 6 [] (R 205349054467 1 [] (L 205343132131 2 []) .nil) (R 205368203137 4 [1] (L 205360561057 1 []) .nil)))))
private def wsTree237 : List (List Nat) := [[],[],[67],[],[],[],[],[59],[],[],[],[],[],[],[],[],[],[],[439],[],[],[2375221],[73,919],[113],[],[],[],[2311],[],[563,137],[],[53],[],[37],[1787],[151],[218599],[],[113],[],[],[],[281],[],[239],[190031,313],[],[],[],[47]]
private def rowTree118 : Cache := R 166531038943 5 [] rowTree236 rowTree237
private def rowTree238 : Cache := (R 221459666173 4 [] (R 212740959619 9 [] (R 206090278081 2 [] (R 205487273983 8 [] (R 205369497103 3 [] (L 205368985057 2 []) (L 205485705091 4 [])) (R 206087127041 1 [] (L 205594067971 1 []) .nil)) (R 206123247881 1 [] (R 206116487167 14 [9] (L 206099705857 2 []) .nil) (R 212734088137 4 [] (L 212427243337 1 []) .nil))) (R 221190182809 2 [] (R 221162555521 1 [] (R 212760262753 5 [] (L 212759411059 2 []) (L 221148627253 1 [])) (R 221189134339 5 [] (L 221173603489 1 []) .nil)) (R 221458479097 2 [] (R 221433054847 8 [] (L 221190815641 3 [3]) .nil) (R 221458610167 6 [] (L 221458610041 3 []) .nil)))) (R 241252560161 5 [] (R 237120955537 2 [] (R 223336591711 4 [] (R 221512034323 4 [] (L 221460299743 6 []) (L 221591761921 1 [])) (R 231250606751 2 [] (L 224863050781 1 []) .nil)) (R 238086066671 8 [6] (R 237789196087 4 [] (L 237750516193 2 []) .nil) (R 241227587521 4 [3] (L 238803444643 6 []) .nil))) (R 243168960511 6 [] (R 242828000491 1 [] (R 242372500273 1 [] (L 241363834111 1 []) .nil) (R 243097338881 4 [] (L 243094902383 2 []) .nil)) (R 243519750323 3 [] (R 243462954247 9 [] (L 243265149763 4 []) .nil) (R 243626707823 1 [] (L 243533456917 1 []) .nil)))))
private def wsTree238 : List (List Nat) := [[],[37,359,107999],[],[37],[],[53],[137573],[],[],[],[751,129229],[59],[],[41],[1873],[],[47],[36838267],[],[13291,59,1027003],[],[653],[],[1457749],[149],[6547],[563],[],[779699],[109],[],[1307],[821],[],[],[7297],[],[],[],[49603],[499],[],[170327],[5741],[],[],[37,10454083],[37],[],[43]]
private def rowTree239 : Cache := (R 261959000131 5 [5] (R 261438842689 6 [] (R 259812272221 4 [] (R 251835957049 6 [] (R 245542101979 13 [1,5] (L 244739417311 6 [5]) (L 250896618121 1 [])) (R 259781052319 3 [] (L 252201886369 1 []) .nil)) (R 259946184643 3 [] (R 259945660321 4 [] (L 259914205027 3 []) .nil) (R 261437231233 2 [] (L 261199725343 9 []) .nil))) (R 261840986401 6 [] (R 261808024483 3 [] (R 261456134143 7 [7] (L 261454135009 2 []) (L 261665149189 1 [])) (R 261810839551 4 [] (L 261809672407 4 []) .nil)) (R 261858787327 6 [] (R 261858787261 8 [] (L 261841495081 4 []) .nil) (R 261944983561 3 [1] (L 261898512649 1 []) .nil)))) (R 264605273983 9 [] (R 262538045281 2 [] (R 261992970493 9 [] (R 261961015297 2 [] (L 261960523837 7 []) (L 261991981057 5 [])) (R 262168879069 2 [] (L 261992970751 14 [13]) .nil)) (R 263256567073 6 [] (R 262695919369 4 [1] (L 262551564673 3 []) .nil) (R 264398911549 2 [] (L 263278914433 2 []) .nil))) (R 272730423169 12 [] (R 272696870911 9 [] (R 272695050367 1 [] (L 264764391007 6 []) .nil) (R 272729643007 13 [13] (L 272729642881 12 [7]) .nil)) (R 274841862403 6 [] (R 274827034723 1 [] (L 274825478461 6 []) .nil) (R 274842255427 4 [] (L 274842181897 9 [5]) .nil)))))
private def wsTree239 : List (List Nat) := [[37],[317],[],[311027,37537],[661,184993,283117],[6637],[],[419,20639],[],[433],[102679],[229],[],[],[23431],[],[],[],[2239],[307],[359],[773],[51913],[97,239],[61],[],[],[],[47,1607],[],[43,4643],[16561],[71],[43],[67],[],[106129],[],[],[24023,89],[4969,11353],[542071],[4909],[137,223],[988591,67],[],[],[],[1451],[1109,1483]]
private def rowTree119 : Cache := R 243724819213 3 [] rowTree238 rowTree239
private def rowTree59 : Cache := R 205368334111 9 [5,9] rowTree118 rowTree119
private def rowTree29 : Cache := R 149233336081 1 [] rowTree58 rowTree59
private def rowTree14 : Cache := R 81465325633 7 [] rowTree28 rowTree29
private def rowTree240 : Cache := (R 321669473119 11 [] (R 302757073937 1 [] (R 299844894721 1 [] (R 287479511521 1 [] (R 274842779647 8 [] (L 274842517603 6 []) (L 286715682493 2 [])) (R 290186294161 6 [] (L 288184832833 2 []) .nil)) (R 301168469011 1 [] (R 300816481981 4 [1] (L 299996286943 7 [7]) .nil) (R 302357885761 9 [] (L 301554842011 6 [5]) .nil))) (R 310425355231 11 [5] (R 309069873001 1 [] (R 309005286817 11 [] (L 302777821601 1 []) (L 309010827761 4 [])) (R 309639582841 10 [7] (L 309573046609 1 [1]) .nil)) (R 310602616867 1 [] (R 310588939363 5 [] (L 310586998723 2 []) .nil) (R 316160206661 4 [] (L 310957309933 6 []) .nil)))) (R 324387989641 6 [] (R 324269102953 8 [] (R 324159750697 3 [] (R 323275495561 2 [] (L 323028463543 6 []) (L 323315588191 3 [])) (R 324197958163 2 [] (L 324166807387 9 []) .nil)) (R 324346541341 1 [] (R 324270030697 8 [5] (L 324269393023 4 []) .nil) (R 324385127551 1 [] (L 324348343441 2 []) .nil))) (R 327340550281 4 [3] (R 325863225409 5 [] (R 325611587071 11 [1] (L 324915663283 5 []) (L 325821525019 6 [])) (R 326356811947 6 [1] (L 325863244831 7 [5]) .nil)) (R 327591866341 5 [] (R 327394994593 9 [] (L 327394986277 5 []) .nil) (R 330665347849 1 [] (L 330459437953 10 []) .nil)))))
private def wsTree240 : List (List Nat) := [[271,523],[],[167],[],[],[24169],[],[47],[],[],[],[103],[83,71],[25919],[3623,179,3697,47],[317],[53,71],[],[383521],[],[],[],[57197383],[],[],[439],[5153,1283],[18133],[],[],[357509],[61357],[],[694091,661],[],[],[1039],[109],[137],[41],[],[2897,983],[],[41,313],[5741],[953,257],[241861,1129],[397],[],[],[6142573]]
private def rowTree241 : Cache := (R 384800956417 4 [] (R 376354109701 2 [] (R 339856057421 3 [] (R 333511907713 8 [3] (R 332380656529 2 [] (L 332340911591 10 []) (L 333213231751 4 [])) (R 334938333379 2 [1] (L 334898086081 2 []) .nil)) (R 356614359967 11 [1] (R 356611267657 3 [] (L 353828628511 9 [5]) .nil) (R 357687343597 4 [] (L 357110039953 1 []) .nil))) (R 384093648691 3 [] (R 384004341001 6 [] (R 381005075809 1 [] (L 381004313047 4 []) (L 381224781961 6 [])) (R 384012964529 1 [] (L 384004347007 5 []) .nil)) (R 384290448991 4 [] (R 384289421563 1 [] (L 384239416831 5 []) .nil) (R 384592219567 4 [] (L 384557356033 4 []) .nil)))) (R 403119762337 7 [] (R 392925528823 5 [] (R 392065493857 3 [] (R 386309304979 1 [] (L 385245635713 5 []) (L 391437869707 3 [])) (R 392909479951 6 [1] (L 392535736009 4 [3]) .nil)) (R 399900304681 1 [] (R 394860705697 1 [] (L 394840466213 5 []) .nil) (R 403073728513 1 [] (L 400569645599 3 []) .nil))) (R 403674808387 2 [] (R 403140763657 5 [1] (R 403119870463 4 [] (L 403119864457 7 [1]) .nil) (R 403652231309 2 [] (L 403186972057 4 []) .nil)) (R 406913813617 4 [] (R 403726131583 5 [] (L 403677257681 1 []) .nil) (R 406963879423 5 [] (L 406962579427 1 []) .nil)))))
private def wsTree241 : List (List Nat) := [[],[64579],[],[1801],[1567],[37,179],[53],[],[],[109],[41],[317],[491],[],[],[199],[],[],[1823,33863],[],[53269],[],[],[73],[],[5581],[13697],[103553],[168263],[],[],[15083],[89],[],[],[41651],[47],[],[],[],[],[],[],[],[823],[2251],[1433],[],[1215649],[727061]]
private def rowTree120 : Cache := R 332209330693 1 [] rowTree240 rowTree241
private def rowTree242 : Cache := (R 477976100113 7 [] (R 442297254403 1 [] (R 412232163493 6 [] (R 410788746751 11 [] (R 410737578403 2 [] (L 410169376577 5 []) (L 410770216471 8 [3])) (R 412231663777 1 [] (L 412179769891 1 []) .nil)) (R 424838740339 2 [] (R 422283768913 4 [] (L 421130071963 1 []) .nil) (R 441841382161 1 [] (L 425482725793 2 []) .nil))) (R 446404626433 4 [] (R 443035071481 2 [] (R 442864580377 4 [] (L 442327621633 4 []) (L 442865898493 10 [])) (R 446353661953 5 [] (L 443186937751 4 [3]) .nil)) (R 471746140321 3 [] (R 464689866733 2 [] (L 463193769737 2 []) .nil) (R 475634525671 2 [] (L 475457029471 6 [3]) .nil)))) (R 499748058847 3 [] (R 486190426633 1 [] (R 482468716417 3 [] (R 482403843547 5 [] (L 477976100863 4 []) (L 482446656721 3 [])) (R 486128591713 2 [] (L 482478478399 1 []) .nil)) (R 491038072013 3 [] (R 487457765899 2 [] (L 486248869891 4 []) .nil) (R 497911976437 4 [] (L 491084203957 5 []) .nil))) (R 523920548023 4 [3] (R 523618546081 3 [] (R 522812629153 2 [] (L 518793463681 4 []) .nil) (R 523920498817 4 [] (L 523619037313 8 [7]) .nil)) (R 523983462403 6 [] (R 523921547203 5 [] (L 523920990337 6 [5]) .nil) (R 524670593023 6 [] (L 523985940991 5 []) .nil)))))
private def wsTree242 : List (List Nat) := [[],[],[],[43,127,349],[],[59],[371071,78251611],[71],[],[409],[53],[],[],[],[],[79],[],[],[],[534637],[],[71],[],[],[],[57259],[977],[],[],[63347],[139],[103],[],[1637],[197],[12289],[397],[4153],[863],[],[],[],[53,2801],[53],[],[223],[],[],[],[53]]
private def rowTree243 : Cache := (R 613163969377 2 [1] (R 574954460539 4 [] (R 529236793567 2 [] (R 526829743393 2 [] (R 525391838737 4 [1] (L 525076097281 2 [1]) (L 526458640963 1 [])) (R 529206995209 5 [] (L 529145947327 5 []) .nil)) (R 549683986633 4 [] (R 549650809627 2 [] (L 547622089033 2 []) .nil) (R 549687132289 8 [1] (L 549686607871 9 []) .nil))) (R 601560661633 2 [] (R 599919332671 2 [] (R 596933346577 3 [] (L 579179896483 2 []) (L 596933347327 10 [])) (R 601560096061 3 [] (L 599992573951 4 []) .nil)) (R 602371567663 1 [] (R 602310482707 4 [] (L 601632390199 5 []) .nil) (R 604715194819 3 [] (L 604642530241 6 [5]) .nil)))) (R 646136724487 4 [] (R 634893206041 4 [] (R 618201760927 1 [] (R 617687997331 2 [] (L 616667763367 3 []) (L 617692737313 2 [])) (R 621177975841 1 [] (L 621176810461 6 []) .nil)) (R 643338332701 2 [1] (R 643272361789 1 [] (L 643261027039 6 []) .nil) (R 646056926959 2 [1] (L 646056925873 2 []) .nil))) (R 648772915711 5 [] (R 648396548161 2 [] (R 648318264667 4 [] (L 646631948161 1 []) .nil) (R 648403988863 6 [] (L 648399888649 2 []) .nil)) (R 649670954719 2 [] (R 649616688733 2 [] (L 648881089579 10 []) .nil) (R 650930809007 1 [] (L 649735519441 4 []) .nil)))))
private def wsTree243 : List (List Nat) := [[],[131],[257],[],[],[],[],[503,4519],[113],[],[1905179],[],[24767],[41,7129,1279661],[],[],[41],[],[47],[55717],[1571],[],[],[149],[2347],[37],[],[],[653],[41],[],[],[],[8677,10513],[],[47],[],[],[],[],[97],[151],[],[],[],[],[],[41],[],[131]]
private def rowTree121 : Cache := R 524690653183 6 [] rowTree242 rowTree243
private def rowTree60 : Cache := R 407511142177 1 [] rowTree120 rowTree121
private def rowTree244 : Cache := (R 785818959901 7 [] (R 714138689729 1 [] (R 655074781321 2 [] (R 651722585641 9 [7] (R 651223174141 7 [] (L 651219436891 2 []) (L 651718410793 3 [3])) (R 652830038527 5 [] (L 652713623893 6 []) .nil)) (R 666507149041 6 [1] (R 661034356783 1 [] (L 660918026113 3 []) .nil) (R 713228719933 13 [] (L 707654144129 2 []) .nil))) (R 775774896067 4 [] (R 769486512127 4 [] (R 768056359561 2 [] (L 768010216201 2 []) (L 768137943889 4 [])) (R 775774521343 8 [] (L 775773894691 1 []) .nil)) (R 783511697791 4 [] (R 782971168687 2 [] (L 782970681217 2 []) .nil) (R 784269653929 1 [] (L 784044106009 1 []) .nil)))) (R 815022284227 1 [] (R 806373740593 6 [] (R 806239728913 8 [3] (R 799944807397 1 [] (L 789680736193 1 []) (L 806098247683 1 [])) (R 806281527313 4 [] (L 806281519123 7 []) .nil)) (R 807450492931 6 [1,3] (R 806379978751 14 [] (L 806373826561 2 []) .nil) (R 815022259873 2 [] (L 807452803063 6 [3]) .nil))) (R 824459437357 5 [] (R 821546712703 6 [] (R 821439562327 3 [] (L 821374101187 2 []) (L 821477513089 8 [7])) (R 821845633057 1 [] (L 821674661887 4 []) .nil)) (R 841559802337 1 [] (R 841453862371 1 [] (L 824462541283 4 []) .nil) (R 841835085823 17 [] (L 841680940393 2 []) .nil)))))
private def wsTree244 : List (List Nat) := [[193,7057,37],[],[],[1762793],[53],[127],[],[41],[227],[1741],[],[953],[83,14503],[],[],[],[],[],[],[683],[59],[47],[],[],[101],[311551],[],[],[],[97],[],[],[67213],[53,131],[],[257],[],[],[],[],[37507],[],[],[21101],[],[40866121],[],[6599],[],[25667],[]]
private def rowTree245 : Cache := (R 955952026921 3 [] (R 886053365779 3 [] (R 885731795323 2 [] (R 850965449923 2 [] (R 849703790539 1 [] (L 844823389471 1 []) (L 850475107081 4 [])) (R 884752107553 3 [] (L 883687311361 3 []) .nil)) (R 885841182847 7 [] (R 885834309601 4 [] (L 885834229471 2 [1]) .nil) (R 885963649033 5 [] (L 885946939393 2 []) .nil))) (R 926672996713 4 [] (R 893244137473 2 [] (R 892706488831 10 [5] (L 886367048191 3 []) (L 892809500041 11 [11])) (R 906339962431 4 [] (L 893351493367 7 []) .nil)) (R 950981047033 8 [] (R 947751175741 1 [1] (L 928727969297 3 []) .nil) (R 952171698721 3 [] (L 951073358881 6 []) .nil)))) (R 1047243358207 5 [5] (R 1007366555647 3 [] (R 974200834843 2 [] (R 964893158059 4 [3] (L 957211644071 4 []) (L 973060602691 2 [])) (R 1007280606331 4 [1] (L 974409333253 1 []) .nil)) (R 1045156341727 1 [] (R 1039183380481 9 [5] (L 1007445564637 1 []) .nil) (R 1047236592739 2 [] (L 1045824536089 3 []) .nil))) (R 1048793752291 2 [] (R 1047841972483 4 [] (R 1047837999367 5 [] (L 1047435149311 10 [9]) .nil) (R 1048739378689 10 [1] (L 1047930189577 1 []) .nil)) (R 1053550434883 1 [] (R 1053018253663 6 [] (L 1049373284587 4 [1]) .nil) (R 1057603713409 7 [3] (L 1057601697853 4 []) .nil)))))
private def wsTree245 : List (List Nat) := [[439,337],[163],[],[],[1716263],[],[],[157],[95723],[83,811],[73],[],[],[],[37],[],[47,41,12539,3613],[],[3359,37,22283],[],[53],[487,151],[],[],[815197,107],[],[],[],[],[],[],[449],[582509],[],[43],[233,251],[],[1433],[137],[],[236477],[],[103],[4201,2298853],[],[],[25981],[],[349381,3433,5700713],[]]
private def rowTree122 : Cache := R 844317267967 4 [] rowTree244 rowTree245
private def rowTree246 : Cache := (R 1242417447361 1 [] (R 1143040747159 3 [] (R 1099373216131 6 [1] (R 1090787483521 6 [] (R 1059057564031 3 [] (L 1058421111169 8 []) (L 1090785403261 2 [])) (R 1099364566081 4 [] (L 1099301897731 5 []) .nil)) (R 1099376361463 13 [3] (R 1099374264577 7 [] (L 1099373740291 5 []) .nil) (R 1099503239167 9 [] (L 1099500093463 9 []) .nil))) (R 1235564491753 1 [] (R 1209033293261 1 [] (R 1204894492807 6 [] (L 1152741303143 1 []) (L 1208975193427 3 [])) (R 1209322538257 1 [] (L 1209122766853 5 []) .nil)) (R 1235891129293 3 [] (R 1235863264903 4 [] (L 1235742620527 2 []) .nil) (R 1241637475489 2 [1] (L 1236013915261 3 []) .nil)))) (R 1303452979327 6 [] (R 1296799253011 2 [] (R 1293269752927 3 [] (R 1286388901309 3 [] (L 1248027637093 2 []) (L 1292259266401 1 [1])) (R 1296636005113 11 [] (L 1293272219647 4 []) .nil)) (R 1302287979007 4 [] (R 1299348891391 4 [1] (L 1296799589143 13 [3]) .nil) (R 1303445501473 6 [] (L 1302438545059 3 []) .nil))) (R 1333014298081 6 [3] (R 1309352235511 2 [] (R 1303522573729 3 [] (L 1303518844321 3 []) .nil) (R 1310147075431 12 [1] (L 1309420328833 2 []) .nil)) (R 1415313241123 4 [] (R 1334047635841 1 [] (L 1334047613023 2 []) .nil) (R 1426457420449 4 [] (L 1415386108417 1 []) .nil)))))
private def wsTree246 : List (List Nat) := [[],[103],[2178263],[59],[2207],[179],[109],[137],[107,752299],[],[3643],[937],[],[],[],[],[2767,83],[],[331],[151],[],[],[],[53],[],[3581],[67],[67],[181],[],[],[],[1200461],[390821],[13933],[],[],[107],[47],[],[311],[2255867],[223],[67,1713797,6917,2237],[],[39983],[],[],[37],[]]
private def rowTree247 : Cache := (R 1640475664193 3 [] (R 1599894126463 4 [] (R 1551549792073 2 [] (R 1537149944437 4 [] (R 1536894375073 5 [] (L 1536275872171 1 []) (L 1537034271013 3 [])) (R 1538691229879 3 [3] (L 1537162083601 1 []) .nil)) (R 1567023349183 6 [3] (R 1562927282029 1 [1] (L 1552488755953 1 []) .nil) (R 1568097471863 7 [] (L 1567892295337 3 []) .nil))) (R 1612760219647 8 [] (R 1612563079201 1 [] (R 1600160270209 6 [5] (L 1599963671161 6 []) (L 1612488708223 15 [])) (R 1612760218897 5 [] (L 1612755604753 2 []) .nil)) (R 1614905606143 12 [11] (R 1614900985861 8 [7] (L 1614708260863 5 [3]) .nil) (R 1636139872447 7 [] (L 1630053895969 4 []) .nil)))) (R 1767379041481 8 [] (R 1643885748133 1 [] (R 1642891968511 7 [] (R 1642879434241 1 [] (L 1642691543041 5 []) (L 1642879540831 8 [])) (R 1643597185123 2 [] (L 1642942087681 2 []) .nil)) (R 1701876598273 4 [] (R 1701857789671 1 [] (L 1701722867773 5 [3]) .nil) (R 1767373984969 9 [] (L 1702072055437 1 []) .nil))) (R 1785628723201 6 [] (R 1772197329907 2 [] (R 1772096221771 2 [] (L 1771676280811 2 []) .nil) (R 1785618549409 6 [] (L 1785401058943 5 []) .nil)) (R 1854117335401 5 [1] (R 1852775063341 1 [] (L 1822283865121 2 []) .nil) (R 1895496506641 5 [] (L 1887375102313 4 []) .nil)))))
private def wsTree247 : List (List Nat) := [[],[53],[],[131],[],[107],[],[34687],[],[],[],[],[227,103],[],[47],[],[1753],[],[41],[38287],[],[173],[],[],[43,7951],[10141913],[9721],[],[215899,271,317],[906461],[53],[29983],[],[],[653],[],[],[83,229],[],[],[],[373],[],[67,274147],[],[18133],[],[],[113,2339,239],[]]
private def rowTree123 : Cache := R 1533657640201 4 [] rowTree246 rowTree247
private def rowTree61 : Cache := R 1058421093409 8 [1,5,7] rowTree122 rowTree123
private def rowTree30 : Cache := R 651219273127 5 [] rowTree60 rowTree61
private def rowTree248 : Cache := (R 2398480827997 1 [] (R 2097849592483 1 [] (R 1954135221949 1 [] (R 1944995602373 3 [] (R 1914437894143 4 [] (L 1911904034419 7 [5]) (L 1930917135871 3 [1])) (R 1951472662441 2 [] (L 1948585441567 5 []) .nil)) (R 2091258486913 1 [] (R 2079569444863 4 [] (L 1989215904673 3 []) .nil) (R 2097478757377 9 [5,9] (L 2094486714367 7 []) .nil))) (R 2198746432261 8 [5] (R 2116842186817 7 [] (R 2098746569173 3 [] (L 2098746568351 3 [1]) (L 2106231361513 6 [])) (R 2198745383689 1 [] (L 2198724937891 2 []) .nil)) (R 2199006445567 8 [] (R 2199002152993 3 [] (L 2199001759777 6 []) .nil) (R 2390908919689 2 [] (L 2305469134841 6 [2]) .nil)))) (R 2573341059937 1 [] (R 2476857192961 1 [] (R 2471791108771 1 [] (R 2466976903591 1 [] (L 2398769072023 2 []) (L 2471789330431 7 [1,5])) (R 2472086622041 3 [] (L 2472046956451 8 []) .nil)) (R 2496084269257 1 [] (R 2487639463219 1 [] (L 2487202973293 1 []) .nil) (R 2539593922687 4 [] (L 2519753345167 4 []) .nil))) (R 2593603544617 4 [] (R 2586544436863 5 [] (R 2586226232287 1 [] (L 2584222747681 2 []) (L 2586537039133 3 [])) (R 2591479966111 3 [] (L 2586677607841 2 []) .nil)) (R 2604890211139 4 [] (R 2598697782781 3 [] (L 2595816085309 6 [1]) .nil) (R 2604897665023 5 [] (L 2604897663811 4 []) .nil)))))
private def wsTree248 : List (List Nat) := [[],[],[61],[1383737],[],[1543],[16141],[99571],[],[],[],[],[16843],[61,157],[168943],[353],[31508749],[61],[],[37],[101],[4421],[211],[59],[],[],[],[],[],[],[],[941],[],[1999,1531],[],[],[],[283],[8116337],[],[],[71],[491],[311],[],[3037],[43],[853,53],[5119],[2131],[79]]
private def rowTree249 : Cache := (R 3199927343857 1 [1] (R 2959431692467 3 [] (R 2679184664077 5 [] (R 2667769555303 1 [] (R 2619160394113 1 [] (L 2606889026089 4 [1]) (L 2657674620973 3 [])) (R 2668204259713 2 [] (L 2668095261703 5 []) .nil)) (R 2719182186011 1 [] (R 2696319262291 2 [] (L 2679514308613 4 []) .nil) (R 2862436058761 1 [] (L 2857229221841 1 []) .nil))) (R 3104977542049 2 [1] (R 3074299888813 2 [] (R 3073425254593 3 [] (L 3072551822377 1 []) (L 3074266334707 1 [1])) (R 3102719289223 4 [] (L 3095118866723 4 []) .nil)) (R 3158712322627 6 [] (R 3143276429311 3 [] (L 3134207422327 1 []) .nil) (R 3199393201747 2 [] (L 3158885644969 2 []) .nil)))) (R 3286161731767 15 [] (R 3229790765009 1 [] (R 3224983568383 7 [] (R 3203991519997 3 [] (L 3200321060113 4 []) (L 3224958909649 1 [])) (R 3229785800737 3 [] (L 3225513762817 3 []) .nil)) (R 3272336050273 3 [] (R 3272089872241 2 [1] (L 3255703256851 3 []) .nil) (R 3285382840351 4 [1] (L 3272697970687 5 []) .nil))) (R 3539029313569 6 [1] (R 3398929743859 4 [] (R 3398704954957 1 [] (L 3287705141761 3 []) .nil) (R 3403862243713 1 [] (L 3403855378849 7 []) .nil)) (R 3570824906881 1 [] (R 3545488736161 1 [1] (L 3543357513697 1 [1]) .nil) (R 3571254040579 4 [] (L 3570828312703 6 []) .nil)))))
private def wsTree249 : List (List Nat) := [[],[72146947],[41,547],[],[],[],[],[],[41],[],[],[],[1741],[],[],[],[],[86677],[],[],[107],[41],[],[],[],[641],[109,167,43],[],[349],[79],[771227],[167],[179],[],[239],[],[15923,1013],[],[163],[],[71,191],[],[15203999],[],[211,47],[3583],[],[],[179],[]]
private def rowTree124 : Cache := R 2606726641663 11 [] rowTree248 rowTree249
private def rowTree250 : Cache := (R 4197351119233 4 [] (R 3889990912321 5 [5] (R 3820219787401 1 [] (R 3707647240513 1 [] (R 3573412757503 12 [] (L 3571265304961 10 []) (L 3707288033443 3 [])) (R 3713008394401 1 [] (L 3708234670801 5 [1]) .nil)) (R 3859599316513 1 [] (R 3859578677723 2 [] (L 3823172348041 2 []) .nil) (R 3889028617801 1 [] (L 3864974398687 2 []) .nil))) (R 4157008248451 8 [1] (R 4029122483593 1 [] (R 3897532543753 3 [] (L 3890673750329 1 []) (L 3913553787103 1 [])) (R 4150347694081 2 [] (L 4035229307869 3 []) .nil)) (R 4189740595297 4 [] (R 4189728608353 4 [] (L 4183027597183 5 []) .nil) (R 4191887527903 6 [] (L 4191879624703 4 []) .nil)))) (R 4943578660861 9 [5] (R 4397999325283 4 [] (R 4363119767647 1 [] (R 4212097116511 3 [] (L 4211637070843 5 [3]) (L 4229892400567 2 [1])) (R 4397484213313 3 [] (L 4397470847137 5 []) .nil)) (R 4837295497381 1 [] (R 4819577187391 5 [] (L 4633204796959 5 []) .nil) (R 4923936567337 2 [] (L 4837735399423 10 []) .nil))) (R 5186670307327 6 [] (R 5168415934051 1 [] (R 4969391825161 2 [] (L 4944084835453 1 []) .nil) (R 5186573972191 4 [1] (L 5183894303053 2 []) .nil)) (R 5198650454089 1 [] (R 5191632170617 7 [] (L 5187168191017 2 []) .nil) (R 5705837122637 1 [] (L 5282288629339 2 []) .nil)))))
private def wsTree250 : List (List Nat) := [[103],[],[],[],[661],[109,137],[],[],[],[],[37],[],[1673489],[],[109644901],[],[199],[],[],[],[],[152981],[],[],[587],[],[599],[],[],[],[],[],[99793],[],[],[67],[101],[],[797,239],[242989,41969],[37],[37],[],[],[],[43],[83],[],[],[]]
private def rowTree251 : Cache := (R 7078058627137 6 [] (R 6451039797247 7 [5] (R 6449916191401 1 [] (R 6272999482289 1 [] (R 6260145874777 3 [] (L 6238663467073 5 [3]) (L 6271709369053 2 [])) (R 6286808448511 4 [] (L 6283332263941 1 []) .nil)) (R 6450246197377 1 [] (R 6449917831303 6 [] (L 6449917796353 1 []) .nil) (R 6451021373443 3 [] (L 6450990481417 1 []) .nil))) (R 6573447443467 3 [] (R 6571555339777 4 [] (R 6544559489791 13 [] (L 6519422766691 6 []) (L 6570765680701 3 [])) (R 6571807130113 1 [] (L 6571786691551 5 []) .nil)) (R 7076776304641 1 [] (R 7069462127743 4 [] (L 6756156524569 1 []) .nil) (R 7078051971073 1 [] (L 7078016649481 1 []) .nil)))) (R 8314016496901 9 [] (R 7657249572031 2 [] (R 7145925902323 3 [] (R 7141646407939 1 [] (L 7086708268963 3 []) (L 7142475988993 1 [])) (R 7646295343369 2 [] (L 7357357679719 2 []) .nil)) (R 7779236784127 3 [] (R 7779039537601 4 [] (L 7659277424683 1 []) .nil) (R 7857347263327 6 [] (L 7779974405059 1 [1]) .nil))) (R 8389914874129 1 [] (R 8382703206601 3 [] (R 8378911065409 2 [] (L 8362303422313 1 []) .nil) (R 8383695290497 3 [] (L 8382744756163 3 []) .nil)) (R 8394728246143 4 [] (R 8390940401929 2 [] (L 8390358092929 1 []) .nil) (R 8424186199069 6 [] (L 8423173920991 2 []) .nil)))))
private def wsTree251 : List (List Nat) := [[37,3331],[32801],[],[],[],[],[],[1291],[103],[],[22067],[],[83],[108637],[33359],[373],[59,2447],[61,113],[315269],[],[1213],[],[],[],[],[59],[131,3271,179],[],[25931],[107137],[],[],[],[],[],[113],[],[145601],[],[],[367,68239],[193357],[],[],[],[],[],[],[211],[]]
private def rowTree125 : Cache := R 6143350436137 3 [] rowTree250 rowTree251
private def rowTree62 : Cache := R 3571255087489 9 [] rowTree124 rowTree125
private def rowTree252 : Cache := (R 10393062660481 4 [] (R 9639542011777 4 [] (R 8795010891703 9 [7] (R 8794949812513 4 [] (R 8727304620031 5 [] (L 8460829707271 5 []) (L 8727306960769 7 [])) (R 8794951649443 3 [] (L 8794949820703 4 []) .nil)) (R 9221930956793 4 [] (R 9221876539363 4 [] (L 8796067856383 9 []) .nil) (R 9626072211073 1 [] (L 9599881183231 5 [1,3]) .nil))) (R 10338108579901 1 [] (R 9938763916681 2 [] (R 9888169173313 6 [] (L 9887589061327 3 []) (L 9925428665539 2 [])) (R 10338072406867 2 [] (L 9938846622883 1 []) .nil)) (R 10374396713143 8 [] (R 10373147944381 3 [1] (L 10373147939551 1 []) .nil) (R 10374493498657 6 [] (L 10374463816993 2 []) .nil)))) (R 12527531591137 1 [] (R 10718026643557 1 [] (R 10473609137527 1 [] (R 10426876743229 3 [3] (L 10418288930359 2 [1]) (L 10427496903433 3 [])) (R 10589459470339 2 [] (L 10562642830921 1 []) .nil)) (R 12295213628899 4 [] (R 12288438304721 2 [] (L 11322516112351 4 []) .nil) (R 12412374663277 2 [] (L 12309529838209 6 []) .nil))) (R 13144747403287 5 [1] (R 13022741308537 2 [] (R 12899934267529 1 [] (L 12899897360521 1 []) .nil) (R 13144709795863 5 [] (L 13143098145283 2 []) .nil)) (R 13509051041407 4 [] (R 13469361372361 1 [] (L 13463930026093 5 []) .nil) (R 14136402959599 1 [] (L 13607574501889 5 []) .nil)))))
private def wsTree252 : List (List Nat) := [[],[486443],[],[],[653,5149013],[35963],[101,131],[],[],[],[],[8867],[],[103],[],[],[],[479],[1019],[109820021],[],[],[],[],[5800591],[],[61],[],[],[59],[],[],[353],[41],[163,139],[59],[59159],[],[324329],[],[],[83],[],[41],[],[59],[13033],[],[],[5863733,18065899849]]
private def rowTree253 : Cache := (R 20586885545983 8 [] (R 16765373095717 2 [] (R 15558554421247 5 [] (R 15313611675893 1 [] (R 14283303819649 3 [] (L 14283276579709 5 []) (L 14821573184251 1 [])) (R 15493509672649 1 [] (L 15439311300577 1 []) .nil)) (R 16066506890503 2 [] (R 15933183245923 3 [] (L 15590432037121 5 []) .nil) (R 16764448045057 1 [] (L 16636553626369 3 []) .nil))) (R 17589988227073 3 [] (R 16856368743817 2 [1] (R 16766887249417 1 [] (L 16765471682593 5 []) (L 16856268066469 4 [])) (R 17452599738241 6 [1] (L 16858442736673 6 []) .nil)) (R 19199762366461 4 [] (R 17592013553929 5 [] (L 17590038552577 3 []) .nil) (R 20586693477661 5 [3] (L 19695708584443 1 []) .nil)))) (R 25835270569937 1 [] (R 21344762200063 5 [] (R 20962353206911 4 [] (R 20746839513667 3 [] (L 20673784135681 2 []) (L 20962353206899 11 [])) (R 21269818341811 3 [] (L 21149387708179 1 []) .nil)) (R 25284362888401 1 [] (R 25072318735567 1 [] (L 24657551331001 5 []) .nil) (R 25804109578249 2 [] (L 25796570996803 2 []) .nil))) (R 28346691148801 1 [] (R 26289494806573 5 [] (R 26181383576969 7 [4] (L 26176793870209 6 [3]) .nil) (R 27189627104539 2 [] (L 27018101871613 2 []) .nil)) (R 29180914598233 1 [] (R 28570067435521 2 [] (L 28566607642591 7 []) .nil) (R 30919795189369 2 [1] (L 30434347329601 1 []) .nil)))))
private def wsTree253 : List (List Nat) := [[97],[13250227],[37,195691],[],[],[521],[47],[],[127],[],[],[4357],[449],[53],[47],[],[],[],[],[4547],[],[47],[61,137,193],[13691],[1013041],[],[],[],[241],[],[],[53,97,223,823],[431],[],[83],[18401],[3183589],[],[],[],[],[],[1292113],[],[],[],[3449],[101],[],[]]
private def rowTree126 : Cache := R 14173350839551 5 [5] rowTree252 rowTree253
private def rowTree254 : Cache := (R 41707298151583 1 [] (R 36412934186947 4 [] (R 33534973051009 6 [] (R 33273107285377 5 [] (R 31266172157629 3 [] (L 31119741808993 2 []) (L 33253868175391 5 [])) (R 33530883080131 2 [] (L 33515645735041 2 []) .nil)) (R 34905182830591 5 [1,5] (R 33869410485439 4 [] (L 33604870300819 7 []) .nil) (R 34909394288767 5 [] (L 34905199476481 8 [7]) .nil))) (R 41169184538149 2 [] (R 39243671425759 4 [1,3] (R 38399451491647 2 [] (L 36887658025921 2 []) (L 38504288794813 2 [])) (R 39552445236793 1 [] (L 39532237923361 1 []) .nil)) (R 41497573622899 1 [] (R 41492789631133 3 [] (L 41352671558017 4 []) .nil) (R 41579164313311 2 [] (L 41528191090873 4 []) .nil)))) (R 57133214236801 1 [] (R 51601968530569 1 [] (R 45290023715809 4 [1] (R 41781321269251 4 [] (L 41710574875681 2 []) (L 42545073618931 1 [])) (R 49189078769683 2 [] (L 45290064444577 3 [1]) .nil)) (R 54461788740193 7 [3] (R 51608318640127 6 [] (L 51608218632211 2 []) .nil) (R 56701349048923 1 [] (L 54466409633791 6 []) .nil))) (R 67061822800129 1 [1] (R 57140244905983 7 [] (R 57140081426431 3 [] (L 57140080377859 4 []) .nil) (R 67035581087743 8 [3] (L 67023236767873 1 []) .nil)) (R 70359751589887 6 [5] (R 69810265800703 1 [] (L 67061958049243 3 []) .nil) (R 70368052118593 1 [] (L 70368004933123 3 []) .nil)))))
private def wsTree254 : List (List Nat) := [[],[],[43,5641,9883],[107],[317],[],[53],[],[139],[],[599],[407179,804409,41],[],[4243,47],[10972043],[],[],[743],[],[],[],[53],[],[],[],[],[313],[],[6933163469],[],[],[283],[],[],[3769],[13226729],[],[],[37],[],[],[71,41],[139],[109],[],[],[],[67],[],[]]
private def rowTree255 : Cache := (R 250129378445311 5 [] (R 113373724081537 2 [] (R 90580047431491 4 [] (R 82769422038049 1 [] (R 76789674573697 3 [] (L 70368542818303 11 []) (L 78487342851517 3 [])) (R 85368504417379 3 [] (L 85079273367283 9 []) .nil)) (R 102410257301377 4 [] (R 99765752652161 5 [2] (L 91551193365343 3 [3]) .nil) (R 107940592244803 1 [] (L 105531641429503 7 [7]) .nil))) (R 140719031453443 3 [] (R 133856627802241 1 [1] (R 114335140544641 3 [] (L 114279617919361 1 []) (L 114348881084419 3 [])) (R 139620797905801 3 [3] (L 134140148056063 5 []) .nil)) (R 200316916043743 1 [] (R 167626237229953 1 [] (L 164693547821161 3 []) .nil) (R 248248524186961 1 [] (L 208645701685537 1 []) .nil)))) (R 536284648701943 6 [] (R 418902137231503 3 [3] (R 331981259271457 1 [] (R 281436854432347 3 [] (L 279273818587009 1 []) (L 331980694666273 1 [])) (R 333682451521801 1 [] (L 331981644473377 1 [1]) .nil)) (R 453823420202881 2 [] (R 435694309921543 4 [] (L 420648068595211 1 []) .nil) (R 498894368514313 1 [] (L 466155210192361 1 []) .nil))) (R 1125897758834689 2 [] (R 871462554140659 4 [] (R 658776075904033 3 [] (L 632515809092641 3 [1]) .nil) (R 1072432231243843 1 [] (L 914786679652339 6 []) .nil)) (R 1947798238833697 1 [] (R 1828262889112969 1 [1] (L 1327914814374571 1 []) .nil) (R 6971700433125259 3 [] (L 3656947651871233 1 []) .nil)))))
private def wsTree255 : List (List Nat) := [[1013,7349],[41],[53],[3067],[],[316321],[],[179],[37],[],[],[],[],[61],[317],[],[15279877,1351957],[18127],[1049],[47],[197],[],[],[163],[],[],[],[],[4759],[37],[61],[],[],[],[173],[],[],[],[],[269],[521,467],[137],[43],[],[1129663],[2339],[],[],[233],[]]
private def rowTree127 : Cache := R 70368206127103 9 [] rowTree254 rowTree255
private def rowTree63 : Cache := R 31118177410651 4 [] rowTree126 rowTree127
private def rowTree31 : Cache := R 8460813581611 1 [] rowTree62 rowTree63
private def rowTree15 : Cache := R 1902549329383 1 [] rowTree30 rowTree31
private def rowTree7 : Cache := R 274842255487 6 [] rowTree14 rowTree15
private def rowTree3 : Cache := R 25032708587 4 [] rowTree6 rowTree7
private def rowTree1 : Cache := R 824743363 9 [7] rowTree2 rowTree3
def table : Cache := rowTree1

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000000 in
private theorem validFacts :
  (((((((validateWith rowTree128 wsTree128 = some [] ∧
  (validateWith rowTree129 wsTree129 = some [] ∧
  (0 < 1123 && checkKeep (2*1123) (2^(22+1)*1123-2) 128 ([7,19].map (fun j => 2^j*1123-1)) []) = true)) ∧
  ((validateWith rowTree130 wsTree130 = some [] ∧
  validateWith rowTree131 wsTree131 = some []) ∧
  ((0 < 11651 && checkKeep (2*11651) (2^(17+1)*11651-2) 128 ([].map (fun j => 2^j*11651-1)) [43,67,47]) = true ∧
  (0 < 4943 && checkKeep (2*4943) (2^(16+1)*4943-2) 128 ([4,16].map (fun j => 2^j*4943-1)) [41]) = true))) ∧
  (((validateWith rowTree132 wsTree132 = some [] ∧
  validateWith rowTree133 wsTree133 = some []) ∧
  ((0 < 48767 && checkKeep (2*48767) (2^(36+1)*48767-2) 128 ([6,26].map (fun j => 2^j*48767-1)) [97,41,547,929,269,359,41,1543,47,37]) = true ∧
  validateWith rowTree134 wsTree134 = some [])) ∧
  ((validateWith rowTree135 wsTree135 = some [] ∧
  (0 < 131071 && checkKeep (2*131071) (2^(29+1)*131071-2) 128 ([5,9,19,23].map (fun j => 2^j*131071-1)) [71,8941,61,311,37]) = true) ∧
  ((0 < 91697 && checkKeep (2*91697) (2^(11+1)*91697-2) 128 ([2].map (fun j => 2^j*91697-1)) [37,43]) = true ∧
  (0 < 25513 && checkKeep (2*25513) (2^(1+1)*25513-2) 128 ([].map (fun j => 2^j*25513-1)) []) = true)))) ∧
  ((((validateWith rowTree136 wsTree136 = some [] ∧
  validateWith rowTree137 wsTree137 = some []) ∧
  ((0 < 285877 && checkKeep (2*285877) (2^(11+1)*285877-2) 128 ([].map (fun j => 2^j*285877-1)) [97]) = true ∧
  validateWith rowTree138 wsTree138 = some [])) ∧
  ((validateWith rowTree139 wsTree139 = some [] ∧
  (0 < 465441 && checkKeep (2*465441) (2^(2+1)*465441-2) 128 ([].map (fun j => 2^j*465441-1)) [383]) = true) ∧
  ((0 < 371729 && checkKeep (2*371729) (2^(2+1)*371729-2) 128 ([].map (fun j => 2^j*371729-1)) []) = true ∧
  validateWith rowTree140 wsTree140 = some []))) ∧
  (((validateWith rowTree141 wsTree141 = some [] ∧
  (0 < 805687 && checkKeep (2*805687) (2^(13+1)*805687-2) 128 ([].map (fun j => 2^j*805687-1)) [1009,43,71]) = true) ∧
  (validateWith rowTree142 wsTree142 = some [] ∧
  validateWith rowTree143 wsTree143 = some [])) ∧
  (((0 < 1237441 && checkKeep (2*1237441) (2^(18+1)*1237441-2) 128 ([1,7,15].map (fun j => 2^j*1237441-1)) [53]) = true ∧
  (0 < 1003447 && checkKeep (2*1003447) (2^(2+1)*1003447-2) 128 ([].map (fun j => 2^j*1003447-1)) []) = true) ∧
  ((0 < 633463 && checkKeep (2*633463) (2^(9+1)*633463-2) 128 ([].map (fun j => 2^j*633463-1)) [103,113]) = true ∧
  (0 < 189281 && checkKeep (2*189281) (2^(14+1)*189281-2) 128 ([].map (fun j => 2^j*189281-1)) [47,2749,431]) = true))))) ∧
  (((((validateWith rowTree144 wsTree144 = some [] ∧
  validateWith rowTree145 wsTree145 = some []) ∧
  ((0 < 1983103 && checkKeep (2*1983103) (2^(13+1)*1983103-2) 128 ([].map (fun j => 2^j*1983103-1)) [3217]) = true ∧
  validateWith rowTree146 wsTree146 = some [])) ∧
  ((validateWith rowTree147 wsTree147 = some [] ∧
  (0 < 2988451 && checkKeep (2*2988451) (2^(5+1)*2988451-2) 128 ([].map (fun j => 2^j*2988451-1)) [223]) = true) ∧
  ((0 < 2473531 && checkKeep (2*2473531) (2^(10+1)*2473531-2) 128 ([3,5].map (fun j => 2^j*2473531-1)) []) = true ∧
  validateWith rowTree148 wsTree148 = some []))) ∧
  (((validateWith rowTree149 wsTree149 = some [] ∧
  (0 < 4715881 && checkKeep (2*4715881) (2^(6+1)*4715881-2) 128 ([1].map (fun j => 2^j*4715881-1)) [1579]) = true) ∧
  (validateWith rowTree150 wsTree150 = some [] ∧
  validateWith rowTree151 wsTree151 = some [])) ∧
  (((0 < 6741193 && checkKeep (2*6741193) (2^(5+1)*6741193-2) 128 ([].map (fun j => 2^j*6741193-1)) []) = true ∧
  (0 < 5902871 && checkKeep (2*5902871) (2^(8+1)*5902871-2) 128 ([].map (fun j => 2^j*5902871-1)) [181]) = true) ∧
  ((0 < 3709793 && checkKeep (2*3709793) (2^(19+1)*3709793-2) 128 ([10].map (fun j => 2^j*3709793-1)) [47,227,47819,97931]) = true ∧
  validateWith rowTree152 wsTree152 = some [])))) ∧
  ((((validateWith rowTree153 wsTree153 = some [] ∧
  (0 < 9535877 && checkKeep (2*9535877) (2^(3+1)*9535877-2) 128 ([].map (fun j => 2^j*9535877-1)) []) = true) ∧
  (validateWith rowTree154 wsTree154 = some [] ∧
  validateWith rowTree155 wsTree155 = some [])) ∧
  (((0 < 12883261 && checkKeep (2*12883261) (2^(11+1)*12883261-2) 128 ([7].map (fun j => 2^j*12883261-1)) []) = true ∧
  (0 < 11719657 && checkKeep (2*11719657) (2^(16+1)*11719657-2) 128 ([].map (fun j => 2^j*11719657-1)) [107,3907,457,1283]) = true) ∧
  (validateWith rowTree156 wsTree156 = some [] ∧
  validateWith rowTree157 wsTree157 = some []))) ∧
  ((((0 < 17591363 && checkKeep (2*17591363) (2^(1+1)*17591363-2) 128 ([].map (fun j => 2^j*17591363-1)) []) = true ∧
  validateWith rowTree158 wsTree158 = some []) ∧
  (validateWith rowTree159 wsTree159 = some [] ∧
  (0 < 23472881 && checkKeep (2*23472881) (2^(1+1)*23472881-2) 128 ([].map (fun j => 2^j*23472881-1)) []) = true)) ∧
  (((0 < 19347049 && checkKeep (2*19347049) (2^(4+1)*19347049-2) 128 ([].map (fun j => 2^j*19347049-1)) []) = true ∧
  (0 < 14870557 && checkKeep (2*14870557) (2^(1+1)*14870557-2) 128 ([].map (fun j => 2^j*14870557-1)) [41]) = true) ∧
  ((0 < 7977547 && checkKeep (2*7977547) (2^(13+1)*7977547-2) 128 ([].map (fun j => 2^j*7977547-1)) [61]) = true ∧
  (0 < 1554733 && checkKeep (2*1554733) (2^(13+1)*1554733-2) 128 ([7].map (fun j => 2^j*1554733-1)) []) = true)))))) ∧
  ((((((validateWith rowTree160 wsTree160 = some [] ∧
  validateWith rowTree161 wsTree161 = some []) ∧
  ((0 < 29740987 && checkKeep (2*29740987) (2^(1+1)*29740987-2) 128 ([].map (fun j => 2^j*29740987-1)) [13151]) = true ∧
  validateWith rowTree162 wsTree162 = some [])) ∧
  ((validateWith rowTree163 wsTree163 = some [] ∧
  (0 < 38954109 && checkKeep (2*38954109) (2^(3+1)*38954109-2) 128 ([].map (fun j => 2^j*38954109-1)) [43]) = true) ∧
  ((0 < 35043059 && checkKeep (2*35043059) (2^(7+1)*35043059-2) 128 ([4].map (fun j => 2^j*35043059-1)) []) = true ∧
  validateWith rowTree164 wsTree164 = some []))) ∧
  (((validateWith rowTree165 wsTree165 = some [] ∧
  (0 < 48198729 && checkKeep (2*48198729) (2^(8+1)*48198729-2) 128 ([5,8].map (fun j => 2^j*48198729-1)) [389,17959]) = true) ∧
  (validateWith rowTree166 wsTree166 = some [] ∧
  validateWith rowTree167 wsTree167 = some [])) ∧
  (((0 < 59505339 && checkKeep (2*59505339) (2^(6+1)*59505339-2) 128 ([1,3].map (fun j => 2^j*59505339-1)) [83257]) = true ∧
  (0 < 55330477 && checkKeep (2*55330477) (2^(8+1)*55330477-2) 128 ([].map (fun j => 2^j*55330477-1)) [12799]) = true) ∧
  ((0 < 45877429 && checkKeep (2*45877429) (2^(2+1)*45877429-2) 128 ([].map (fun j => 2^j*45877429-1)) []) = true ∧
  validateWith rowTree168 wsTree168 = some [])))) ∧
  ((((validateWith rowTree169 wsTree169 = some [] ∧
  (0 < 77782003 && checkKeep (2*77782003) (2^(1+1)*77782003-2) 128 ([].map (fun j => 2^j*77782003-1)) []) = true) ∧
  (validateWith rowTree170 wsTree170 = some [] ∧
  validateWith rowTree171 wsTree171 = some [])) ∧
  (((0 < 95861251 && checkKeep (2*95861251) (2^(1+1)*95861251-2) 128 ([].map (fun j => 2^j*95861251-1)) [6131]) = true ∧
  (0 < 87043153 && checkKeep (2*87043153) (2^(6+1)*87043153-2) 128 ([].map (fun j => 2^j*87043153-1)) []) = true) ∧
  (validateWith rowTree172 wsTree172 = some [] ∧
  validateWith rowTree173 wsTree173 = some []))) ∧
  ((((0 < 116887423 && checkKeep (2*116887423) (2^(7+1)*116887423-2) 128 ([].map (fun j => 2^j*116887423-1)) [79]) = true ∧
  validateWith rowTree174 wsTree174 = some []) ∧
  (validateWith rowTree175 wsTree175 = some [] ∧
  (0 < 147628029 && checkKeep (2*147628029) (2^(7+1)*147628029-2) 128 ([].map (fun j => 2^j*147628029-1)) [53,5849,43]) = true)) ∧
  (((0 < 122973331 && checkKeep (2*122973331) (2^(11+1)*122973331-2) 128 ([3,9].map (fun j => 2^j*122973331-1)) [173,43,37]) = true ∧
  (0 < 103075219 && checkKeep (2*103075219) (2^(6+1)*103075219-2) 128 ([].map (fun j => 2^j*103075219-1)) [587]) = true) ∧
  ((0 < 70441781 && checkKeep (2*70441781) (2^(1+1)*70441781-2) 128 ([].map (fun j => 2^j*70441781-1)) []) = true ∧
  validateWith rowTree176 wsTree176 = some []))))) ∧
  (((((validateWith rowTree177 wsTree177 = some [] ∧
  (0 < 172665263 && checkKeep (2*172665263) (2^(4+1)*172665263-2) 128 ([2].map (fun j => 2^j*172665263-1)) [151]) = true) ∧
  (validateWith rowTree178 wsTree178 = some [] ∧
  validateWith rowTree179 wsTree179 = some [])) ∧
  (((0 < 205833091 && checkKeep (2*205833091) (2^(6+1)*205833091-2) 128 ([].map (fun j => 2^j*205833091-1)) [37]) = true ∧
  (0 < 191724433 && checkKeep (2*191724433) (2^(5+1)*191724433-2) 128 ([].map (fun j => 2^j*191724433-1)) []) = true) ∧
  (validateWith rowTree180 wsTree180 = some [] ∧
  validateWith rowTree181 wsTree181 = some []))) ∧
  ((((0 < 255852511 && checkKeep (2*255852511) (2^(16+1)*255852511-2) 128 ([1].map (fun j => 2^j*255852511-1)) [14303,2953,22643,1427]) = true ∧
  validateWith rowTree182 wsTree182 = some []) ∧
  (validateWith rowTree183 wsTree183 = some [] ∧
  (0 < 322953733 && checkKeep (2*322953733) (2^(1+1)*322953733-2) 128 ([].map (fun j => 2^j*322953733-1)) []) = true)) ∧
  (((0 < 301569421 && checkKeep (2*301569421) (2^(5+1)*301569421-2) 128 ([1,3].map (fun j => 2^j*301569421-1)) []) = true ∧
  (0 < 237165431 && checkKeep (2*237165431) (2^(4+1)*237165431-2) 128 ([].map (fun j => 2^j*237165431-1)) [47521]) = true) ∧
  (validateWith rowTree184 wsTree184 = some [] ∧
  validateWith rowTree185 wsTree185 = some [])))) ∧
  (((((0 < 399458307 && checkKeep (2*399458307) (2^(5+1)*399458307-2) 128 ([].map (fun j => 2^j*399458307-1)) [151,53]) = true ∧
  validateWith rowTree186 wsTree186 = some []) ∧
  (validateWith rowTree187 wsTree187 = some [] ∧
  (0 < 476380369 && checkKeep (2*476380369) (2^(2+1)*476380369-2) 128 ([1].map (fun j => 2^j*476380369-1)) []) = true)) ∧
  (((0 < 443215217 && checkKeep (2*443215217) (2^(9+1)*443215217-2) 128 ([].map (fun j => 2^j*443215217-1)) [39293]) = true ∧
  validateWith rowTree188 wsTree188 = some []) ∧
  (validateWith rowTree189 wsTree189 = some [] ∧
  (0 < 615680543 && checkKeep (2*615680543) (2^(2+1)*615680543-2) 128 ([].map (fun j => 2^j*615680543-1)) []) = true))) ∧
  (((validateWith rowTree190 wsTree190 = some [] ∧
  validateWith rowTree191 wsTree191 = some []) ∧
  ((0 < 767113471 && checkKeep (2*767113471) (2^(3+1)*767113471-2) 128 ([3].map (fun j => 2^j*767113471-1)) []) = true ∧
  (0 < 653918207 && checkKeep (2*653918207) (2^(5+1)*653918207-2) 128 ([2].map (fun j => 2^j*653918207-1)) []) = true)) ∧
  (((0 < 566773357 && checkKeep (2*566773357) (2^(2+1)*566773357-2) 128 ([].map (fun j => 2^j*566773357-1)) []) = true ∧
  (0 < 375783377 && checkKeep (2*375783377) (2^(7+1)*375783377-2) 128 ([].map (fun j => 2^j*375783377-1)) [223,41201]) = true) ∧
  ((0 < 158109031 && checkKeep (2*158109031) (2^(8+1)*158109031-2) 128 ([3].map (fun j => 2^j*158109031-1)) [74527,5881]) = true ∧
  (0 < 25729057 && checkKeep (2*25729057) (2^(8+1)*25729057-2) 128 ([].map (fun j => 2^j*25729057-1)) [157]) = true))))))) ∧
  (((((((validateWith rowTree192 wsTree192 = some [] ∧
  validateWith rowTree193 wsTree193 = some []) ∧
  ((0 < 928980841 && checkKeep (2*928980841) (2^(9+1)*928980841-2) 128 ([1,5].map (fun j => 2^j*928980841-1)) [239,2221]) = true ∧
  validateWith rowTree194 wsTree194 = some [])) ∧
  ((validateWith rowTree195 wsTree195 = some [] ∧
  (0 < 1175068481 && checkKeep (2*1175068481) (2^(10+1)*1175068481-2) 128 ([].map (fun j => 2^j*1175068481-1)) [2677,83,73]) = true) ∧
  ((0 < 983784931 && checkKeep (2*983784931) (2^(2+1)*983784931-2) 128 ([1].map (fun j => 2^j*983784931-1)) []) = true ∧
  validateWith rowTree196 wsTree196 = some []))) ∧
  (((validateWith rowTree197 wsTree197 = some [] ∧
  (0 < 1298133421 && checkKeep (2*1298133421) (2^(1+1)*1298133421-2) 128 ([].map (fun j => 2^j*1298133421-1)) []) = true) ∧
  (validateWith rowTree198 wsTree198 = some [] ∧
  validateWith rowTree199 wsTree199 = some [])) ∧
  (((0 < 1606222327 && checkKeep (2*1606222327) (2^(6+1)*1606222327-2) 128 ([].map (fun j => 2^j*1606222327-1)) [3137]) = true ∧
  (0 < 1521087157 && checkKeep (2*1521087157) (2^(1+1)*1521087157-2) 128 ([1].map (fun j => 2^j*1521087157-1)) []) = true) ∧
  ((0 < 1230550681 && checkKeep (2*1230550681) (2^(3+1)*1230550681-2) 128 ([].map (fun j => 2^j*1230550681-1)) [53]) = true ∧
  validateWith rowTree200 wsTree200 = some [])))) ∧
  ((((validateWith rowTree201 wsTree201 = some [] ∧
  (0 < 1946523031 && checkKeep (2*1946523031) (2^(2+1)*1946523031-2) 128 ([].map (fun j => 2^j*1946523031-1)) []) = true) ∧
  (validateWith rowTree202 wsTree202 = some [] ∧
  validateWith rowTree203 wsTree203 = some [])) ∧
  (((0 < 2461120213 && checkKeep (2*2461120213) (2^(3+1)*2461120213-2) 128 ([].map (fun j => 2^j*2461120213-1)) [313]) = true ∧
  (0 < 2249797397 && checkKeep (2*2249797397) (2^(1+1)*2249797397-2) 128 ([].map (fun j => 2^j*2249797397-1)) []) = true) ∧
  (validateWith rowTree204 wsTree204 = some [] ∧
  validateWith rowTree205 wsTree205 = some []))) ∧
  ((((0 < 3005700547 && checkKeep (2*3005700547) (2^(2+1)*3005700547-2) 128 ([].map (fun j => 2^j*3005700547-1)) []) = true ∧
  validateWith rowTree206 wsTree206 = some []) ∧
  (validateWith rowTree207 wsTree207 = some [] ∧
  (0 < 3656777349 && checkKeep (2*3656777349) (2^(2+1)*3656777349-2) 128 ([].map (fun j => 2^j*3656777349-1)) []) = true)) ∧
  (((0 < 3209681953 && checkKeep (2*3209681953) (2^(7+1)*3209681953-2) 128 ([3].map (fun j => 2^j*3209681953-1)) [47]) = true ∧
  (0 < 2587297681 && checkKeep (2*2587297681) (2^(2+1)*2587297681-2) 128 ([].map (fun j => 2^j*2587297681-1)) []) = true) ∧
  ((0 < 1851070807 && checkKeep (2*1851070807) (2^(6+1)*1851070807-2) 128 ([].map (fun j => 2^j*1851070807-1)) [443]) = true ∧
  validateWith rowTree208 wsTree208 = some []))))) ∧
  (((((validateWith rowTree209 wsTree209 = some [] ∧
  (0 < 4693251599 && checkKeep (2*4693251599) (2^(4+1)*4693251599-2) 128 ([].map (fun j => 2^j*4693251599-1)) [46499]) = true) ∧
  (validateWith rowTree210 wsTree210 = some [] ∧
  validateWith rowTree211 wsTree211 = some [])) ∧
  (((0 < 5872360051 && checkKeep (2*5872360051) (2^(4+1)*5872360051-2) 128 ([1].map (fun j => 2^j*5872360051-1)) []) = true ∧
  (0 < 5065656163 && checkKeep (2*5065656163) (2^(16+1)*5065656163-2) 128 ([7].map (fun j => 2^j*5065656163-1)) []) = true) ∧
  (validateWith rowTree212 wsTree212 = some [] ∧
  validateWith rowTree213 wsTree213 = some []))) ∧
  ((((0 < 6647356843 && checkKeep (2*6647356843) (2^(6+1)*6647356843-2) 128 ([].map (fun j => 2^j*6647356843-1)) []) = true ∧
  validateWith rowTree214 wsTree214 = some []) ∧
  (validateWith rowTree215 wsTree215 = some [] ∧
  (0 < 8182546303 && checkKeep (2*8182546303) (2^(17+1)*8182546303-2) 128 ([].map (fun j => 2^j*8182546303-1)) []) = true)) ∧
  (((0 < 7539475753 && checkKeep (2*7539475753) (2^(1+1)*7539475753-2) 128 ([].map (fun j => 2^j*7539475753-1)) []) = true ∧
  (0 < 6298021129 && checkKeep (2*6298021129) (2^(11+1)*6298021129-2) 128 ([5].map (fun j => 2^j*6298021129-1)) [821,409]) = true) ∧
  (validateWith rowTree216 wsTree216 = some [] ∧
  validateWith rowTree217 wsTree217 = some [])))) ∧
  (((((0 < 10229846383 && checkKeep (2*10229846383) (2^(12+1)*10229846383-2) 128 ([11].map (fun j => 2^j*10229846383-1)) []) = true ∧
  validateWith rowTree218 wsTree218 = some []) ∧
  (validateWith rowTree219 wsTree219 = some [] ∧
  (0 < 12835070047 && checkKeep (2*12835070047) (2^(11+1)*12835070047-2) 128 ([].map (fun j => 2^j*12835070047-1)) [41]) = true)) ∧
  (((0 < 12021358207 && checkKeep (2*12021358207) (2^(8+1)*12021358207-2) 128 ([].map (fun j => 2^j*12021358207-1)) []) = true ∧
  validateWith rowTree220 wsTree220 = some []) ∧
  (validateWith rowTree221 wsTree221 = some [] ∧
  (0 < 16388555647 && checkKeep (2*16388555647) (2^(9+1)*16388555647-2) 128 ([].map (fun j => 2^j*16388555647-1)) []) = true))) ∧
  (((validateWith rowTree222 wsTree222 = some [] ∧
  validateWith rowTree223 wsTree223 = some []) ∧
  ((0 < 22146231171 && checkKeep (2*22146231171) (2^(3+1)*22146231171-2) 128 ([1].map (fun j => 2^j*22146231171-1)) []) = true ∧
  (0 < 19656657817 && checkKeep (2*19656657817) (2^(2+1)*19656657817-2) 128 ([1].map (fun j => 2^j*19656657817-1)) []) = true)) ∧
  (((0 < 14956622881 && checkKeep (2*14956622881) (2^(9+1)*14956622881-2) 128 ([].map (fun j => 2^j*14956622881-1)) [1135171]) = true ∧
  (0 < 9563274751 && checkKeep (2*9563274751) (2^(4+1)*9563274751-2) 128 ([1].map (fun j => 2^j*9563274751-1)) [433]) = true) ∧
  ((0 < 3903477211 && checkKeep (2*3903477211) (2^(1+1)*3903477211-2) 128 ([].map (fun j => 2^j*3903477211-1)) []) = true ∧
  validateWith rowTree224 wsTree224 = some [])))))) ∧
  ((((((validateWith rowTree225 wsTree225 = some [] ∧
  (0 < 27917234143 && checkKeep (2*27917234143) (2^(8+1)*27917234143-2) 128 ([].map (fun j => 2^j*27917234143-1)) []) = true) ∧
  (validateWith rowTree226 wsTree226 = some [] ∧
  validateWith rowTree227 wsTree227 = some [])) ∧
  (((0 < 40554600253 && checkKeep (2*40554600253) (2^(9+1)*40554600253-2) 128 ([].map (fun j => 2^j*40554600253-1)) [1021,199]) = true ∧
  (0 < 32771320789 && checkKeep (2*32771320789) (2^(1+1)*32771320789-2) 128 ([].map (fun j => 2^j*32771320789-1)) []) = true) ∧
  (validateWith rowTree228 wsTree228 = some [] ∧
  validateWith rowTree229 wsTree229 = some []))) ∧
  ((((0 < 53104842739 && checkKeep (2*53104842739) (2^(3+1)*53104842739-2) 128 ([3].map (fun j => 2^j*53104842739-1)) []) = true ∧
  validateWith rowTree230 wsTree230 = some []) ∧
  (validateWith rowTree231 wsTree231 = some [] ∧
  (0 < 75302592649 && checkKeep (2*75302592649) (2^(1+1)*75302592649-2) 128 ([].map (fun j => 2^j*75302592649-1)) []) = true)) ∧
  (((0 < 60775213663 && checkKeep (2*60775213663) (2^(9+1)*60775213663-2) 128 ([].map (fun j => 2^j*60775213663-1)) [326581,151]) = true ∧
  (0 < 48069613663 && checkKeep (2*48069613663) (2^(2+1)*48069613663-2) 128 ([].map (fun j => 2^j*48069613663-1)) []) = true) ∧
  (validateWith rowTree232 wsTree232 = some [] ∧
  validateWith rowTree233 wsTree233 = some [])))) ∧
  (((((0 < 97871202523 && checkKeep (2*97871202523) (2^(6+1)*97871202523-2) 128 ([].map (fun j => 2^j*97871202523-1)) [47]) = true ∧
  validateWith rowTree234 wsTree234 = some []) ∧
  (validateWith rowTree235 wsTree235 = some [] ∧
  (0 < 121562496833 && checkKeep (2*121562496833) (2^(6+1)*121562496833-2) 128 ([].map (fun j => 2^j*121562496833-1)) [269]) = true)) ∧
  (((0 < 105403239553 && checkKeep (2*105403239553) (2^(7+1)*105403239553-2) 128 ([].map (fun j => 2^j*105403239553-1)) [41]) = true ∧
  validateWith rowTree236 wsTree236 = some []) ∧
  (validateWith rowTree237 wsTree237 = some [] ∧
  (0 < 166531038943 && checkKeep (2*166531038943) (2^(5+1)*166531038943-2) 128 ([].map (fun j => 2^j*166531038943-1)) [373]) = true))) ∧
  (((validateWith rowTree238 wsTree238 = some [] ∧
  validateWith rowTree239 wsTree239 = some []) ∧
  ((0 < 243724819213 && checkKeep (2*243724819213) (2^(3+1)*243724819213-2) 128 ([].map (fun j => 2^j*243724819213-1)) []) = true ∧
  (0 < 205368334111 && checkKeep (2*205368334111) (2^(9+1)*205368334111-2) 128 ([5,9].map (fun j => 2^j*205368334111-1)) [41]) = true)) ∧
  (((0 < 149233336081 && checkKeep (2*149233336081) (2^(1+1)*149233336081-2) 128 ([].map (fun j => 2^j*149233336081-1)) []) = true ∧
  (0 < 81465325633 && checkKeep (2*81465325633) (2^(7+1)*81465325633-2) 128 ([].map (fun j => 2^j*81465325633-1)) [2251]) = true) ∧
  (validateWith rowTree240 wsTree240 = some [] ∧
  validateWith rowTree241 wsTree241 = some []))))) ∧
  ((((((0 < 332209330693 && checkKeep (2*332209330693) (2^(1+1)*332209330693-2) 128 ([].map (fun j => 2^j*332209330693-1)) []) = true ∧
  validateWith rowTree242 wsTree242 = some []) ∧
  (validateWith rowTree243 wsTree243 = some [] ∧
  (0 < 524690653183 && checkKeep (2*524690653183) (2^(6+1)*524690653183-2) 128 ([].map (fun j => 2^j*524690653183-1)) [3769]) = true)) ∧
  (((0 < 407511142177 && checkKeep (2*407511142177) (2^(1+1)*407511142177-2) 128 ([].map (fun j => 2^j*407511142177-1)) [137]) = true ∧
  validateWith rowTree244 wsTree244 = some []) ∧
  (validateWith rowTree245 wsTree245 = some [] ∧
  (0 < 844317267967 && checkKeep (2*844317267967) (2^(4+1)*844317267967-2) 128 ([].map (fun j => 2^j*844317267967-1)) [59093]) = true))) ∧
  (((validateWith rowTree246 wsTree246 = some [] ∧
  validateWith rowTree247 wsTree247 = some []) ∧
  ((0 < 1533657640201 && checkKeep (2*1533657640201) (2^(4+1)*1533657640201-2) 128 ([].map (fun j => 2^j*1533657640201-1)) [1951]) = true ∧
  (0 < 1058421093409 && checkKeep (2*1058421093409) (2^(8+1)*1058421093409-2) 128 ([1,5,7].map (fun j => 2^j*1058421093409-1)) []) = true)) ∧
  (((0 < 651219273127 && checkKeep (2*651219273127) (2^(5+1)*651219273127-2) 128 ([].map (fun j => 2^j*651219273127-1)) [839]) = true ∧
  validateWith rowTree248 wsTree248 = some []) ∧
  (validateWith rowTree249 wsTree249 = some [] ∧
  (0 < 2606726641663 && checkKeep (2*2606726641663) (2^(11+1)*2606726641663-2) 128 ([].map (fun j => 2^j*2606726641663-1)) [2341,17194081]) = true)))) ∧
  ((((validateWith rowTree250 wsTree250 = some [] ∧
  validateWith rowTree251 wsTree251 = some []) ∧
  ((0 < 6143350436137 && checkKeep (2*6143350436137) (2^(3+1)*6143350436137-2) 128 ([].map (fun j => 2^j*6143350436137-1)) []) = true ∧
  (0 < 3571255087489 && checkKeep (2*3571255087489) (2^(9+1)*3571255087489-2) 128 ([].map (fun j => 2^j*3571255087489-1)) [571,79,89,2539]) = true)) ∧
  ((validateWith rowTree252 wsTree252 = some [] ∧
  validateWith rowTree253 wsTree253 = some []) ∧
  ((0 < 14173350839551 && checkKeep (2*14173350839551) (2^(5+1)*14173350839551-2) 128 ([5].map (fun j => 2^j*14173350839551-1)) []) = true ∧
  validateWith rowTree254 wsTree254 = some []))) ∧
  (((validateWith rowTree255 wsTree255 = some [] ∧
  (0 < 70368206127103 && checkKeep (2*70368206127103) (2^(9+1)*70368206127103-2) 128 ([].map (fun j => 2^j*70368206127103-1)) [43,25793]) = true) ∧
  ((0 < 31118177410651 && checkKeep (2*31118177410651) (2^(4+1)*31118177410651-2) 128 ([].map (fun j => 2^j*31118177410651-1)) [127]) = true ∧
  (0 < 8460813581611 && checkKeep (2*8460813581611) (2^(1+1)*8460813581611-2) 128 ([].map (fun j => 2^j*8460813581611-1)) []) = true)) ∧
  (((0 < 1902549329383 && checkKeep (2*1902549329383) (2^(1+1)*1902549329383-2) 128 ([].map (fun j => 2^j*1902549329383-1)) []) = true ∧
  (0 < 274842255487 && checkKeep (2*274842255487) (2^(6+1)*274842255487-2) 128 ([].map (fun j => 2^j*274842255487-1)) []) = true) ∧
  ((0 < 25032708587 && checkKeep (2*25032708587) (2^(4+1)*25032708587-2) 128 ([].map (fun j => 2^j*25032708587-1)) [449]) = true ∧
  (0 < 824743363 && checkKeep (2*824743363) (2^(9+1)*824743363-2) 128 ([7].map (fun j => 2^j*824743363-1)) [47]) = true)))))))) :=
  ⟨⟨⟨⟨⟨⟨⟨by decide +kernel,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩,
  ⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩⟩,
  ⟨⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩,
  ⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩⟩⟩,
  ⟨⟨⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩,
  ⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩⟩,
  ⟨⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩,
  ⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩⟩⟩⟩,
  ⟨⟨⟨⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩,
  ⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩⟩,
  ⟨⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩,
  ⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩⟩⟩,
  ⟨⟨⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩,
  ⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩⟩,
  ⟨⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩,
  ⟨⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩⟩⟩⟩⟩

private theorem valid128 : Valid rowTree128 := valid_of_validateWith rowTree128 wsTree128 [] validFacts.1.1.1.1.1.1.1
private theorem valid129 : Valid rowTree129 := valid_of_validateWith rowTree129 wsTree129 [] validFacts.1.1.1.1.1.1.2.1
private theorem valid64 : Valid rowTree64 := valid_node validFacts.1.1.1.1.1.1.2.2 valid128 valid129
private theorem valid130 : Valid rowTree130 := valid_of_validateWith rowTree130 wsTree130 [] validFacts.1.1.1.1.1.2.1.1
private theorem valid131 : Valid rowTree131 := valid_of_validateWith rowTree131 wsTree131 [] validFacts.1.1.1.1.1.2.1.2
private theorem valid65 : Valid rowTree65 := valid_node validFacts.1.1.1.1.1.2.2.1 valid130 valid131
private theorem valid32 : Valid rowTree32 := valid_node validFacts.1.1.1.1.1.2.2.2 valid64 valid65
private theorem valid132 : Valid rowTree132 := valid_of_validateWith rowTree132 wsTree132 [] validFacts.1.1.1.1.2.1.1.1
private theorem valid133 : Valid rowTree133 := valid_of_validateWith rowTree133 wsTree133 [] validFacts.1.1.1.1.2.1.1.2
private theorem valid66 : Valid rowTree66 := valid_node validFacts.1.1.1.1.2.1.2.1 valid132 valid133
private theorem valid134 : Valid rowTree134 := valid_of_validateWith rowTree134 wsTree134 [] validFacts.1.1.1.1.2.1.2.2
private theorem valid135 : Valid rowTree135 := valid_of_validateWith rowTree135 wsTree135 [] validFacts.1.1.1.1.2.2.1.1
private theorem valid67 : Valid rowTree67 := valid_node validFacts.1.1.1.1.2.2.1.2 valid134 valid135
private theorem valid33 : Valid rowTree33 := valid_node validFacts.1.1.1.1.2.2.2.1 valid66 valid67
private theorem valid16 : Valid rowTree16 := valid_node validFacts.1.1.1.1.2.2.2.2 valid32 valid33
private theorem valid136 : Valid rowTree136 := valid_of_validateWith rowTree136 wsTree136 [] validFacts.1.1.1.2.1.1.1.1
private theorem valid137 : Valid rowTree137 := valid_of_validateWith rowTree137 wsTree137 [] validFacts.1.1.1.2.1.1.1.2
private theorem valid68 : Valid rowTree68 := valid_node validFacts.1.1.1.2.1.1.2.1 valid136 valid137
private theorem valid138 : Valid rowTree138 := valid_of_validateWith rowTree138 wsTree138 [] validFacts.1.1.1.2.1.1.2.2
private theorem valid139 : Valid rowTree139 := valid_of_validateWith rowTree139 wsTree139 [] validFacts.1.1.1.2.1.2.1.1
private theorem valid69 : Valid rowTree69 := valid_node validFacts.1.1.1.2.1.2.1.2 valid138 valid139
private theorem valid34 : Valid rowTree34 := valid_node validFacts.1.1.1.2.1.2.2.1 valid68 valid69
private theorem valid140 : Valid rowTree140 := valid_of_validateWith rowTree140 wsTree140 [] validFacts.1.1.1.2.1.2.2.2
private theorem valid141 : Valid rowTree141 := valid_of_validateWith rowTree141 wsTree141 [] validFacts.1.1.1.2.2.1.1.1
private theorem valid70 : Valid rowTree70 := valid_node validFacts.1.1.1.2.2.1.1.2 valid140 valid141
private theorem valid142 : Valid rowTree142 := valid_of_validateWith rowTree142 wsTree142 [] validFacts.1.1.1.2.2.1.2.1
private theorem valid143 : Valid rowTree143 := valid_of_validateWith rowTree143 wsTree143 [] validFacts.1.1.1.2.2.1.2.2
private theorem valid71 : Valid rowTree71 := valid_node validFacts.1.1.1.2.2.2.1.1 valid142 valid143
private theorem valid35 : Valid rowTree35 := valid_node validFacts.1.1.1.2.2.2.1.2 valid70 valid71
private theorem valid17 : Valid rowTree17 := valid_node validFacts.1.1.1.2.2.2.2.1 valid34 valid35
private theorem valid8 : Valid rowTree8 := valid_node validFacts.1.1.1.2.2.2.2.2 valid16 valid17
private theorem valid144 : Valid rowTree144 := valid_of_validateWith rowTree144 wsTree144 [] validFacts.1.1.2.1.1.1.1.1
private theorem valid145 : Valid rowTree145 := valid_of_validateWith rowTree145 wsTree145 [] validFacts.1.1.2.1.1.1.1.2
private theorem valid72 : Valid rowTree72 := valid_node validFacts.1.1.2.1.1.1.2.1 valid144 valid145
private theorem valid146 : Valid rowTree146 := valid_of_validateWith rowTree146 wsTree146 [] validFacts.1.1.2.1.1.1.2.2
private theorem valid147 : Valid rowTree147 := valid_of_validateWith rowTree147 wsTree147 [] validFacts.1.1.2.1.1.2.1.1
private theorem valid73 : Valid rowTree73 := valid_node validFacts.1.1.2.1.1.2.1.2 valid146 valid147
private theorem valid36 : Valid rowTree36 := valid_node validFacts.1.1.2.1.1.2.2.1 valid72 valid73
private theorem valid148 : Valid rowTree148 := valid_of_validateWith rowTree148 wsTree148 [] validFacts.1.1.2.1.1.2.2.2
private theorem valid149 : Valid rowTree149 := valid_of_validateWith rowTree149 wsTree149 [] validFacts.1.1.2.1.2.1.1.1
private theorem valid74 : Valid rowTree74 := valid_node validFacts.1.1.2.1.2.1.1.2 valid148 valid149
private theorem valid150 : Valid rowTree150 := valid_of_validateWith rowTree150 wsTree150 [] validFacts.1.1.2.1.2.1.2.1
private theorem valid151 : Valid rowTree151 := valid_of_validateWith rowTree151 wsTree151 [] validFacts.1.1.2.1.2.1.2.2
private theorem valid75 : Valid rowTree75 := valid_node validFacts.1.1.2.1.2.2.1.1 valid150 valid151
private theorem valid37 : Valid rowTree37 := valid_node validFacts.1.1.2.1.2.2.1.2 valid74 valid75
private theorem valid18 : Valid rowTree18 := valid_node validFacts.1.1.2.1.2.2.2.1 valid36 valid37
private theorem valid152 : Valid rowTree152 := valid_of_validateWith rowTree152 wsTree152 [] validFacts.1.1.2.1.2.2.2.2
private theorem valid153 : Valid rowTree153 := valid_of_validateWith rowTree153 wsTree153 [] validFacts.1.1.2.2.1.1.1.1
private theorem valid76 : Valid rowTree76 := valid_node validFacts.1.1.2.2.1.1.1.2 valid152 valid153
private theorem valid154 : Valid rowTree154 := valid_of_validateWith rowTree154 wsTree154 [] validFacts.1.1.2.2.1.1.2.1
private theorem valid155 : Valid rowTree155 := valid_of_validateWith rowTree155 wsTree155 [] validFacts.1.1.2.2.1.1.2.2
private theorem valid77 : Valid rowTree77 := valid_node validFacts.1.1.2.2.1.2.1.1 valid154 valid155
private theorem valid38 : Valid rowTree38 := valid_node validFacts.1.1.2.2.1.2.1.2 valid76 valid77
private theorem valid156 : Valid rowTree156 := valid_of_validateWith rowTree156 wsTree156 [] validFacts.1.1.2.2.1.2.2.1
private theorem valid157 : Valid rowTree157 := valid_of_validateWith rowTree157 wsTree157 [] validFacts.1.1.2.2.1.2.2.2
private theorem valid78 : Valid rowTree78 := valid_node validFacts.1.1.2.2.2.1.1.1 valid156 valid157
private theorem valid158 : Valid rowTree158 := valid_of_validateWith rowTree158 wsTree158 [] validFacts.1.1.2.2.2.1.1.2
private theorem valid159 : Valid rowTree159 := valid_of_validateWith rowTree159 wsTree159 [] validFacts.1.1.2.2.2.1.2.1
private theorem valid79 : Valid rowTree79 := valid_node validFacts.1.1.2.2.2.1.2.2 valid158 valid159
private theorem valid39 : Valid rowTree39 := valid_node validFacts.1.1.2.2.2.2.1.1 valid78 valid79
private theorem valid19 : Valid rowTree19 := valid_node validFacts.1.1.2.2.2.2.1.2 valid38 valid39
private theorem valid9 : Valid rowTree9 := valid_node validFacts.1.1.2.2.2.2.2.1 valid18 valid19
private theorem valid4 : Valid rowTree4 := valid_node validFacts.1.1.2.2.2.2.2.2 valid8 valid9
private theorem valid160 : Valid rowTree160 := valid_of_validateWith rowTree160 wsTree160 [] validFacts.1.2.1.1.1.1.1.1
private theorem valid161 : Valid rowTree161 := valid_of_validateWith rowTree161 wsTree161 [] validFacts.1.2.1.1.1.1.1.2
private theorem valid80 : Valid rowTree80 := valid_node validFacts.1.2.1.1.1.1.2.1 valid160 valid161
private theorem valid162 : Valid rowTree162 := valid_of_validateWith rowTree162 wsTree162 [] validFacts.1.2.1.1.1.1.2.2
private theorem valid163 : Valid rowTree163 := valid_of_validateWith rowTree163 wsTree163 [] validFacts.1.2.1.1.1.2.1.1
private theorem valid81 : Valid rowTree81 := valid_node validFacts.1.2.1.1.1.2.1.2 valid162 valid163
private theorem valid40 : Valid rowTree40 := valid_node validFacts.1.2.1.1.1.2.2.1 valid80 valid81
private theorem valid164 : Valid rowTree164 := valid_of_validateWith rowTree164 wsTree164 [] validFacts.1.2.1.1.1.2.2.2
private theorem valid165 : Valid rowTree165 := valid_of_validateWith rowTree165 wsTree165 [] validFacts.1.2.1.1.2.1.1.1
private theorem valid82 : Valid rowTree82 := valid_node validFacts.1.2.1.1.2.1.1.2 valid164 valid165
private theorem valid166 : Valid rowTree166 := valid_of_validateWith rowTree166 wsTree166 [] validFacts.1.2.1.1.2.1.2.1
private theorem valid167 : Valid rowTree167 := valid_of_validateWith rowTree167 wsTree167 [] validFacts.1.2.1.1.2.1.2.2
private theorem valid83 : Valid rowTree83 := valid_node validFacts.1.2.1.1.2.2.1.1 valid166 valid167
private theorem valid41 : Valid rowTree41 := valid_node validFacts.1.2.1.1.2.2.1.2 valid82 valid83
private theorem valid20 : Valid rowTree20 := valid_node validFacts.1.2.1.1.2.2.2.1 valid40 valid41
private theorem valid168 : Valid rowTree168 := valid_of_validateWith rowTree168 wsTree168 [] validFacts.1.2.1.1.2.2.2.2
private theorem valid169 : Valid rowTree169 := valid_of_validateWith rowTree169 wsTree169 [] validFacts.1.2.1.2.1.1.1.1
private theorem valid84 : Valid rowTree84 := valid_node validFacts.1.2.1.2.1.1.1.2 valid168 valid169
private theorem valid170 : Valid rowTree170 := valid_of_validateWith rowTree170 wsTree170 [] validFacts.1.2.1.2.1.1.2.1
private theorem valid171 : Valid rowTree171 := valid_of_validateWith rowTree171 wsTree171 [] validFacts.1.2.1.2.1.1.2.2
private theorem valid85 : Valid rowTree85 := valid_node validFacts.1.2.1.2.1.2.1.1 valid170 valid171
private theorem valid42 : Valid rowTree42 := valid_node validFacts.1.2.1.2.1.2.1.2 valid84 valid85
private theorem valid172 : Valid rowTree172 := valid_of_validateWith rowTree172 wsTree172 [] validFacts.1.2.1.2.1.2.2.1
private theorem valid173 : Valid rowTree173 := valid_of_validateWith rowTree173 wsTree173 [] validFacts.1.2.1.2.1.2.2.2
private theorem valid86 : Valid rowTree86 := valid_node validFacts.1.2.1.2.2.1.1.1 valid172 valid173
private theorem valid174 : Valid rowTree174 := valid_of_validateWith rowTree174 wsTree174 [] validFacts.1.2.1.2.2.1.1.2
private theorem valid175 : Valid rowTree175 := valid_of_validateWith rowTree175 wsTree175 [] validFacts.1.2.1.2.2.1.2.1
private theorem valid87 : Valid rowTree87 := valid_node validFacts.1.2.1.2.2.1.2.2 valid174 valid175
private theorem valid43 : Valid rowTree43 := valid_node validFacts.1.2.1.2.2.2.1.1 valid86 valid87
private theorem valid21 : Valid rowTree21 := valid_node validFacts.1.2.1.2.2.2.1.2 valid42 valid43
private theorem valid10 : Valid rowTree10 := valid_node validFacts.1.2.1.2.2.2.2.1 valid20 valid21
private theorem valid176 : Valid rowTree176 := valid_of_validateWith rowTree176 wsTree176 [] validFacts.1.2.1.2.2.2.2.2
private theorem valid177 : Valid rowTree177 := valid_of_validateWith rowTree177 wsTree177 [] validFacts.1.2.2.1.1.1.1.1
private theorem valid88 : Valid rowTree88 := valid_node validFacts.1.2.2.1.1.1.1.2 valid176 valid177
private theorem valid178 : Valid rowTree178 := valid_of_validateWith rowTree178 wsTree178 [] validFacts.1.2.2.1.1.1.2.1
private theorem valid179 : Valid rowTree179 := valid_of_validateWith rowTree179 wsTree179 [] validFacts.1.2.2.1.1.1.2.2
private theorem valid89 : Valid rowTree89 := valid_node validFacts.1.2.2.1.1.2.1.1 valid178 valid179
private theorem valid44 : Valid rowTree44 := valid_node validFacts.1.2.2.1.1.2.1.2 valid88 valid89
private theorem valid180 : Valid rowTree180 := valid_of_validateWith rowTree180 wsTree180 [] validFacts.1.2.2.1.1.2.2.1
private theorem valid181 : Valid rowTree181 := valid_of_validateWith rowTree181 wsTree181 [] validFacts.1.2.2.1.1.2.2.2
private theorem valid90 : Valid rowTree90 := valid_node validFacts.1.2.2.1.2.1.1.1 valid180 valid181
private theorem valid182 : Valid rowTree182 := valid_of_validateWith rowTree182 wsTree182 [] validFacts.1.2.2.1.2.1.1.2
private theorem valid183 : Valid rowTree183 := valid_of_validateWith rowTree183 wsTree183 [] validFacts.1.2.2.1.2.1.2.1
private theorem valid91 : Valid rowTree91 := valid_node validFacts.1.2.2.1.2.1.2.2 valid182 valid183
private theorem valid45 : Valid rowTree45 := valid_node validFacts.1.2.2.1.2.2.1.1 valid90 valid91
private theorem valid22 : Valid rowTree22 := valid_node validFacts.1.2.2.1.2.2.1.2 valid44 valid45
private theorem valid184 : Valid rowTree184 := valid_of_validateWith rowTree184 wsTree184 [] validFacts.1.2.2.1.2.2.2.1
private theorem valid185 : Valid rowTree185 := valid_of_validateWith rowTree185 wsTree185 [] validFacts.1.2.2.1.2.2.2.2
private theorem valid92 : Valid rowTree92 := valid_node validFacts.1.2.2.2.1.1.1.1 valid184 valid185
private theorem valid186 : Valid rowTree186 := valid_of_validateWith rowTree186 wsTree186 [] validFacts.1.2.2.2.1.1.1.2
private theorem valid187 : Valid rowTree187 := valid_of_validateWith rowTree187 wsTree187 [] validFacts.1.2.2.2.1.1.2.1
private theorem valid93 : Valid rowTree93 := valid_node validFacts.1.2.2.2.1.1.2.2 valid186 valid187
private theorem valid46 : Valid rowTree46 := valid_node validFacts.1.2.2.2.1.2.1.1 valid92 valid93
private theorem valid188 : Valid rowTree188 := valid_of_validateWith rowTree188 wsTree188 [] validFacts.1.2.2.2.1.2.1.2
private theorem valid189 : Valid rowTree189 := valid_of_validateWith rowTree189 wsTree189 [] validFacts.1.2.2.2.1.2.2.1
private theorem valid94 : Valid rowTree94 := valid_node validFacts.1.2.2.2.1.2.2.2 valid188 valid189
private theorem valid190 : Valid rowTree190 := valid_of_validateWith rowTree190 wsTree190 [] validFacts.1.2.2.2.2.1.1.1
private theorem valid191 : Valid rowTree191 := valid_of_validateWith rowTree191 wsTree191 [] validFacts.1.2.2.2.2.1.1.2
private theorem valid95 : Valid rowTree95 := valid_node validFacts.1.2.2.2.2.1.2.1 valid190 valid191
private theorem valid47 : Valid rowTree47 := valid_node validFacts.1.2.2.2.2.1.2.2 valid94 valid95
private theorem valid23 : Valid rowTree23 := valid_node validFacts.1.2.2.2.2.2.1.1 valid46 valid47
private theorem valid11 : Valid rowTree11 := valid_node validFacts.1.2.2.2.2.2.1.2 valid22 valid23
private theorem valid5 : Valid rowTree5 := valid_node validFacts.1.2.2.2.2.2.2.1 valid10 valid11
private theorem valid2 : Valid rowTree2 := valid_node validFacts.1.2.2.2.2.2.2.2 valid4 valid5
private theorem valid192 : Valid rowTree192 := valid_of_validateWith rowTree192 wsTree192 [] validFacts.2.1.1.1.1.1.1.1
private theorem valid193 : Valid rowTree193 := valid_of_validateWith rowTree193 wsTree193 [] validFacts.2.1.1.1.1.1.1.2
private theorem valid96 : Valid rowTree96 := valid_node validFacts.2.1.1.1.1.1.2.1 valid192 valid193
private theorem valid194 : Valid rowTree194 := valid_of_validateWith rowTree194 wsTree194 [] validFacts.2.1.1.1.1.1.2.2
private theorem valid195 : Valid rowTree195 := valid_of_validateWith rowTree195 wsTree195 [] validFacts.2.1.1.1.1.2.1.1
private theorem valid97 : Valid rowTree97 := valid_node validFacts.2.1.1.1.1.2.1.2 valid194 valid195
private theorem valid48 : Valid rowTree48 := valid_node validFacts.2.1.1.1.1.2.2.1 valid96 valid97
private theorem valid196 : Valid rowTree196 := valid_of_validateWith rowTree196 wsTree196 [] validFacts.2.1.1.1.1.2.2.2
private theorem valid197 : Valid rowTree197 := valid_of_validateWith rowTree197 wsTree197 [] validFacts.2.1.1.1.2.1.1.1
private theorem valid98 : Valid rowTree98 := valid_node validFacts.2.1.1.1.2.1.1.2 valid196 valid197
private theorem valid198 : Valid rowTree198 := valid_of_validateWith rowTree198 wsTree198 [] validFacts.2.1.1.1.2.1.2.1
private theorem valid199 : Valid rowTree199 := valid_of_validateWith rowTree199 wsTree199 [] validFacts.2.1.1.1.2.1.2.2
private theorem valid99 : Valid rowTree99 := valid_node validFacts.2.1.1.1.2.2.1.1 valid198 valid199
private theorem valid49 : Valid rowTree49 := valid_node validFacts.2.1.1.1.2.2.1.2 valid98 valid99
private theorem valid24 : Valid rowTree24 := valid_node validFacts.2.1.1.1.2.2.2.1 valid48 valid49
private theorem valid200 : Valid rowTree200 := valid_of_validateWith rowTree200 wsTree200 [] validFacts.2.1.1.1.2.2.2.2
private theorem valid201 : Valid rowTree201 := valid_of_validateWith rowTree201 wsTree201 [] validFacts.2.1.1.2.1.1.1.1
private theorem valid100 : Valid rowTree100 := valid_node validFacts.2.1.1.2.1.1.1.2 valid200 valid201
private theorem valid202 : Valid rowTree202 := valid_of_validateWith rowTree202 wsTree202 [] validFacts.2.1.1.2.1.1.2.1
private theorem valid203 : Valid rowTree203 := valid_of_validateWith rowTree203 wsTree203 [] validFacts.2.1.1.2.1.1.2.2
private theorem valid101 : Valid rowTree101 := valid_node validFacts.2.1.1.2.1.2.1.1 valid202 valid203
private theorem valid50 : Valid rowTree50 := valid_node validFacts.2.1.1.2.1.2.1.2 valid100 valid101
private theorem valid204 : Valid rowTree204 := valid_of_validateWith rowTree204 wsTree204 [] validFacts.2.1.1.2.1.2.2.1
private theorem valid205 : Valid rowTree205 := valid_of_validateWith rowTree205 wsTree205 [] validFacts.2.1.1.2.1.2.2.2
private theorem valid102 : Valid rowTree102 := valid_node validFacts.2.1.1.2.2.1.1.1 valid204 valid205
private theorem valid206 : Valid rowTree206 := valid_of_validateWith rowTree206 wsTree206 [] validFacts.2.1.1.2.2.1.1.2
private theorem valid207 : Valid rowTree207 := valid_of_validateWith rowTree207 wsTree207 [] validFacts.2.1.1.2.2.1.2.1
private theorem valid103 : Valid rowTree103 := valid_node validFacts.2.1.1.2.2.1.2.2 valid206 valid207
private theorem valid51 : Valid rowTree51 := valid_node validFacts.2.1.1.2.2.2.1.1 valid102 valid103
private theorem valid25 : Valid rowTree25 := valid_node validFacts.2.1.1.2.2.2.1.2 valid50 valid51
private theorem valid12 : Valid rowTree12 := valid_node validFacts.2.1.1.2.2.2.2.1 valid24 valid25
private theorem valid208 : Valid rowTree208 := valid_of_validateWith rowTree208 wsTree208 [] validFacts.2.1.1.2.2.2.2.2
private theorem valid209 : Valid rowTree209 := valid_of_validateWith rowTree209 wsTree209 [] validFacts.2.1.2.1.1.1.1.1
private theorem valid104 : Valid rowTree104 := valid_node validFacts.2.1.2.1.1.1.1.2 valid208 valid209
private theorem valid210 : Valid rowTree210 := valid_of_validateWith rowTree210 wsTree210 [] validFacts.2.1.2.1.1.1.2.1
private theorem valid211 : Valid rowTree211 := valid_of_validateWith rowTree211 wsTree211 [] validFacts.2.1.2.1.1.1.2.2
private theorem valid105 : Valid rowTree105 := valid_node validFacts.2.1.2.1.1.2.1.1 valid210 valid211
private theorem valid52 : Valid rowTree52 := valid_node validFacts.2.1.2.1.1.2.1.2 valid104 valid105
private theorem valid212 : Valid rowTree212 := valid_of_validateWith rowTree212 wsTree212 [] validFacts.2.1.2.1.1.2.2.1
private theorem valid213 : Valid rowTree213 := valid_of_validateWith rowTree213 wsTree213 [] validFacts.2.1.2.1.1.2.2.2
private theorem valid106 : Valid rowTree106 := valid_node validFacts.2.1.2.1.2.1.1.1 valid212 valid213
private theorem valid214 : Valid rowTree214 := valid_of_validateWith rowTree214 wsTree214 [] validFacts.2.1.2.1.2.1.1.2
private theorem valid215 : Valid rowTree215 := valid_of_validateWith rowTree215 wsTree215 [] validFacts.2.1.2.1.2.1.2.1
private theorem valid107 : Valid rowTree107 := valid_node validFacts.2.1.2.1.2.1.2.2 valid214 valid215
private theorem valid53 : Valid rowTree53 := valid_node validFacts.2.1.2.1.2.2.1.1 valid106 valid107
private theorem valid26 : Valid rowTree26 := valid_node validFacts.2.1.2.1.2.2.1.2 valid52 valid53
private theorem valid216 : Valid rowTree216 := valid_of_validateWith rowTree216 wsTree216 [] validFacts.2.1.2.1.2.2.2.1
private theorem valid217 : Valid rowTree217 := valid_of_validateWith rowTree217 wsTree217 [] validFacts.2.1.2.1.2.2.2.2
private theorem valid108 : Valid rowTree108 := valid_node validFacts.2.1.2.2.1.1.1.1 valid216 valid217
private theorem valid218 : Valid rowTree218 := valid_of_validateWith rowTree218 wsTree218 [] validFacts.2.1.2.2.1.1.1.2
private theorem valid219 : Valid rowTree219 := valid_of_validateWith rowTree219 wsTree219 [] validFacts.2.1.2.2.1.1.2.1
private theorem valid109 : Valid rowTree109 := valid_node validFacts.2.1.2.2.1.1.2.2 valid218 valid219
private theorem valid54 : Valid rowTree54 := valid_node validFacts.2.1.2.2.1.2.1.1 valid108 valid109
private theorem valid220 : Valid rowTree220 := valid_of_validateWith rowTree220 wsTree220 [] validFacts.2.1.2.2.1.2.1.2
private theorem valid221 : Valid rowTree221 := valid_of_validateWith rowTree221 wsTree221 [] validFacts.2.1.2.2.1.2.2.1
private theorem valid110 : Valid rowTree110 := valid_node validFacts.2.1.2.2.1.2.2.2 valid220 valid221
private theorem valid222 : Valid rowTree222 := valid_of_validateWith rowTree222 wsTree222 [] validFacts.2.1.2.2.2.1.1.1
private theorem valid223 : Valid rowTree223 := valid_of_validateWith rowTree223 wsTree223 [] validFacts.2.1.2.2.2.1.1.2
private theorem valid111 : Valid rowTree111 := valid_node validFacts.2.1.2.2.2.1.2.1 valid222 valid223
private theorem valid55 : Valid rowTree55 := valid_node validFacts.2.1.2.2.2.1.2.2 valid110 valid111
private theorem valid27 : Valid rowTree27 := valid_node validFacts.2.1.2.2.2.2.1.1 valid54 valid55
private theorem valid13 : Valid rowTree13 := valid_node validFacts.2.1.2.2.2.2.1.2 valid26 valid27
private theorem valid6 : Valid rowTree6 := valid_node validFacts.2.1.2.2.2.2.2.1 valid12 valid13
private theorem valid224 : Valid rowTree224 := valid_of_validateWith rowTree224 wsTree224 [] validFacts.2.1.2.2.2.2.2.2
private theorem valid225 : Valid rowTree225 := valid_of_validateWith rowTree225 wsTree225 [] validFacts.2.2.1.1.1.1.1.1
private theorem valid112 : Valid rowTree112 := valid_node validFacts.2.2.1.1.1.1.1.2 valid224 valid225
private theorem valid226 : Valid rowTree226 := valid_of_validateWith rowTree226 wsTree226 [] validFacts.2.2.1.1.1.1.2.1
private theorem valid227 : Valid rowTree227 := valid_of_validateWith rowTree227 wsTree227 [] validFacts.2.2.1.1.1.1.2.2
private theorem valid113 : Valid rowTree113 := valid_node validFacts.2.2.1.1.1.2.1.1 valid226 valid227
private theorem valid56 : Valid rowTree56 := valid_node validFacts.2.2.1.1.1.2.1.2 valid112 valid113
private theorem valid228 : Valid rowTree228 := valid_of_validateWith rowTree228 wsTree228 [] validFacts.2.2.1.1.1.2.2.1
private theorem valid229 : Valid rowTree229 := valid_of_validateWith rowTree229 wsTree229 [] validFacts.2.2.1.1.1.2.2.2
private theorem valid114 : Valid rowTree114 := valid_node validFacts.2.2.1.1.2.1.1.1 valid228 valid229
private theorem valid230 : Valid rowTree230 := valid_of_validateWith rowTree230 wsTree230 [] validFacts.2.2.1.1.2.1.1.2
private theorem valid231 : Valid rowTree231 := valid_of_validateWith rowTree231 wsTree231 [] validFacts.2.2.1.1.2.1.2.1
private theorem valid115 : Valid rowTree115 := valid_node validFacts.2.2.1.1.2.1.2.2 valid230 valid231
private theorem valid57 : Valid rowTree57 := valid_node validFacts.2.2.1.1.2.2.1.1 valid114 valid115
private theorem valid28 : Valid rowTree28 := valid_node validFacts.2.2.1.1.2.2.1.2 valid56 valid57
private theorem valid232 : Valid rowTree232 := valid_of_validateWith rowTree232 wsTree232 [] validFacts.2.2.1.1.2.2.2.1
private theorem valid233 : Valid rowTree233 := valid_of_validateWith rowTree233 wsTree233 [] validFacts.2.2.1.1.2.2.2.2
private theorem valid116 : Valid rowTree116 := valid_node validFacts.2.2.1.2.1.1.1.1 valid232 valid233
private theorem valid234 : Valid rowTree234 := valid_of_validateWith rowTree234 wsTree234 [] validFacts.2.2.1.2.1.1.1.2
private theorem valid235 : Valid rowTree235 := valid_of_validateWith rowTree235 wsTree235 [] validFacts.2.2.1.2.1.1.2.1
private theorem valid117 : Valid rowTree117 := valid_node validFacts.2.2.1.2.1.1.2.2 valid234 valid235
private theorem valid58 : Valid rowTree58 := valid_node validFacts.2.2.1.2.1.2.1.1 valid116 valid117
private theorem valid236 : Valid rowTree236 := valid_of_validateWith rowTree236 wsTree236 [] validFacts.2.2.1.2.1.2.1.2
private theorem valid237 : Valid rowTree237 := valid_of_validateWith rowTree237 wsTree237 [] validFacts.2.2.1.2.1.2.2.1
private theorem valid118 : Valid rowTree118 := valid_node validFacts.2.2.1.2.1.2.2.2 valid236 valid237
private theorem valid238 : Valid rowTree238 := valid_of_validateWith rowTree238 wsTree238 [] validFacts.2.2.1.2.2.1.1.1
private theorem valid239 : Valid rowTree239 := valid_of_validateWith rowTree239 wsTree239 [] validFacts.2.2.1.2.2.1.1.2
private theorem valid119 : Valid rowTree119 := valid_node validFacts.2.2.1.2.2.1.2.1 valid238 valid239
private theorem valid59 : Valid rowTree59 := valid_node validFacts.2.2.1.2.2.1.2.2 valid118 valid119
private theorem valid29 : Valid rowTree29 := valid_node validFacts.2.2.1.2.2.2.1.1 valid58 valid59
private theorem valid14 : Valid rowTree14 := valid_node validFacts.2.2.1.2.2.2.1.2 valid28 valid29
private theorem valid240 : Valid rowTree240 := valid_of_validateWith rowTree240 wsTree240 [] validFacts.2.2.1.2.2.2.2.1
private theorem valid241 : Valid rowTree241 := valid_of_validateWith rowTree241 wsTree241 [] validFacts.2.2.1.2.2.2.2.2
private theorem valid120 : Valid rowTree120 := valid_node validFacts.2.2.2.1.1.1.1.1 valid240 valid241
private theorem valid242 : Valid rowTree242 := valid_of_validateWith rowTree242 wsTree242 [] validFacts.2.2.2.1.1.1.1.2
private theorem valid243 : Valid rowTree243 := valid_of_validateWith rowTree243 wsTree243 [] validFacts.2.2.2.1.1.1.2.1
private theorem valid121 : Valid rowTree121 := valid_node validFacts.2.2.2.1.1.1.2.2 valid242 valid243
private theorem valid60 : Valid rowTree60 := valid_node validFacts.2.2.2.1.1.2.1.1 valid120 valid121
private theorem valid244 : Valid rowTree244 := valid_of_validateWith rowTree244 wsTree244 [] validFacts.2.2.2.1.1.2.1.2
private theorem valid245 : Valid rowTree245 := valid_of_validateWith rowTree245 wsTree245 [] validFacts.2.2.2.1.1.2.2.1
private theorem valid122 : Valid rowTree122 := valid_node validFacts.2.2.2.1.1.2.2.2 valid244 valid245
private theorem valid246 : Valid rowTree246 := valid_of_validateWith rowTree246 wsTree246 [] validFacts.2.2.2.1.2.1.1.1
private theorem valid247 : Valid rowTree247 := valid_of_validateWith rowTree247 wsTree247 [] validFacts.2.2.2.1.2.1.1.2
private theorem valid123 : Valid rowTree123 := valid_node validFacts.2.2.2.1.2.1.2.1 valid246 valid247
private theorem valid61 : Valid rowTree61 := valid_node validFacts.2.2.2.1.2.1.2.2 valid122 valid123
private theorem valid30 : Valid rowTree30 := valid_node validFacts.2.2.2.1.2.2.1.1 valid60 valid61
private theorem valid248 : Valid rowTree248 := valid_of_validateWith rowTree248 wsTree248 [] validFacts.2.2.2.1.2.2.1.2
private theorem valid249 : Valid rowTree249 := valid_of_validateWith rowTree249 wsTree249 [] validFacts.2.2.2.1.2.2.2.1
private theorem valid124 : Valid rowTree124 := valid_node validFacts.2.2.2.1.2.2.2.2 valid248 valid249
private theorem valid250 : Valid rowTree250 := valid_of_validateWith rowTree250 wsTree250 [] validFacts.2.2.2.2.1.1.1.1
private theorem valid251 : Valid rowTree251 := valid_of_validateWith rowTree251 wsTree251 [] validFacts.2.2.2.2.1.1.1.2
private theorem valid125 : Valid rowTree125 := valid_node validFacts.2.2.2.2.1.1.2.1 valid250 valid251
private theorem valid62 : Valid rowTree62 := valid_node validFacts.2.2.2.2.1.1.2.2 valid124 valid125
private theorem valid252 : Valid rowTree252 := valid_of_validateWith rowTree252 wsTree252 [] validFacts.2.2.2.2.1.2.1.1
private theorem valid253 : Valid rowTree253 := valid_of_validateWith rowTree253 wsTree253 [] validFacts.2.2.2.2.1.2.1.2
private theorem valid126 : Valid rowTree126 := valid_node validFacts.2.2.2.2.1.2.2.1 valid252 valid253
private theorem valid254 : Valid rowTree254 := valid_of_validateWith rowTree254 wsTree254 [] validFacts.2.2.2.2.1.2.2.2
private theorem valid255 : Valid rowTree255 := valid_of_validateWith rowTree255 wsTree255 [] validFacts.2.2.2.2.2.1.1.1
private theorem valid127 : Valid rowTree127 := valid_node validFacts.2.2.2.2.2.1.1.2 valid254 valid255
private theorem valid63 : Valid rowTree63 := valid_node validFacts.2.2.2.2.2.1.2.1 valid126 valid127
private theorem valid31 : Valid rowTree31 := valid_node validFacts.2.2.2.2.2.1.2.2 valid62 valid63
private theorem valid15 : Valid rowTree15 := valid_node validFacts.2.2.2.2.2.2.1.1 valid30 valid31
private theorem valid7 : Valid rowTree7 := valid_node validFacts.2.2.2.2.2.2.1.2 valid14 valid15
private theorem valid3 : Valid rowTree3 := valid_node validFacts.2.2.2.2.2.2.2.1 valid6 valid7
private theorem valid1 : Valid rowTree1 := valid_node validFacts.2.2.2.2.2.2.2.2 valid2 valid3

theorem all_checked : Valid table := valid1

namespace Fast
open Core243Event

def window (lo hi : Nat) (ps : List Nat) : List Nat :=
  ps.filter (fun p => lo-1 < p && p ≤ hi)

def rowShape (parts : List Nat) (d : Nat) : Bool :=
  match parts with
  | [] => d % 3 != 0
  | _ :: _ => validShape parts (2*d-1)

def row (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  if hi+1 < 2*d then [] else
  if d = 0 then [] else
  let shape := rowShape s.parts d
  if !shape then [] else
  let fixedOK := fun p => !(excluded present).contains p
  let fallback := fun (_ : Unit) =>
    if 661 < lo then scan (lo-1) hi (fun _ => true) 128 (2*d)
    else scan (lo-1) hi fixedOK 128 (2*d)
  match lookup d table with
  | some (H, ps) =>
    if hi ≤ H then
      if 661 < lo then window lo hi ps
      else ps.filter (fun p => lo-1 < p && p ≤ hi && fixedOK p)
    else fallback ()
  | none => fallback ()

def walk (emitRow : Nat → List Nat) (H : Nat) : List Nat → Nat → List Nat
  | [], d => emitRow d
  | c :: cs, d =>
    let left := walk emitRow H cs d
    let z := c * d
    if z ≤ H then left ++ walk emitRow H cs z else left

private theorem val_double (k n : Nat) : valuation 3 k (2*n) = valuation 3 k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [valuation]
    by_cases e : n % 3 = 0
    · have f : (2*n) % 3 = 0 := by omega
      simp only [e, f, if_pos, show 2*n/3 = 2*(n/3) by omega, ih]
    · have f : (2*n) % 3 ≠ 0 := by omega
      simp only [e, f, if_false]

private theorem shape_double (parts : List Nat) (z : Nat) :
    validShape parts (2*z-1) = validShape parts (z-1) := by
  by_cases h : z = 0
  · simp [h]
  · simp only [validShape, Nat.sub_add_cancel (by omega : 1 ≤ 2*z), Nat.sub_add_cancel (by omega : 1 ≤ z), val_double]

private theorem far_fixed (present : Bool) {p : Nat} (large : 661 < p) :
    (excluded present).contains p = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hm := List.contains_iff_mem.mp h
  have all : ((excluded present).all (fun r => decide (r ≤ 661))) = true := by
    cases present <;> decide
  have hs := of_decide_eq_true (List.all_eq_true.mp all p hm)
  omega

private theorem shape_at (d : Nat) (pos : d ≠ 0) (parts : List Nat) :
    rowShape parts d = validShape parts (2*d-1) := by
  unfold rowShape
  cases parts with
  | cons => rfl
  | nil =>
    simp only [validShape, Nat.sub_add_cancel (by omega : 1 ≤ 2*d), val_double]
    change (d % 3 != 0) = (valuation 3 (127+1) d == 0 || ([] : List Nat).contains (valuation 3 (127+1) d))
    rw [valuation]
    by_cases e : d % 3 = 0 <;> simp [e]

private theorem shape_of_mem_doubles (parts : List Nat) {hi : Nat} :
    ∀ k z p, 0 < z → p ∈ (doubles (hi+1) k z).map (fun x => x - 1) →
      validShape parts p = validShape parts (z - 1) := by
  intro k
  induction k with
  | zero => intro _ _ _ h; simp [doubles] at h
  | succ k ih =>
    intro z p hz hp
    by_cases h : z ≤ hi + 1
    · simp only [doubles, h, if_true, List.map_cons, List.mem_cons] at hp
      rcases hp with rfl | htail
      · rfl
      · exact (ih (2*z) p (by omega) htail).trans (shape_double parts z)
    · simp only [doubles, h, if_false, List.map_nil, List.not_mem_nil] at hp

private theorem row_bounds (present : Bool) (s : Node) (lo hi d p : Nat)
    (hp : p ∈ row present s lo hi d) : lo ≤ p ∧ p ≤ hi := by
  unfold row at hp
  split at hp
  · simp at hp
  split at hp
  · simp at hp
  dsimp only at hp
  split at hp
  · simp at hp
  split at hp
  · split at hp
    · split at hp
      · simp only [window, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hp; omega
      · simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hp; omega
    · split at hp
      · rw [scan_eq] at hp; simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hp; omega
      · rw [scan_eq] at hp; simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hp; omega
  · split at hp
    · rw [scan_eq] at hp; simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hp; omega
    · rw [scan_eq] at hp; simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hp; omega

private theorem row_complete (present : Bool) (s : Node) (lo hi d p : Nat)
    (hd : 0 < d) (hmem : p ∈ (doubles (hi+1) 128 (2*d)).map (fun x => x - 1))
    (hlo : lo - 1 < p) (hhi : p ≤ hi) (hpr : p.Prime)
    (hexcl : (excluded present).contains p = false) (hsh : validShape s.parts p = true) :
    p ∈ row present s lo hi d := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem
  have hxb := doubles_le hx
  have h2d : ¬ (hi + 1 < 2 * d) := by omega
  have hd0 : d ≠ 0 := by omega
  have hsh0 : rowShape s.parts d = true := by
    rw [shape_at d hd0 s.parts]
    have hmap : x - 1 ∈ (doubles (hi+1) 128 (2*d)).map (fun y => y - 1) := List.mem_map.mpr ⟨x, hx, rfl⟩
    rw [← shape_of_mem_doubles s.parts 128 (2*d) (x - 1) (by omega) hmap]
    exact hsh
  unfold row
  simp only [h2d, hd0, hsh0, Bool.not_true, Bool.false_eq_true, if_false]
  cases hlu : lookup d table with
  | none =>
    dsimp only
    split
    · rw [scan_eq]; simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨List.mem_map.mpr ⟨x, hx, rfl⟩, ⟨hlo, hhi⟩, trivial⟩
    · rw [scan_eq]; simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨List.mem_map.mpr ⟨x, hx, rfl⟩, ⟨hlo, hhi⟩, by simpa using hexcl⟩
  | some val =>
    obtain ⟨H, ps⟩ := val
    dsimp only
    by_cases hfit : hi ≤ H
    · simp only [hfit, if_true]
      have hxH : x ∈ doubles (H+1) 128 (2*d) := doubles_mono (by omega) 128 (2*d) x hx
      have hps : x - 1 ∈ ps := all_checked d H ps hlu (x - 1) (List.mem_map.mpr ⟨x, hxH, rfl⟩) hpr
      split
      · simp only [window, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hps, hlo, hhi⟩
      · simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hps, ⟨hlo, hhi⟩, by simpa using hexcl⟩
    · simp only [hfit, if_false]
      split
      · rw [scan_eq]; simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨List.mem_map.mpr ⟨x, hx, rfl⟩, ⟨hlo, hhi⟩, trivial⟩
      · rw [scan_eq]; simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨List.mem_map.mpr ⟨x, hx, rfl⟩, ⟨hlo, hhi⟩, by simpa using hexcl⟩

private theorem products_pos {U : Nat} {xs : List Nat} (positive : ∀ c ∈ xs, 0 < c)
    {u : Nat} (mem : u ∈ products U xs) : 0 < u := by
  induction xs generalizing u with
  | nil =>
    by_cases hu : 1 ≤ U
    · simp [products, hu] at mem; omega
    · simp [products, hu] at mem
  | cons c cs ih =>
    rw [products, List.mem_append] at mem
    have tail : ∀ r ∈ cs, 0 < r := fun r hr => positive r (List.mem_cons_of_mem _ hr)
    rcases mem with left | right
    · exact ih tail left
    · obtain ⟨v, hv, eq⟩ := List.mem_map.mp (List.mem_filter.mp right).1
      rw [← eq]; exact Nat.mul_pos (positive c (by simp)) (ih tail hv)

private theorem flat_filter {α β : Type} (xs : List α) (check : α → Bool) (f : α → List β)
    (empty : ∀ x, check x = false → f x = []) :
    (xs.filter check).flatMap f = xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : check x <;> simp [h, ih, empty]

private theorem walk_eq (emitRow : Nat → List Nat) (H U : Nat) (upper : H ≤ U) (up : 0 < U)
    (dead : ∀ k, H < k → emitRow k = []) (xs : List Nat) (positive : ∀ c ∈ xs, 0 < c)
    (d : Nat) (dpos : 0 < d) :
    walk emitRow H xs d = (products U xs).flatMap (fun u => emitRow (d * u)) := by
  induction xs generalizing d with
  | nil => simp [walk, products, show 1 ≤ U by omega]
  | cons c cs ih =>
    have tail : ∀ r ∈ cs, 0 < r := fun r hr => positive r (List.mem_cons_of_mem _ hr)
    have cp := positive c (by simp)
    rw [walk, products, List.flatMap_append, ih tail d dpos]
    have ignored (x : Nat) (no : decide (x ≤ U) = false) : emitRow (d * x) = [] := by
      apply dead
      have big := of_decide_eq_false no
      have le : x ≤ d * x := by simpa only [one_mul] using Nat.mul_le_mul_right x (show 1 ≤ d by omega)
      omega
    rw [flat_filter _ _ _ ignored, List.flatMap_map]
    by_cases yes : c * d ≤ H
    · rw [if_pos yes, ih tail (c * d) (Nat.mul_pos cp dpos)]
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    · rw [if_neg yes]
      have empty : (products U cs).flatMap (fun x => emitRow (d * (c * x))) = [] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro x hx
        apply dead
        have xp := products_pos tail hx
        have le := Nat.mul_le_mul_left (c * d) (show 1 ≤ x by omega)
        calc
          H < c * d := Nat.lt_of_not_ge yes
          _ ≤ (c * d) * x := by simpa only [mul_one] using le
          _ = d * (c * x) := by ac_rfl
      rw [empty, List.append_nil]

def emit (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  match s.parts with
  | [] => row present s lo hi d
  | _ :: _ => (List.range (s.parts.sum + 1)).flatMap (fun j => row present s lo hi (3^j * d))

private theorem emit_eq (present : Bool) (s : Node) (lo hi d : Nat) :
    emit present s lo hi d = (List.range (s.parts.sum + 1)).flatMap (fun j => row present s lo hi (3^j * d)) := by
  unfold emit
  cases hp : s.parts with
  | nil => simp
  | cons j js => rfl

private theorem emit_dead (present : Bool) (s : Node) (lo hi d : Nat) (large : (hi + 1) / 2 < d) :
    emit present s lo hi d = [] := by
  have out : hi + 1 < 2 * d := by omega
  unfold emit
  split
  · simp only [row, out, if_true]
  · apply List.flatMap_eq_nil_iff.mpr
    intro x _
    have positive : 1 ≤ 3 ^ x := Nat.one_le_pow x 3 (by decide)
    have le : d ≤ 3 ^ x * d := by simpa only [one_mul] using Nat.mul_le_mul_right d positive
    simp only [row, show hi + 1 < 2 * (3 ^ x * d) by omega, if_true]

def choicesRow (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  let all := (Core243Event.products (hi+1) s.openPrimes).flatMap (fun d => (List.range (s.parts.sum+1)).flatMap
    (fun j => row present s lo hi (3^j * d)))
  all.insertionSort (· ≤ ·)

def choices (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  if s.openPrimes.contains 0 then choicesRow present s lo hi else
  (walk (emit present s lo hi) ((hi+1)/2) s.openPrimes 1).insertionSort (· ≤ ·)

theorem choices_eq (present : Bool) (s : Node) (lo hi : Nat) :
    choices present s lo hi = choicesRow present s lo hi := by
  unfold choices
  split
  · rfl
  · rename_i h
    have positive : ∀ r ∈ s.openPrimes, 0 < r := by
      intro r hr
      by_contra! no
      have eq : r = 0 := by omega
      exact h (List.contains_iff_mem.mpr (eq ▸ hr))
    rw [walk_eq _ _ (hi+1) (by omega) (by omega) (emit_dead _ _ _ _) _ positive 1 (by decide)]
    simp only [one_mul, choicesRow, emit_eq]

theorem choices_pairwise (present : Bool) (s : Node) (lo hi : Nat) :
    (choices present s lo hi).Pairwise (· ≤ ·) := by
  rw [choices_eq, choicesRow]
  exact List.pairwise_insertionSort _ _

theorem choices_bounds (present : Bool) (s : Node) (lo hi p : Nat)
    (hp : p ∈ choices present s lo hi) : lo ≤ p ∧ p ≤ hi := by
  rw [choices_eq, choicesRow, List.mem_insertionSort, List.mem_flatMap] at hp
  obtain ⟨d, _, hj⟩ := hp
  obtain ⟨j, _, hrow⟩ := List.mem_flatMap.mp hj
  exact row_bounds present s lo hi (3^j * d) p hrow

theorem choices_complete (present : Bool) (s : Node) (lo hi p : Nat)
    (hpos : ∀ r ∈ s.openPrimes, 0 < r)
    (raw : p ∈ Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes)
    (hpr : p.Prime)
    (hexcl : (excluded present).contains p = false)
    (hsh : validShape s.parts p = true) :
    p ∈ choices present s lo hi := by
  rw [choices_eq, choicesRow, List.mem_insertionSort, List.mem_flatMap]
  simp only [Core243Event.candidates, Core243Event.shifts, List.mem_filter, List.mem_map,
    List.mem_flatMap, decide_eq_true_eq] at raw
  obtain ⟨⟨x, ⟨d, hd, j, hj, hx⟩, rfl⟩, hlo, hhi⟩ := raw
  have hdpos : 0 < d := products_pos hpos hd
  have h3d : 0 < 3^j * d := Nat.mul_pos (Nat.pow_pos (by decide)) hdpos
  refine ⟨d, hd, List.mem_flatMap.mpr ⟨j, hj, ?_⟩⟩
  exact row_complete present s lo hi (3^j * d) (x - 1) h3d (List.mem_map.mpr ⟨x, hx, rfl⟩) hlo hhi hpr hexcl hsh

end Fast
end RowCache

def choices (present : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  RowCache.Fast.choices present s lo hi

end

def slotFloor (choices : List ℕ) (first hi child : ℕ) : ℕ :=
  let known := (choices.find? (fun p => (p+1)%child==0)).getD (max (2*child-1) (hi+1))
  min known (2*child*first-1)

def smoothList (choices : List ℕ) (openPrimes : List ℕ) (j : ℕ) : List ℕ :=
  choices.filter (fun p => valuation 3 128 (p+1)==j && !openPrimes.any (fun r => (p+1)%r==0))

def smoothCap (choices : List ℕ) (s : Node) (hi : ℕ) (v : Ratio) (j : ℕ) : Ratio :=
  let needed := s.parts.count j
  if needed==0 then v else
    let used := (smoothList choices s.openPrimes j).take needed
    let far := max (hi+1) (2*3^j-1)
    let after := used.foldl includePath v
    (List.replicate (needed-used.length) far).foldl includePath after

def cap (ps : List ℕ) (s : Node) (first hi : ℕ) : Ratio :=
  let start := mersenneTail first
  let slots := s.openPrimes.foldl (fun v r => includePath v (slotFloor ps first hi r)) start
  [1,2,3,4,5].foldl (smoothCap ps s hi) slots

def after (s : Node) (p : ℕ) : Node :=
  let k := valuation 2 128 (p+1)
  let j := valuation 3 128 (p+1)
  let d := (p+1)/2^k
  ⟨(s.openPrimes.filter (fun r => (p+1)%r != 0)) ++ [p], s.parts.erase j,
    s.denominator/d*p, s.twos+k, p+1⟩

def run (present : Bool) : ℕ → Node → Bool
  | 0, _ => false
  | fuel+1, s =>
    let N := 2^s.twos
    let D := s.denominator
    if 2*D≤N then true else
    if threshold*(2*D-N)≤N then false else
    let hi := ceiling s
    let lo := floor s
    if hi+1 ≥ 2^128 then false else
    if hi<lo then true else
    let ps := choices present s lo hi
    match ps with
    | [] => true
    | first::_ =>
      let v := cap ps s first hi
      if N*v.numerator*(threshold+1) < D*v.denominator*(2*threshold) then true else
      ps.all (fun p => run present fuel (after s p))

def start (present : Bool) (parts : List ℕ) : Node :=
  if present then ⟨[37],parts,2310687,22,4⟩ else ⟨[19,23,31],parts,282007899,29,4⟩

end OMA.ElevenCensusReplay

/- The exact C++ finite search interval for any genuine remaining set.

The horizon and its analytic proof are the census team's geometric forest
bound, based on the path method of @studer and MatriX- in PR #42675.
The final theorem specializes it to the integer state invariant and proves
the lower endpoint from the same state equation.
-/

namespace OMA.ElevenPartitionWindow
open ElevenHorizon
open ElevenForest

theorem next_prime_le_horizon (H D N b : ℕ) (O T : Finset ℕ)
    (hd : 0<D) (hH : 0<H) (hn : 0<N) (gap : (H+1)*N < 2*H*D)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∣ p'+1 → p=p')
    (hcost : (T.filter (fun p => 3 ∣ p+1)).card ≤ b)
    (weight : 2*(D:ℚ)*(H:ℚ)/((H:ℚ)+1) ≤ N*∏ p∈T, AW p) :
    ∃ p∈T, p ≤ horizon H D N (O.card+b) := by
  classical
  let h := O.card+b
  let C := horizon H D N h
  let G := 2*H*D-(H+1)*N
  have big : 4*G < (C+1)*G := calc
    _ ≤ 4*(2*H*D) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ ≤ (2*h+4)*(2*H*D) := Nat.mul_le_mul_right _ (by omega)
    _ < (C+1)*G := horizon_mul H D N h gap
  have bound : 4<C+1 := Nat.lt_of_mul_lt_mul_right big
  by_contra! none
  have cap := geometric_far_weight O T C b (by omega) hO hT hdis hchildren hunique hcost none
  apply (not_lt_of_ge weight) (no_solution_beyond H D N h hd hH hn gap _ ?_)
  change _ ≤ (((C:ℚ)+1+1)/((C:ℚ)+1-1))^h * (((C:ℚ)+1)/((C:ℚ)+1-4))
  rw [show (C:ℚ)+1-1 = C by ring,show (C:ℚ)+1+1 = C+2 by ring,
    show (C:ℚ)+1-4 = C-3 by ring]
  exact cap

end OMA.ElevenPartitionWindow

namespace OMA.ElevenPartitionBridge
open Finset

theorem least_in_window {a z b H : ℕ} {O S : Finset ℕ} (state : State a z b O S)
    (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5)
    (gap : (H+1)*2^z < 2*H*denominator b O) :
    ∃ p∈S, (∀ q∈S,p≤q) ∧ 2^z/(2*denominator b O-2^z) < p ∧
    p ≤ ElevenHorizon.horizon H (denominator b O) (2^z) (O.card + recipients (partition S)) := by
  let D := denominator b O
  let N := 2^z
  have hd : 0<D := by
    exact Nat.mul_pos (by positivity) (Finset.prod_pos fun q hq => (state.old q hq).1.pos)
  have hn : 0<N := by dsimp [N]; positivity
  have nexp : (2:ℕ)^(a+1)=2*2^a := by rw [pow_succ,Nat.mul_comm]
  have E : (2^a+1)*N*(∏ q∈S,(q+1)) = 2*2^a*D*(∏ q∈S,q) := by
    simpa only [nexp] using state.balance
  obtain ⟨lo,hi⟩ := ElevenCensusState.from_integer_balance H (2^a) N D S Hle hd
    (fun q hq => (state.future q hq).1.pos) E
  have same : ∏ q∈S,ElevenCensusState.W q = ∏ q∈S,ElevenForest.AW q := by
    apply Finset.prod_congr rfl
    intro q hq
    have qpos : (0:ℚ)<q := by exact_mod_cast (state.future q hq).1.pos
    unfold ElevenCensusState.W ElevenForest.AW
    field_simp
  have costs := recipient_count S (bounded_cost (state.total.le.trans small))
  have gr := graph state
  rw [same] at lo
  obtain ⟨q,hq,qhi⟩ := OMA.ElevenPartitionWindow.next_prime_le_horizon H D N (recipients (partition S)) O S
    hd Hpos hn gap state.old state.future state.disjoint gr.1 gr.2.1 costs.symm.le lo
  have nonempty : S.Nonempty := ⟨q,hq⟩
  let p := S.min' nonempty
  have hp : p∈S := S.min'_mem nonempty
  have lq : ∀r∈S,p≤r := fun _ hr => S.min'_le _ hr
  refine ⟨p,hp,lq,?_,(lq q hq).trans qhi⟩
  have wp (r : ℕ) (hr : r∈S) : 1≤ElevenCensusState.W r := by
    have rp : (0:ℚ)<r := by exact_mod_cast (state.future r hr).1.pos
    unfold ElevenCensusState.W
    apply (le_div_iff₀ rp).mpr
    linarith
  have tail : 1 ≤ ∏r∈S.erase p,ElevenCensusState.W r :=
    Finset.one_le_prod fun r hr => wp r (mem_of_mem_erase hr)
  have N0 : 0≤(N:ℚ) := by positivity
  have weight : (N:ℚ)*ElevenCensusState.W p < 2*D := by
    rw [← Finset.mul_prod_erase S ElevenCensusState.W hp,←mul_assoc] at hi
    exact (le_mul_of_one_le_right (mul_nonneg N0 (by linarith [wp p hp])) tail).trans_lt hi
  have pp : (0:ℚ)<p := by exact_mod_cast (state.future p hp).1.pos
  unfold ElevenCensusState.W at weight
  rw [←mul_div_assoc] at weight
  have bound := (div_lt_iff₀ pp).mp weight
  apply ElevenCensusState.lower_prime
  exact_mod_cast bound

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

def fixedPresent : Finset ℕ := {5,7,11,17,19,37,43,67,83,257,331,661}
def fixedAbsent : Finset ℕ := insert 23 (insert 31 fixedPresent)

theorem present_exclusions {T : Finset ℕ} (h : InitialPrime T) :
    Disjoint fixedPresent (T.erase 37) := by
  apply Finset.disjoint_left.mpr
  intro p fixed hs
  have hx := (h p (mem_of_mem_erase hs)).2.2
  have n37 := (mem_erase.mp hs).1
  simp only [fixedPresent,mem_insert,mem_singleton,not_or] at fixed hx
  tauto

theorem absent_exclusions {T : Finset ℕ} (h : InitialPrime T) (no37 : 37∉T) :
    Disjoint fixedAbsent ((T.erase 23).erase 31) := by
  apply Finset.disjoint_left.mpr
  intro p fixed hs
  have ht := mem_of_mem_erase (mem_of_mem_erase hs)
  have hx := (h p ht).2.2
  have n31 := (mem_erase.mp hs).1
  have n23 := (mem_erase.mp (mem_of_mem_erase hs)).1
  have n37 : p≠37 := fun e => no37 (e ▸ ht)
  simp only [fixedAbsent,fixedPresent,mem_insert,mem_singleton,not_or] at fixed hx
  tauto

/-- Every genuine state with positive gap has a genuine next choice. It passes the
interval, fixed-prime, exact partition, factorization, and exact-division tests.
The final conjunct preserves the lower endpoint for the recursive call. -/
theorem next_choice {a z b H first : ℕ} {O S fixed : Finset ℕ} (state : State a z b O S)
    (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5) (gap : (H+1)*2^z < 2*H*denominator b O)
    (floor : ∀p∈S, first≤p) (exc : Disjoint fixed S) :
    ∃ p∈S, p.Prime ∧ p∉fixed ∧
      max first (2^z/(2*denominator b O-2^z)+1) ≤ p ∧
      p ≤ ElevenHorizon.horizon H (denominator b O) (2^z) (O.card+recipients (partition S)) ∧
      0<(p+1).factorization 2 ∧ used p ⊆ O ∧
      p+1=2^(p+1).factorization 2 * oddPart p ∧ cost p≤5 ∧
      (cost p=0 ∨ 0<count S (cost p)) ∧
      (∀ j, count (S.erase p) j = count S j - if cost p=j then 1 else 0) ∧
      oddPart p∣denominator b O ∧
      (denominator b O/oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) ∧
      State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) ∧
      Disjoint fixed (S.erase p) ∧ (∀ q∈S.erase p,p+1≤q) := by
  obtain ⟨p,hp,least,lo,hi⟩ := least_in_window state Hpos Hle small gap
  obtain ⟨two,sub,shape,div,den,next⟩ := advance state hp least
  refine ⟨p,hp,(state.future p hp).1,fun hh => Finset.disjoint_left.mp exc hh hp,
    max_le (floor p hp) (by omega),hi,two,sub,shape,bounded_cost (state.total.le.trans small) p hp,
    Or.inr (count_pos hp),erase_count hp,div,den,next,?_,?_⟩
  · exact Finset.disjoint_left.mpr fun _ hf hs => Finset.disjoint_left.mp exc hf (mem_of_mem_erase hs)
  · intro q hq
    obtain ⟨ne,hqs⟩ := mem_erase.mp hq
    have := least q hqs
    omega

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

/-- The finite supplier list contains the least genuine remaining prime.
The list may use any duplicate-free enumeration of the open set. -/
theorem mem_candidates {a z b p lo hi K : ℕ} {O S : Finset ℕ}
    (state : State a z b O S) (hp : p∈S) (least : ∀q∈S,p≤q)
    (opens : List ℕ) (nd : opens.Nodup) (rep : opens.toFinset=O)
    (low : lo≤p) (high : p≤hi) (hk : hi+1≤2^K) :
    p∈Core243Event.candidates K b (lo-1) hi opens := by
  obtain ⟨two,sub,shape,_,_,_⟩ := advance state hp least
  let choose := fun c => decide (c∈used p)
  have selected : (opens.filter choose).toFinset=used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,choose,decide_eq_true_eq]
    refine ⟨And.right,fun hc => ⟨?_,hc⟩⟩
    exact List.mem_toFinset.mp (rep ▸ sub hc)
  have prodEq : (opens.filter choose).prod = ∏c∈used p,c := by
    have h := List.prod_toFinset id (List.Nodup.filter choose nd)
    simpa only [selected,List.map_id_fun,id_eq] using h.symm
  have p5 := (state.future p hp).2
  have max2 : (p+1).factorization 2≤K :=
    Nat.factorization_le_of_le_pow ((Nat.succ_le_succ high).trans hk)
  have max3 := (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans state.total.le
  have positive (c : ℕ) (hc : c∈opens) : 0<c := by
    have ho : c∈O := rep ▸ List.mem_toFinset.mpr hc
    exact (state.old c ho).1.pos
  apply Core243Event.candidate_of_form choose positive two max2 max3 (by omega) high
  simpa only [oddPart,mul_assoc,prodEq] using shape

/-- Interface for a finite certificate at the C++ floor and horizon. A
genuine successor survives fixed-prime exclusions, has a valid updated state,
and gives the lower endpoint for the next recursive call. -/
theorem next_listed {a z b H first K lo hi : ℕ} {O S fixed : Finset ℕ}
    (state : State a z b O S) (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5)
    (gap : (H+1)*2^z < 2*H*denominator b O) (floor : ∀p∈S,first≤p)
    (exc : Disjoint fixed S) (opens : List ℕ) (nd : opens.Nodup) (rep : opens.toFinset=O)
    (lower : lo=max first (2^z/(2*denominator b O-2^z)+1))
    (upper : hi=ElevenHorizon.horizon H (denominator b O) (2^z) (O.card+recipients (partition S)))
    (hk : hi+1≤2^K) :
    ∃ p ∈ Core243Event.candidates K b (lo-1) hi opens, p∈S ∧ p.Prime ∧ p∉fixed ∧
      (cost p=0 ∨ 0<count S (cost p)) ∧
      State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) ∧
      Disjoint fixed (S.erase p) ∧ (∀ q∈S.erase p,p+1≤q) := by
  obtain ⟨p,hp,pr,allowed,loP,hiP,_,_,_,_,slot,_,_,_,step,still,ordered⟩ :=
    next_choice state Hpos Hle small gap floor exc
  have least (q : ℕ) (hq : q∈S) : p≤q := by
    by_cases e : q=p
    · omega
    · have := ordered q (mem_erase.mpr ⟨e,hq⟩)
      omega
  refine ⟨p,mem_candidates state hp least opens nd rep (lower ▸ loP) (upper ▸ hiP) hk,
    hp,pr,allowed,slot,step,still,ordered⟩

end OMA.ElevenPartitionBridge

/- Per-node soundness of the numerical remaining-weight test in the two exponent-eleven
censuses. Candidate records retain the successor's exact power of three and spent ordinary
primes. The primality filter may admit composites. -/
namespace OMA.ElevenRemainingWeight
open Finset ElevenForest ElevenPartitionBridge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

structure Entry where
  p : ℕ
  j : ℕ
  spent : Finset ℕ
deriving DecidableEq

def entry (p : ℕ) : Entry := ⟨p,cost p,used p⟩
def ordered (es : List Entry) := es.Pairwise fun e f => e.p ≤ f.p

/-- Sorting and interval facts plus completeness only for future primes with no future child. -/
structure Catalog (O S : Finset ℕ) (es : List Entry) (C : ℕ) : Prop where
  order : ordered es
  bounds : ∀ e∈es, 2≤e.p ∧ e.p≤C
  cover : ∀ p∈S, p≤C → used p ⊆ O → entry p ∈ es

def supplier (es : List Entry) (r m C : ℕ) :=
  let default := max (2*r-1) (C+1)
  let found := ((es.find? (fun e => decide (r∈e.spent))).map Entry.p).getD default
  min (2*r*m-1) (min default found)

def smoothList (es : List Entry) (j : ℕ) :=
  (es.filter fun e => decide (e.spent=∅ ∧ e.j=j)).map Entry.p

def smoothFloor (C j : ℕ) := max (C+1) (2*3^j-1)

def remainingWeight (es : List Entry) (O : Finset ℕ) (n : ℕ → ℕ) (m C : ℕ) : ℚ :=
  (∏r∈O, BW (supplier es r m C)) *
    ((∏j∈Icc 1 5, rootCap (smoothFloor C j) (n j) (smoothList es j)) *
      (Core243Large.mtDynamic (m-1)).val)

private theorem first_match {es : List Entry} {pred : Entry → Bool} (ord : ordered es)
    {e : Entry} (mem : e∈es) (yes : pred e = true) :
    ∃ f, es.find? pred = some f ∧ f.p≤e.p := by
  induction es with
  | nil => simp at mem
  | cons a es ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    by_cases hit : pred a = true
    · refine ⟨a,by simp [List.find?,hit],?_⟩
      rcases List.mem_cons.mp mem with rfl|h
      · exact le_rfl
      · exact head _ h
    · have af : pred a = false := Bool.eq_false_iff.mpr hit
      have m : e∈es := (List.mem_cons.mp mem).resolve_left (fun he => hit (he ▸ yes))
      obtain ⟨f,hf,bound⟩ := ih tail m
      exact ⟨f,by simpa [List.find?,af] using hf,bound⟩

theorem supplier_two {O S : Finset ℕ} {es : List Entry} {C r m : ℕ}
    (cat : Catalog O S es C) (hr : 5 ≤ r) (hm : 2 ≤ m) : 2 ≤ supplier es r m C := by
  have mul : 2*r*2≤2*r*m := Nat.mul_le_mul_left _ hm
  have d : 2 ≤ max (2*r-1) (C+1) := (show 2≤2*r-1 by omega).trans (le_max_left _ _)
  unfold supplier
  apply le_min (by omega)
  apply le_min d
  cases he : es.find? (fun e => decide (r∈e.spent)) with
  | none => exact d
  | some e => exact (cat.bounds _ (List.mem_of_find?_eq_some he)).1

private theorem supplier_le {a z b : ℕ} {O S : Finset ℕ} {es : List Entry} {C m : ℕ}
    (st : State a z b O S) (cat : Catalog O S es C) (low : ∀ q∈S,m≤q)
    {r p : ℕ} (hr : r∈O) (hp : p∈S) (dv : r∣p+1) : supplier es r m C ≤ p := by
  obtain ⟨rpr,r5⟩ := st.old _ hr
  obtain ⟨ppr,p5⟩ := st.future _ hp
  have step := two_mul_le rpr (by omega) ppr (by omega) dv
  unfold supplier
  by_cases hi : p≤C
  · by_cases old : used p⊆O
    · have yes : (decide (r∈(entry p).spent)) = true :=
        decide_eq_true (used_iff.mpr ⟨rpr,by omega,by omega,dv⟩)
      obtain ⟨f,hf,le⟩ := first_match (pred:=fun e => decide (r∈e.spent)) cat.order
        (cat.cover _ hp hi old) yes
      rw [hf]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans le)
    · obtain ⟨c,hc,hn⟩ := Finset.not_subset.mp old
      obtain ⟨pr,c2,c3,dc⟩ := used_iff.mp hc
      have cS := (mem_union.mp ((graph st).1 _ hp _ pr c2 c3 dc)).resolve_left hn
      have rc : r≠c := fun e => hn (e ▸ hr)
      have tr := (Nat.coprime_primes Nat.prime_two rpr).mpr (by omega)
      have tc := (Nat.coprime_primes Nat.prime_two pr).mpr (by omega)
      have rc' := (Nat.coprime_primes rpr pr).mpr rc
      have odd := Nat.odd_iff.mp (ppr.odd_of_ne_two (by omega))
      have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
      have both : 2*r*c ∣ p+1 := (Nat.coprime_mul_iff_left.mpr ⟨tc,rc'⟩).mul_dvd_of_dvd_of_dvd
        (tr.mul_dvd_of_dvd_of_dvd even dv) dc
      have size := (Nat.mul_le_mul_left (2*r) (low _ cS)).trans (Nat.le_of_dvd (by omega) both)
      exact (min_le_left _ _).trans (by omega)
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (max_le (by omega) (by omega)))

private theorem smooth_empty {p k j : ℕ} (h : p+1=2^k*3^j) : used p=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  rw [h] at dv
  rcases pr.dvd_mul.mp dv with d|d
  · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d))
  · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow d))

private theorem smooth_bound {a z b : ℕ} {O S R : Finset ℕ} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S es C) (C1 : 1≤C)
    (small : ∀p∈S,cost p≤5) (sub : R⊆S)
    (smooth : ∀p∈R, 3∣p+1 ∧ ∃ k j : ℕ, p+1=2^k*3^j) :
    (∏p∈R,BW p) ≤ ∏j∈Icc 1 5, rootCap (smoothFloor C j) (count S j) (smoothList es j) := by
  classical
  have maps (p : ℕ) (hp : p∈R) : cost p∈Icc 1 5 :=
    mem_Icc.mpr ⟨Nat.prime_three.factorization_pos_of_dvd (by omega) (smooth _ hp).1,small _ (sub hp)⟩
  rw [← Finset.prod_fiberwise_of_maps_to maps BW]
  apply Finset.prod_le_prod
  · intro j hj
    apply Finset.prod_nonneg
    intro p hp
    obtain ⟨_,p5⟩ := st.future _ (sub (mem_filter.mp hp).1)
    unfold BW
    apply div_nonneg (by positivity)
    exact sub_nonneg.mpr (by exact_mod_cast (show 1≤p by omega))
  · intro j hj
    apply rootCap_sound (floor:=smoothFloor C j) ((by omega : 2≤C+1).trans (le_max_left _ _))
    · intro p hp
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
      have hh := cat.bounds _ (List.mem_filter.mp he).1
      exact ⟨hh.1,hh.2.trans ((Nat.le_succ C).trans (le_max_left _ _))⟩
    · exact List.pairwise_map.mpr (cat.order.filter _)
    · apply Finset.card_le_card
      intro p hp
      obtain ⟨hr,eq⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨sub hr,eq⟩
    · intro p hp
      obtain ⟨hr,hj'⟩ := mem_filter.mp hp
      obtain ⟨_,k,t,shape⟩ := smooth _ hr
      have empty := smooth_empty shape
      by_cases hi : p≤C
      · left
        apply List.mem_map.mpr
        refine ⟨entry p,List.mem_filter.mpr ⟨cat.cover _ (sub hr) hi (by simp [empty]),?_⟩,rfl⟩
        simp [entry,empty,hj']
      · right
        have odd := Nat.odd_iff.mp ((st.future p (sub hr)).1.odd_of_ne_two (by have := (st.future p (sub hr)).2; omega))
        have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
        have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
        have two : 2≤2^(p+1).factorization 2 := Nat.pow_le_pow_right (n:=2) (by decide) twos
        have form := candidate_shape ((graph st).2.2 _ (sub hr))
        rw [empty,Finset.prod_empty,mul_one,hj'] at form
        have bound := Nat.mul_le_mul_right (3^j) two
        exact max_le (by omega) (by omega)

/-- The smallest retained entry is a lower bound for every future prime: the actual
least prime has only old children and the global horizon places it in the catalog. -/
theorem first_lower {a z b : ℕ} {O S : Finset ℕ} {e : Entry} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S (e::es) C) (within : ∃p∈S,p≤C) :
    ∀q∈S,e.p≤q := by
  obtain ⟨p,hp,hi⟩ := within
  let u := S.min' ⟨p,hp⟩
  have hu : u∈S := S.min'_mem _
  have least (q) (hq : q∈S) : u≤q := S.min'_le _ hq
  obtain ⟨pr,p5⟩ := st.future _ hu
  have listed := cat.cover _ hu ((least _ hp).trans hi) (least_consumes_open hu least pr p5 (graph st).1)
  have eu : e.p≤u := by
    rcases List.mem_cons.mp listed with eq|mem
    · exact le_of_eq (congrArg Entry.p eq.symm)
    · exact (List.pairwise_cons.mp cat.order).1 _ mem
  exact fun q hq => eu.trans (least _ hq)

/-- The exact three factors in the C++ per-node comparison, with the real multiplicities,
including missing recipients and suppliers beyond the horizon. -/
theorem remainingWeight_sound {a z b : ℕ} {O S : Finset ℕ} {e : Entry} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S (e::es) C) (small : ∀q∈S,cost q≤5)
    (within : ∃p∈S,p≤C) :
    (∏p∈S, AW p) ≤ remainingWeight (e::es) O (count S) e.p C := by
  classical
  have low := first_lower st cat within
  have bounds := cat.bounds e (by simp)
  have g := graph st
  apply weight_by_roots O S _ _ _ st.old st.future st.disjoint g.1 g.2.1
  · intro r hr
    exact supplier_two cat (st.old _ hr).2 bounds.1
  · intro r hr p hp hv
    exact supplier_le st cat low hr hp hv
  · intro R sub h
    exact smooth_bound st cat (by omega) small sub h
  · intro R sub h
    apply Core243Large.mersenne_dynamic (e.p-1) R (fun p hp => (st.future _ (sub hp)).1) h
    intro p hp
    have := low p (sub hp)
    omega

end OMA.ElevenRemainingWeight

/- Equality of the executable per-node rational weight and the graph bound. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge
open ElevenCensusReplay
abbrev E := ElevenRemainingWeight.Entry
abbrev Cata := ElevenRemainingWeight.Catalog

def tag (s : Node) (p : ℕ) : E :=
  ⟨p,valuation 3 128 (p+1),(s.openPrimes.filter (fun r => (p+1)%r==0)).toFinset⟩

def val (v : Ratio) : ℚ := (v.numerator:ℚ)/v.denominator
def frac (v : Ratio) : Core243Large.Frac := ⟨v.numerator,v.denominator⟩

private theorem inc_val (v : Ratio) {p : ℕ} (hp : 1≤p) :
    val (includePath v p)=val v * BW p := by
  simp [val,includePath,BW,Nat.cast_sub hp,div_mul_div_comm]

private theorem fold_factor {α : Type} (xs : List α) (step : Ratio → α → Ratio) (f : α → ℚ)
    (h : ∀v,∀x∈xs,val (step v x)=val v*f x) (v : Ratio) :
    val (xs.foldl step v)=val v*(xs.map f).prod := by
  induction xs generalizing v with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun v y hy => h v y (by simp [hy])),h v x (by simp)]
    simp [mul_assoc]

private theorem tail_frac (first : ℕ) (hfirst : 1≤first) :
    frac (mersenneTail first)=Core243Large.mtDynamic (first-1) := by
  let start : Ratio := ⟨2^60,2^60-1⟩
  have same (l : List ℕ) (v : Ratio) :
      frac ((l.filter (fun p => decide (first≤p))).foldl includePath v) =
      l.foldl (fun acc p => acc.mul (if first-1<p then Core243Large.bWeight p else ⟨1,1⟩))
        (frac v) := by
    induction l generalizing v with
    | nil => rfl
    | cons p l ih =>
      by_cases yes : first≤p
      · have pos : first-1<p := by omega
        simp only [List.filter_cons,decide_eq_true yes,ite_true,List.foldl_cons,if_pos pos]
        exact ih (includePath v p)
      · have neg : ¬first-1<p := by omega
        simpa [List.filter_cons,yes,neg,Core243Large.Frac.mul,frac] using ih v
  by_cases big : first>2305843009213693951
  · have test : ¬first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_pos big,Core243Large.mtDynamic,if_neg test]
    simp [frac,Core243Large.dyadicCeiling,
      show first-1+1=first by omega]
  · have test : first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_neg big,Core243Large.mtDynamic,if_pos test]
    exact same mersennes start

private theorem smooth_tags (xs : List ℕ) (s : Node) (j : ℕ) :
    ElevenRemainingWeight.smoothList (xs.map (tag s)) j = smoothList xs s.openPrimes j := by
  simp only [ElevenRemainingWeight.smoothList,List.filter_map,List.map_map]
  change (List.map id _)=_
  rw [List.map_id]
  apply List.filter_congr
  intro p hp
  simp only [Function.comp_apply,tag,List.toFinset_eq_empty_iff,List.filter_eq_nil_iff,beq_iff_eq]
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_false, and_comm]

private theorem slot_tags (xs : List ℕ) (s : Node) {r first hi : ℕ}
    (hr : r∈s.openPrimes) (bounded : ∀p∈xs,p≤hi) :
    ElevenRemainingWeight.supplier (xs.map (tag s)) r first hi = slotFloor xs first hi r := by
  unfold ElevenRemainingWeight.supplier slotFloor
  rw [List.find?_map]
  have same : (fun e : E => decide (r∈e.spent)) ∘ tag s =
      (fun p => (p+1)%r==0) := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp [tag,hr]
  rw [same]
  cases h : xs.find? (fun p => (p+1)%r==0) with
  | none => simp [min_comm]
  | some p =>
    have b := bounded _ (List.mem_of_find?_eq_some h)
    have le : p ≤ max (2*r-1) (hi+1) := b.trans ((Nat.le_succ _).trans (le_max_right _ _))
    simp [tag,min_eq_right le,min_comm]

private theorem cap_take (f n : ℕ) (l : List ℕ) :
    ((l.take n).map BW).prod * BW f^(n-(l.take n).length)=rootCap f n l := by
  induction n generalizing l with
  | zero => simp [rootCap]
  | succ n ih =>
    cases l with
    | nil => simp [rootCap]
    | cons x l => simpa [rootCap,mul_assoc] using congrArg (BW x * ·) (ih l)

private theorem smooth_value (xs : List ℕ) (s : Node) (hi j : ℕ) (v : Ratio)
    (bounded : ∀p∈xs,2≤p) (C1 : 1≤hi) :
    val (smoothCap xs s hi v j) = val v *
      rootCap (ElevenRemainingWeight.smoothFloor hi j) (s.parts.count j) (smoothList xs s.openPrimes j) := by
  let n := s.parts.count j
  let l := smoothList xs s.openPrimes j
  let f := ElevenRemainingWeight.smoothFloor hi j
  have fl : 1≤f := (show 1≤hi+1 by omega).trans (le_max_left _ _)
  by_cases zero : n=0
  · simp [smoothCap,show s.parts.count j=0 from zero,rootCap]
  · have nn : (s.parts.count j==0)=false := by simpa [n] using zero
    simp only [smoothCap,nn,Bool.false_eq_true,if_false]
    change val ((List.replicate (n-(l.take n).length) f).foldl includePath
      ((l.take n).foldl includePath v)) = val v * rootCap f n l
    rw [fold_factor _ includePath BW (by
      intro a p hp
      have eq := (List.mem_replicate.mp hp).2
      exact inc_val a (eq ▸ fl))]
    rw [fold_factor _ includePath BW (by
      intro a p hp
      have mem := List.mem_of_mem_take hp
      exact inc_val a ((by decide : 1≤2).trans (bounded _ (List.mem_filter.mp mem).1)))]
    rw [List.map_replicate,List.prod_replicate,mul_assoc,cap_take]

private theorem cap_value {a z b : ℕ} {O S : Finset ℕ} {s : Node} {h : ℕ} {t : List ℕ} {C : ℕ}
    (st : State a z b O S) (cat : Cata O S ((h::t).map (tag s)) C)
    (nd : s.openPrimes.Nodup) (rep : s.openPrimes.toFinset=O)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j) :
    val (cap (h::t) s h C)=ElevenRemainingWeight.remainingWeight
      ((h::t).map (tag s)) O (count S) h C := by
  let xs := h::t
  let rs := xs.map (tag s)
  have bounds (p : ℕ) (hp : p∈xs) : 2≤p ∧ p≤C :=
    cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)
  have hh := bounds h (by simp [xs])
  have floors (r : ℕ) (hr : r∈s.openPrimes) :
      2 ≤ ElevenRemainingWeight.supplier rs r h C := by
    have ho : r∈O := rep ▸ List.mem_toFinset.mpr hr
    exact ElevenRemainingWeight.supplier_two cat (st.old _ ho).2 hh.1
  let slot := fun r => ElevenRemainingWeight.supplier rs r h C
  let smooth := fun j => rootCap (ElevenRemainingWeight.smoothFloor C j) (count S j)
      (ElevenRemainingWeight.smoothList rs j)
  have jset : ([1,2,3,4,5]:List ℕ).toFinset = Icc 1 5 := by decide
  have proveJ (j : ℕ) (hj : j∈([1,2,3,4,5]:List ℕ)) (v : Ratio) :
      val (smoothCap xs s C v j) = val v * smooth j := by
    have jmem : j∈Icc 1 5 := jset ▸ List.mem_toFinset.mpr hj
    rw [smooth_value xs s C j v (fun p hp => (bounds _ hp).1) (by omega)]
    simp only [smooth,rs,smooth_tags,parts j jmem]
  have jint := List.prod_toFinset smooth (l:=[1,2,3,4,5]) (by decide)
  rw [jset] at jint
  have sint := List.prod_toFinset (fun r => BW (slot r)) nd
  rw [rep] at sint
  unfold cap
  rw [fold_factor _ (smoothCap xs s C) smooth (fun v j hj => proveJ _ hj v),←jint]
  rw [fold_factor _ _ (fun r => BW (slot r)) (by
    intro v r hr
    rw [←slot_tags xs s hr (fun p hp => (bounds _ hp).2)]
    exact inc_val _ ((by decide : 1≤2).trans (floors _ hr))),←sint]
  have mt := congrArg Core243Large.Frac.val (tail_frac h ((by decide : 1≤2).trans hh.1))
  change val (mersenneTail h)=_ at mt
  rw [mt]
  unfold ElevenRemainingWeight.remainingWeight
  change _ = (∏r∈O,BW (slot r))*((∏j∈Icc 1 5,smooth j)*_)
  ring

theorem cap_sound {a z b : ℕ} {O S : Finset ℕ} {s : Node} {h : ℕ} {t : List ℕ} {C : ℕ}
    (st : State a z b O S) (cat : Cata O S ((h::t).map (tag s)) C)
    (nd : s.openPrimes.Nodup) (rep : s.openPrimes.toFinset=O)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j)
    (small : ∀p∈S,cost p≤5) (within : ∃p∈S,p≤C) :
    (∏p∈S,AW p) ≤ val (cap (h::t) s h C) := by
  rw [cap_value st cat nd rep parts]
  exact ElevenRemainingWeight.remainingWeight_sound st cat small within

end OMA.ElevenReplayCap

/- Soundness of the sorted candidate catalog at every admissible search node. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay

private theorem old_shape {a z b : ℕ} {s : Node} {S : Finset ℕ}
    {p lo hi : ℕ} (st : State a z b s.openPrimes.toFinset S)
    (nd : s.openPrimes.Nodup) (hp : p∈S) (old : used p ⊆ s.openPrimes.toFinset)
    (lp : lo≤p) (high : p≤hi) (limit : hi+1<2^128) :
    p∈Core243Event.candidates 128 b (lo-1) hi s.openPrimes := by
  let choose := fun c => decide (c∈used p)
  have selected : (s.openPrimes.filter choose).toFinset=used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,choose,decide_eq_true_eq]
    exact ⟨And.right,fun hc => ⟨List.mem_toFinset.mp (old hc),hc⟩⟩
  have prodEq : (s.openPrimes.filter choose).prod = ∏c∈used p,c := by
    have h := List.prod_toFinset id (List.Nodup.filter choose nd)
    simpa only [selected,List.map_id_fun,id_eq] using h.symm
  obtain ⟨pr,p5⟩ := st.future p hp
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have max2 : (p+1).factorization 2≤128 :=
    Nat.factorization_le_of_le_pow ((Nat.succ_le_succ high).trans limit.le)
  have max3 := (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans st.total.le
  apply Core243Event.candidate_of_form choose (fun c hc => (st.old c (List.mem_toFinset.mpr hc)).1.pos)
    twos max2 max3 (by omega) high
  simpa only [prodEq] using candidate_shape ((graph st).2.2 p hp)

private theorem true_tag {a z b : ℕ} {s : Node} {S : Finset ℕ} {p : ℕ}
    (st : State a z b s.openPrimes.toFinset S) (limit : p+1<2^128)
    (old : used p ⊆ s.openPrimes.toFinset) : tag s p = ElevenRemainingWeight.entry p := by
  have k : valuation 3 128 (p+1) = cost p :=
    valuation_correct Nat.prime_three _ _ (by omega) (limit.trans_le (Nat.pow_le_pow_left (by decide) 128))
  have spent : (s.openPrimes.filter (fun r => (p+1)%r==0)).toFinset = used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,beq_iff_eq]
    constructor
    · rintro ⟨ho,d⟩
      obtain ⟨pr,c5⟩ := st.old c (List.mem_toFinset.mpr ho)
      exact used_iff.mpr ⟨pr,by omega,by omega,Nat.dvd_of_mod_eq_zero d⟩
    · intro hc
      exact ⟨List.mem_toFinset.mp (old hc),Nat.mod_eq_zero_of_dvd (used_iff.mp hc).2.2.2⟩
  simp [tag,ElevenRemainingWeight.entry,k,spent]

theorem choices_catalog {present : Bool} {a z lo hi : ℕ} {s : Node} {S : Finset ℕ}
    (st : State a z s.parts.sum s.openPrimes.toFinset S) (nd : s.openPrimes.Nodup)
    (lo2 : 2≤lo) (lower : ∀p∈S,lo≤p) (limit : hi+1<2^128)
    (survives : ∀p∈S, p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes →
      p+1<2^128 → p∈choices present s lo hi) :
    Cata s.openPrimes.toFinset S ((choices present s lo hi).map (tag s)) hi := by
  constructor
  · apply List.pairwise_map.mpr
    exact RowCache.Fast.choices_pairwise present s lo hi
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    have hb := RowCache.Fast.choices_bounds present s lo hi p hp
    change 2≤p ∧ p≤hi
    omega
  · intro p hp hhi old
    have short : p+1<2^128 := by omega
    rw [←true_tag st short old]
    exact List.mem_map_of_mem (survives p hp (old_shape st nd hp old (lower _ hp) hhi limit) short)

theorem choices_cap_cross {present : Bool} {a z lo hi : ℕ} {s : Node} {S : Finset ℕ}
    {h : ℕ} {t : List ℕ} (st : State a z s.parts.sum s.openPrimes.toFinset S)
    (nd : s.openPrimes.Nodup) (lo2 : 2≤lo) (lower : ∀p∈S,lo≤p)
    (limit : hi+1<2^128) (within : ∃p∈S,p≤hi) (small : ∀p∈S,cost p≤5)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j)
    (survives : ∀p∈S,p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes →
      p+1<2^128 → p∈choices present s lo hi) (head : choices present s lo hi=h::t) :
    let v := cap (h::t) s h hi
    (v.denominator:ℚ)*(∏p∈S,AW p) ≤ v.numerator := by
  let v := cap (h::t) s h hi
  have cat := choices_catalog st nd lo2 lower limit survives
  rw [head] at cat
  have bound := cap_sound st cat nd rfl parts small within
  change (∏p∈S,AW p) ≤ (v.numerator:ℚ)/v.denominator at bound
  change (v.denominator:ℚ)*(∏p∈S,AW p) ≤ v.numerator
  by_cases zero : v.denominator=0
  · simp [zero]
  · have pos : (0:ℚ)<v.denominator := by exact_mod_cast Nat.pos_of_ne_zero zero
    simpa only [mul_comm] using (le_div_iff₀ pos).mp bound

end OMA.ElevenReplayCap

/- Soundness of the exact integer replay for the exponent-eleven balance. -/
namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- Connect the executable node to the actual finite set of unexpanded primes. -/
structure Realizes (present : Bool) (a : ℕ) (s : Node) (S : Finset ℕ) : Prop where
  state : State a s.twos s.parts.sum s.openPrimes.toFinset S
  den : s.denominator = denominator s.parts.sum s.openPrimes.toFinset
  nodup : s.openPrimes.Nodup
  noZero : 0∉s.parts
  counts : ∀ j, 0<j → s.parts.count j = count S j
  small : s.parts.sum≤5
  lower : ∀p∈S,s.first≤p
  fixed : Disjoint (excluded present).toFinset S
  first_two : 2 ≤ s.first

private theorem parts_length (l : List ℕ) (noZero : 0∉l) (small : l.sum≤5) :
    l.length = l.count 1 + l.count 2 + l.count 3 + l.count 4 + l.count 5 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hit : p∈p::l := by simp
    have pos : p≠0 := fun h => noZero (h ▸ hit)
    have le := (List.le_sum_of_mem hit).trans small
    have rest := ih (fun h => noZero (List.mem_cons_of_mem _ h)) (by simpa using
      (show p+l.sum≤5 from small) |> fun h => (by omega : l.sum≤5))
    have cases : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp [rest] <;> omega

theorem length_eq {present a s S} (r : Realizes present a s S) :
    s.parts.length = recipients (partition S) := by
  rw [parts_length s.parts r.noZero r.small]
  simp only [recipients,partition]
  rw [r.counts 1 (by decide),r.counts 2 (by decide),r.counts 3 (by decide),r.counts 4 (by decide),
      r.counts 5 (by decide)]

private theorem open_length {xs : List ℕ} (h : xs.Nodup) : xs.toFinset.card = xs.length := by
  rw [List.card_toFinset,List.Nodup.dedup h]

theorem cap_gap {N D : ℕ} (gap : N<threshold*(2*D-N)) :
    (threshold+1)*N<2*threshold*D := by
  have eq : threshold*(2*D-N) = threshold*(2*D)-threshold*N := Nat.mul_sub _ _ _
  rw [eq] at gap
  have same : 2*threshold*D=threshold*(2*D) := by ring
  rw [same, Nat.add_mul, one_mul]
  omega

theorem interval_ceiling {present a s S} (r : Realizes present a s S) :
    ceiling s = ElevenHorizon.horizon threshold (denominator s.parts.sum s.openPrimes.toFinset)
      (2^s.twos) (s.openPrimes.toFinset.card + recipients (partition S)) := by
  have balance : threshold*(2*s.denominator-2^s.twos)-2^s.twos =
      2*threshold*s.denominator-(threshold+1)*2^s.twos := by
    rw [Nat.mul_sub,Nat.add_mul,one_mul]
    have eq : 2*threshold*s.denominator=threshold*(2*s.denominator) := by ring
    omega
  rw [← r.den,open_length r.nodup,←length_eq r]
  simp only [ceiling,ElevenHorizon.horizon,balance]
  ac_rfl

private theorem shape_ok {present a s S p} (r : Realizes present a s S) (hp : p∈S)
    (limit : p+1<2^128) : validShape s.parts p=true := by
  have large : p+1<3^128 := limit.trans_le (Nat.pow_le_pow_left (by decide : 2≤3) _)
  have v := valuation_correct Nat.prime_three 128 (p+1) (by omega) large
  simp only [validShape,v]
  by_cases e : cost p=0
  · simp [cost] at e
    simp [e]
  · have n := count_pos hp
    have mem := List.count_pos_iff.mp (by rw [r.counts (cost p) (by omega)]; exact n)
    simp [show (p+1).factorization 3 ∈ s.parts from mem]

theorem choice_mem {present a s S p lo hi} (r : Realizes present a s S) (hp : p∈S)
    (raw : p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes)
    (limit : p+1<2^128) : p∈choices present s lo hi := by
  have excludedP : p∉excluded present := fun hx => Finset.disjoint_left.mp r.fixed (List.mem_toFinset.mpr hx) hp
  have ef : (excluded present).contains p=false := by simpa using excludedP
  have hpos : ∀ q ∈ s.openPrimes, 0 < q := fun q hq => by
    have := (r.state.old q (List.mem_toFinset.mpr hq)).2; omega
  exact RowCache.Fast.choices_complete present s lo hi p hpos raw (r.state.future p hp).1 ef (shape_ok r hp limit)

theorem next_live {present a s S} (r : Realizes present a s S) (ha : 64≤a)
    (_upper : 2^s.twos<2*s.denominator) (gap : 2^s.twos<threshold*(2*s.denominator-2^s.twos))
    (limit : ceiling s+1<2^128) :
    ∃p∈choices present s (floor s) (ceiling s), p∈S ∧ (∀q∈S,p≤q) ∧ p+1<2^128 := by
  have Hle : threshold≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  obtain ⟨p,raw,hp,_,_,_,_,_,ordered⟩ := next_listed r.state (Nat.two_pow_pos _ : 0<threshold) Hle r.small
    (r.den ▸ cap_gap gap) r.lower r.fixed s.openPrimes r.nodup rfl
    (show floor s = _ by simp only [floor,r.den]) (interval_ceiling r) limit.le
  have high : p≤ceiling s := (of_decide_eq_true (List.mem_filter.mp raw).2).2
  have short : p+1<2^128 := by omega
  refine ⟨p,choice_mem r hp raw short,hp,?_,short⟩
  intro q hq
  by_cases e : q=p
  · omega
  · have := ordered q (mem_erase.mpr ⟨e,hq⟩)
    omega

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- The only analytic pruning input to the recursive soundness theorem.
The cap ratio is cross-multiplied to allow a zero denominator. -/
def CapSound : Prop :=
  ∀ {present : Bool} {a : ℕ} {s : Node} {S : Finset ℕ} {first : ℕ} {rest : List ℕ},
    Realizes present a s S → 64≤a →
    2^s.twos<2*s.denominator → 2^s.twos<threshold*(2*s.denominator-2^s.twos) →
    ceiling s+1<2^128 → floor s≤ceiling s →
    choices present s (floor s) (ceiling s)=first::rest →
    let v := cap (first::rest) s first (ceiling s)
    (v.denominator:ℚ)*(∏p∈S,ElevenForest.AW p) ≤ v.numerator

private theorem erase_sum {present a s S p} (r : Realizes present a s S) (hp : p∈S) :
    (s.parts.erase (cost p)).sum = s.parts.sum-cost p := by
  by_cases z : cost p=0
  · simp [z,List.erase_of_not_mem r.noZero]
  · have mem := List.count_pos_iff.mp (by rw [r.counts (cost p) (by omega)]; exact count_pos hp)
    have h := (List.perm_cons_erase mem).sum_eq
    simp only [List.sum_cons] at h
    omega

theorem after_realizes {present a s S p} (r : Realizes present a s S) (hp : p∈S)
    (least : ∀q∈S,p≤q) (limit : p+1<2^128) :
    Realizes present a (after s p) (S.erase p) := by
  have v2 := valuation_correct Nat.prime_two 128 (p+1) (by omega) limit
  have v3 := valuation_correct Nat.prime_three 128 (p+1) (by omega)
    (limit.trans_le (Nat.pow_le_pow_left (by decide : 2≤3) _))
  obtain ⟨_,_,shape,_,denStep,step⟩ := advance r.state hp least
  have dEq : (p+1)/2^((p+1).factorization 2) = oddPart p :=
    Nat.div_eq_of_eq_mul_right (by positivity) shape
  let keep := fun q => (p+1)%q != 0
  have openSet :
      ((s.openPrimes.filter keep) ++ [p]).toFinset = insert p (s.openPrimes.toFinset \ used p) := by
    ext q
    simp only [List.mem_toFinset,List.mem_append,List.mem_filter,List.mem_singleton,
      mem_insert,mem_sdiff,keep,bne_iff_ne]
    by_cases hq : q∈s.openPrimes
    · obtain ⟨pr,q5⟩ := r.state.old q (List.mem_toFinset.mpr hq)
      have eq : q∈used p ↔ (p+1)%q=0 := by
        rw [used_iff]
        exact ⟨fun h => Nat.mod_eq_zero_of_dvd h.2.2.2,
          fun h => ⟨pr,by omega,by omega,Nat.dvd_of_mod_eq_zero h⟩⟩
      simp [hq,eq,or_comm]
    · simp [hq]
  have nextSum : ((after s p).parts).sum = s.parts.sum-cost p := by
    simpa only [after,v3] using erase_sum r hp
  have nextOpens : (after s p).openPrimes.toFinset = insert p (s.openPrimes.toFinset \ used p) := openSet
  have nextTwos : (after s p).twos = s.twos+(p+1).factorization 2 := by simp only [after,v2]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [nextTwos,nextSum,nextOpens] using step
  · rw [nextSum,nextOpens]
    simpa only [after,v2,dEq,r.den] using denStep
  · change (s.openPrimes.filter keep ++ [p]).Nodup
    rw [List.nodup_append_comm]
    simp only [List.singleton_append,List.nodup_cons,List.mem_filter,not_and]
    exact ⟨fun hx => (Finset.disjoint_left.mp r.state.disjoint (List.mem_toFinset.mpr hx) hp).elim,
      r.nodup.filter keep⟩
  · exact fun h => r.noZero (List.mem_of_mem_erase h)
  · intro j hj
    simp only [after,v3,List.count_erase,beq_iff_eq,r.counts j hj,erase_count hp]
  · rw [nextSum]
    exact (Nat.sub_le _ _).trans r.small
  · intro q hq
    change p+1≤q
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    have := least q mem
    omega
  · exact Finset.disjoint_left.mpr fun _ hf hs => Finset.disjoint_left.mp r.fixed hf (mem_of_mem_erase hs)
  · change 2≤p+1
    have := (r.state.future p hp).2
    omega

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

theorem weight_bounds {present a s S} (r : Realizes present a s S) (ha : 64≤a) :
    2*(s.denominator:ℚ)*threshold/((threshold:ℚ)+1) ≤
        (2^s.twos:ℕ)*(∏p∈S,ElevenForest.AW p) ∧
    (2^s.twos:ℕ)*(∏p∈S,ElevenForest.AW p) < 2*s.denominator := by
  have Hle : threshold≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  have Dpos : 0<s.denominator := by
    rw [r.den]
    exact Nat.mul_pos (by positivity) (Finset.prod_pos (fun c hc => (r.state.old c hc).1.pos))
  have nexp : (2:ℕ)^(a+1)=2*2^a := by rw [pow_succ,Nat.mul_comm]
  have E : (2^a+1)*2^s.twos*(∏q∈S,(q+1))=2*2^a*s.denominator*(∏q∈S,q) := by
    simpa only [r.den,nexp] using r.state.balance
  have w := ElevenCensusState.from_integer_balance threshold (2^a) (2^s.twos) s.denominator S Hle Dpos
    (fun q hq => (r.state.future q hq).1.pos) E
  have same : ∏q∈S,ElevenCensusState.W q = ∏q∈S,ElevenForest.AW q := by
    apply Finset.prod_congr rfl
    intro q hq
    have qpos : (0:ℚ)<q := by exact_mod_cast (r.state.future q hq).1.pos
    unfold ElevenCensusState.W ElevenForest.AW
    field_simp
  simpa only [same] using w

theorem below_two {present a s S} (r : Realizes present a s S) (ha : 64≤a) :
    2^s.twos<2*s.denominator := by
  have weight : (1:ℚ)≤∏p∈S,ElevenForest.AW p := by
    apply Finset.one_le_prod
    intro p _
    unfold ElevenForest.AW
    exact le_add_of_nonneg_right (by positivity)
  have h := (le_mul_of_one_le_right (show (0:ℚ)≤((2^s.twos:ℕ):ℚ) by positivity) weight).trans_lt
    (weight_bounds r ha).2
  exact_mod_cast h

theorem no_cap_prune {present a s S first rest} (caps : CapSound) (r : Realizes present a s S)
    (ha : 64≤a) (upper : 2^s.twos<2*s.denominator)
    (gap : 2^s.twos<threshold*(2*s.denominator-2^s.twos))
    (limit : ceiling s+1<2^128) (interval : floor s≤ceiling s)
    (ps : choices present s (floor s) (ceiling s)=first::rest) :
    let v := cap (first::rest) s first (ceiling s)
    ¬2^s.twos*v.numerator*(threshold+1)<s.denominator*v.denominator*(2*threshold) := by
  let v := cap (first::rest) s first (ceiling s)
  let W : ℚ := ∏p∈S,ElevenForest.AW p
  let N : ℚ := ((2^s.twos:ℕ):ℚ)
  have capQ : (v.denominator:ℚ)*W≤v.numerator := caps r ha upper gap limit interval ps
  have low := (div_le_iff₀ (by positivity : 0<(threshold:ℚ)+1)).mp (weight_bounds r ha).1
  have lowQ : 2*(s.denominator:ℚ)*threshold≤ N*W*((threshold:ℚ)+1) := low
  have N0 : 0≤N*((threshold:ℚ)+1) := by dsimp [N]; positivity
  have rat : (s.denominator:ℚ)*v.denominator*(2*threshold) ≤ N*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _ ≤ (v.denominator:ℚ)*(N*W*((threshold:ℚ)+1)) :=
      mul_le_mul_of_nonneg_left lowQ (Nat.cast_nonneg _)
    _ = (N*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _ ≤ (N*((threshold:ℚ)+1))*v.numerator := mul_le_mul_of_nonneg_left capQ N0
    _ = _ := by ring
  apply not_lt_of_ge
  dsimp only [N] at rat
  exact_mod_cast rat

theorem choice_bounds {present s lo hi p} (h : p∈choices present s lo hi) :
    lo≤p ∧ p≤hi :=
  RowCache.Fast.choices_bounds present s lo hi p h

/-- A successful finite traversal rules out every genuine integral state.
The remaining-weight estimate is its only mathematical parameter. -/
theorem run_sound (caps : CapSound) {present : Bool} {a : ℕ} (ha : 64≤a) (fuel : ℕ)
    (s : Node) (S : Finset ℕ) (yes : run present fuel s=true) : ¬Realizes present a s S := by
  induction fuel generalizing s S with
  | zero => simp [run] at yes
  | succ fuel ih =>
    intro r
    have upper := below_two r ha
    have d : ¬2*s.denominator≤2^s.twos := by omega
    simp only [run,d,if_false] at yes
    by_cases noGap : threshold*(2*s.denominator-2^s.twos)≤2^s.twos
    · simp [noGap] at yes
    rw [if_neg noGap] at yes
    by_cases tooLarge : 2^128≤ceiling s+1
    · rw [if_pos tooLarge] at yes
      contradiction
    rw [if_neg tooLarge] at yes
    have gap := Nat.lt_of_not_ge noGap
    have limit := Nat.lt_of_not_ge tooLarge
    obtain ⟨p,pc,hp,least,short⟩ := next_live r ha upper gap limit
    obtain ⟨le,hi⟩ := choice_bounds pc
    have interval := le.trans hi
    rw [if_neg (not_lt_of_ge interval)] at yes
    cases ps : choices present s (floor s) (ceiling s) with
    | nil => simp [ps] at pc
    | cons first rest =>
      have np := no_cap_prune caps r ha upper gap limit interval ps
      rw [ps] at yes
      simp only [np,if_false] at yes
      have all : (first::rest).all (fun q => run present fuel (after s q))=true := yes
      have child := (List.all_eq_true.mp all) p (ps ▸ pc)
      exact ih (after s p) (S.erase p) child (after_realizes r hp least short)

end OMA.ElevenReplaySound

/- The numerical pruning premise of the recursive exponent-eleven replay. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

theorem actual_cap_sound : CapSound := by
  intro present a s S first rest r ha _ gap limit _ head
  have Hle : threshold≤2^a := by
    unfold threshold
    exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  obtain ⟨p,hp,least,lower,upper⟩ :=
    least_in_window r.state (by unfold threshold; exact pow_pos (by decide) _ : 0<threshold) Hle r.small
      (r.den ▸ cap_gap gap)
  have lowerAll (q : ℕ) (hq : q∈S) : floor s≤q := by
    unfold floor
    rw [r.den]
    exact max_le (r.lower _ hq) ((Nat.succ_le_of_lt lower).trans (least _ hq))
  have within : ∃p∈S,p≤ceiling s := ⟨p,hp,by simpa only [interval_ceiling r] using upper⟩
  apply choices_cap_cross r.state r.nodup (r.first_two.trans (le_max_left _ _)) lowerAll limit within
    (bounded_cost (r.state.total.le.trans r.small)) (fun j hj => r.counts j (mem_Icc.mp hj).1)
    (fun q hq raw short => choice_mem r hq raw short) head


theorem closed_of_replay {present : Bool} {a : ℕ} (ha : 64≤a) (fuel : ℕ)
    (s : Node) (S : Finset ℕ) (yes : run present fuel s=true) : ¬Realizes present a s S :=
  run_sound actual_cap_sound ha fuel s S yes

end OMA.ElevenReplayCap

/- Put the normalized exponent-eleven balance into the exact replay start node. -/
namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- The part list uses the descending order of the published census job names. -/
def encode (v : Pattern) : List ℕ :=
  List.replicate v.fives 5 ++ List.replicate v.fours 4 ++ List.replicate v.threes 3 ++
  List.replicate v.twos 2 ++ List.replicate v.ones 1

def jobs (present : Bool) := (if present then presentPatterns else absentPatterns).map encode

theorem job_names :
    jobs true = [[5],[4,1],[3,2],[3,1,1],[2,2,1],[2,1,1,1],[1,1,1,1,1]] ∧
    jobs false = [[4],[3,1],[2,2],[2,1,1],[1,1,1,1]] := by decide

private theorem encode_sum (p : Pattern) : (encode p).sum=value p := by
  simp [encode,value,List.sum_replicate]
  omega

private theorem encode_positive (p : Pattern) : 0∉encode p := by simp [encode]

private theorem encode_counts {S : Finset ℕ} (small : ∑p∈S,cost p ≤ 5) (j : ℕ) (hj : 0<j) :
    (encode (partition S)).count j = count S j := by
  by_cases bound : j≤5
  · interval_cases j <;> simp_all [encode,partition,List.count_replicate]
  · have ne (k : ℕ) (hk : k≤5) : k≠j := by omega
    have zero : count S j=0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hp
      exact ne (cost p) (bounded_cost small p mem) eq
    simp [encode,List.count_replicate,ne 1 (by decide),ne 2 (by decide),ne 3 (by decide),
      ne 4 (by decide),ne 5 (by decide),zero]

private theorem initialNode {present : Bool} {a z b : ℕ} {opens : List ℕ} {D : ℕ} {S : Finset ℕ}
    (r : State a z b opens.toFinset S) (den : denominator b opens.toFinset = D)
    (nd : opens.Nodup) (small : b≤5) (exc : Disjoint (excluded present).toFinset S) :
    Realizes present a ⟨opens,encode (partition S),D,z,4⟩ S := by
  have costSmall := r.total.le.trans small
  have sum : (encode (partition S)).sum=b :=
    (encode_sum _).trans ((partition_value _ (bounded_cost costSmall)).trans r.total)
  refine ⟨?_,?_,nd,encode_positive _,encode_counts costSmall,?_,?_,exc,(show (2:ℕ)≤4 by decide)⟩
  · simpa only [sum] using r
  · simpa only [sum] using den.symm
  · simpa only [sum] using small
  · intro p hp
    exact (by decide : 4≤5).trans (r.future p hp).2

end OMA.ElevenReplaySound
namespace OMA.ElevenCensusReplay


def children (present : Bool) (s : Node) : Option (List Node) :=
  let N := 2^s.twos
  let D := s.denominator
  if 2*D≤N then some [] else
  if threshold*(2*D-N)≤N then none else
  let hi := ceiling s
  let lo := floor s
  if hi+1 ≥ 2^128 then none else
  if hi<lo then some [] else
  let ps := choices present s lo hi
  match ps with
  | [] => some []
  | first::_ =>
    let v := cap ps s first hi
    if N*v.numerator*(threshold+1) < D*v.denominator*(2*threshold) then some [] else
    some (ps.map (after s))

theorem one_layer (present : Bool) (k : ℕ) (s : Node) :
    run present (k+1) s = ((children present s).map (fun xs => xs.all (run present k))).getD false := by
  by_cases o : 2*s.denominator ≤ 2^s.twos
  · simp only [run,children,if_pos o]; rfl
  by_cases g : threshold*(2*s.denominator-2^s.twos) ≤ 2^s.twos
  · simp only [run,children,if_neg o,if_pos g]; rfl
  by_cases b : 2^128 ≤ ceiling s+1
  · simp only [run,children,if_neg o,if_neg g,if_pos b]; rfl
  by_cases u : ceiling s < floor s
  · simp only [run,children,if_neg o,if_neg g,if_neg b,if_pos u]; rfl
  cases h : choices present s (floor s) (ceiling s) with
  | nil => simp only [run,children,if_neg o,if_neg g,if_neg b,if_neg u,h]; rfl
  | cons p tail =>
    simp only [run,children,if_neg o,if_neg g,if_neg b,if_neg u,h]
    split <;> simp_all [List.all_map,Function.comp_def]

theorem link {present : Bool} {k : ℕ} {s : Node} {xs : List Node}
    (layer : children present s = some xs) (rest : xs.all (run present k) = true) :
    run present (k+1) s = true := by
  rw [one_layer,layer]
  exact rest

def cutRun (present : Bool) (refs : List (ℕ × Node)) : ℕ → Node → Bool
  | 0, s => refs.contains (0,s)
  | k+1, s => if refs.contains (k+1,s) then true else
      match children present s with
      | none => false
      | some xs => xs.all (cutRun present refs k)

theorem cut_sound {present : Bool} {refs : List (ℕ × Node)}
    (known : ∀ z∈refs,run present z.1 z.2 = true) :
    ∀ k s, cutRun present refs k s = true → run present k s = true := by
  intro k
  induction k with
  | zero =>
    intro s h
    exact known (0,s) (by simpa [cutRun] using h)
  | succ k ih =>
    intro s h
    by_cases seen : (k+1,s)∈refs
    · exact known (k+1,s) seen
    · have skip : refs.contains (k+1,s) = false := by simpa using seen
      cases next : children present s with
      | none => simp only [cutRun,skip,Bool.false_eq_true,if_false,next] at h
      | some xs =>
        apply link next
        have all : xs.all (cutRun present refs k) = true := by
          simpa only [cutRun,skip,Bool.false_eq_true,if_false,next] using h
        exact List.all_eq_true.mpr (fun q hq => ih q (List.all_eq_true.mp all q hq))

end OMA.ElevenCensusReplay


/- Reuse the proven remaining-weight cap on progressively shorter candidate
lists. A larger supplier horizon sharpens this cap while the next prime still
obeys the original smaller horizon. -/
namespace OMA.ElevenWideSuffix
open Finset ElevenCensusReplay ElevenReplaySound ElevenPartitionBridge ElevenReplayCap

def prune (s : Node) (x scan : ℕ) (xs : List ℕ) : Bool :=
  let v := cap (x::xs) s x scan
  decide (2^s.twos*v.numerator*(threshold+1)  <  s.denominator*v.denominator*(2*threshold))

def keep (s : Node) (hi scan : ℕ) : List ℕ → List ℕ
  | [] => []
  | x::xs => if hi < x || prune s x scan xs then [] else x :: keep s hi scan xs

private theorem no_prune {present a s S x xs scan} (r : Realizes present a s S)
    (ha : 64 ≤ a) (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) scan)
    (within : ∃p∈S,p ≤ scan) : prune s x scan xs=false := by
  let v := cap (x::xs) s x scan
  let W : ℚ := ∏p∈S,ElevenForest.AW p
  have h := cap_sound r.state cat r.nodup rfl (fun j hj => r.counts j (mem_Icc.mp hj).1)
    (bounded_cost (r.state.total.le.trans r.small)) within
  change W  ≤  (v.numerator:ℚ)/v.denominator at h
  have hQ : (v.denominator:ℚ)*W  ≤  v.numerator := by
    by_cases zero : v.denominator=0
    · simp [zero]
    · exact (mul_comm _ _).trans_le ((le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero zero)).mp h)
  have low := (div_le_iff₀ (by positivity : 0 < (threshold:ℚ)+1)).mp (weight_bounds r ha).1
  let N : ℚ := ((2^s.twos:ℕ):ℚ)
  change 2*(s.denominator:ℚ)*threshold  ≤  N*W*((threshold:ℚ)+1) at low
  have rat : (s.denominator:ℚ)*v.denominator*(2*threshold)  ≤  N*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _  ≤  (v.denominator:ℚ)*(N*W*((threshold:ℚ)+1)) :=
      mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)
    _ = (N*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _  ≤  (N*((threshold:ℚ)+1))*v.numerator :=
      mul_le_mul_of_nonneg_left hQ (by dsimp [N]; positivity)
    _ = _ := by ring
  rw [prune,decide_eq_false_iff_not]
  apply not_lt_of_ge
  dsimp only [N] at rat
  exact_mod_cast rat

private theorem mem_keep {present a s S hi scan p} (r : Realizes present a s S)
    (ha : 64 ≤ a) (hp : p∈S) (least : ∀q∈S,p ≤ q) (hiP : p ≤ hi) (wide : hi ≤ scan)
    (xs : List ℕ) (mem : p∈xs) (cat : Cata s.openPrimes.toFinset S (xs.map (tag s)) scan) :
    p ∈ keep s hi scan xs := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    have ord := List.pairwise_cons.mp cat.order
    have xp : x ≤ p := by
      rcases List.mem_cons.mp mem with e|rest
      · exact le_of_eq e.symm
      · exact ord.1 _ (List.mem_map_of_mem rest)
    have no := no_prune r ha cat ⟨p,hp,hiP.trans wide⟩
    rw [keep,if_neg (by simp [no,not_lt_of_ge (xp.trans hiP)])]
    by_cases eq : p=x
    · exact List.mem_cons.mpr (Or.inl eq)
    have more := (List.mem_cons.mp mem).resolve_left eq
    refine List.mem_cons.mpr (Or.inr (ih more ⟨ord.2,?_,?_⟩))
    · intro e he
      exact cat.bounds e (List.mem_cons_of_mem _ he)
    · intro q hq upper old
      have seen := cat.cover q hq upper old
      refine (List.mem_cons.mp seen).resolve_left ?_
      intro eqtag
      have qe : q=x := congrArg ElevenRemainingWeight.Entry.p eqtag
      have := least q hq
      omega

def run (present : Bool) (scale : ℕ) : ℕ → Node → Bool
  | 0, _ => false
  | k+1,s =>
    let N := 2^s.twos
    let D := s.denominator
    let hi := ceiling s
    let scan := max hi (scale*hi)
    if 2*D ≤ N then true else
    if threshold*(2*D-N) ≤ N || 2^128 ≤ scan+1 then false else
    (keep s hi scan (choices present s (floor s) scan)).all (fun p => run present scale k (after s p))

/-- A successful replay excludes the underlying exact balance at any scale. -/
theorem run_sound {present a s S} (ha : 64 ≤ a) (scale fuel : ℕ)
    (r : Realizes present a s S) : run present scale fuel s ≠ true := by
  induction fuel generalizing s S with
  | zero => simp [run]
  | succ k ih =>
    intro yes
    have below := below_two r ha
    simp only [run,not_le_of_gt below,if_false] at yes
    let hi := ceiling s
    let scan := max hi (scale*hi)
    have big : hi ≤ scan := le_max_left _ _
    change (if decide (threshold*(2*s.denominator-2^s.twos) ≤ 2^s.twos) || decide (2^128 ≤ scan+1)
      then false else (keep s hi scan (choices present s (floor s) scan)).all _) = true at yes
    by_cases bad : threshold*(2*s.denominator-2^s.twos) ≤ 2^s.twos ∨ 2^128 ≤ scan+1
    · simp only [Bool.or_eq_true,decide_eq_true_eq,if_pos bad,Bool.false_eq_true] at yes
    have gap : 2^s.twos  <  threshold*(2*s.denominator-2^s.twos) := by omega
    have limit : scan+1 < 2^128 := by omega
    simp only [Bool.or_eq_true,decide_eq_true_eq,if_neg bad] at yes
    obtain ⟨p,hchoice,hp,least,short⟩ := next_live r ha below gap (show ceiling s+1 < 2^128 by change hi+1 < _; omega)
    obtain ⟨lower,upper⟩ := choice_bounds hchoice
    have up : p ≤ scan := upper.trans big
    have within := mem_candidates r.state hp least s.openPrimes r.nodup rfl lower up limit.le
    have mem := choice_mem r hp within short
    have cat := choices_catalog (present:=present) r.state r.nodup (r.first_two.trans (le_max_left _ _))
      (fun q hq => lower.trans (least q hq)) limit (fun q hq raw sh => choice_mem r hq raw sh)
    have child := List.all_eq_true.mp yes p (mem_keep r ha hp least upper big _ mem cat)
    exact ih (after_realizes r hp least short) child

end OMA.ElevenWideSuffix

/- Independent kernel-checked checkpoints for the extended-horizon pair search. -/
namespace OMA.ElevenWideSuffix
open ElevenCensusReplay hiding run children one_layer link cutRun cut_sound

def children (present : Bool) (scale : ℕ) (s : Node) : Option (List Node) :=
  let N := 2^s.twos
  let D := s.denominator
  let hi := ceiling s
  let scan := max hi (scale*hi)
  if 2*D ≤ N then some [] else
  if threshold*(2*D-N) ≤ N || 2^128 ≤ scan+1 then none else
  some ((keep s hi scan (choices present s (floor s) scan)).map (after s))

theorem one_layer (present : Bool) (scale k : ℕ) (s : Node) :
    run present scale (k+1) s =
      ((children present scale s).map (fun xs => xs.all (run present scale k))).getD false := by
  simp only [run, children]
  split
  · rfl
  · split
    · rfl
    · simp [List.all_map, Function.comp_def]

def cutRun (present : Bool) (scale : ℕ) (refs : List (ℕ × Node)) : ℕ → Node → Bool
  | 0,s => refs.contains (0,s)
  | k+1,s => if refs.contains (k+1,s) then true else
      match children present scale s with
      | none => false
      | some xs => xs.all (cutRun present scale refs k)

theorem cut_sound {present : Bool} {scale : ℕ} {refs : List (ℕ × Node)}
    (known : ∀z∈refs,run present scale z.1 z.2=true) :
    ∀ k s, cutRun present scale refs k s=true → run present scale k s=true := by
  intro k
  induction k with
  | zero =>
    intro s h
    exact known (0,s) (by simpa [cutRun] using h)
  | succ k ih =>
    intro s h
    by_cases seen : (k+1,s)∈refs
    · exact known _ seen
    · have skip : refs.contains (k+1,s)=false := by simpa using seen
      cases next : children present scale s with
      | none => simp only [cutRun,skip,Bool.false_eq_true,if_false,next] at h
      | some xs =>
        rw [one_layer,next]
        apply List.all_eq_true.mpr
        have all : xs.all (cutRun present scale refs k)=true := by
          simpa only [cutRun,skip,Bool.false_eq_true,if_false,next] using h
        exact fun q hq => ih q (List.all_eq_true.mp all q hq)

end OMA.ElevenWideSuffix


namespace OMA.SevenCore1931No37
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound

def core : Finset ℕ := {5,7,11,13,19,23,31,43,137,257,547}
def root : Node := ⟨[13,19,31],[1,1],17710641,25,5⟩

private theorem bal_cancel {a : ℕ} {P : Finset ℕ} (hsub : core ⊆ P)
    (bal0 : (2^a+1)*2188*(∏ p ∈ P,(p+1)) = 2^(a+1)*2187*(∏ p ∈ P,p)) :
    (2^a+1)*2^25*(∏ r ∈ P \ core,(r+1)) = 2^(a+1)*17710641*(∏ r ∈ P \ core,r) := by
  rw [← Finset.prod_sdiff hsub (f := fun p => p+1), ← Finset.prod_sdiff hsub (f := fun p => p)] at bal0
  have hL : 2188 * (∏ p ∈ core, (p+1)) = 6933798045405 * 2^25 := by decide
  have hR : 2187 * (∏ p ∈ core, p) = 6933798045405 * 17710641 := by decide
  have hmul : 6933798045405 * ((2^a+1)*2^25*(∏ r ∈ P \ core,(r+1))) =
      6933798045405 * (2^(a+1)*17710641*(∏ r ∈ P \ core,r)) := by
    calc
      6933798045405 * ((2^a+1)*2^25*(∏ r ∈ P \ core,(r+1)))
          = (2^a+1)*(6933798045405*2^25)*(∏ r ∈ P \ core,(r+1)) := by ring
      _ = (2^a+1)*(2188*(∏ p ∈ core,(p+1)))*(∏ r ∈ P \ core,(r+1)) := by rw [← hL]
      _ = (2^a+1)*2188*((∏ r ∈ P \ core,(r+1))*(∏ p ∈ core,(p+1))) := by ring
      _ = 2^(a+1)*2187*((∏ r ∈ P \ core,r)*(∏ p ∈ core,p)) := bal0
      _ = 2^(a+1)*(2187*(∏ p ∈ core,p))*(∏ r ∈ P \ core,r) := by ring
      _ = 2^(a+1)*(6933798045405*17710641)*(∏ r ∈ P \ core,r) := by rw [hR]
      _ = 6933798045405 * (2^(a+1)*17710641*(∏ r ∈ P \ core,r)) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6933798045405) hmul

private theorem v3_budget {a : ℕ} {P : Finset ℕ} (ha16 : a % 16 = 8)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) (hsub : core ⊆ P)
    (bal0 : (2^a+1)*2188*(∏ p ∈ P,(p+1)) = 2^(a+1)*2187*(∏ p ∈ P,p)) :
    ∑ r ∈ P \ core, cost r = 2 := by
  have ha_ev : Even a := ⟨a / 2, by omega⟩
  have hnot3_pow : ¬ 3 ∣ 2^a + 1 := by
    obtain ⟨k, rfl⟩ := ha_ev
    have hm : (2 ^ (k + k) + 1) % 3 = 2 := by
      have : (2 ^ (k + k)) % 3 = 1 := by
        rw [← two_mul, pow_mul, Nat.pow_mod]; norm_num
      omega
    intro hd; have := Nat.mod_eq_zero_of_dvd hd; omega
  have hnot3_2188 : ¬ 3 ∣ 2188 := by decide
  have h2187 : (2187 : ℕ) = 3^7 := by decide
  have hP0 : ∀ p ∈ P, p ≠ 0 := fun p hp => (hP p hp).1.ne_zero
  have hP1 : ∀ p ∈ P, p + 1 ≠ 0 := fun _ _ => Nat.succ_ne_zero _
  have hnot3_prod : ¬ 3 ∣ ∏ p ∈ P, p := by
    intro hd
    obtain ⟨p, hp, h3p⟩ := Nat.prime_three.prime.exists_mem_finset_dvd hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp h3p
    exact (hP p hp).2.2 this.symm
  have hfac := congrArg (fun x => x.factorization 3) bal0
  rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr hP1),
    Nat.factorization_mul (by positivity) (by decide : (2188 : ℕ) ≠ 0),
    Nat.factorization_prod hP1, Finsupp.add_apply, Finsupp.add_apply, Finsupp.finsetSum_apply,
    Nat.factorization_eq_zero_of_not_dvd hnot3_pow, Nat.factorization_eq_zero_of_not_dvd hnot3_2188,
    zero_add, zero_add,
    Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr hP0),
    Nat.factorization_mul (by positivity) (by decide : (2187 : ℕ) ≠ 0),
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun hd => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)),
    h2187, Nat.prime_three.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hnot3_prod, zero_add, add_zero] at hfac
  rw [← Finset.sum_sdiff hsub (f := fun p => (p+1).factorization 3)] at hfac
  have hcore3 : ∑ p ∈ core, (p+1).factorization 3 = 5 := by
    have v1 : (5+1 : ℕ).factorization 3 = 1 := by
      rw [show (5+1:ℕ) = 3*2 by decide, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.prime_three.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3∣2)]
    have v2 : (11+1 : ℕ).factorization 3 = 1 := by
      rw [show (11+1:ℕ) = 3*4 by decide, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.prime_three.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3∣4)]
    have v3 : (23+1 : ℕ).factorization 3 = 1 := by
      rw [show (23+1:ℕ) = 3*8 by decide, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.prime_three.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3∣8)]
    have v4 : (137+1 : ℕ).factorization 3 = 1 := by
      rw [show (137+1:ℕ) = 3*46 by decide, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.prime_three.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3∣46)]
    have v5 : (257+1 : ℕ).factorization 3 = 1 := by
      rw [show (257+1:ℕ) = 3*86 by decide, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.prime_three.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3∣86)]
    have z7 : (7+1 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    have z13 : (13+1 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    have z19 : (19+1 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    have z31 : (31+1 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    have z37 : (37+1 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    have z43 : (43+1 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    have z547 : (547+1 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    simp [core, v1, v2, v3, v4, v5, z7, z13, z19, z31, z37, z43, z547]
  change ∑ r ∈ P \ core, (r+1).factorization 3 = 2
  omega

private theorem realized {a : ℕ} {P : Finset ℕ}
    (ha16 : a % 16 = 8)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hsub6 : ({11, 23, 43, 137, 257, 547} : Finset ℕ) ⊆ P)
    (havoids : ∀ p ∈ P, ¬ 257 ∣ p + 1 ∧ ¬ 547 ∣ p + 1)
    (bal0 : (2^a+1)*2188*(∏ p ∈ P,(p+1)) = 2^(a+1)*2187*(∏ p ∈ P,p))
    (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h13 : 13 ∈ P)
    (no9 : ∀ q ∈ P, q ∉ ({5,7,11,13,23,43,137,257,547} : Finset ℕ) → ¬ 9 ∣ q + 1)
    (h19 : 19 ∈ P) (h31 : 31 ∈ P) (h37 : 37 ∉ P) :
    Realizes true a root (P \ core) := by
  have hsub : core ⊆ P := by
    intro q hq
    simp only [core, mem_insert, mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h5
    · exact h7
    · exact hsub6 (by decide)
    · exact h13
    · exact h19
    · exact hsub6 (by decide)
    · exact h31
    
    · exact hsub6 (by decide)
    · exact hsub6 (by decide)
    · exact hsub6 (by decide)
    · exact hsub6 (by decide)
  set R := P \ core
  have total : ∑ r ∈ R, cost r = 2 := v3_budget ha16 hP hsub bal0
  have hle1 : ∀ r ∈ R, cost r ≤ 1 := by
    intro r hr
    obtain ⟨hrP, hrC⟩ := mem_sdiff.mp hr
    have hnot9 : ¬ 9 ∣ r + 1 := no9 r hrP (fun hm => hrC (by
      have : ({5,7,11,13,23,43,137,257,547} : Finset ℕ) ⊆ core := by decide
      exact this hm))
    by_contra hgt
    have h2 : 2 ≤ (r + 1).factorization 3 := by change ¬ (r + 1).factorization 3 ≤ 1 at hgt; omega
    have hd9 : 3 ^ 2 ∣ r + 1 := (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mpr h2
    exact hnot9 (by simpa using hd9)
  have hcount : ∀ j, 0 < j → ([1,1] : List ℕ).count j = count R j := by
    intro j hj
    have hzero_gt : ∀ k, 2 ≤ k → count R k = 0 := by
      intro k hk
      apply Finset.card_eq_zero.mpr; apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr; obtain ⟨hrR, heq⟩ := mem_filter.mp hr
      have := hle1 r hrR; omega
    by_cases h1 : j = 1
    · subst h1
      have hpart : partition R = ⟨count R 1, 0, 0, 0, 0⟩ := by
        simp [partition, hzero_gt 2 (by decide), hzero_gt 3 (by decide), hzero_gt 4 (by decide), hzero_gt 5 (by decide)]
      have hv := (partition_value R (bounded_cost (by omega : ∑ r ∈ R, cost r ≤ 5))).trans total
      rw [hpart] at hv
      change count R 1 + 2*0 + 3*0 + 4*0 + 5*0 = 2 at hv
      have hc1 : count R 1 = 2 := by omega
      simp [hc1]
    · have hj2 : 2 ≤ j := by omega
      rw [hzero_gt j hj2]
      have : j ≠ 1 := h1
      simp [List.count_cons, h1, Ne.symm h1]
  let O := ([13,19,31] : List ℕ).toFinset
  have den : denominator 2 O = 17710641 := by decide
  have state : State a 25 2 O R := by
    refine ⟨?_, ?_, ?_, fun r hr => (havoids r (mem_sdiff.mp hr).1).1, total, ?_⟩
    · intro r hr
      simp only [O, List.toFinset_cons, List.toFinset_nil, mem_insert, notMem_empty, or_false] at hr
      rcases hr with rfl|rfl|rfl <;> decide
    · intro r hr
      obtain ⟨hrp, hr2, hr3⟩ := hP r (mem_sdiff.mp hr).1
      have := hrp.two_le
      have hr4 : r ≠ 4 := by rintro rfl; exact absurd hrp (by decide)
      exact ⟨hrp, by omega⟩
    · apply disjoint_left.mpr; intro r hr hR
      exact (mem_sdiff.mp hR).2 ((show O ⊆ core by decide) hr)
    · simpa only [den] using bal_cancel hsub bal0
  have fixed : Disjoint (excluded true).toFinset R := by
    apply disjoint_left.mpr; intro r hr hR
    simp only [excluded, List.toFinset_cons, List.toFinset_nil, mem_insert, notMem_empty, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (mem_sdiff.mp hR).2 (by decide)
    · exact (mem_sdiff.mp hR).2 (by decide)
    · exact (mem_sdiff.mp hR).2 (by decide)
    · exact (mem_sdiff.mp hR).2 (by decide)
    · exact (mem_sdiff.mp hR).2 (by decide)
    · exact (mem_sdiff.mp hR).2 (by decide)
    · exact (mem_sdiff.mp hR).2 (by decide)
    · exact h37 (mem_sdiff.mp hR).1
    · exact (mem_sdiff.mp hR).2 (by decide)
    · exact (mem_sdiff.mp hR).2 (by decide)
    · exact (mem_sdiff.mp hR).2 (by decide)
    · exact (mem_sdiff.mp hR).2 (by decide)
  change Realizes true a root R
  refine ⟨?_, ?_, (by decide : ([13,19,31] : List ℕ).Nodup), (by decide : 0 ∉ ([1,1] : List ℕ)), hcount, ?_, ?_, fixed, (by decide : 2 ≤ 5)⟩
  · change State a 25 ([1,1] : List ℕ).sum O R; exact state
  · change 17710641 = denominator ([1,1] : List ℕ).sum O; exact den.symm
  · decide
  · intro r hr
    obtain ⟨hrp, hr2, hr3⟩ := hP r (mem_sdiff.mp hr).1
    change 5 ≤ r
    have := hrp.two_le
    have hr4 : r ≠ 4 := by rintro rfl; exact absurd hrp (by decide)
    omega

theorem from_wide (h : ElevenWideSuffix.run true 4 50 root = true) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H4_R1.H4 := by
  intro a P ha ha16 _ _ hP hsub6 havoids bal h5 h7 h13 _ no9 h19 h31 h37
  exact ElevenWideSuffix.run_sound ha 4 _ (realized ha16 hP hsub6 havoids bal h5 h7 h13 no9 h19 h31 h37) h

end OMA.SevenCore1931No37

namespace OMA.ElevenPairSlices
open OMA.ElevenCensusReplay

private abbrev Point := ℕ × Node
private abbrev Pass (p : Point) := ElevenWideSuffix.run true 4 p.1 p.2 = true
private abbrev Slice (refs : List Point) (p : Point) := ElevenWideSuffix.cutRun true 4 refs p.1 p.2 = true

private theorem linkSlices (p : Point) (refs : List {z : Point // Pass z})
    (ok : Slice (refs.map Subtype.val) p) : Pass p := by
  have known : ∀ z ∈ refs.map Subtype.val, Pass z := by
    intro z hz; obtain ⟨r, _, rfl⟩ := List.mem_map.mp hz; exact r.property
  exact ElevenWideSuffix.cut_sound (scale:=4) (refs:=refs.map Subtype.val) known p.1 p.2 ok

private def q_main_0 : Point := (40,⟨[47,61,8191,79087,131071,154591],[],9671496152574223200414403,84,154592⟩)
private def q_main_1 : Point := (40,⟨[47,61,103,6143,16381,131071,154591],[],154742563070678016589134191,88,154592⟩)
private def q_main_2 : Point := (40,⟨[47,61,4831,6143,16381,131071,210943],[],9903541150372983362650103111,94,210944⟩)
private def q_main_3 : Point := (42,⟨[47,61,103,4831,6143,16381],[],36894022145223606161,66,16382⟩)
private def q_main_4 : Point := (43,⟨[47,61,103,4831,6143,8191],[],18448137195014135771,65,8192⟩)
private def q_main_5 : Point := (44,⟨[47,61,103,4831,8191],[1],9009345854638191,54,8192⟩)
private def q_main_6 : Point := (46,⟨[47,61,103,151],[1],34379237721,36,152⟩)
private def q_main_7 : Point := (46,⟨[19,47,61,103,191],[],275413363553,39,192⟩)
private def q_main_8 : Point := (41,⟨[61,103,6007,8191,29023],[],2305881806694881981,62,29024⟩)
private def q_main_9 : Point := (39,⟨[47,487,607,1531,8191,13183,131071,524287],[],40564927526399142121211086293421,106,524288⟩)
private def q_main_10 : Point := (41,⟨[47,103,607,1531,8191,15583],[],147577478025493103437,68,15584⟩)
private def q_main_11 : Point := (40,⟨[47,103,487,8191,19423,48991],[],4722442814413539770497,73,48992⟩)
private def q_main_12 : Point := (43,⟨[47,103,487,607,1531],[],563068262576923,50,1532⟩)
private def q_main_13 : Point := (38,⟨[19,103,751,3061,8191,15583,131071,524287],[],10141236581081481073159978598759,104,524288⟩)
private def q_main_14 : Point := (39,⟨[19,103,751,3061,8191,15583,131071],[],19342910621628003504111257,85,131072⟩)
private def q_main_15 : Point := (41,⟨[19,103,487,751,3061,8191],[],4612040398065762863,63,8192⟩)
private def q_main_16 : Point := (38,⟨[61,607,823,6007,16381,98047,131071],[],9903539762859582730454073863,94,131072⟩)
private def q_main_17 : Point := (37,⟨[103,1531,6007,8191,15607,19423,131071],[],79228685411061639660597800147,97,131072⟩)
private def q_main_18 : Point := (34,⟨[103,1531,1951,6007,16381,131071,155383,1048573],[],166153554376279290873081765183661013,118,1048574⟩)
private def q_main_19 : Point := (40,⟨[103,607,1531,1951,6007,8191],[],2361489707665358769509,72,8192⟩)
private def q_main_20 : Point := (37,⟨[61,103,607,6007,12241,16381],[],1180602814776368250599,71,16382⟩)
private def q_main_21 : Point := (34,⟨[61,103,6007,8191,131071,155383,391711],[],633826836586441175521995473381,100,391712⟩)
private def q_main_22 : Point := (35,⟨[61,103,6007,8191,12241,131071,155383],[],19807139208892848119059068011,95,155384⟩)
private def q_main_23 : Point := (34,⟨[61,103,6007,19423,131071,262111,391711],[],2535313990176808537808038097981,102,391712⟩)
private def q_main_24 : Point := (36,⟨[61,103,6007,8191,12241,19423,131071],[],2475908335238255079490576691,92,131072⟩)
private def q_main_25 : Point := (37,⟨[61,103,6007,8191,12241,19423],[],18889825630675397910221,75,19424⟩)
private def q_main_26 : Point := (42,⟨[61,103,607,751,3061],[],2253160560598487,52,3062⟩)
private def q_main_27 : Point := (44,⟨[61,103,383,607,751],[],281921102485861,49,752⟩)
private def q_main_28 : Point := (44,⟨[47,61,383,607,823],[],140976951963797,48,824⟩)
private def q_main_29 : Point := (35,⟨[19,823,1951,6007,6121,16381,131071,524287],[],324518868304484936610077887771601,109,524288⟩)
private def q_main_30 : Point := (41,⟨[19,751,823,1951,3061],[],18023830539703049,55,3062⟩)
private def q_main_31 : Point := (47,⟨[19,47,61,103],[1],4325864349,33,104⟩)
private def q_main_32 : Point := (42,⟨[13,47,61,127,28927,131071,262111],[],1208935540812307290618103,81,262112⟩)
private def q_main_33 : Point := (44,⟨[13,47,61,127,8191,28927],[],288235992590854633,59,28928⟩)
private def q_main_34 : Point := (42,⟨[13,47,127,487,4831,262111],[1],36893559262605595329,66,262112⟩)
private def q_main_35 : Point := (42,⟨[13,47,127,487,4831,8191,524287],[1],604465228168166596288863,80,524288⟩)
private def q_main_36 : Point := (44,⟨[13,47,127,487,4831],[1],140755478643039,48,4832⟩)
private def q_main_37 : Point := (41,⟨[13,47,127,151,487,8191,24571,131071],[],38685688788810017765052463,86,131072⟩)
private def q_main_38 : Point := (42,⟨[13,47,127,151,487,8191,24571],[],295150634303621836753,69,24572⟩)
private def q_main_39 : Point := (43,⟨[13,47,127,151,487,6143,8191],[],73790661614388870749,67,8192⟩)
private def q_main_40 : Point := (40,⟨[13,47,127,7247,8191,15583,131071,524287],[],1267651908425711593010047058003,101,524288⟩)
private def q_main_41 : Point := (42,⟨[13,47,127,7247,8191,15583],[],18446939033939705939,65,15584⟩)
private def q_main_42 : Point := (45,⟨[13,47,127,151,487],[1],4399519204119,43,488⟩)
private def q_main_43 : Point := (42,⟨[61,127,151,563,1663,131071,524287],[],19342828124311675217861377,85,524288⟩)
private def q_main_44 : Point := (38,⟨[13,61,127,8191,9661,18013,131071,524287],[],2535308373530395226738181035777,102,524288⟩)
private def q_main_45 : Point := (40,⟨[13,61,127,8191,9661,18013],[],36893944376917907201,66,18014⟩)
private def q_main_46 : Point := (45,⟨[13,61,127,151,563],[],2200368270451,42,564⟩)
private def q_main_47 : Point := (44,⟨[13,61,151,751,1523],[],35198414257123,46,1524⟩)
private def q_main_48 : Point := (42,⟨[61,127,751,1663,4831,6143],[],73793212682832055891,67,6144⟩)
private def q_main_49 : Point := (38,⟨[127,1663,4831,8191,9011,131071,499711,524287],[],664615794944790073943869065555882349,120,524288⟩)
private def q_main_50 : Point := (40,⟨[61,127,1663,4831,8191,9011,131071],[],154743528134213441467606777,88,131072⟩)
private def q_main_51 : Point := (41,⟨[61,127,1663,4831,8191,9011],[],1180608434621033191687,71,9012⟩)
private def q_main_52 : Point := (39,⟨[127,1663,8191,9661,91621,131071],[1],154742994463621560173602611,88,131072⟩)
private def q_main_53 : Point := (36,⟨[127,751,1663,115931,131071,499711,524287,1048447],[],170141283851605998458605664896179051253,128,1048448⟩)
private def q_main_54 : Point := (36,⟨[127,751,1663,8191,115931,131071,499711,1048573],[],2658457560486031277166904077476086111,122,1048574⟩)
private def q_main_55 : Point := (40,⟨[61,127,751,1663,8191,115931],[],2361214130083156263967,72,115932⟩)
private def q_main_56 : Point := (38,⟨[61,1663,9661,131071,190753,262111],[1],4951785017949151828901090469,93,262112⟩)
private def q_main_57 : Point := (38,⟨[61,751,1663,9661,131071,195071,262111],[],1267657111696811419843268570311,101,262112⟩)
private def q_main_58 : Point := (39,⟨[61,127,751,1663,9661,131071,262111],[1],2475905488547683412502552021,92,262112⟩)
private def q_main_59 : Point := (41,⟨[61,127,751,1663,8191,9661],[1],590308624373119510731,70,9662⟩)
private def q_main_60 : Point := (43,⟨[61,127,751,1663,4831],[1],36037707642600711,56,4832⟩)
private def q_main_61 : Point := (39,⟨[61,127,151,1663,6007,6143,524287,1048447],[],10141205743002942263928801749203,104,1048448⟩)
private def q_main_62 : Point := (39,⟨[61,127,151,1663,6007,6143,8191,1048573],[],158456339752581757103451872761,98,1048574⟩)
private def q_main_63 : Point := (42,⟨[61,127,151,1663,6007,6143],[],18449050645906636627,65,6144⟩)
private def q_main_64 : Point := (44,⟨[61,127,151,751,1663],[1],1126411478789631,51,1664⟩)
private def q_main_65 : Point := (43,⟨[61,751,1811,3301],[],70382853456397,47,3302⟩)
private def q_main_66 : Point := (43,⟨[13,61,127,1811,6007],[],281569826912179,49,6008⟩)
private def q_main_67 : Point := (38,⟨[151,751,15607,26407,131071,262111],[1],1237945764812742498188473899,91,262112⟩)
private def q_main_68 : Point := (40,⟨[151,751,8191,15607,26407],[1],295152648134317294389,69,26408⟩)
private def q_main_69 : Point := (43,⟨[151,751,1951,3301],[1],563085126714921,50,3302⟩)
private def q_main_70 : Point := (37,⟨[13,6007,8191,48767,131071,154591,249727],[],40565178632729284460838286045333,106,249728⟩)
private def q_main_71 : Point := (41,⟨[13,127,1951,4831,6007,8191],[1],590323831415801627937,70,8192⟩)
private def q_main_72 : Point := (42,⟨[13,127,1951,4831,6007],[1],72069812161616607,57,6008⟩)
private def q_main_73 : Point := (39,⟨[13,127,751,1951,4831,8191,24571,131071],[],79228386440383937239585918127,97,131072⟩)
private def q_main_74 : Point := (35,⟨[13,127,1951,24571,154591,1048447,1048573,6152191],[],21267648139742149904210207770016342717,125,6152192⟩)
private def q_main_75 : Point := (38,⟨[13,127,751,1951,8191,24571,154591,524287],[],10141225893051078504739465725359,104,524288⟩)
private def q_main_76 : Point := (40,⟨[13,127,751,1951,4831,8191,24571],[],604469229962264247923537,80,24572⟩)
private def q_main_77 : Point := (44,⟨[13,127,151,751,1951],[1],281627853440271,49,1952⟩)
private def q_main_78 : Point := (36,⟨[61,4831,6007,24571,26407,131071,262111],[],10141247580256483251566910554513,104,262112⟩)
private def q_main_79 : Point := (38,⟨[61,4831,6007,8191,24571,26407],[],2417889510007093434240143,82,26408⟩)
private def q_main_80 : Point := (44,⟨[61,151,751,3301],[1],17605429384731,45,3302⟩)
private def q_main_81 : Point := (38,⟨[47,1663,1951,6091,8191,9661,131071],[],2475909238250068559106303697,92,131072⟩)
private def q_main_82 : Point := (46,⟨[13,47,61,127,151],[1],551069140557,40,152⟩)
private def q_main_83 : Point := (42,⟨[13,47,127,191,487,19423,131071],[],4722405826325475359669,73,131072⟩)
private def q_main_84 : Point := (44,⟨[13,47,127,191,487,607],[],1125975845403851,51,608⟩)
private def q_main_85 : Point := (42,⟨[13,19,127,191,487,6007,8191],[],36896968366575977257,66,8192⟩)
private def q_main_86 : Point := (39,⟨[61,127,191,607,751,1663,16381,1048573],[],4951764761546955108951289387,93,1048574⟩)
private def q_main_87 : Point := (41,⟨[61,127,191,607,751,1663,16381],[],4722384384822949960519,73,16382⟩)
private def q_main_88 : Point := (37,⟨[61,751,1663,19423,131071,388111,524287,1048447],[],10633826988181401279824337217195222307,124,1048448⟩)
private def q_main_89 : Point := (36,⟨[61,751,1663,8191,19423,388111,1048573,4194271],[],5316912227039443460617397156567398409,123,4194272⟩)
private def q_main_90 : Point := (38,⟨[61,751,1663,8191,19423,131071,388111,524287],[],83076852583100393136745249064612771,117,524288⟩)
private def q_main_91 : Point := (39,⟨[61,751,1663,8191,19423,131071,388111],[],158456823425147663658922019933,98,388112⟩)
private def q_main_92 : Point := (37,⟨[127,191,751,1663,19423,131071,499711,524287,1048447],[],5444522550859571398847125319303644159759,133,1048448⟩)
private def q_main_93 : Point := (39,⟨[127,191,751,1663,8191,19423,131071,499711],[],81129940277816429924482669611121,107,499712⟩)
private def q_main_94 : Point := (35,⟨[127,1663,19423,131071,573763,1048447,1048573,7995391],[],696898314723989583595970918895031546458263,140,7995392⟩)
private def q_main_95 : Point := (37,⟨[61,127,191,751,1663,19423,131071,1048447,1048573],[],1329230530732559844008534825633623111,121,1048574⟩)
private def q_main_96 : Point := (40,⟨[61,127,191,751,1663,8191,19423,131071],[],9903576981388847204471069971,94,131072⟩)
private def q_main_97 : Point := (38,⟨[61,751,1663,8191,155383,388111,524287],[],5070614731128702682512828429221,103,524288⟩)
private def q_main_98 : Point := (40,⟨[61,127,191,751,1663,8191,155383],[],604467090065382118026421,80,155384⟩)
private def q_main_99 : Point := (42,⟨[61,127,191,607,751,1663,8191],[],2361336334539086937709,72,8192⟩)
private def q_main_100 : Point := (41,⟨[13,127,191,607,751,8191,15607],[],4722789056425479213733,73,15608⟩)
private def q_main_101 : Point := (43,⟨[13,127,191,607,751,1951],[],72077457934447459,57,1952⟩)
private def q_main_102 : Point := (46,⟨[13,19,47,61,127,191],[],4414635565301,43,192⟩)
private def q_main_103 : Point := (46,⟨[13,47,61,127,227],[],276142814363,39,228⟩)
private def q_main_104 : Point := (43,⟨[13,127,487,607,1123],[],140856731022449,48,1124⟩)
private def q_main_105 : Point := (40,⟨[13,127,487,607,3061,6007],[],2306315992105001201,62,6008⟩)
private def q_main_106 : Point := (37,⟨[13,127,487,607,751,8191,12241,524287],[],4951772675633991343955893061,93,524288⟩)
private def q_main_107 : Point := (39,⟨[13,127,487,607,751,6121,8191],[],4722773213121657544643,73,8192⟩)
private def q_main_108 : Point := (35,⟨[13,127,751,12241,15583,19423,131071,524287],[],81129745665015869300637199114541,107,524288⟩)
private def q_main_109 : Point := (37,⟨[13,127,751,12241,15583,19423],[],1180604440520421548333,71,19424⟩)
private def q_main_110 : Point := (39,⟨[487,607,1531,3301,6007,8191],[],18891482857566849503111,75,8192⟩)
private def q_main_111 : Point := (43,⟨[13,127,383,487,607,751],[],36077510342101579,56,752⟩)
private def q_main_112 : Point := (34,⟨[127,1213,1663,6007,12241,15607,131071],[],9903540170658528666430059299,94,131072⟩)
private def q_main_113 : Point := (31,⟨[751,1663,8191,24481,131071,308101,499423],[],1298074591915181594431387459875563,111,499424⟩)
private def q_main_114 : Point := (28,⟨[127,1213,1663,24481,131071,499423,524287,2096893,6152191],[],713623871864591133855270063369784447173847433,150,6152192⟩)
private def q_main_115 : Point := (30,⟨[127,751,1213,1663,24481,131071,499423,524287,1048447],[],43556172374519860002772267926733576626227,136,1048448⟩)
private def q_main_116 : Point := (33,⟨[127,751,1213,1663,8191,15607,24481,131071],[],20282521940914548027507167818517,105,131072⟩)
private def q_main_117 : Point := (39,⟨[127,751,1213,1663,1951,3061],[],295291149454409035601,69,3062⟩)
private def q_main_118 : Point := (48,⟨[13,19,47,61],[1],545982879,30,62⟩)
private def q_main_119 : Point := (50,⟨[13,19,31],[1,1],17710641,25,5⟩)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000000 in
private theorem arithmeticFacts0 :
  ((((((Pass q_main_0 ∧
  (Pass q_main_1 ∧
  Pass q_main_2)) ∧
  ((Slice [q_main_1,q_main_2] q_main_3 ∧
  Slice [q_main_3] q_main_4) ∧
  (Pass q_main_5 ∧
  Slice [q_main_0,q_main_4,q_main_5] q_main_6))) ∧
  (((Pass q_main_7 ∧
  Pass q_main_8) ∧
  (Pass q_main_9 ∧
  Pass q_main_10)) ∧
  ((Pass q_main_11 ∧
  Slice [q_main_9,q_main_10,q_main_11] q_main_12) ∧
  (Pass q_main_13 ∧
  Slice [q_main_13] q_main_14)))) ∧
  (((Slice [q_main_14] q_main_15 ∧
  (Pass q_main_16 ∧
  Pass q_main_17)) ∧
  ((Pass q_main_18 ∧
  Slice [q_main_17,q_main_18] q_main_19) ∧
  (Pass q_main_20 ∧
  Pass q_main_21))) ∧
  (((Slice [q_main_21] q_main_22 ∧
  Pass q_main_23) ∧
  (Slice [q_main_22,q_main_23] q_main_24 ∧
  Slice [q_main_24] q_main_25)) ∧
  ((Slice [q_main_20,q_main_25] q_main_26 ∧
  Slice [q_main_16,q_main_19,q_main_26] q_main_27) ∧
  (Pass q_main_28 ∧
  Pass q_main_29))))) ∧
  ((((Slice [q_main_29] q_main_30 ∧
  (Slice [q_main_6,q_main_7,q_main_8,q_main_12,q_main_15,q_main_27,q_main_28,q_main_30] q_main_31 ∧
  Pass q_main_32)) ∧
  ((Slice [q_main_32] q_main_33 ∧
  Pass q_main_34) ∧
  (Pass q_main_35 ∧
  Slice [q_main_34,q_main_35] q_main_36))) ∧
  (((Pass q_main_37 ∧
  Slice [q_main_37] q_main_38) ∧
  (Slice [q_main_38] q_main_39 ∧
  Pass q_main_40)) ∧
  ((Slice [q_main_40] q_main_41 ∧
  Slice [q_main_36,q_main_39,q_main_41] q_main_42) ∧
  (Pass q_main_43 ∧
  Pass q_main_44)))) ∧
  (((Slice [q_main_44] q_main_45 ∧
  (Slice [q_main_43,q_main_45] q_main_46 ∧
  Pass q_main_47)) ∧
  ((Pass q_main_48 ∧
  Pass q_main_49) ∧
  (Slice [q_main_49] q_main_50 ∧
  Slice [q_main_50] q_main_51))) ∧
  (((Pass q_main_52 ∧
  Pass q_main_53) ∧
  (Pass q_main_54 ∧
  Slice [q_main_53,q_main_54] q_main_55)) ∧
  ((Pass q_main_56 ∧
  Pass q_main_57) ∧
  (Pass q_main_58 ∧
  Slice [q_main_52,q_main_55,q_main_56,q_main_57,q_main_58] q_main_59)))))) ∧
  (((((Slice [q_main_48,q_main_51,q_main_59] q_main_60 ∧
  (Pass q_main_61 ∧
  Pass q_main_62)) ∧
  ((Slice [q_main_61,q_main_62] q_main_63 ∧
  Slice [q_main_60,q_main_63] q_main_64) ∧
  (Pass q_main_65 ∧
  Pass q_main_66))) ∧
  (((Pass q_main_67 ∧
  Slice [q_main_67] q_main_68) ∧
  (Slice [q_main_68] q_main_69 ∧
  Pass q_main_70)) ∧
  ((Slice [q_main_70] q_main_71 ∧
  Slice [q_main_71] q_main_72) ∧
  (Pass q_main_73 ∧
  Pass q_main_74)))) ∧
  (((Slice [q_main_74] q_main_75 ∧
  (Slice [q_main_73,q_main_75] q_main_76 ∧
  Slice [q_main_69,q_main_72,q_main_76] q_main_77)) ∧
  ((Pass q_main_78 ∧
  Slice [q_main_78] q_main_79) ∧
  (Slice [q_main_79] q_main_80 ∧
  Pass q_main_81))) ∧
  (((Slice [q_main_42,q_main_46,q_main_47,q_main_64,q_main_65,q_main_66,q_main_77,q_main_80,q_main_81] q_main_82 ∧
  Pass q_main_83) ∧
  (Slice [q_main_83] q_main_84 ∧
  Pass q_main_85)) ∧
  ((Pass q_main_86 ∧
  Slice [q_main_86] q_main_87) ∧
  (Pass q_main_88 ∧
  Pass q_main_89))))) ∧
  ((((Slice [q_main_88,q_main_89] q_main_90 ∧
  (Slice [q_main_90] q_main_91 ∧
  Pass q_main_92)) ∧
  ((Slice [q_main_92] q_main_93 ∧
  Pass q_main_94) ∧
  (Pass q_main_95 ∧
  Slice [q_main_91,q_main_93,q_main_94,q_main_95] q_main_96))) ∧
  (((Pass q_main_97 ∧
  Slice [q_main_97] q_main_98) ∧
  (Slice [q_main_87,q_main_96,q_main_98] q_main_99 ∧
  Pass q_main_100)) ∧
  ((Slice [q_main_100] q_main_101 ∧
  Slice [q_main_84,q_main_85,q_main_99,q_main_101] q_main_102) ∧
  (Pass q_main_103 ∧
  Pass q_main_104)))) ∧
  (((Pass q_main_105 ∧
  (Pass q_main_106 ∧
  Slice [q_main_106] q_main_107)) ∧
  ((Pass q_main_108 ∧
  Slice [q_main_108] q_main_109) ∧
  (Pass q_main_110 ∧
  Slice [q_main_105,q_main_107,q_main_109,q_main_110] q_main_111))) ∧
  (((Pass q_main_112 ∧
  Pass q_main_113) ∧
  (Pass q_main_114 ∧
  Slice [q_main_114] q_main_115)) ∧
  ((Slice [q_main_113,q_main_115] q_main_116 ∧
  Slice [q_main_112,q_main_116] q_main_117) ∧
  (Slice [q_main_31,q_main_33,q_main_82,q_main_102,q_main_103,q_main_104,q_main_111,q_main_117] q_main_118 ∧
  Slice [q_main_118] q_main_119))))))) :=
  ⟨⟨⟨⟨⟨⟨by decide +kernel,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩⟩,
  ⟨⟨⟨⟨by decide +kernel,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩⟩⟩,
  ⟨⟨⟨⟨⟨by decide +kernel,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩⟩,
  ⟨⟨⟨⟨by decide +kernel,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩,
  ⟨⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩,
  ⟨⟨by decide +kernel,
  by decide +kernel⟩,
  ⟨by decide +kernel,
  by decide +kernel⟩⟩⟩⟩⟩⟩⟩

private theorem t_main_0 : Pass q_main_0 := arithmeticFacts0.1.1.1.1.1.1
private theorem t_main_1 : Pass q_main_1 := arithmeticFacts0.1.1.1.1.1.2.1
private theorem t_main_2 : Pass q_main_2 := arithmeticFacts0.1.1.1.1.1.2.2
private theorem t_main_3 : Pass q_main_3 := linkSlices q_main_3 [⟨q_main_1,t_main_1⟩,⟨q_main_2,t_main_2⟩] arithmeticFacts0.1.1.1.1.2.1.1
private theorem t_main_4 : Pass q_main_4 := linkSlices q_main_4 [⟨q_main_3,t_main_3⟩] arithmeticFacts0.1.1.1.1.2.1.2
private theorem t_main_5 : Pass q_main_5 := arithmeticFacts0.1.1.1.1.2.2.1
private theorem t_main_6 : Pass q_main_6 := linkSlices q_main_6 [⟨q_main_0,t_main_0⟩,⟨q_main_4,t_main_4⟩,⟨q_main_5,t_main_5⟩] arithmeticFacts0.1.1.1.1.2.2.2
private theorem t_main_7 : Pass q_main_7 := arithmeticFacts0.1.1.1.2.1.1.1
private theorem t_main_8 : Pass q_main_8 := arithmeticFacts0.1.1.1.2.1.1.2
private theorem t_main_9 : Pass q_main_9 := arithmeticFacts0.1.1.1.2.1.2.1
private theorem t_main_10 : Pass q_main_10 := arithmeticFacts0.1.1.1.2.1.2.2
private theorem t_main_11 : Pass q_main_11 := arithmeticFacts0.1.1.1.2.2.1.1
private theorem t_main_12 : Pass q_main_12 := linkSlices q_main_12 [⟨q_main_9,t_main_9⟩,⟨q_main_10,t_main_10⟩,⟨q_main_11,t_main_11⟩] arithmeticFacts0.1.1.1.2.2.1.2
private theorem t_main_13 : Pass q_main_13 := arithmeticFacts0.1.1.1.2.2.2.1
private theorem t_main_14 : Pass q_main_14 := linkSlices q_main_14 [⟨q_main_13,t_main_13⟩] arithmeticFacts0.1.1.1.2.2.2.2
private theorem t_main_15 : Pass q_main_15 := linkSlices q_main_15 [⟨q_main_14,t_main_14⟩] arithmeticFacts0.1.1.2.1.1.1
private theorem t_main_16 : Pass q_main_16 := arithmeticFacts0.1.1.2.1.1.2.1
private theorem t_main_17 : Pass q_main_17 := arithmeticFacts0.1.1.2.1.1.2.2
private theorem t_main_18 : Pass q_main_18 := arithmeticFacts0.1.1.2.1.2.1.1
private theorem t_main_19 : Pass q_main_19 := linkSlices q_main_19 [⟨q_main_17,t_main_17⟩,⟨q_main_18,t_main_18⟩] arithmeticFacts0.1.1.2.1.2.1.2
private theorem t_main_20 : Pass q_main_20 := arithmeticFacts0.1.1.2.1.2.2.1
private theorem t_main_21 : Pass q_main_21 := arithmeticFacts0.1.1.2.1.2.2.2
private theorem t_main_22 : Pass q_main_22 := linkSlices q_main_22 [⟨q_main_21,t_main_21⟩] arithmeticFacts0.1.1.2.2.1.1.1
private theorem t_main_23 : Pass q_main_23 := arithmeticFacts0.1.1.2.2.1.1.2
private theorem t_main_24 : Pass q_main_24 := linkSlices q_main_24 [⟨q_main_22,t_main_22⟩,⟨q_main_23,t_main_23⟩] arithmeticFacts0.1.1.2.2.1.2.1
private theorem t_main_25 : Pass q_main_25 := linkSlices q_main_25 [⟨q_main_24,t_main_24⟩] arithmeticFacts0.1.1.2.2.1.2.2
private theorem t_main_26 : Pass q_main_26 := linkSlices q_main_26 [⟨q_main_20,t_main_20⟩,⟨q_main_25,t_main_25⟩] arithmeticFacts0.1.1.2.2.2.1.1
private theorem t_main_27 : Pass q_main_27 := linkSlices q_main_27 [⟨q_main_16,t_main_16⟩,⟨q_main_19,t_main_19⟩,⟨q_main_26,t_main_26⟩] arithmeticFacts0.1.1.2.2.2.1.2
private theorem t_main_28 : Pass q_main_28 := arithmeticFacts0.1.1.2.2.2.2.1
private theorem t_main_29 : Pass q_main_29 := arithmeticFacts0.1.1.2.2.2.2.2
private theorem t_main_30 : Pass q_main_30 := linkSlices q_main_30 [⟨q_main_29,t_main_29⟩] arithmeticFacts0.1.2.1.1.1.1
private theorem t_main_31 : Pass q_main_31 := linkSlices q_main_31 [⟨q_main_6,t_main_6⟩,⟨q_main_7,t_main_7⟩,⟨q_main_8,t_main_8⟩,⟨q_main_12,t_main_12⟩,⟨q_main_15,t_main_15⟩,⟨q_main_27,t_main_27⟩,⟨q_main_28,t_main_28⟩,⟨q_main_30,t_main_30⟩] arithmeticFacts0.1.2.1.1.1.2.1
private theorem t_main_32 : Pass q_main_32 := arithmeticFacts0.1.2.1.1.1.2.2
private theorem t_main_33 : Pass q_main_33 := linkSlices q_main_33 [⟨q_main_32,t_main_32⟩] arithmeticFacts0.1.2.1.1.2.1.1
private theorem t_main_34 : Pass q_main_34 := arithmeticFacts0.1.2.1.1.2.1.2
private theorem t_main_35 : Pass q_main_35 := arithmeticFacts0.1.2.1.1.2.2.1
private theorem t_main_36 : Pass q_main_36 := linkSlices q_main_36 [⟨q_main_34,t_main_34⟩,⟨q_main_35,t_main_35⟩] arithmeticFacts0.1.2.1.1.2.2.2
private theorem t_main_37 : Pass q_main_37 := arithmeticFacts0.1.2.1.2.1.1.1
private theorem t_main_38 : Pass q_main_38 := linkSlices q_main_38 [⟨q_main_37,t_main_37⟩] arithmeticFacts0.1.2.1.2.1.1.2
private theorem t_main_39 : Pass q_main_39 := linkSlices q_main_39 [⟨q_main_38,t_main_38⟩] arithmeticFacts0.1.2.1.2.1.2.1
private theorem t_main_40 : Pass q_main_40 := arithmeticFacts0.1.2.1.2.1.2.2
private theorem t_main_41 : Pass q_main_41 := linkSlices q_main_41 [⟨q_main_40,t_main_40⟩] arithmeticFacts0.1.2.1.2.2.1.1
private theorem t_main_42 : Pass q_main_42 := linkSlices q_main_42 [⟨q_main_36,t_main_36⟩,⟨q_main_39,t_main_39⟩,⟨q_main_41,t_main_41⟩] arithmeticFacts0.1.2.1.2.2.1.2
private theorem t_main_43 : Pass q_main_43 := arithmeticFacts0.1.2.1.2.2.2.1
private theorem t_main_44 : Pass q_main_44 := arithmeticFacts0.1.2.1.2.2.2.2
private theorem t_main_45 : Pass q_main_45 := linkSlices q_main_45 [⟨q_main_44,t_main_44⟩] arithmeticFacts0.1.2.2.1.1.1
private theorem t_main_46 : Pass q_main_46 := linkSlices q_main_46 [⟨q_main_43,t_main_43⟩,⟨q_main_45,t_main_45⟩] arithmeticFacts0.1.2.2.1.1.2.1
private theorem t_main_47 : Pass q_main_47 := arithmeticFacts0.1.2.2.1.1.2.2
private theorem t_main_48 : Pass q_main_48 := arithmeticFacts0.1.2.2.1.2.1.1
private theorem t_main_49 : Pass q_main_49 := arithmeticFacts0.1.2.2.1.2.1.2
private theorem t_main_50 : Pass q_main_50 := linkSlices q_main_50 [⟨q_main_49,t_main_49⟩] arithmeticFacts0.1.2.2.1.2.2.1
private theorem t_main_51 : Pass q_main_51 := linkSlices q_main_51 [⟨q_main_50,t_main_50⟩] arithmeticFacts0.1.2.2.1.2.2.2
private theorem t_main_52 : Pass q_main_52 := arithmeticFacts0.1.2.2.2.1.1.1
private theorem t_main_53 : Pass q_main_53 := arithmeticFacts0.1.2.2.2.1.1.2
private theorem t_main_54 : Pass q_main_54 := arithmeticFacts0.1.2.2.2.1.2.1
private theorem t_main_55 : Pass q_main_55 := linkSlices q_main_55 [⟨q_main_53,t_main_53⟩,⟨q_main_54,t_main_54⟩] arithmeticFacts0.1.2.2.2.1.2.2
private theorem t_main_56 : Pass q_main_56 := arithmeticFacts0.1.2.2.2.2.1.1
private theorem t_main_57 : Pass q_main_57 := arithmeticFacts0.1.2.2.2.2.1.2
private theorem t_main_58 : Pass q_main_58 := arithmeticFacts0.1.2.2.2.2.2.1
private theorem t_main_59 : Pass q_main_59 := linkSlices q_main_59 [⟨q_main_52,t_main_52⟩,⟨q_main_55,t_main_55⟩,⟨q_main_56,t_main_56⟩,⟨q_main_57,t_main_57⟩,⟨q_main_58,t_main_58⟩] arithmeticFacts0.1.2.2.2.2.2.2
private theorem t_main_60 : Pass q_main_60 := linkSlices q_main_60 [⟨q_main_48,t_main_48⟩,⟨q_main_51,t_main_51⟩,⟨q_main_59,t_main_59⟩] arithmeticFacts0.2.1.1.1.1.1
private theorem t_main_61 : Pass q_main_61 := arithmeticFacts0.2.1.1.1.1.2.1
private theorem t_main_62 : Pass q_main_62 := arithmeticFacts0.2.1.1.1.1.2.2
private theorem t_main_63 : Pass q_main_63 := linkSlices q_main_63 [⟨q_main_61,t_main_61⟩,⟨q_main_62,t_main_62⟩] arithmeticFacts0.2.1.1.1.2.1.1
private theorem t_main_64 : Pass q_main_64 := linkSlices q_main_64 [⟨q_main_60,t_main_60⟩,⟨q_main_63,t_main_63⟩] arithmeticFacts0.2.1.1.1.2.1.2
private theorem t_main_65 : Pass q_main_65 := arithmeticFacts0.2.1.1.1.2.2.1
private theorem t_main_66 : Pass q_main_66 := arithmeticFacts0.2.1.1.1.2.2.2
private theorem t_main_67 : Pass q_main_67 := arithmeticFacts0.2.1.1.2.1.1.1
private theorem t_main_68 : Pass q_main_68 := linkSlices q_main_68 [⟨q_main_67,t_main_67⟩] arithmeticFacts0.2.1.1.2.1.1.2
private theorem t_main_69 : Pass q_main_69 := linkSlices q_main_69 [⟨q_main_68,t_main_68⟩] arithmeticFacts0.2.1.1.2.1.2.1
private theorem t_main_70 : Pass q_main_70 := arithmeticFacts0.2.1.1.2.1.2.2
private theorem t_main_71 : Pass q_main_71 := linkSlices q_main_71 [⟨q_main_70,t_main_70⟩] arithmeticFacts0.2.1.1.2.2.1.1
private theorem t_main_72 : Pass q_main_72 := linkSlices q_main_72 [⟨q_main_71,t_main_71⟩] arithmeticFacts0.2.1.1.2.2.1.2
private theorem t_main_73 : Pass q_main_73 := arithmeticFacts0.2.1.1.2.2.2.1
private theorem t_main_74 : Pass q_main_74 := arithmeticFacts0.2.1.1.2.2.2.2
private theorem t_main_75 : Pass q_main_75 := linkSlices q_main_75 [⟨q_main_74,t_main_74⟩] arithmeticFacts0.2.1.2.1.1.1
private theorem t_main_76 : Pass q_main_76 := linkSlices q_main_76 [⟨q_main_73,t_main_73⟩,⟨q_main_75,t_main_75⟩] arithmeticFacts0.2.1.2.1.1.2.1
private theorem t_main_77 : Pass q_main_77 := linkSlices q_main_77 [⟨q_main_69,t_main_69⟩,⟨q_main_72,t_main_72⟩,⟨q_main_76,t_main_76⟩] arithmeticFacts0.2.1.2.1.1.2.2
private theorem t_main_78 : Pass q_main_78 := arithmeticFacts0.2.1.2.1.2.1.1
private theorem t_main_79 : Pass q_main_79 := linkSlices q_main_79 [⟨q_main_78,t_main_78⟩] arithmeticFacts0.2.1.2.1.2.1.2
private theorem t_main_80 : Pass q_main_80 := linkSlices q_main_80 [⟨q_main_79,t_main_79⟩] arithmeticFacts0.2.1.2.1.2.2.1
private theorem t_main_81 : Pass q_main_81 := arithmeticFacts0.2.1.2.1.2.2.2
private theorem t_main_82 : Pass q_main_82 := linkSlices q_main_82 [⟨q_main_42,t_main_42⟩,⟨q_main_46,t_main_46⟩,⟨q_main_47,t_main_47⟩,⟨q_main_64,t_main_64⟩,⟨q_main_65,t_main_65⟩,⟨q_main_66,t_main_66⟩,⟨q_main_77,t_main_77⟩,⟨q_main_80,t_main_80⟩,⟨q_main_81,t_main_81⟩] arithmeticFacts0.2.1.2.2.1.1.1
private theorem t_main_83 : Pass q_main_83 := arithmeticFacts0.2.1.2.2.1.1.2
private theorem t_main_84 : Pass q_main_84 := linkSlices q_main_84 [⟨q_main_83,t_main_83⟩] arithmeticFacts0.2.1.2.2.1.2.1
private theorem t_main_85 : Pass q_main_85 := arithmeticFacts0.2.1.2.2.1.2.2
private theorem t_main_86 : Pass q_main_86 := arithmeticFacts0.2.1.2.2.2.1.1
private theorem t_main_87 : Pass q_main_87 := linkSlices q_main_87 [⟨q_main_86,t_main_86⟩] arithmeticFacts0.2.1.2.2.2.1.2
private theorem t_main_88 : Pass q_main_88 := arithmeticFacts0.2.1.2.2.2.2.1
private theorem t_main_89 : Pass q_main_89 := arithmeticFacts0.2.1.2.2.2.2.2
private theorem t_main_90 : Pass q_main_90 := linkSlices q_main_90 [⟨q_main_88,t_main_88⟩,⟨q_main_89,t_main_89⟩] arithmeticFacts0.2.2.1.1.1.1
private theorem t_main_91 : Pass q_main_91 := linkSlices q_main_91 [⟨q_main_90,t_main_90⟩] arithmeticFacts0.2.2.1.1.1.2.1
private theorem t_main_92 : Pass q_main_92 := arithmeticFacts0.2.2.1.1.1.2.2
private theorem t_main_93 : Pass q_main_93 := linkSlices q_main_93 [⟨q_main_92,t_main_92⟩] arithmeticFacts0.2.2.1.1.2.1.1
private theorem t_main_94 : Pass q_main_94 := arithmeticFacts0.2.2.1.1.2.1.2
private theorem t_main_95 : Pass q_main_95 := arithmeticFacts0.2.2.1.1.2.2.1
private theorem t_main_96 : Pass q_main_96 := linkSlices q_main_96 [⟨q_main_91,t_main_91⟩,⟨q_main_93,t_main_93⟩,⟨q_main_94,t_main_94⟩,⟨q_main_95,t_main_95⟩] arithmeticFacts0.2.2.1.1.2.2.2
private theorem t_main_97 : Pass q_main_97 := arithmeticFacts0.2.2.1.2.1.1.1
private theorem t_main_98 : Pass q_main_98 := linkSlices q_main_98 [⟨q_main_97,t_main_97⟩] arithmeticFacts0.2.2.1.2.1.1.2
private theorem t_main_99 : Pass q_main_99 := linkSlices q_main_99 [⟨q_main_87,t_main_87⟩,⟨q_main_96,t_main_96⟩,⟨q_main_98,t_main_98⟩] arithmeticFacts0.2.2.1.2.1.2.1
private theorem t_main_100 : Pass q_main_100 := arithmeticFacts0.2.2.1.2.1.2.2
private theorem t_main_101 : Pass q_main_101 := linkSlices q_main_101 [⟨q_main_100,t_main_100⟩] arithmeticFacts0.2.2.1.2.2.1.1
private theorem t_main_102 : Pass q_main_102 := linkSlices q_main_102 [⟨q_main_84,t_main_84⟩,⟨q_main_85,t_main_85⟩,⟨q_main_99,t_main_99⟩,⟨q_main_101,t_main_101⟩] arithmeticFacts0.2.2.1.2.2.1.2
private theorem t_main_103 : Pass q_main_103 := arithmeticFacts0.2.2.1.2.2.2.1
private theorem t_main_104 : Pass q_main_104 := arithmeticFacts0.2.2.1.2.2.2.2
private theorem t_main_105 : Pass q_main_105 := arithmeticFacts0.2.2.2.1.1.1
private theorem t_main_106 : Pass q_main_106 := arithmeticFacts0.2.2.2.1.1.2.1
private theorem t_main_107 : Pass q_main_107 := linkSlices q_main_107 [⟨q_main_106,t_main_106⟩] arithmeticFacts0.2.2.2.1.1.2.2
private theorem t_main_108 : Pass q_main_108 := arithmeticFacts0.2.2.2.1.2.1.1
private theorem t_main_109 : Pass q_main_109 := linkSlices q_main_109 [⟨q_main_108,t_main_108⟩] arithmeticFacts0.2.2.2.1.2.1.2
private theorem t_main_110 : Pass q_main_110 := arithmeticFacts0.2.2.2.1.2.2.1
private theorem t_main_111 : Pass q_main_111 := linkSlices q_main_111 [⟨q_main_105,t_main_105⟩,⟨q_main_107,t_main_107⟩,⟨q_main_109,t_main_109⟩,⟨q_main_110,t_main_110⟩] arithmeticFacts0.2.2.2.1.2.2.2
private theorem t_main_112 : Pass q_main_112 := arithmeticFacts0.2.2.2.2.1.1.1
private theorem t_main_113 : Pass q_main_113 := arithmeticFacts0.2.2.2.2.1.1.2
private theorem t_main_114 : Pass q_main_114 := arithmeticFacts0.2.2.2.2.1.2.1
private theorem t_main_115 : Pass q_main_115 := linkSlices q_main_115 [⟨q_main_114,t_main_114⟩] arithmeticFacts0.2.2.2.2.1.2.2
private theorem t_main_116 : Pass q_main_116 := linkSlices q_main_116 [⟨q_main_113,t_main_113⟩,⟨q_main_115,t_main_115⟩] arithmeticFacts0.2.2.2.2.2.1.1
private theorem t_main_117 : Pass q_main_117 := linkSlices q_main_117 [⟨q_main_112,t_main_112⟩,⟨q_main_116,t_main_116⟩] arithmeticFacts0.2.2.2.2.2.1.2
private theorem t_main_118 : Pass q_main_118 := linkSlices q_main_118 [⟨q_main_31,t_main_31⟩,⟨q_main_33,t_main_33⟩,⟨q_main_82,t_main_82⟩,⟨q_main_102,t_main_102⟩,⟨q_main_103,t_main_103⟩,⟨q_main_104,t_main_104⟩,⟨q_main_111,t_main_111⟩,⟨q_main_117,t_main_117⟩] arithmeticFacts0.2.2.2.2.2.2.1
private theorem t_main_119 : Pass q_main_119 := linkSlices q_main_119 [⟨q_main_118,t_main_118⟩] arithmeticFacts0.2.2.2.2.2.2.2

theorem part_main : Pass q_main_119 := t_main_119
end OMA.ElevenPairSlices

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H4_R1.H4 :=
  OMA.SevenCore1931No37.from_wide OMA.ElevenPairSlices.part_main
