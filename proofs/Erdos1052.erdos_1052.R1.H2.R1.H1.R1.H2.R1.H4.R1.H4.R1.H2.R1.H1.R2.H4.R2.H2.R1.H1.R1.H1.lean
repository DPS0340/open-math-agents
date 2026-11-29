import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R1_H1_R1

/-!
A finite prime-shift weight certificate shows that 271 cannot be absent
when the mandatory ten-prime core and 15493 are present, 487 is absent,
and the 2-adic valuation is at least 128. The proof uses the path-bound
and five-fiber leaf estimate from the ancestor reductions.
-/

namespace Erdos1052No271

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen kernel_balance_one one_add_le_B two_pow_mul_pow_of_odd_primes_eq
    fiber_bound zleaf_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (far_step kk_le table_close)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private def roots : Finset ℕ := {3,7,31,67,127,271,577,1087,2311,8191,78607}
private def cut (j : ℕ) : ℕ := 16 - 4 * j
private def tailPart (j : ℕ) : ℚ :=
  if j < 4 then let u : ℚ := 2 ^ (cut j) * 17 ^ j; u / (u - 2)
  else 17 ^ 4 / (17 ^ 4 - 3)
private def tail : ℚ := ∏ j ∈ Finset.range 5, tailPart j

private lemma short_leaf {k j q : ℕ} (hj : j < 4) (hk : 1 ≤ k) (hcut : k ≤ cut j)
    (hp : q.Prime) (eq : q + 1 = 2 ^ k * 17 ^ j) : q ∈ roots := by
  have hq : q = 2 ^ k * 17 ^ j - 1 := by omega
  subst q
  interval_cases j <;> norm_num [cut] at hcut <;> interval_cases k <;>
    first | decide | (exfalso; norm_num at hp)

private lemma leaves_bound {L : Finset ℕ} (β : ℕ → ℚ)
    (hp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hl : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 17)
    (hw : ∀ x ∈ L, 0 ≤ β x ∧ β x ≤ ((x : ℚ) + 1) / (x - 1))
    (hr : ∀ x ∈ roots, 1 ≤ β x) :
    ∏ x ∈ L, β x ≤ (∏ x ∈ roots, β x) * tail := by
  classical
  have rep (x : ℕ) (hx : x ∈ L) : ∃ k j : ℕ, 1 ≤ k ∧ x + 1 = 2 ^ k * 17 ^ j := by
    obtain ⟨k, j, h⟩ := two_pow_mul_pow_of_odd_primes_eq (by omega : x + 1 ≠ 0) (hl x hx)
    refine ⟨k, j, ?_, h⟩
    by_contra! small
    have hk : k = 0 := by omega
    simp only [hk, pow_zero, one_mul] at h
    have hodd := (hp x hx).1.odd_of_ne_two (hp x hx).2
    have ho : Odd (17 ^ j : ℕ) := (by decide : Odd (17 : ℕ)).pow
    rw [← h] at ho
    rw [Nat.odd_iff] at hodd ho
    omega
  choose! K J H using rep
  let S := L.filter (fun x => x ∉ roots)
  have hs (x : ℕ) (hx : x ∈ S) := (Finset.mem_filter.mp hx)
  have fiber (j : ℕ) (hj : j ∈ Finset.range 5) :
      ∏ x ∈ S.filter (fun x => min (J x) 4 = j), β x ≤ tailPart j := by
    let T := S.filter (fun x => min (J x) 4 = j)
    have ht (x : ℕ) (hx : x ∈ T) := Finset.mem_filter.mp hx
    have major := Finset.prod_le_prod (fun x (hx : x ∈ T) => (hw x (hs x (ht x hx).1).1).1)
      (fun x (hx : x ∈ T) => (hw x (hs x (ht x hx).1).1).2)
    apply major.trans
    by_cases low : j < 4
    · let u := 2 ^ (cut j) * 17 ^ j
      have hu : 3 ≤ u := by dsimp [u]; interval_cases j <;> decide
      have b := fiber_bound hu T (fun x hx => by
        obtain ⟨hS, hj'⟩ := ht x hx
        have hxL := (hs x hS).1
        have hxJ : J x = j := by omega
        obtain ⟨hk, eq⟩ := H x hxL
        rw [hxJ] at eq
        have wide : cut j < K x := by
          by_contra! small
          exact (hs x hS).2 (short_leaf low hk small (hp x hxL).1 eq)
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt wide)
        refine ⟨d, by omega, ?_⟩
        rw [eq, hd, pow_add]
        dsimp [u]
        ring)
      simpa [u, tailPart, low] using b
    · have hj4 : j = 4 := by have := Finset.mem_range.mp hj; omega
      have b := zleaf_bound (z := 17) (by decide) 4 (by decide) T (fun x hx => by
        obtain ⟨hS, hj'⟩ := ht x hx
        obtain ⟨hk, eq⟩ := H x (hs x hS).1
        exact ⟨K x, J x, hk, by omega, eq⟩)
      simpa [tailPart, low] using b
  have hsmall : ∏ x ∈ L.filter (fun x => x ∈ roots), β x ≤ ∏ x ∈ roots, β x := by
    apply Finset.prod_le_prod_of_subset_of_one_le
    · exact fun x hx => (Finset.mem_filter.mp hx).2
    · exact fun x hx => (hw x (Finset.mem_filter.mp hx).1).1
    · exact fun x hx _ => hr x hx
  have htail : ∏ x ∈ S, β x ≤ tail := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := fun x => min (J x) 4) (t := Finset.range 5)
      (fun x _ => Finset.mem_range.mpr (by omega))]
    exact Finset.prod_le_prod (fun j _ => Finset.prod_nonneg fun x hx =>
      (hw x (hs x (Finset.mem_filter.mp hx).1).1).1) fiber
  have hmult := mul_le_mul hsmall htail
    (Finset.prod_nonneg fun x hx => (hw x (hs x hx).1).1)
    (Finset.prod_nonneg fun x hx => (zero_le_one.trans (hr x hx)))
  simpa only [S, Finset.prod_filter_mul_prod_filter_not] using hmult

private def trial : Finset ℕ :=
  {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,
   101,103,107,109,113,127,131,181,191,211,229}

private def Screen (p : ℕ) : Prop := 2 ≤ p ∧ ∀ d ∈ trial, d ∣ p → d = p

private lemma screen_of_prime {p : ℕ} (hp : p.Prime) : Screen p := by
  have ok : ∀ d ∈ trial, d ≠ 1 := by decide
  exact ⟨hp.two_le, fun d hd h => ((Nat.dvd_prime hp).mp h).resolve_left (ok d hd)⟩

private def B (p : ℕ) : ℚ := ((p : ℚ) + 1) / (p - 1)
private def step (c : ℕ) : ℚ := 1 + 1 / (c : ℚ)

private def tested : Finset ℕ :=
  {3,7,11,13,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103}

private def Eligible (c p : ℕ) : Prop :=
  p ≠ 17 ∧ p ≠ 5 ∧ p ≠ 2 ∧ p ≠ 271 ∧ p ≠ 487 ∧
  ¬ 5 ∣ p + 1 ∧ ¬ 271 ∣ p + 1 ∧ ¬ 487 ∣ p + 1 ∧
  (3 ∣ p + 1 → p = 11) ∧ (7 ∣ p + 1 → p = 13) ∧ (11 ∣ p + 1 → p = 43) ∧
  (13 ∣ p + 1 → p = 103) ∧ (31 ∣ p + 1 → p = 61) ∧
  (61 ∣ p + 1 → p = 15493) ∧ (127 ∣ p + 1 → p = 15493) ∧
  (∀ d ∈ tested, ¬ d * d ∣ p + 1 ∧ (d ∣ p + 1 → c ≤ d)) ∧ Screen p

private def searchRows : Finset ℕ :=
  {43, 67, 103, 577, 823, 1087, 1153, 2143, 5503, 8191, 15493, 16381}

private def allRows : Finset ℕ :=
  {3, 7, 11, 13, 31, 43, 61, 67, 103, 127, 577, 823, 1087, 1153, 2143, 5503, 8191, 15493, 16381}

private def wVal : ℕ → ℚ
  | 3 => 2080/1397
  | 7 => 20480/16459
  | 11 => 1560/1397
  | 13 => 17920/16459
  | 31 => 325120/309859
  | 43 => 130/127
  | 61 => 314960/309859
  | 67 => 43520/42859
  | 103 => 16640/16459
  | 127 => 312320/309859
  | 577 => 23120/23059
  | 823 => 16480/16459
  | 1087 => 21760/21739
  | 1153 => 23080/23059
  | 2143 => 42880/42859
  | 5503 => 110080/110059
  | 8191 => 131072/131047
  | 15493 => 309880/309859
  | 16381 => 131056/131047
  | _ => 1

private def cutoff : ℕ → ℕ
  | 43 => 130
  | 67 => 64
  | 103 => 40
  | 577 => 20
  | 823 => 40
  | 1087 => 40
  | 1153 => 40
  | 2143 => 40
  | 5503 => 40
  | 8191 => 16
  | 15493 => 40
  | 16381 => 16
  | _ => 1

private def weight (p : ℕ) : ℚ :=
  if p = 271 then 1 else if p ∈ allRows then wVal p else B p

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem no271_core {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h17 : 17 ∉ P)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (ha : 20 ≤ a) (he : 4 ≤ e)
    (hcore : ({3,7,11,13,31,43,61,67,103,127,15493} : Finset ℕ) ⊆ P)
    (hno487 : 487 ∉ P) (hno271 : 271 ∉ P) : False := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 17 ^ e → c ∈ ({17} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨close, _, uniq, _, _, square, _, _⟩ := facts hP hK E
  have h11 : 11 ∈ P := hcore (by decide)
  have h13 : 13 ∈ P := hcore (by decide)
  have h43 : 43 ∈ P := hcore (by decide)
  have h61 : 61 ∈ P := hcore (by decide)
  have h103 : 103 ∈ P := hcore (by decide)
  have h15493 : 15493 ∈ P := hcore (by decide)
  have only3 (p : ℕ) (hp : p ∈ P) (hd : 3 ∣ p + 1) : p = 11 :=
    uniq 3 (by decide) (by decide) (by decide) p hp 11 h11 hd (by decide)
  have only7 (p : ℕ) (hp : p ∈ P) (hd : 7 ∣ p + 1) : p = 13 :=
    uniq 7 (by decide) (by decide) (by decide) p hp 13 h13 hd (by decide)
  have only11 (p : ℕ) (hp : p ∈ P) (hd : 11 ∣ p + 1) : p = 43 :=
    uniq 11 (by decide) (by decide) (by decide) p hp 43 h43 hd (by decide)
  have only13 (p : ℕ) (hp : p ∈ P) (hd : 13 ∣ p + 1) : p = 103 :=
    uniq 13 (by decide) (by decide) (by decide) p hp 103 h103 hd (by decide)
  have only31 (p : ℕ) (hp : p ∈ P) (hd : 31 ∣ p + 1) : p = 61 :=
    uniq 31 (by decide) (by decide) (by decide) p hp 61 h61 hd (by decide)
  have only61 (p : ℕ) (hp : p ∈ P) (hd : 61 ∣ p + 1) : p = 15493 :=
    uniq 61 (by decide) (by decide) (by decide) p hp 15493 h15493 hd (by decide)
  have only127 (p : ℕ) (hp : p ∈ P) (hd : 127 ∣ p + 1) : p = 15493 :=
    uniq 127 (by decide) (by decide) (by decide) p hp 15493 h15493 hd (by decide)
  have no5 : 5 ∉ P := fun h5 => by have := only3 5 h5 (by decide); omega
  have base : ∀ c ∈ allRows, step c ≤ wVal c ∧ wVal c ≤ B c := by decide +kernel
  have rootOK : ∀ c ∈ roots, 1 ≤ weight c := by decide +kernel
  have far : ∀ c ∈ searchRows, 2 ≤ c * cutoff c - 1 ∧
      step c * B (c * cutoff c - 1) ≤ weight c := by decide +kernel
  have near : ∀ c ∈ searchRows, ∀ k : Fin (cutoff c), Eligible c (c * k.val - 1) →
      step c * weight (c * k.val - 1) ≤ weight c := by
    dsimp only [Eligible, Screen, tested, trial]
    decide +kernel
  have cap : (1 + 1 / (2 : ℚ) ^ 20) * (((1 + 17 ^ 4 : ℕ) : ℚ) / (17 ^ 4 : ℕ)) *
      ((∏ c ∈ roots, weight c) * tail) < 2 := by
    norm_num [roots, Finset.prod_insert, Finset.prod_singleton, weight, allRows, wVal, B,
      tail, Finset.prod_range_succ, tailPart, cut]
  have bounds (p : ℕ) (hp : p ∈ P) :
      1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ) + 1) / (p - 1) := by
    have hp271 : p ≠ 271 := fun h => hno271 (h ▸ hp)
    by_cases hS : p ∈ allRows
    · simpa [weight, hp271, hS, step, B] using base p hS
    · simpa [weight, hp271, hS, B] using
        (show 1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / (p - 1) ∧ _ ≤ _ from
          ⟨one_add_le_B (hP p hp).1.two_le, le_refl (((p : ℚ) + 1) / (p - 1))⟩)
  have td : ∀ d ∈ tested, d.Prime ∧ d ≠ 2 ∧ d ∉ ({17} : Finset ℕ) := by decide
  have edge : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({17} : Finset ℕ) → d ∣ p + 1 → c ≤ d) →
      weight c ≠ ((c : ℚ) + 1) / (c - 1) → (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
    intro p hp c hc hd least changed
    have hc271 : c ≠ 271 := fun h => hno271 (h ▸ hc)
    have hS : c ∈ allRows := by
      by_contra hn
      exact changed (by simp [weight, B, hn, hc271])
    by_cases hu : c = 3 ∨ c = 7 ∨ c = 11 ∨ c = 13 ∨ c = 31 ∨ c = 61 ∨ c = 127
    · rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [only3 p hp hd]; norm_num [weight, allRows, wVal]
      · rw [only7 p hp hd]; norm_num [weight, allRows, wVal]
      · rw [only11 p hp hd]; norm_num [weight, allRows, wVal]
      · rw [only13 p hp hd]; norm_num [weight, allRows, wVal]
      · rw [only31 p hp hd]; norm_num [weight, allRows, wVal]
      · rw [only61 p hp hd]; norm_num [weight, allRows, wVal]
      · rw [only127 p hp hd]; norm_num [weight, allRows, wVal]
    · have hsr : c ∈ searchRows := by
        have hsplit : ∀ x ∈ allRows,
            x = 3 ∨ x = 7 ∨ x = 11 ∨ x = 13 ∨ x = 31 ∨ x = 61 ∨ x = 127 ∨ x ∈ searchRows := by
          decide
        rcases hsplit c hS with h | h | h | h | h | h | h | h
        · exact (hu (Or.inl h)).elim
        · exact (hu (Or.inr (Or.inl h))).elim
        · exact (hu (Or.inr (Or.inr (Or.inl h)))).elim
        · exact (hu (Or.inr (Or.inr (Or.inr (Or.inl h))))).elim
        · exact (hu (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))).elim
        · exact (hu (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))).elim
        · exact (hu (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))).elim
        · exact h
      obtain ⟨k, hk⟩ := hd
      have farrow := far c hsr
      by_cases high : cutoff c ≤ k
      · have bound := Nat.mul_le_mul_left c high
        exact far_step farrow.1 (show c * cutoff c - 1 ≤ p by omega) (bounds p hp).2 farrow.2
      have eligible : Eligible c p := by
        refine ⟨fun h => h17 (h ▸ hp), fun h => no5 (h ▸ hp), (hP p hp).2,
          fun h => hno271 (h ▸ hp), fun h => hno487 (h ▸ hp),
          fun h => no5 (close 5 (by decide) (by decide) (by decide) p hp h),
          fun h => hno271 (close 271 (by norm_num) (by decide) (by decide) p hp h),
          fun h => hno487 (close 487 (by norm_num) (by decide) (by decide) p hp h),
          only3 p hp, only7 p hp, only11 p hp, only13 p hp, only31 p hp,
          only61 p hp, only127 p hp, ?_, screen_of_prime (hP p hp).1⟩
        intro d hd'
        obtain ⟨hpr, h2, hn⟩ := td d hd'
        exact ⟨square d hpr h2 hn p hp, least d hpr h2 hn⟩
      have ep : c * k - 1 = p := by omega
      change step c * weight p ≤ weight c
      simpa only [ep] using near c hsr ⟨k, by omega⟩ (by simpa only [ep] using eligible)
  obtain ⟨L, sub, hl, hm⟩ := master_gen hP hK (by positivity) E weight bounds edge
  have bound := leaves_bound weight (fun p hp => hP p (sub hp))
    (fun p hp c hpr h2 hd => Finset.mem_singleton.mp (hl p hp c hpr h2 hd))
    (fun p hp => ⟨(show (0 : ℚ) ≤ 1 + 1 / (p : ℚ) by positivity).trans (bounds p (sub hp)).1,
      (bounds p (sub hp)).2⟩) rootOK
  have total := hm.trans (mul_le_mul_of_nonneg_left bound (by positivity))
  have tailpos : (0 : ℚ) ≤ tail := by norm_num [tail, Finset.prod_range_succ, tailPart, cut]
  exact table_close ha total (by positivity) (kk_le (by decide : 1 ≤ 17) (le_refl 17) he)
    (Finset.prod_nonneg fun x hx => zero_le_one.trans (rootOK x hx)) tailpos (le_refl _) cap

end Erdos1052No271

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R1_H1_R1.H1 := by
  classical
  intro n h rep he _ _ hcore10 h15493 hno487 h128 hno271
  have pr : Nat.Prime 17 := by decide
  have he2 := (pr.pow_dvd_iff_le_factorization h.2.ne').mp ((rep 17).mpr rfl).2.2
  obtain ⟨hzn, hs⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated h.2.ne' rep
  obtain ⟨hP, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h
    (Nat.mem_primeFactors.mpr ⟨pr, hzn, h.2.ne'⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({17} : Finset ℕ))
  have hm (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h17 : p ≠ 17) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      by simpa using h17⟩
  have hn (p : ℕ) (hp : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2).2.1
  have h17 : 17 ∉ P := fun hmem => (Finset.mem_filter.mp hmem).2 (by simp)
  have hcore : ({3,7,11,13,31,43,61,67,103,127,15493} : Finset ℕ) ⊆ P := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hm 3 (by decide) (by decide) (by decide) (hcore10 3 (by decide))
    · exact hm 7 (by decide) (by decide) (by decide) (hcore10 7 (by decide))
    · exact hm 11 (by decide) (by decide) (by decide) (hcore10 11 (by decide))
    · exact hm 13 (by decide) (by decide) (by decide) (hcore10 13 (by decide))
    · exact hm 31 (by decide) (by decide) (by decide) (hcore10 31 (by decide))
    · exact hm 43 (by decide) (by decide) (by decide) (hcore10 43 (by decide))
    · exact hm 61 (by decide) (by decide) (by decide) (hcore10 61 (by decide))
    · exact hm 67 (by decide) (by decide) (by decide) (hcore10 67 (by decide))
    · exact hm 103 (by decide) (by decide) (by decide) (hcore10 103 (by decide))
    · exact hm 127 (by decide) (by decide) (by decide) (hcore10 127 (by decide))
    · exact hm 15493 (by norm_num) (by decide) (by decide) h15493
  exact Erdos1052No271.no271_core hP h17 E (by omega) (by omega) hcore
    (fun h487 => hno487 (hn 487 h487)) (fun h271 => hno271 (hn 271 h271))
