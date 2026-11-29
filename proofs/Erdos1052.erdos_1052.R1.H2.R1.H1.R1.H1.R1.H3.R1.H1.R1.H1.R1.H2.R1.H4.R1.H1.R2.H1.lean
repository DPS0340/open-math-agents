import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R2

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R1.H4.R1.H1.R2.H1

If `q > 3` is prime with `q ∣ 1 + 3^(2^s)` (`s ≥ 12`) and `q + 7 = 8 * 3^e`, then
`2^(s+1) ∣ q - 1 = 8 * (3^e - 1)`. Writing `e = 2^t * u` (`u` odd), lifting-the-exponent
forces `t ≥ s - 4`. Raising `8 * 3^e ≡ 7 (mod q)` to `2^(s-t)` yields either a contradiction
(`t ≥ s`) or `q ∣ 7^(2^k) + 8^(2^k)` for `k ∈ {1, 2, 3, 4}`. The four values are
`113`, `6497`, `17 * 1326001`, and the prime `314707907280257`, none of whose prime factors
are `≡ 1 (mod 8192)`.
-/

namespace OMA.Proof_Erdos1052_Up87006_H1

private lemma zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro h'
  apply h
  have h2 : ((c : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h'
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp h2

private lemma prime_8329 : Nat.Prime 8329 := by
  refine lucas_primality 8329 (7 : ZMod 8329) ?_ (fun q hq hd => ?_)
  · rw [show 8329 - 1 = 8328 from by norm_num]; reduce_mod_char
  · have e : 8329 - 1 = [2 ^ 3, 3 ^ 1, 347 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (8329 - 1) / 2 = 4164 from by norm_num]
      have h2 : (7 : ZMod 8329) ^ 4164 = ((8328 : ℕ) : ZMod 8329) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (8329 - 1) / 3 = 2776 from by norm_num]
      have h2 : (7 : ZMod 8329) ^ 2776 = ((7276 : ℕ) : ZMod 8329) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (8329 - 1) / 347 = 24 from by norm_num]
      have h2 : (7 : ZMod 8329) ^ 24 = ((1328 : ℕ) : ZMod 8329) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

private lemma prime_714751 : Nat.Prime 714751 := by
  refine lucas_primality 714751 (6 : ZMod 714751) ?_ (fun q hq hd => ?_)
  · rw [show 714751 - 1 = 714750 from by norm_num]; reduce_mod_char
  · have e : 714751 - 1 = [2 ^ 1, 3 ^ 1, 5 ^ 3, 953 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (714751 - 1) / 2 = 357375 from by norm_num]
      have h2 : (6 : ZMod 714751) ^ 357375 = ((714750 : ℕ) : ZMod 714751) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (714751 - 1) / 3 = 238250 from by norm_num]
      have h2 : (6 : ZMod 714751) ^ 238250 = ((213833 : ℕ) : ZMod 714751) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (714751 - 1) / 5 = 142950 from by norm_num]
      have h2 : (6 : ZMod 714751) ^ 142950 = ((49315 : ℕ) : ZMod 714751) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (714751 - 1) / 953 = 750 from by norm_num]
      have h2 : (6 : ZMod 714751) ^ 750 = ((289238 : ℕ) : ZMod 714751) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

private lemma prime_1326001 : Nat.Prime 1326001 := by
  refine lucas_primality 1326001 (14 : ZMod 1326001) ?_ (fun q hq hd => ?_)
  · rw [show 1326001 - 1 = 1326000 from by norm_num]; reduce_mod_char
  · have e : 1326001 - 1 = [2 ^ 4, 3 ^ 1, 5 ^ 3, 13 ^ 1, 17 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (1326001 - 1) / 2 = 663000 from by norm_num]
      have h2 : (14 : ZMod 1326001) ^ 663000 = ((1326000 : ℕ) : ZMod 1326001) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (1326001 - 1) / 3 = 442000 from by norm_num]
      have h2 : (14 : ZMod 1326001) ^ 442000 = ((364621 : ℕ) : ZMod 1326001) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (1326001 - 1) / 5 = 265200 from by norm_num]
      have h2 : (14 : ZMod 1326001) ^ 265200 = ((383359 : ℕ) : ZMod 1326001) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (1326001 - 1) / 13 = 102000 from by norm_num]
      have h2 : (14 : ZMod 1326001) ^ 102000 = ((110316 : ℕ) : ZMod 1326001) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (1326001 - 1) / 17 = 78000 from by norm_num]
      have h2 : (14 : ZMod 1326001) ^ 78000 = ((349579 : ℕ) : ZMod 1326001) := by push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

private lemma prime_314707907280257 : Nat.Prime 314707907280257 := by
  refine lucas_primality 314707907280257 (3 : ZMod 314707907280257) ?_ (fun q hq hd => ?_)
  · rw [show 314707907280257 - 1 = 314707907280256 from by norm_num]; reduce_mod_char
  · have e : 314707907280257 - 1 = [2 ^ 7, 7 ^ 1, 59 ^ 1, 8329 ^ 1, 714751 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (314707907280257 - 1) / 2 = 157353953640128 from by norm_num]
      have h2 : (3 : ZMod 314707907280257) ^ 157353953640128 = ((314707907280256 : ℕ) : ZMod 314707907280257) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (314707907280257 - 1) / 7 = 44958272468608 from by norm_num]
      have h2 : (3 : ZMod 314707907280257) ^ 44958272468608 = ((36849045347662 : ℕ) : ZMod 314707907280257) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (314707907280257 - 1) / 59 = 5334032326784 from by norm_num]
      have h2 : (3 : ZMod 314707907280257) ^ 5334032326784 = ((163746009520714 : ℕ) : ZMod 314707907280257) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_8329).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (314707907280257 - 1) / 8329 = 37784596864 from by norm_num]
      have h2 : (3 : ZMod 314707907280257) ^ 37784596864 = ((213466843898271 : ℕ) : ZMod 314707907280257) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_714751).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (314707907280257 - 1) / 714751 = 440304256 from by norm_num]
      have h2 : (3 : ZMod 314707907280257) ^ 440304256 = ((164514704282633 : ℕ) : ZMod 314707907280257) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

private lemma three_pow_mod_two_pow {u : ℕ} (hu : Odd u) :
    ∀ t : ℕ, 1 ≤ t → 3 ^ (2 ^ t * u) % 2 ^ (t + 3) = 2 ^ (t + 2) + 1
  | 0, h => by omega
  | 1, _ => by
    rcases hu with ⟨k, rfl⟩
    have hpow : 3 ^ (2 ^ 1 * (2 * k + 1)) = (3 ^ 4) ^ k * 3 ^ 2 := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [hpow, show 2 ^ (1 + 3) = 16 by norm_num, show 2 ^ (1 + 2) + 1 = 9 by norm_num]
    rw [Nat.mul_mod, Nat.pow_mod]
    norm_num
  | t + 2, _ => by
    have ih := three_pow_mod_two_pow hu (t + 1) (by omega)
    set x := 3 ^ (2 ^ (t + 1) * u)
    have hx_eq : 3 ^ (2 ^ (t + 2) * u) = x ^ 2 := by
      dsimp only [x]
      rw [← pow_mul]
      congr 1
      rw [pow_succ']
      ring
    rw [hx_eq]
    have hdiv := Nat.div_add_mod x (2 ^ (t + 4))
    set k := x / 2 ^ (t + 4)
    have hx_form : x = 2 ^ (t + 4) * k + (2 ^ (t + 3) + 1) := by
      rw [← ih]; exact hdiv.symm
    have hsq : x ^ 2 =
        2 ^ (t + 5) * (2 ^ (t + 3) * k ^ 2 + 2 ^ (t + 3) * k + 2 ^ (t + 1) + k) +
          (2 ^ (t + 4) + 1) := by
      rw [hx_form]
      have h1 : 2 ^ (t + 4) = 2 * 2 ^ (t + 3) := by rw [pow_succ']
      have h2 : 2 ^ (t + 5) = 2 * 2 ^ (t + 4) := by rw [pow_succ']
      have h5 : 2 ^ (t + 3) * 2 ^ (t + 3) = 2 ^ (t + 5) * 2 ^ (t + 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have h6 : 2 ^ (t + 4) * 2 ^ (t + 4) = 2 ^ (t + 5) * 2 ^ (t + 3) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have h7 : 2 * (2 ^ (t + 4) * 2 ^ (t + 3)) = 2 ^ (t + 5) * 2 ^ (t + 3) := by
        rw [← pow_add, ← pow_succ', ← pow_add]; congr 1; omega
      linear_combination h5 + k ^ 2 * h6 + k * h7 + k * h2 + h1
    rw [hsq, Nat.mul_add_mod]
    have hlt : 2 ^ (t + 4) + 1 < 2 ^ (t + 5) := by
      have : 2 ^ (t + 5) = 2 * 2 ^ (t + 4) := by rw [pow_succ']
      have : 1 < 2 ^ (t + 4) := Nat.one_lt_pow (by omega) (by decide)
      omega
    exact Nat.mod_eq_of_lt hlt

theorem solution_aux :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R2.H1 := by
  intro s q e hs hq hq3 hd heq
  haveI : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by omega
  have hz : ((1 + 3 ^ (2 ^ s) : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have h3pow : (3 : ZMod q) ^ (2 ^ s) = -1 := by linear_combination hz
  have h3pow2 : (3 : ZMod q) ^ (2 ^ (s + 1)) = 1 := by
    rw [pow_succ, pow_mul, h3pow]; ring
  have h3ne1 : (3 : ZMod q) ^ (2 ^ s) ≠ 1 := by
    rw [h3pow]
    intro h
    have h2z : ((2 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination -h
    have h2d : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2z
    have := Nat.le_of_dvd (by decide) h2d
    omega
  have hord : orderOf (3 : ZMod q) = 2 ^ (s + 1) := orderOf_eq_prime_pow h3ne1 h3pow2
  have h30 : (3 : ZMod q) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by positivity)] at h3pow; exact one_ne_zero (neg_eq_zero.mp h3pow.symm)
  have hdvd_qm1 : 2 ^ (s + 1) ∣ q - 1 :=
    hord ▸ orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one h30)
  have h8192 : 8192 ∣ q - 1 :=
    dvd_trans (Nat.pow_dvd_pow 2 (show 13 ≤ s + 1 by omega)) hdvd_qm1
  have hq_ge : 8193 ≤ q := by
    have := Nat.le_of_dvd (by omega) h8192; omega
  have he_ne : e ≠ 0 := by
    rintro rfl; simp at heq; omega
  have h3e_ge : 1 ≤ 3 ^ e := Nat.one_le_pow e 3 (by decide)
  have hqm1_eq : q - 1 = 8 * (3 ^ e - 1) := by omega
  set t := e.factorization 2
  set u := ordCompl[2] e
  have he_split : 2 ^ t * u = e := Nat.ordProj_mul_ordCompl_eq_self e 2
  have hu_odd : Odd u := by
    have hnd : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two he_ne
    exact Nat.odd_iff.mpr (by omega)
  have h8z : (8 : ZMod q) * (3 : ZMod q) ^ e = (7 : ZMod q) := by
    have h1 : ((q + 7 : ℕ) : ZMod q) = ((8 * 3 ^ e : ℕ) : ZMod q) := by rw [heq]
    push_cast at h1
    rw [ZMod.natCast_self, zero_add] at h1
    exact h1.symm
  -- Show s ≤ t + 4
  have hs_le : s ≤ t + 4 := by
    by_cases ht0 : t = 0
    · have he_odd : Odd e := by rw [← he_split, ht0, pow_zero, one_mul]; exact hu_odd
      rcases he_odd with ⟨m, hm⟩
      have hmod4 : 3 ^ e % 4 = 3 := by
        rw [hm, pow_add, pow_one, pow_mul]
        norm_num [Nat.mul_mod, Nat.pow_mod]
      have hnd4 : ¬ 4 ∣ 3 ^ e - 1 := by omega
      have h32 : 32 ∣ q - 1 := dvd_trans (by decide : 32 ∣ 8192) h8192
      rw [hqm1_eq] at h32
      rcases h32 with ⟨c, hc⟩
      exact absurd ⟨c, by omega⟩ hnd4
    · have ht1 : 1 ≤ t := by omega
      have hmod := three_pow_mod_two_pow hu_odd t ht1
      rw [he_split] at hmod
      by_contra hlt
      push Not at hlt
      have hdvd_t6 : 2 ^ (t + 6) ∣ q - 1 :=
        dvd_trans (Nat.pow_dvd_pow 2 (show t + 6 ≤ s + 1 by omega)) hdvd_qm1
      rw [hqm1_eq] at hdvd_t6
      have h8pow : 2 ^ (t + 6) = 8 * 2 ^ (t + 3) := by
        rw [show t + 6 = 3 + (t + 3) by omega, pow_add]; norm_num
      rw [h8pow] at hdvd_t6
      have hdvd_t3 : 2 ^ (t + 3) ∣ 3 ^ e - 1 := (mul_dvd_mul_iff_left (by decide : 8 ≠ 0)).mp hdvd_t6
      have hmod0 : (3 ^ e - 1) % 2 ^ (t + 3) = 0 := Nat.mod_eq_zero_of_dvd hdvd_t3
      have h1 : (3 ^ e - 1) % 2 ^ (t + 3) = 2 ^ (t + 2) := by
        have hlt1 : 2 ^ (t + 2) < 2 ^ (t + 3) := by
          have : 2 ^ (t + 3) = 2 * 2 ^ (t + 2) := by rw [pow_succ']
          have : 0 < 2 ^ (t + 2) := by positivity
          omega
        have hdiv := Nat.div_add_mod (3 ^ e) (2 ^ (t + 3))
        have hsub : 3 ^ e - 1 = 2 ^ (t + 3) * (3 ^ e / 2 ^ (t + 3)) + 2 ^ (t + 2) := by omega
        rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt1]
      have hpos : 0 < 2 ^ (t + 2) := by positivity
      omega
  -- Split cases on t vs s
  by_cases hts1 : s + 1 ≤ t
  · have h3e1 : (3 : ZMod q) ^ e = 1 := by
      have hdvd : 2 ^ (s + 1) ∣ e := dvd_trans (Nat.pow_dvd_pow 2 hts1) ⟨u, he_split.symm⟩
      rcases hdvd with ⟨m, hm⟩
      rw [hm, pow_mul, h3pow2, one_pow]
    rw [h3e1, mul_one] at h8z
    have h10 : (1 : ZMod q) = 0 := by linear_combination h8z
    exact one_ne_zero h10
  · by_cases hts : t = s
    · have h3em1 : (3 : ZMod q) ^ e = -1 := by
        rw [← he_split, hts, pow_mul, h3pow, hu_odd.neg_one_pow]
      rw [h3em1] at h8z
      have h15 : ((15 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination -h8z
      have hd15 : q ∣ 15 := (ZMod.natCast_eq_zero_iff 15 q).mp h15
      have := Nat.le_of_dvd (by decide) hd15
      omega
    · set k := s - t
      have hk_ge1 : 1 ≤ k := by omega
      have hk_le4 : k ≤ 4 := by omega
      have hke : 2 ^ k * e = 2 ^ s * u := by
        rw [← he_split, ← mul_assoc, ← pow_add, show k + t = s by omega]
      have hpow_neg1 : ((3 : ZMod q) ^ e) ^ (2 ^ k) = -1 := by
        rw [← pow_mul, mul_comm e (2 ^ k), hke, pow_mul, h3pow, hu_odd.neg_one_pow]
      have hsum0 : ((7 ^ (2 ^ k) + 8 ^ (2 ^ k) : ℕ) : ZMod q) = 0 := by
        push_cast
        have h1 : (7 : ZMod q) ^ (2 ^ k) = ((8 : ZMod q) * (3 : ZMod q) ^ e) ^ (2 ^ k) := by
          rw [h8z]
        rw [h1, mul_pow, hpow_neg1]
        ring
      have hq_dvd : q ∣ 7 ^ (2 ^ k) + 8 ^ (2 ^ k) := (ZMod.natCast_eq_zero_iff _ _).mp hsum0
      interval_cases k
      · norm_num at hq_dvd
        have := Nat.le_of_dvd (by decide) hq_dvd; omega
      · norm_num at hq_dvd
        have := Nat.le_of_dvd (by decide) hq_dvd; omega
      · have hfac : 7 ^ (2 ^ 3) + 8 ^ (2 ^ 3) = 17 * 1326001 := by norm_num
        rw [hfac] at hq_dvd
        rcases hq.dvd_mul.mp hq_dvd with h17 | hbig
        · have := Nat.le_of_dvd (by decide) h17; omega
        · have hqeq := (Nat.prime_dvd_prime_iff_eq hq prime_1326001).mp hbig
          subst hqeq
          norm_num at h8192
      · have hval : 7 ^ (2 ^ 4) + 8 ^ (2 ^ 4) = 314707907280257 := by norm_num
        rw [hval] at hq_dvd
        have hqeq := (Nat.prime_dvd_prime_iff_eq hq prime_314707907280257).mp hq_dvd
        subst hqeq
        norm_num at h8192

end OMA.Proof_Erdos1052_Up87006_H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R2.H1 :=
  OMA.Proof_Erdos1052_Up87006_H1.solution_aux
