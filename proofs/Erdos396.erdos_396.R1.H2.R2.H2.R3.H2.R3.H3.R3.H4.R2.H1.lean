import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R2

/-!
# Proof of Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R3.H3.R3.H4.R2.H1

For fixed `L, C : ℕ` (`0 < C`), let `K₀ = Nat.log C X + 1` and `t₀ = K₀ / 10`.
For each prime `p ∈ C.primeFactors`, put `K = Nat.log p X + 1 ≥ K₀` and `t = K / 10 ≥ t₀`.
Any `m < X` failing `2 * v_p((m + L).descFactorial L) ≤ v_p(m.centralBinom)` either:
- has `p ^ (t + 1) ∣ m + j` for some `j ∈ Icc 1 L` (at most `2 * L * X / p ^ (t + 1)` such `m`), or
- has `v_p((m + L).descFactorial L) ≤ L + t` (since at most `L / p ^ r + 1` terms in `Icc 1 L`
  are divisible by `p ^ r` for `1 ≤ r ≤ t`, and `∑_{r=1}^t L / p ^ r ≤ L`), forcing
  `hiCount p K m ≤ v_p(m.centralBinom) < 2 * (L + t)`.
By an exponential-tilt sum over `range (p ^ K)` with weight `(1/2) ^ hiCount p K m`,
the second set has cardinality at most `4 ^ (L + t) * (5/6) ^ K * p ^ K ≤ 4 ^ L * C * (2/3) ^ t * X`.
Summing over `p ∈ C.primeFactors` gives `Bad.card ≤ M₀ * (2/3) ^ t₀ * X`, which implies
`Bad.card ^ (d + 1) ≤ X ^ d` for `d = 40 * (Nat.clog 2 C + 1)` and all sufficiently large `X`.
-/

namespace OMA.Proof_Erdos396_Up90676_H1

open Finset

private def hiCount (p K m : ℕ) : ℕ :=
  ((range K).filter (fun r => p ≤ 2 * ((m / p ^ r) % p))).card

private lemma hiCount_succ (p K q v : ℕ) (hp : 2 ≤ p) (hv : v < p ^ K) (hq : q < p) :
    hiCount p (K + 1) (q * p ^ K + v) = hiCount p K v + (if p ≤ 2 * q then 1 else 0) := by
  have hp_pos : 0 < p := by omega
  have hpK_pos : 0 < p ^ K := pow_pos hp_pos K
  have htop : (q * p ^ K + v) / p ^ K % p = q := by
    rw [Nat.mul_comm q (p ^ K), Nat.mul_add_div hpK_pos, Nat.div_eq_of_lt hv, add_zero,
      Nat.mod_eq_of_lt hq]
  have hlo : ∀ r < K, (q * p ^ K + v) / p ^ r % p = (v / p ^ r) % p := by
    intro r hr
    have hpr_pos : 0 < p ^ r := pow_pos hp_pos r
    have hsplit : q * p ^ K = p ^ r * (p * (q * p ^ (K - r - 1))) := by
      have hexp : r + 1 + (K - r - 1) = K := by omega
      calc q * p ^ K = q * p ^ (r + 1 + (K - r - 1)) := by rw [hexp]
        _ = q * (p ^ r * p * p ^ (K - r - 1)) := by rw [pow_add, pow_add, pow_one]
        _ = p ^ r * (p * (q * p ^ (K - r - 1))) := by ring
    rw [hsplit, Nat.mul_add_div hpr_pos, Nat.mul_add_mod]
  unfold hiCount
  rw [Finset.range_add_one, Finset.filter_insert]
  have hfilt : (range K).filter (fun r => p ≤ 2 * ((q * p ^ K + v) / p ^ r % p)) =
      (range K).filter (fun r => p ≤ 2 * (v / p ^ r % p)) := by
    refine Finset.filter_congr fun r hr => ?_
    rw [hlo r (mem_range.mp hr)]
  rw [hfilt, htop]
  split_ifs with h1
  · rw [Finset.card_insert_of_notMem (fun hm => by have := mem_range.mp (mem_filter.mp hm).1; omega)]
  · omega

private lemma one_step_weight_le (p : ℕ) (hp : 2 ≤ p) :
    ∑ q ∈ range p, (if p ≤ 2 * q then ((1 : ℚ) / 2) else 1) ≤ ((5 : ℚ) / 6) * (p : ℚ) := by
  let lo := (range p).filter (fun q => ¬ p ≤ 2 * q)
  let hi := (range p).filter (fun q => p ≤ 2 * q)
  have hlo_eq : lo = range ((p + 1) / 2) := by
    ext q
    simp only [lo, mem_filter, mem_range]
    omega
  have hlo_card : lo.card = (p + 1) / 2 := by rw [hlo_eq, Finset.card_range]
  have hhi_card : hi.card = p - (p + 1) / 2 := by
    have hsum : hi.card + lo.card = (range p).card := Finset.card_filter_add_card_filter_not _
    rw [Finset.card_range, hlo_card] at hsum
    omega
  have hsplit : ∑ q ∈ range p, (if p ≤ 2 * q then ((1 : ℚ) / 2) else 1) =
      (hi.card : ℚ) * ((1 : ℚ) / 2) + (lo.card : ℚ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (range p) (fun q => p ≤ 2 * q)]
    have h1 : ∑ q ∈ hi, (if p ≤ 2 * q then ((1 : ℚ) / 2) else 1) = (hi.card : ℚ) * ((1 : ℚ) / 2) := by
      have : ∀ q ∈ hi, (if p ≤ 2 * q then ((1 : ℚ) / 2) else 1) = (1 : ℚ) / 2 :=
        fun q hq => if_pos (mem_filter.mp hq).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ q ∈ lo, (if p ≤ 2 * q then ((1 : ℚ) / 2) else 1) = (lo.card : ℚ) := by
      have : ∀ q ∈ lo, (if p ≤ 2 * q then ((1 : ℚ) / 2) else 1) = 1 :=
        fun q hq => if_neg (mem_filter.mp hq).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact congrArg₂ (· + ·) h1 h2
  rw [hsplit, hhi_card, hlo_card]
  have hnat : 3 * ((p - (p + 1) / 2) + 2 * ((p + 1) / 2)) ≤ 5 * p := by omega
  have hQ : (3 : ℚ) * (((p - (p + 1) / 2 : ℕ) : ℚ) + 2 * (((p + 1) / 2 : ℕ) : ℚ)) ≤ 5 * (p : ℚ) := by
    exact_mod_cast hnat
  linarith

private lemma exp_tilt_sum_le (p : ℕ) (hp : 2 ≤ p) :
    ∀ K : ℕ, ∑ m ∈ range (p ^ K), ((1 : ℚ) / 2) ^ (hiCount p K m) ≤ (((5 : ℚ) / 6) * (p : ℚ)) ^ K := by
  intro K
  induction K with
  | zero =>
    simp [hiCount]
  | succ K ih =>
    have hp_pos : 0 < p := by omega
    have hpK_pos : 0 < p ^ K := pow_pos hp_pos K
    have hbij : ∑ m ∈ range (p ^ (K + 1)), ((1 : ℚ) / 2) ^ (hiCount p (K + 1) m) =
        ∑ qv ∈ range p ×ˢ range (p ^ K),
          ((1 : ℚ) / 2) ^ (hiCount p (K + 1) (qv.1 * p ^ K + qv.2)) := by
      refine (Finset.sum_bij (fun (qv : ℕ × ℕ) _ => qv.1 * p ^ K + qv.2) ?_ ?_ ?_ ?_).symm
      · intro qv hqv
        rcases mem_product.mp hqv with ⟨hq, hv⟩
        have hq' := mem_range.mp hq
        have hv' := mem_range.mp hv
        refine mem_range.mpr ?_
        rw [pow_succ']
        have h1 : qv.1 * p ^ K + p ^ K = (qv.1 + 1) * p ^ K := by ring
        have h2 : (qv.1 + 1) * p ^ K ≤ p * p ^ K := Nat.mul_le_mul_right _ (by omega)
        omega
      · intro qv1 h1 qv2 h2 heq
        rcases mem_product.mp h1 with ⟨_, hv1⟩
        rcases mem_product.mp h2 with ⟨_, hv2⟩
        have hv1' := mem_range.mp hv1
        have hv2' := mem_range.mp hv2
        have hqeq : qv1.1 = qv2.1 := by
          have h := congrArg (· / p ^ K) heq
          rw [Nat.mul_comm qv1.1 _, Nat.mul_comm qv2.1 _,
            Nat.mul_add_div hpK_pos, Nat.mul_add_div hpK_pos,
            Nat.div_eq_of_lt hv1', Nat.div_eq_of_lt hv2', add_zero, add_zero] at h
          exact h
        have hveq : qv1.2 = qv2.2 := by rw [hqeq] at heq; omega
        exact Prod.ext hqeq hveq
      · intro m hm
        have hm' := mem_range.mp hm
        have hq : m / p ^ K < p := by
          rw [pow_succ'] at hm'
          exact (Nat.div_lt_iff_lt_mul hpK_pos).mpr (by simpa [mul_comm] using hm')
        refine ⟨(m / p ^ K, m % p ^ K), mem_product.mpr ⟨mem_range.mpr hq, mem_range.mpr (Nat.mod_lt m hpK_pos)⟩, ?_⟩
        rw [Nat.mul_comm (m / p ^ K) (p ^ K), Nat.div_add_mod]
      · intro _ _; rfl
    rw [hbij, Finset.sum_product]
    have hfactor : ∀ q ∈ range p, ∀ v ∈ range (p ^ K),
        ((1 : ℚ) / 2) ^ (hiCount p (K + 1) (q * p ^ K + v)) =
          (if p ≤ 2 * q then ((1 : ℚ) / 2) else 1) * ((1 : ℚ) / 2) ^ (hiCount p K v) := by
      intro q hq v hv
      rw [hiCount_succ p K q v hp (mem_range.mp hv) (mem_range.mp hq), pow_add]
      split_ifs <;> ring
    calc ∑ q ∈ range p, ∑ v ∈ range (p ^ K),
            ((1 : ℚ) / 2) ^ (hiCount p (K + 1) (q * p ^ K + v))
        = ∑ q ∈ range p, ∑ v ∈ range (p ^ K),
            (if p ≤ 2 * q then ((1 : ℚ) / 2) else 1) * ((1 : ℚ) / 2) ^ (hiCount p K v) := by
          refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun v hv => hfactor q hq v hv
      _ = (∑ q ∈ range p, (if p ≤ 2 * q then ((1 : ℚ) / 2) else 1)) *
            (∑ v ∈ range (p ^ K), ((1 : ℚ) / 2) ^ (hiCount p K v)) := by
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul]
      _ ≤ (((5 : ℚ) / 6) * (p : ℚ)) * (((5 : ℚ) / 6) * (p : ℚ)) ^ K :=
          mul_le_mul (one_step_weight_le p hp) ih
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = (((5 : ℚ) / 6) * (p : ℚ)) ^ (K + 1) := (pow_succ' _ _).symm

private lemma hiCount_le_centralBinom_val {p K m : ℕ} (hp : p.Prime) :
    hiCount p K m ≤ m.centralBinom.factorization p := by
  have hf := Nat.factorization_choose' (p := p) (n := m) (k := m)
    (b := Nat.log p (m + m) + 1) hp (Nat.lt_succ_self _)
  rw [Nat.centralBinom, two_mul, hf]
  let S := (range K).filter (fun r => p ≤ 2 * ((m / p ^ r) % p))
  let T := (Ico 1 (Nat.log p (m + m) + 1)).filter (fun j => p ^ j ≤ m % p ^ j + m % p ^ j)
  change S.card ≤ T.card
  have hinj : Set.InjOn (· + 1) (S : Set ℕ) := fun _ _ _ _ h => Nat.succ.inj h
  have hsub : S.image (· + 1) ⊆ T := by
    intro j hj
    rcases mem_image.mp hj with ⟨r, hrS, rfl⟩
    have hr_dig : p ≤ 2 * ((m / p ^ r) % p) := (mem_filter.mp hrS).2
    have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
    have hdiv_ge : p ^ r * ((m / p ^ r) % p) ≤ m % p ^ (r + 1) := by
      have h1 : (m % p ^ (r + 1)) / p ^ r = (m / p ^ r) % p := by
        have hdiv := Nat.div_add_mod m (p ^ (r + 1))
        have hmlt := Nat.mod_lt m (pow_pos hp.pos (r + 1))
        have hm_div : m / p ^ r = (m % p ^ (r + 1)) / p ^ r + p * (m / p ^ (r + 1)) := by
          have hmul : p ^ (r + 1) * (m / p ^ (r + 1)) = p ^ r * (p * (m / p ^ (r + 1))) := by
            rw [pow_succ]; ring
          conv_lhs => rw [← hdiv, add_comm, hmul]
          exact Nat.add_mul_div_left _ _ hpr_pos
        rw [hm_div, Nat.add_mul_mod_self_left]
        have hltp : (m % p ^ (r + 1)) / p ^ r < p := by
          rw [Nat.div_lt_iff_lt_mul hpr_pos, ← pow_succ']; exact hmlt
        exact (Nat.mod_eq_of_lt hltp).symm
      rw [← h1]
      exact Nat.mul_div_le (m % p ^ (r + 1)) (p ^ r)
    have hcarry : p ^ (r + 1) ≤ m % p ^ (r + 1) + m % p ^ (r + 1) := by
      calc p ^ (r + 1) = p ^ r * p := pow_succ p r
        _ ≤ p ^ r * (2 * ((m / p ^ r) % p)) := Nat.mul_le_mul_left _ hr_dig
        _ = p ^ r * ((m / p ^ r) % p) + p ^ r * ((m / p ^ r) % p) := by ring
        _ ≤ m % p ^ (r + 1) + m % p ^ (r + 1) := Nat.add_le_add hdiv_ge hdiv_ge
    have hle_2m : p ^ (r + 1) ≤ m + m :=
      hcarry.trans (Nat.add_le_add (Nat.mod_le m _) (Nat.mod_le m _))
    have hlog : r + 1 ≤ Nat.log p (m + m) := Nat.le_log_of_pow_le hp.one_lt hle_2m
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hcarry⟩
  rw [← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card hsub

private lemma interval_mult_count_le (a L q : ℕ) (hq : 0 < q) :
    ((Icc 1 L).filter (fun j => q ∣ a + j)).card ≤ L / q + 1 := by
  set S := (Icc 1 L).filter (fun j => q ∣ a + j)
  by_cases hne : S.Nonempty
  · let j₀ := S.min' hne
    have hj0S : j₀ ∈ S := S.min'_mem hne
    have hj0_dvd : q ∣ a + j₀ := (mem_filter.mp hj0S).2
    have hdvd_diff : ∀ j ∈ S, j₀ ≤ j ∧ q ∣ j - j₀ := by
      intro j hj
      have hle : j₀ ≤ j := S.min'_le j hj
      have hj_dvd : q ∣ a + j := (mem_filter.mp hj).2
      have hsub : (a + j) - (a + j₀) = j - j₀ := by omega
      refine ⟨hle, ?_⟩
      rw [← hsub]
      exact Nat.dvd_sub hj_dvd hj0_dvd
    have hinj : Set.InjOn (fun j => (j - j₀) / q) (S : Set ℕ) := by
      intro j1 h1 j2 h2 heq
      dsimp only at heq
      obtain ⟨hle1, hd1⟩ := hdvd_diff j1 h1
      obtain ⟨hle2, hd2⟩ := hdvd_diff j2 h2
      have hdiff : j1 - j₀ = j2 - j₀ := by
        calc j1 - j₀ = q * ((j1 - j₀) / q) := (Nat.mul_div_cancel' hd1).symm
          _ = q * ((j2 - j₀) / q) := by rw [heq]
          _ = j2 - j₀ := Nat.mul_div_cancel' hd2
      omega
    have himg : S.image (fun j => (j - j₀) / q) ⊆ range (L / q + 1) := by
      intro z hz
      rcases mem_image.mp hz with ⟨j, hjS, rfl⟩
      have hjL : j ≤ L := (mem_Icc.mp (mem_filter.mp hjS).1).2
      have hle : (j - j₀) / q ≤ L / q := Nat.div_le_div_right (by omega : j - j₀ ≤ L)
      exact mem_range.mpr (by omega)
    calc S.card = (S.image (fun j => (j - j₀) / q)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (range (L / q + 1)).card := Finset.card_le_card himg
      _ = L / q + 1 := Finset.card_range _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

private lemma range_shift_mult_count_le (X j q : ℕ) (hq : 0 < q) :
    ((range X).filter (fun m => q ∣ m + j)).card ≤ X / q + 1 := by
  set S := (range X).filter (fun m => q ∣ m + j)
  by_cases hne : S.Nonempty
  · let m₀ := S.min' hne
    have hm0S : m₀ ∈ S := S.min'_mem hne
    have hm0_dvd : q ∣ m₀ + j := (mem_filter.mp hm0S).2
    have hdvd_diff : ∀ m ∈ S, m₀ ≤ m ∧ q ∣ m - m₀ := by
      intro m hm
      have hle : m₀ ≤ m := S.min'_le m hm
      have hm_dvd : q ∣ m + j := (mem_filter.mp hm).2
      have hsub : (m + j) - (m₀ + j) = m - m₀ := by omega
      refine ⟨hle, ?_⟩
      rw [← hsub]
      exact Nat.dvd_sub hm_dvd hm0_dvd
    have hinj : Set.InjOn (fun m => (m - m₀) / q) (S : Set ℕ) := by
      intro m1 h1 m2 h2 heq
      dsimp only at heq
      obtain ⟨hle1, hd1⟩ := hdvd_diff m1 h1
      obtain ⟨hle2, hd2⟩ := hdvd_diff m2 h2
      have hdiff : m1 - m₀ = m2 - m₀ := by
        calc m1 - m₀ = q * ((m1 - m₀) / q) := (Nat.mul_div_cancel' hd1).symm
          _ = q * ((m2 - m₀) / q) := by rw [heq]
          _ = m2 - m₀ := Nat.mul_div_cancel' hd2
      omega
    have himg : S.image (fun m => (m - m₀) / q) ⊆ range (X / q + 1) := by
      intro z hz
      rcases mem_image.mp hz with ⟨m, hmS, rfl⟩
      have hmX : m < X := mem_range.mp (mem_filter.mp hmS).1
      have hle : (m - m₀) / q ≤ X / q := Nat.div_le_div_right (by omega : m - m₀ ≤ X)
      exact mem_range.mpr (by omega)
    calc S.card = (S.image (fun m => (m - m₀) / q)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (range (X / q + 1)).card := Finset.card_le_card himg
      _ = X / q + 1 := Finset.card_range _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

private lemma descFact_val_le {p m L t : ℕ} (hp : p.Prime)
    (hno : ∀ j ∈ Icc 1 L, ¬ p ^ (t + 1) ∣ m + j) :
    ((m + L).descFactorial L).factorization p ≤ L + t := by
  have hprod_eq : (m + L).descFactorial L = ∏ j ∈ Icc 1 L, (m + j) := by
    rw [Nat.descFactorial_eq_prod_range]
    refine Finset.prod_bij (fun i _ => L - i) ?_ ?_ ?_ ?_
    · intro i hi; have := mem_range.mp hi; exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i1 h1 i2 h2 heq
      have := mem_range.mp h1; have := mem_range.mp h2; omega
    · intro j hj
      rcases mem_Icc.mp hj with ⟨hj1, hjL⟩
      exact ⟨L - j, mem_range.mpr (by omega), by omega⟩
    · intro i hi; have := mem_range.mp hi; omega
  rw [hprod_eq, Nat.factorization_prod_apply (fun j hj => by have := (mem_Icc.mp hj).1; omega)]
  have hterm : ∀ j ∈ Icc 1 L, (m + j).factorization p =
      ((Icc 1 t).filter (fun r => p ^ r ∣ m + j)).card := by
    intro j hj
    have hj_pos : 0 < m + j := by have := (mem_Icc.mp hj).1; omega
    have hle_t : (m + j).factorization p ≤ t := by
      by_contra hgt
      push Not at hgt
      exact hno j hj ((hp.pow_dvd_iff_le_factorization hj_pos.ne').mpr (by omega))
    have hfilt_eq : (Icc 1 t).filter (fun r => p ^ r ∣ m + j) = Icc 1 ((m + j).factorization p) := by
      ext r
      simp only [mem_filter, mem_Icc, hp.pow_dvd_iff_le_factorization hj_pos.ne']
      omega
    rw [hfilt_eq, Nat.card_Icc]
    omega
  have hswap : ∑ j ∈ Icc 1 L, (m + j).factorization p =
      ∑ r ∈ Icc 1 t, ((Icc 1 L).filter (fun j => p ^ r ∣ m + j)).card := by
    calc ∑ j ∈ Icc 1 L, (m + j).factorization p
        = ∑ j ∈ Icc 1 L, ∑ r ∈ Icc 1 t, (if p ^ r ∣ m + j then 1 else 0) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hterm j hj, Finset.card_filter]
      _ = ∑ r ∈ Icc 1 t, ∑ j ∈ Icc 1 L, (if p ^ r ∣ m + j then 1 else 0) := Finset.sum_comm
      _ = ∑ r ∈ Icc 1 t, ((Icc 1 L).filter (fun j => p ^ r ∣ m + j)).card := by
          refine Finset.sum_congr rfl fun r _ => (Finset.card_filter _ _).symm
  rw [hswap]
  have hle_sum : ∑ r ∈ Icc 1 t, ((Icc 1 L).filter (fun j => p ^ r ∣ m + j)).card ≤
      ∑ r ∈ Icc 1 t, (L / p ^ r + 1) :=
    Finset.sum_le_sum fun r _ => interval_mult_count_le m L (p ^ r) (pow_pos hp.pos r)
  have hsum_div : ∑ r ∈ Icc 1 t, (L / p ^ r) ≤ L := by
    have hQ : ((∑ r ∈ Icc 1 t, (L / p ^ r) : ℕ) : ℚ) ≤ (L : ℚ) := by
      have hgeom : ∀ n : ℕ, ∑ r ∈ Icc 1 n, ((1 : ℚ) / 2) ^ r = 1 - ((1 : ℚ) / 2) ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          rw [hIcc, Finset.sum_insert (fun hm => by have := (mem_Icc.mp hm).2; omega), ihn, pow_succ]
          ring
      push_cast
      calc ∑ r ∈ Icc 1 t, ((L / p ^ r : ℕ) : ℚ)
          ≤ ∑ r ∈ Icc 1 t, ((L : ℚ) * ((1 : ℚ) / 2) ^ r) := by
            refine Finset.sum_le_sum fun r _ => ?_
            have h2r : 2 ^ r ≤ p ^ r := Nat.pow_le_pow_left hp.two_le r
            have h2r_pos : (0 : ℚ) < (2 : ℚ) ^ r := by positivity
            have hmul : (L / p ^ r) * 2 ^ r ≤ L :=
              (Nat.mul_le_mul_left _ h2r).trans (Nat.div_mul_le_self L (p ^ r))
            have hmulQ : ((L / p ^ r : ℕ) : ℚ) * (2 : ℚ) ^ r ≤ (L : ℚ) := by exact_mod_cast hmul
            rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ h2r_pos]
            exact hmulQ
        _ = (L : ℚ) * ∑ r ∈ Icc 1 t, ((1 : ℚ) / 2) ^ r := (Finset.mul_sum _ _ _).symm
        _ = (L : ℚ) * (1 - ((1 : ℚ) / 2) ^ t) := by rw [hgeom t]
        _ ≤ (L : ℚ) := by
            have hnn : (0 : ℚ) ≤ (L : ℚ) * ((1 : ℚ) / 2) ^ t := by positivity
            linarith
    exact_mod_cast hQ
  have hsum_ones : ∑ _r ∈ Icc 1 t, 1 = t := by simp [Nat.card_Icc]
  calc ∑ r ∈ Icc 1 t, ((Icc 1 L).filter (fun j => p ^ r ∣ m + j)).card
      ≤ ∑ r ∈ Icc 1 t, (L / p ^ r + 1) := hle_sum
    _ = (∑ r ∈ Icc 1 t, (L / p ^ r)) + ∑ _r ∈ Icc 1 t, 1 := Finset.sum_add_distrib
    _ ≤ L + t := by omega

theorem solution_aux :
    OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R2.H1 := by
  classical
  intro L C hC
  by_cases hC1 : C ≤ 1
  · refine ⟨1, 1, le_refl 1, fun X _ => ?_⟩
    have hCeq : C = 1 := by omega
    subst hCeq
    simp
  have hC2 : 2 ≤ C := by omega
  let b : ℕ := Nat.clog 2 C + 1
  have hb_pos : 1 ≤ b := by omega
  have hC_le_2b : C ≤ 2 ^ b :=
    (Nat.le_pow_clog (by decide : 1 < 2) C).trans (Nat.pow_le_pow_right (by decide) (by omega))
  let d : ℕ := 40 * b
  have hd1 : 1 ≤ d := by omega
  let M₀ : ℕ := C * (2 * L + 4 ^ L * C)
  let m₀ : ℕ := Nat.clog 2 (M₀ + 1)
  have hM0_le : M₀ ≤ 2 ^ m₀ :=
    (Nat.le_succ M₀).trans (Nat.le_pow_clog (by decide : 1 < 2) (M₀ + 1))
  let K_min : ℕ := m₀ * (d + 1) + 20
  refine ⟨d, C ^ K_min, hd1, fun X hX => ?_⟩
  have hX_pos : 1 ≤ X := le_trans (Nat.one_le_pow _ _ (by omega)) hX
  let K₀ : ℕ := Nat.log C X + 1
  let t₀ : ℕ := K₀ / 10
  have hK0_ge : K_min + 1 ≤ K₀ := by
    have : K_min ≤ Nat.log C X := Nat.le_log_of_pow_le (by omega) hX
    omega
  let Bad := (range X).filter (fun m => ∃ p ∈ C.primeFactors,
    m.centralBinom.factorization p < 2 * ((m + L).descFactorial L).factorization p)
  let E (p : ℕ) := (range X).filter (fun m =>
    m.centralBinom.factorization p < 2 * ((m + L).descFactorial L).factorization p)
  have hBad_cov : Bad ⊆ C.primeFactors.biUnion E := by
    intro m hm
    rcases mem_filter.mp hm with ⟨hmX, p, hpC, hlt⟩
    exact mem_biUnion.mpr ⟨p, hpC, mem_filter.mpr ⟨hmX, hlt⟩⟩
  have hper_p : ∀ p ∈ C.primeFactors,
      ((E p).card : ℚ) ≤ ((2 * L + 4 ^ L * C : ℕ) : ℚ) * ((2 : ℚ) / 3) ^ t₀ * (X : ℚ) := by
    intro p hpC
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpC
    have hp_le_C : p ≤ C := Nat.le_of_dvd hC (Nat.dvd_of_mem_primeFactors hpC)
    let K : ℕ := Nat.log p X + 1
    let t : ℕ := K / 10
    have hK_ge_K0 : K₀ ≤ K := by
      have hlog : Nat.log C X ≤ Nat.log p X := Nat.log_anti_left hp.one_lt hp_le_C
      omega
    have ht_ge_t0 : t₀ ≤ t := Nat.div_le_div_right hK_ge_K0
    have hX_lt_pK : X < p ^ K := Nat.lt_pow_succ_log_self hp.one_lt X
    have hpK1_le_X : p ^ (K - 1) ≤ X := by
      simpa only [K, Nat.add_sub_cancel] using Nat.pow_log_le_self p (by omega : X ≠ 0)
    have hpK_le_CX : p ^ K ≤ C * X := by
      have h1 : p ^ K = p * p ^ (K - 1) := by
        conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ']
      rw [h1]
      exact Nat.mul_le_mul hp_le_C hpK1_le_X
    let A := (range X).filter (fun m => ∃ j ∈ Icc 1 L, p ^ (t + 1) ∣ m + j)
    let B := (range X).filter (fun m => m.centralBinom.factorization p < 2 * (L + t))
    have hE_sub : E p ⊆ A ∪ B := by
      intro m hm
      rcases mem_filter.mp hm with ⟨hmX, hlt⟩
      by_cases hA : ∃ j ∈ Icc 1 L, p ^ (t + 1) ∣ m + j
      · exact mem_union_left _ (mem_filter.mpr ⟨hmX, hA⟩)
      · push Not at hA
        have hval := descFact_val_le hp hA
        exact mem_union_right _ (mem_filter.mpr ⟨hmX, by omega⟩)
    -- Bound A.card
    have hA_cov : A ⊆ (Icc 1 L).biUnion (fun j => (range X).filter (fun m => p ^ (t + 1) ∣ m + j)) := by
      intro m hm
      rcases mem_filter.mp hm with ⟨hmX, j, hj, hdvd⟩
      exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨hmX, hdvd⟩⟩
    have hpt1_le_X : p ^ (t + 1) ≤ X := by
      have ht1 : t + 1 ≤ K - 1 := by omega
      exact (Nat.pow_le_pow_right hp.pos ht1).trans hpK1_le_X
    have hA_card : (A.card : ℚ) ≤ (2 * (L : ℚ)) * ((2 : ℚ) / 3) ^ t * (X : ℚ) := by
      have hpt1_pos : 0 < p ^ (t + 1) := pow_pos hp.pos (t + 1)
      have hdiv_ge1 : 1 ≤ X / p ^ (t + 1) :=
        (Nat.le_div_iff_mul_le hpt1_pos).mpr (by simpa using hpt1_le_X)
      have hA_nat : A.card ≤ L * (2 * (X / p ^ (t + 1))) := by
        calc A.card
            ≤ ∑ j ∈ Icc 1 L, ((range X).filter (fun m => p ^ (t + 1) ∣ m + j)).card :=
              (Finset.card_le_card hA_cov).trans Finset.card_biUnion_le
          _ ≤ ∑ _j ∈ Icc 1 L, (X / p ^ (t + 1) + 1) :=
              Finset.sum_le_sum fun j _ => range_shift_mult_count_le X j (p ^ (t + 1)) hpt1_pos
          _ = L * (X / p ^ (t + 1) + 1) := by simp [Nat.card_Icc]
          _ ≤ L * (2 * (X / p ^ (t + 1))) := Nat.mul_le_mul_left L (by omega)
      have hpt1_Q : (0 : ℚ) < (p : ℚ) ^ (t + 1) := pow_pos (Nat.cast_pos.mpr hp.pos) (t + 1)
      have hdivQ : ((X / p ^ (t + 1) : ℕ) : ℚ) ≤ (X : ℚ) / (p : ℚ) ^ (t + 1) := by
        rw [le_div_iff₀ hpt1_Q]
        exact_mod_cast Nat.div_mul_le_self X (p ^ (t + 1))
      have h2t_le : (2 : ℚ) ^ t ≤ (p : ℚ) ^ (t + 1) := by
        have h1 : 2 ^ t ≤ p ^ (t + 1) :=
          (Nat.pow_le_pow_left hp.two_le t).trans (Nat.pow_le_pow_right hp.pos (by omega))
        exact_mod_cast h1
      have hinv_le : (1 : ℚ) / (p : ℚ) ^ (t + 1) ≤ ((2 : ℚ) / 3) ^ t := by
        calc (1 : ℚ) / (p : ℚ) ^ (t + 1)
            ≤ (1 : ℚ) / (2 : ℚ) ^ t := one_div_le_one_div_of_le (by positivity) h2t_le
          _ = ((1 : ℚ) / 2) ^ t := by rw [one_div_pow]
          _ ≤ ((2 : ℚ) / 3) ^ t := pow_le_pow_left₀ (by positivity) (by norm_num) t
      calc (A.card : ℚ)
          ≤ (L : ℚ) * (2 * ((X / p ^ (t + 1) : ℕ) : ℚ)) := by exact_mod_cast hA_nat
        _ ≤ (L : ℚ) * (2 * ((X : ℚ) / (p : ℚ) ^ (t + 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdivQ (by norm_num)) (by positivity)
        _ = (2 * (L : ℚ)) * ((1 : ℚ) / (p : ℚ) ^ (t + 1)) * (X : ℚ) := by ring
        _ ≤ (2 * (L : ℚ)) * ((2 : ℚ) / 3) ^ t * (X : ℚ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le (by positivity)) (by positivity)
    -- Bound B.card via exponential tilt
    have hB_card : (B.card : ℚ) ≤ ((4 ^ L * C : ℕ) : ℚ) * ((2 : ℚ) / 3) ^ t * (X : ℚ) := by
      have hB_sub_pK : B ⊆ range (p ^ K) := fun m hm =>
        mem_range.mpr ((mem_range.mp (mem_filter.mp hm).1).trans hX_lt_pK)
      have hmarkov : (B.card : ℚ) * ((1 : ℚ) / 2) ^ (2 * (L + t)) ≤
          (((5 : ℚ) / 6) * (p : ℚ)) ^ K := by
        calc (B.card : ℚ) * ((1 : ℚ) / 2) ^ (2 * (L + t))
            = ∑ _m ∈ B, ((1 : ℚ) / 2) ^ (2 * (L + t)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ m ∈ B, ((1 : ℚ) / 2) ^ (hiCount p K m) := by
              refine Finset.sum_le_sum fun m hm => ?_
              have hlt := (mem_filter.mp hm).2
              have hhi : hiCount p K m ≤ 2 * (L + t) := (hiCount_le_centralBinom_val hp).trans hlt.le
              exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hhi
          _ ≤ ∑ m ∈ range (p ^ K), ((1 : ℚ) / 2) ^ (hiCount p K m) :=
              Finset.sum_le_sum_of_subset_of_nonneg hB_sub_pK fun _ _ _ => by positivity
          _ ≤ (((5 : ℚ) / 6) * (p : ℚ)) ^ K := exp_tilt_sum_le p hp.two_le K
      have hmul4 : ((4 : ℚ) ^ (L + t)) * ((1 : ℚ) / 2) ^ (2 * (L + t)) = 1 := by
        rw [pow_mul, show ((1 : ℚ) / 2) ^ 2 = (1 : ℚ) / 4 by norm_num, ← mul_pow]
        norm_num
      have hB_raw : (B.card : ℚ) ≤ (4 : ℚ) ^ (L + t) * ((5 : ℚ) / 6) ^ K * (p : ℚ) ^ K := by
        have h1 := mul_le_mul_of_nonneg_left hmarkov (by positivity : (0 : ℚ) ≤ (4 : ℚ) ^ (L + t))
        have h2 : (4 : ℚ) ^ (L + t) * ((B.card : ℚ) * ((1 : ℚ) / 2) ^ (2 * (L + t))) = (B.card : ℚ) := by
          calc (4 : ℚ) ^ (L + t) * ((B.card : ℚ) * ((1 : ℚ) / 2) ^ (2 * (L + t)))
              = (B.card : ℚ) * ((4 : ℚ) ^ (L + t) * ((1 : ℚ) / 2) ^ (2 * (L + t))) := by ring
            _ = (B.card : ℚ) := by rw [hmul4, mul_one]
        rw [h2, mul_pow] at h1
        linarith
      have h4_56 : (4 : ℚ) ^ t * ((5 : ℚ) / 6) ^ K ≤ ((2 : ℚ) / 3) ^ t := by
        have h10t : 10 * t ≤ K := by omega
        calc (4 : ℚ) ^ t * ((5 : ℚ) / 6) ^ K
            ≤ (4 : ℚ) ^ t * ((5 : ℚ) / 6) ^ (10 * t) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h10t) (by positivity)
          _ = (4 * ((5 : ℚ) / 6) ^ 10) ^ t := by rw [pow_mul, ← mul_pow]
          _ ≤ ((2 : ℚ) / 3) ^ t := pow_le_pow_left₀ (by positivity) (by norm_num) t
      have hpK_Q : (p : ℚ) ^ K ≤ (C : ℚ) * (X : ℚ) := by exact_mod_cast hpK_le_CX
      calc (B.card : ℚ)
          ≤ (4 : ℚ) ^ (L + t) * ((5 : ℚ) / 6) ^ K * (p : ℚ) ^ K := hB_raw
        _ = (4 : ℚ) ^ L * ((4 : ℚ) ^ t * ((5 : ℚ) / 6) ^ K) * (p : ℚ) ^ K := by rw [pow_add]; ring
        _ ≤ (4 : ℚ) ^ L * ((2 : ℚ) / 3) ^ t * ((C : ℚ) * (X : ℚ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h4_56 (by positivity)) hpK_Q (by positivity) (by positivity)
        _ = ((4 ^ L * C : ℕ) : ℚ) * ((2 : ℚ) / 3) ^ t * (X : ℚ) := by push_cast; ring
    have hE_nat : (E p).card ≤ A.card + B.card :=
      (Finset.card_le_card hE_sub).trans (Finset.card_union_le A B)
    have ht_mono : ((2 : ℚ) / 3) ^ t ≤ ((2 : ℚ) / 3) ^ t₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) ht_ge_t0
    calc ((E p).card : ℚ)
        ≤ (A.card : ℚ) + (B.card : ℚ) := by exact_mod_cast hE_nat
      _ ≤ (2 * (L : ℚ)) * ((2 : ℚ) / 3) ^ t * (X : ℚ) +
          ((4 ^ L * C : ℕ) : ℚ) * ((2 : ℚ) / 3) ^ t * (X : ℚ) := add_le_add hA_card hB_card
      _ = ((2 * L + 4 ^ L * C : ℕ) : ℚ) * ((2 : ℚ) / 3) ^ t * (X : ℚ) := by push_cast; ring
      _ ≤ ((2 * L + 4 ^ L * C : ℕ) : ℚ) * ((2 : ℚ) / 3) ^ t₀ * (X : ℚ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_mono (by positivity)) (by positivity)
  have hpf_le_C : C.primeFactors.card ≤ C := by
    have hsub : C.primeFactors ⊆ Icc 1 C := fun p hp =>
      mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos, Nat.le_of_dvd hC (Nat.dvd_of_mem_primeFactors hp)⟩
    exact (Finset.card_le_card hsub).trans_eq (by simp [Nat.card_Icc])
  have hBad_Q : (Bad.card : ℚ) ≤ (M₀ : ℚ) * ((2 : ℚ) / 3) ^ t₀ * (X : ℚ) := by
    have hBad_nat : Bad.card ≤ ∑ p ∈ C.primeFactors, (E p).card :=
      (Finset.card_le_card hBad_cov).trans Finset.card_biUnion_le
    calc (Bad.card : ℚ)
        ≤ ∑ p ∈ C.primeFactors, ((E p).card : ℚ) := by exact_mod_cast hBad_nat
      _ ≤ ∑ _p ∈ C.primeFactors, (((2 * L + 4 ^ L * C : ℕ) : ℚ) * ((2 : ℚ) / 3) ^ t₀ * (X : ℚ)) :=
          Finset.sum_le_sum hper_p
      _ = (C.primeFactors.card : ℚ) * (((2 * L + 4 ^ L * C : ℕ) : ℚ) * ((2 : ℚ) / 3) ^ t₀ * (X : ℚ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C : ℚ) * (((2 * L + 4 ^ L * C : ℕ) : ℚ) * ((2 : ℚ) / 3) ^ t₀ * (X : ℚ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hpf_le_C) (by positivity)
      _ = (M₀ : ℚ) * ((2 : ℚ) / 3) ^ t₀ * (X : ℚ) := by dsimp [M₀]; push_cast; ring
  -- Compare (M₀ * (2/3)^t₀)^(d+1) * X ≤ 1
  have h2_le_32 : (2 : ℚ) ≤ ((3 : ℚ) / 2) ^ 2 := by norm_num
  have hM0_32 : (M₀ : ℚ) ≤ ((3 : ℚ) / 2) ^ (2 * m₀) := by
    calc (M₀ : ℚ) ≤ (2 : ℚ) ^ m₀ := by exact_mod_cast hM0_le
      _ ≤ (((3 : ℚ) / 2) ^ 2) ^ m₀ := pow_le_pow_left₀ (by norm_num) h2_le_32 m₀
      _ = ((3 : ℚ) / 2) ^ (2 * m₀) := (pow_mul _ 2 m₀).symm
  have hX_32 : (X : ℚ) ≤ ((3 : ℚ) / 2) ^ (2 * b * K₀) := by
    have hX_lt_CK : X ≤ C ^ K₀ := (Nat.lt_pow_succ_log_self (by omega) X).le
    have hX_2 : X ≤ 2 ^ (b * K₀) := by
      calc X ≤ C ^ K₀ := hX_lt_CK
        _ ≤ (2 ^ b) ^ K₀ := Nat.pow_le_pow_left hC_le_2b K₀
        _ = 2 ^ (b * K₀) := (pow_mul 2 b K₀).symm
    calc (X : ℚ) ≤ (2 : ℚ) ^ (b * K₀) := by exact_mod_cast hX_2
      _ ≤ (((3 : ℚ) / 2) ^ 2) ^ (b * K₀) := pow_le_pow_left₀ (by norm_num) h2_le_32 _
      _ = ((3 : ℚ) / 2) ^ (2 * b * K₀) := by rw [← pow_mul, mul_assoc]
  have hexp_ok : 2 * m₀ * (d + 1) + 2 * b * K₀ ≤ t₀ * (d + 1) := by
    have ht10 : K₀ ≤ 10 * t₀ + 9 := by dsimp [t₀]; omega
    have h1 : 4 * b * K₀ ≤ 4 * b * (10 * t₀ + 9) := Nat.mul_le_mul_left (4 * b) ht10
    have h2 : 4 * b * (10 * t₀) = t₀ * d := by dsimp [d]; ring
    have h3 : 2 * b * K₀ ≥ 2 * m₀ * (d + 1) + 36 * b := by
      have hK_lo : m₀ * (d + 1) + 20 ≤ K₀ := by dsimp [K_min] at hK0_ge; omega
      have h4 : 2 * b * (m₀ * (d + 1) + 20) ≤ 2 * b * K₀ := Nat.mul_le_mul_left (2 * b) hK_lo
      have h5 : 2 * m₀ * (d + 1) ≤ 2 * b * (m₀ * (d + 1)) := by
        have := Nat.mul_le_mul_right (m₀ * (d + 1)) (show 2 ≤ 2 * b by omega)
        linarith
      have h6 : 2 * b * (m₀ * (d + 1) + 20) = 2 * b * (m₀ * (d + 1)) + 40 * b := by ring
      omega
    have h4 : t₀ * d ≤ t₀ * (d + 1) := Nat.mul_le_mul_left t₀ (by omega)
    have h5 : 4 * b * (10 * t₀ + 9) = 4 * b * (10 * t₀) + 36 * b := by ring
    have h6 : 4 * b * K₀ = 2 * b * K₀ + 2 * b * K₀ := by ring
    omega
  have hfactor_le1 : ((M₀ : ℚ) * ((2 : ℚ) / 3) ^ t₀) ^ (d + 1) * (X : ℚ) ≤ 1 := by
    have hprod_le : (M₀ : ℚ) ^ (d + 1) * (X : ℚ) ≤ ((3 : ℚ) / 2) ^ (t₀ * (d + 1)) := by
      calc (M₀ : ℚ) ^ (d + 1) * (X : ℚ)
          ≤ (((3 : ℚ) / 2) ^ (2 * m₀)) ^ (d + 1) * ((3 : ℚ) / 2) ^ (2 * b * K₀) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hM0_32 _) hX_32 (by positivity) (by positivity)
        _ = ((3 : ℚ) / 2) ^ (2 * m₀ * (d + 1) + 2 * b * K₀) := by rw [← pow_mul, ← pow_add]
        _ ≤ ((3 : ℚ) / 2) ^ (t₀ * (d + 1)) := pow_le_pow_right₀ (by norm_num) hexp_ok
    calc ((M₀ : ℚ) * ((2 : ℚ) / 3) ^ t₀) ^ (d + 1) * (X : ℚ)
        = ((M₀ : ℚ) ^ (d + 1) * (X : ℚ)) * ((2 : ℚ) / 3) ^ (t₀ * (d + 1)) := by
          rw [mul_pow, ← pow_mul]; ring
      _ ≤ ((3 : ℚ) / 2) ^ (t₀ * (d + 1)) * ((2 : ℚ) / 3) ^ (t₀ * (d + 1)) :=
          mul_le_mul_of_nonneg_right hprod_le (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  have hfinal_Q : ((Bad.card ^ (d + 1) : ℕ) : ℚ) ≤ ((X ^ d : ℕ) : ℚ) := by
    push_cast
    calc (Bad.card : ℚ) ^ (d + 1)
        ≤ ((M₀ : ℚ) * ((2 : ℚ) / 3) ^ t₀ * (X : ℚ)) ^ (d + 1) :=
          pow_le_pow_left₀ (by positivity) hBad_Q _
      _ = (((M₀ : ℚ) * ((2 : ℚ) / 3) ^ t₀) ^ (d + 1) * (X : ℚ)) * (X : ℚ) ^ d := by
          rw [mul_pow, pow_succ]; ring
      _ ≤ 1 * (X : ℚ) ^ d := mul_le_mul_of_nonneg_right hfactor_le1 (by positivity)
      _ = (X : ℚ) ^ d := one_mul _
  exact_mod_cast hfinal_Q

end OMA.Proof_Erdos396_Up90676_H1

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R2.H1 :=
  OMA.Proof_Erdos396_Up90676_H1.solution_aux
