import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R3_H3_R2

/-!
# Proof of Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R3.H3.R2.H1

For each endpoint `n = m + off` (`off ∈ {0, 9}`) with `9 ≤ m < N` satisfying `Test N d n`
but failing `v_p(n.descFactorial 9) ≤ v_p(n.centralBinom)` for some prime `p > 17`,
since `p ≥ 19 > 9` at most one term `n - i` (`i < 9`) is divisible by `p`, so
`v_p(n.descFactorial 9) = v_p(n - i)`. Splitting at `P₀ = 2 ^ (h + 8)` yields three sets:
1. `E1` (missing prime, `v_p(n.centralBinom) = 0`, hence `p ^ d ≤ N` by `Test`):
   dyadic prime shells `Q_k` with `d' = d / 2 ≥ 2h + 29` and low-digit decay `(3/5)^(s-1)`
   give `E1.card ≤ N / 2^(h+2)`.
2. `E2` (large deficient prime `p > P₀`, hence `p ^ 2 ∣ n - i`):
   telescoping `1/k^2 ≤ 1/(k-1) - 1/k` gives `E2.card ≤ N / 2^(h+3) + N / 2^(h+4)` for large `N`.
3. `E3` (fixed small deficient prime `17 < p ≤ P₀`):
   exponential-tilt sum over `range (p ^ K)` gives `E3.card ≤ N / 2^(h+4)` for large `N`.
Summing both endpoints yields `2 ^ h * Bad.card ≤ N`.
-/

namespace OMA.Proof_Erdos396_Up92232_H1

open Finset
open scoped Classical

private lemma dyadic_prime_card {Q : Finset ℕ} {m : ℕ} (hm : 1 ≤ m)
    (hQ : ∀ p ∈ Q, p.Prime ∧ 2 ^ m ≤ p ∧ p < 2 ^ (m + 1)) :
    m * Q.card ≤ 2 * 2 ^ m := by
  by_cases hm1 : m = 1
  · subst hm1
    have hsub : Q ⊆ ({2, 3} : Finset ℕ) := by
      intro p hp; have := (hQ p hp).2; simp only [mem_insert, mem_singleton]; omega
    have hcard : Q.card ≤ 2 := (Finset.card_le_card hsub).trans (by decide)
    omega
  · have h2m : 2 ≤ m := by omega
    let N := 2 ^ m
    have h4 : 4 ≤ N := Nat.pow_le_pow_right (by decide : 0 < 2) h2m
    have hlt : ∀ p ∈ Q, N < p := by
      intro p hp
      obtain ⟨hpr, hlo, _⟩ := hQ p hp
      refine lt_of_le_of_ne hlo ?_
      intro heq
      have h2dvd : 2 ∣ p := heq ▸ dvd_pow_self 2 (by omega : m ≠ 0)
      rcases (Nat.dvd_prime hpr).mp h2dvd with h | h <;> omega
    have hdvd : (∏ p ∈ Q, p) ∣ (N + N).choose N :=
      prod_primes_dvd _ (fun p hp => (hQ p hp).1.prime) (fun p hp =>
        (hQ p hp).1.dvd_choose_add (hlt p hp) (hlt p hp) (by
          have hhi := (hQ p hp).2.2; rw [pow_succ] at hhi; dsimp [N]; omega))
    have hcap := Nat.le_of_dvd (Nat.choose_pos (Nat.le_add_right N N)) hdvd
    have hwt : (2 ^ m) ^ Q.card ≤ ∏ p ∈ Q, p := by
      simpa only [Finset.prod_const] using Finset.prod_le_prod' (fun p hp => (hQ p hp).2.1)
    have hexp : 2 ^ (m * Q.card) ≤ 2 ^ (2 * 2 ^ m) := by
      calc 2 ^ (m * Q.card) = (2 ^ m) ^ Q.card := pow_mul 2 m Q.card
        _ ≤ (N + N).choose N := hwt.trans hcap
        _ ≤ 2 ^ (N + N) := Nat.choose_le_two_pow (N + N) N
        _ = 2 ^ (2 * 2 ^ m) := by dsimp [N]; rw [two_mul]
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hexp

private noncomputable def lowSet (p i s : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun u => u % p = i ∧ ∀ r ∈ Ico 1 s, 2 * ((u / p ^ r) % p) < p)
    (fun _ => Classical.propDecidable _) (range (p ^ s))

private lemma mem_lowSet {p i s u : ℕ} :
    u ∈ lowSet p i s ↔ u < p ^ s ∧ u % p = i ∧ ∀ r ∈ Ico 1 s, 2 * ((u / p ^ r) % p) < p := by
  unfold lowSet
  rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _), Finset.mem_range]

private lemma low_digits_card (p i : ℕ) (hp : 2 ≤ p) :
    ∀ s : ℕ, 1 ≤ s → (lowSet p i s).card ≤ ((p + 1) / 2) ^ (s - 1) := by
  intro s hs
  obtain ⟨d, rfl⟩ : ∃ d, s = d + 1 := ⟨s - 1, by omega⟩
  clear hs
  simp only [Nat.add_sub_cancel]
  induction d with
  | zero =>
    simp only [pow_zero]
    have hsub : lowSet p i 1 ⊆ {i} := by
      intro u hu
      rcases mem_lowSet.mp hu with ⟨hu_r, hu_mod, _⟩
      have hlt : u < p := by simpa only [pow_one] using hu_r
      rw [Nat.mod_eq_of_lt hlt] at hu_mod
      exact mem_singleton.mpr hu_mod
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
  | succ d ih =>
    set S1 := lowSet p i (d + 1 + 1)
    set S0 := lowSet p i (d + 1)
    have hpd_pos : 0 < p ^ (d + 1) := pow_pos (by omega) (d + 1)
    have hinj : Set.InjOn (fun u => (u / p ^ (d + 1), u % p ^ (d + 1))) (S1 : Set ℕ) := by
      intro u₁ _ u₂ _ heq
      have h1 : u₁ / p ^ (d + 1) = u₂ / p ^ (d + 1) := (Prod.mk.inj heq).1
      have h2 : u₁ % p ^ (d + 1) = u₂ % p ^ (d + 1) := (Prod.mk.inj heq).2
      have hd1 := Nat.div_add_mod u₁ (p ^ (d + 1))
      have hd2 := Nat.div_add_mod u₂ (p ^ (d + 1))
      rw [h1, h2] at hd1
      exact hd1.symm.trans hd2
    have himg : S1.image (fun u => (u / p ^ (d + 1), u % p ^ (d + 1))) ⊆
        range ((p + 1) / 2) ×ˢ S0 := by
      intro x hx
      rcases mem_image.mp hx with ⟨u, huS1, rfl⟩
      rcases mem_lowSet.mp huS1 with ⟨hu_lt', hu_i, hu_dig⟩
      have hq_lt : u / p ^ (d + 1) < p := by
        rw [pow_succ] at hu_lt'
        exact (Nat.div_lt_iff_lt_mul hpd_pos).mpr (by simpa [mul_comm] using hu_lt')
      have htop : 2 * (u / p ^ (d + 1)) < p := by
        have h := hu_dig (d + 1) (mem_Ico.mpr ⟨by omega, by omega⟩)
        rwa [Nat.mod_eq_of_lt hq_lt] at h
      refine mem_product.mpr ⟨mem_range.mpr (by omega), mem_lowSet.mpr ⟨Nat.mod_lt u hpd_pos, ?_, ?_⟩⟩
      · have hp_dvd : p ∣ p ^ (d + 1) := dvd_pow_self p (by omega)
        rwa [Nat.mod_mod_of_dvd u hp_dvd]
      · intro r hr
        rcases mem_Ico.mp hr with ⟨hr1, hr2⟩
        have hdig := hu_dig r (mem_Ico.mpr ⟨hr1, by omega⟩)
        have hpr_pos : 0 < p ^ r := pow_pos (by omega) r
        have hpr_dvd : p ^ (r + 1) ∣ p ^ (d + 1) := Nat.pow_dvd_pow p (by omega)
        have hmod_eq : (u % p ^ (d + 1)) / p ^ r % p = (u / p ^ r) % p := by
          have h1 : (u % p ^ (d + 1)) % p ^ (r + 1) = u % p ^ (r + 1) :=
            Nat.mod_mod_of_dvd u hpr_dvd
          have h2 : ∀ a : ℕ, (a % p ^ (r + 1)) / p ^ r = (a / p ^ r) % p := by
            intro a
            have hdiv := Nat.div_add_mod a (p ^ (r + 1))
            have hmod_lt := Nat.mod_lt a (pow_pos (by omega : 0 < p) (r + 1))
            have ha_div : a / p ^ r = (a % p ^ (r + 1)) / p ^ r + p * (a / p ^ (r + 1)) := by
              have hmul : p ^ (r + 1) * (a / p ^ (r + 1)) = p ^ r * (p * (a / p ^ (r + 1))) := by
                rw [pow_succ]; ring
              conv_lhs => rw [← hdiv, add_comm, hmul]
              exact Nat.add_mul_div_left _ _ hpr_pos
            rw [ha_div, Nat.add_mul_mod_self_left]
            have hlt_p : (a % p ^ (r + 1)) / p ^ r < p := by
              rw [Nat.div_lt_iff_lt_mul hpr_pos, ← pow_succ']; exact hmod_lt
            exact (Nat.mod_eq_of_lt hlt_p).symm
          rw [← h2 (u % p ^ (d + 1)), h1, h2 u]
        rwa [hmod_eq]
    calc S1.card = (S1.image (fun u => (u / p ^ (d + 1), u % p ^ (d + 1)))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (range ((p + 1) / 2) ×ˢ S0).card := Finset.card_le_card himg
      _ = ((p + 1) / 2) * S0.card := by rw [Finset.card_product, Finset.card_range]
      _ ≤ ((p + 1) / 2) * ((p + 1) / 2) ^ d := Nat.mul_le_mul_left _ ih
      _ = ((p + 1) / 2) ^ (d + 1) := (pow_succ' _ _).symm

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
      (range K).filter (fun r => p ≤ 2 * (v / p ^ r % p)) :=
    Finset.filter_congr fun r hr => by rw [hlo r (mem_range.mp hr)]
  rw [hfilt, htop]
  split_ifs with h1
  · rw [Finset.card_insert_of_notMem (fun hm => by have := mem_range.mp (mem_filter.mp hm).1; omega)]
  · omega

private lemma one_step_weight_le (p : ℕ) (hp : 2 ≤ p) :
    ∑ q ∈ range p, (if p ≤ 2 * q then ((1 : ℚ) / 2) else 1) ≤ ((5 : ℚ) / 6) * (p : ℚ) := by
  let lo := (range p).filter (fun q => ¬ p ≤ 2 * q)
  let hi := (range p).filter (fun q => p ≤ 2 * q)
  have hlo_eq : lo = range ((p + 1) / 2) := by ext q; simp only [lo, mem_filter, mem_range]; omega
  have hlo_card : lo.card = (p + 1) / 2 := by rw [hlo_eq, Finset.card_range]
  have hhi_card : hi.card = p - (p + 1) / 2 := by
    have hsum : hi.card + lo.card = (range p).card := Finset.card_filter_add_card_filter_not _
    rw [Finset.card_range, hlo_card] at hsum; omega
  have hsplit : ∑ q ∈ range p, (if p ≤ 2 * q then ((1 : ℚ) / 2) else 1) =
      (hi.card : ℚ) * ((1 : ℚ) / 2) + (lo.card : ℚ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (range p) (fun q => p ≤ 2 * q)]
    have h1 : ∑ q ∈ hi, (if p ≤ 2 * q then ((1 : ℚ) / 2) else 1) = (hi.card : ℚ) * ((1 : ℚ) / 2) := by
      rw [Finset.sum_congr rfl fun q hq => if_pos (mem_filter.mp hq).2, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ q ∈ lo, (if p ≤ 2 * q then ((1 : ℚ) / 2) else 1) = (lo.card : ℚ) := by
      rw [Finset.sum_congr rfl fun q hq => if_neg (mem_filter.mp hq).2, Finset.sum_const, nsmul_eq_mul, mul_one]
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
  | zero => simp [hiCount]
  | succ K ih =>
    have hp_pos : 0 < p := by omega
    have hpK_pos : 0 < p ^ K := pow_pos hp_pos K
    have hbij : ∑ m ∈ range (p ^ (K + 1)), ((1 : ℚ) / 2) ^ (hiCount p (K + 1) m) =
        ∑ qv ∈ range p ×ˢ range (p ^ K),
          ((1 : ℚ) / 2) ^ (hiCount p (K + 1) (qv.1 * p ^ K + qv.2)) := by
      refine (Finset.sum_bij (fun (qv : ℕ × ℕ) _ => qv.1 * p ^ K + qv.2) ?_ ?_ ?_ ?_).symm
      · intro qv hqv
        rcases mem_product.mp hqv with ⟨hq, hv⟩
        have hq' := mem_range.mp hq; have hv' := mem_range.mp hv
        refine mem_range.mpr ?_; rw [pow_succ']
        have h1 : qv.1 * p ^ K + p ^ K = (qv.1 + 1) * p ^ K := by ring
        have h2 : (qv.1 + 1) * p ^ K ≤ p * p ^ K := Nat.mul_le_mul_right _ (by omega)
        omega
      · intro qv1 h1 qv2 h2 heq
        rcases mem_product.mp h1 with ⟨_, hv1⟩; rcases mem_product.mp h2 with ⟨_, hv2⟩
        have hv1' := mem_range.mp hv1; have hv2' := mem_range.mp hv2
        have hqeq : qv1.1 = qv2.1 := by
          have h := congrArg (· / p ^ K) heq
          rw [Nat.mul_comm qv1.1 _, Nat.mul_comm qv2.1 _, Nat.mul_add_div hpK_pos,
            Nat.mul_add_div hpK_pos, Nat.div_eq_of_lt hv1', Nat.div_eq_of_lt hv2',
            add_zero, add_zero] at h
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
    calc ∑ q ∈ range p, ∑ v ∈ range (p ^ K), ((1 : ℚ) / 2) ^ (hiCount p (K + 1) (q * p ^ K + v))
        = ∑ q ∈ range p, ∑ v ∈ range (p ^ K),
            (if p ≤ 2 * q then ((1 : ℚ) / 2) else 1) * ((1 : ℚ) / 2) ^ (hiCount p K v) :=
          Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun v hv => hfactor q hq v hv
      _ = (∑ q ∈ range p, (if p ≤ 2 * q then ((1 : ℚ) / 2) else 1)) *
            (∑ v ∈ range (p ^ K), ((1 : ℚ) / 2) ^ (hiCount p K v)) := by
          simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
      _ ≤ (((5 : ℚ) / 6) * (p : ℚ)) * (((5 : ℚ) / 6) * (p : ℚ)) ^ K :=
          mul_le_mul (one_step_weight_le p hp) ih (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = (((5 : ℚ) / 6) * (p : ℚ)) ^ (K + 1) := (pow_succ' _ _).symm

private lemma hiCount_le_centralBinom_val {p K n : ℕ} (hp : p.Prime) :
    hiCount p K n ≤ n.centralBinom.factorization p := by
  have hf := Nat.factorization_choose' (p := p) (n := n) (k := n)
    (b := Nat.log p (n + n) + 1) hp (Nat.lt_succ_self _)
  rw [Nat.centralBinom, two_mul, hf]
  let S := (range K).filter (fun r => p ≤ 2 * ((n / p ^ r) % p))
  let T := (Ico 1 (Nat.log p (n + n) + 1)).filter (fun j => p ^ j ≤ n % p ^ j + n % p ^ j)
  change S.card ≤ T.card
  have hinj : Set.InjOn (· + 1) (S : Set ℕ) := fun _ _ _ _ h => Nat.succ.inj h
  have hsub : S.image (· + 1) ⊆ T := by
    intro j hj
    rcases mem_image.mp hj with ⟨r, hrS, rfl⟩
    have hr_dig : p ≤ 2 * ((n / p ^ r) % p) := (mem_filter.mp hrS).2
    have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
    have hdiv_ge : p ^ r * ((n / p ^ r) % p) ≤ n % p ^ (r + 1) := by
      have h1 : (n % p ^ (r + 1)) / p ^ r = (n / p ^ r) % p := by
        have hdiv := Nat.div_add_mod n (p ^ (r + 1))
        have hmlt := Nat.mod_lt n (pow_pos hp.pos (r + 1))
        have hn_div : n / p ^ r = (n % p ^ (r + 1)) / p ^ r + p * (n / p ^ (r + 1)) := by
          have hmul : p ^ (r + 1) * (n / p ^ (r + 1)) = p ^ r * (p * (n / p ^ (r + 1))) := by
            rw [pow_succ]; ring
          conv_lhs => rw [← hdiv, add_comm, hmul]
          exact Nat.add_mul_div_left _ _ hpr_pos
        rw [hn_div, Nat.add_mul_mod_self_left]
        have hltp : (n % p ^ (r + 1)) / p ^ r < p := by
          rw [Nat.div_lt_iff_lt_mul hpr_pos, ← pow_succ']; exact hmlt
        exact (Nat.mod_eq_of_lt hltp).symm
      rw [← h1]
      exact Nat.mul_div_le (n % p ^ (r + 1)) (p ^ r)
    have hcarry : p ^ (r + 1) ≤ n % p ^ (r + 1) + n % p ^ (r + 1) := by
      calc p ^ (r + 1) = p ^ r * p := pow_succ p r
        _ ≤ p ^ r * (2 * ((n / p ^ r) % p)) := Nat.mul_le_mul_left _ hr_dig
        _ = p ^ r * ((n / p ^ r) % p) + p ^ r * ((n / p ^ r) % p) := by ring
        _ ≤ n % p ^ (r + 1) + n % p ^ (r + 1) := Nat.add_le_add hdiv_ge hdiv_ge
    have hle_2n : p ^ (r + 1) ≤ n + n :=
      hcarry.trans (Nat.add_le_add (Nat.mod_le n _) (Nat.mod_le n _))
    have hlog : r + 1 ≤ Nat.log p (n + n) := Nat.le_log_of_pow_le hp.one_lt hle_2n
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hcarry⟩
  rw [← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card hsub

private lemma shift_mod_fiber_le (N off q u : ℕ) :
    ((range N).filter (fun m => (m + off) % q = u)).card ≤ N / q + 1 := by
  set S := (range N).filter (fun m => (m + off) % q = u)
  by_cases hne : S.Nonempty
  · let m₀ := S.min' hne
    have hm0S : m₀ ∈ S := S.min'_mem hne
    have hm0_mod : (m₀ + off) % q = u := (mem_filter.mp hm0S).2
    have hdvd_diff : ∀ m ∈ S, m₀ ≤ m ∧ q ∣ m - m₀ := by
      intro m hm
      have hle : m₀ ≤ m := S.min'_le m hm
      have hm_mod : (m + off) % q = u := (mem_filter.mp hm).2
      have hme : m₀ + off ≡ m + off [MOD q] := hm0_mod.trans hm_mod.symm
      have hsub : (m + off) - (m₀ + off) = m - m₀ := by omega
      exact ⟨hle, hsub ▸ (Nat.modEq_iff_dvd' (by omega)).mp hme⟩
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
    have himg : S.image (fun m => (m - m₀) / q) ⊆ range (N / q + 1) := by
      intro z hz
      rcases mem_image.mp hz with ⟨m, hmS, rfl⟩
      have hmN : m < N := mem_range.mp (mem_filter.mp hmS).1
      have hle : (m - m₀) / q ≤ N / q := Nat.div_le_div_right (by omega : m - m₀ ≤ N)
      exact mem_range.mpr (by omega)
    calc S.card = (S.image (fun m => (m - m₀) / q)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (range (N / q + 1)).card := Finset.card_le_card himg
      _ = N / q + 1 := Finset.card_range _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

private lemma shift_sub_dvd_count_le (N off i q : ℕ) (hi : i ≤ 9) :
    ((range N).filter (fun m => 9 ≤ m ∧ q ∣ m + off - i)).card ≤ N / q + 1 := by
  set S := (range N).filter (fun m => 9 ≤ m ∧ q ∣ m + off - i)
  by_cases hne : S.Nonempty
  · let m₀ := S.min' hne
    have hm0S : m₀ ∈ S := S.min'_mem hne
    have hm0_ge : 9 ≤ m₀ := (mem_filter.mp hm0S).2.1
    have hm0_dvd : q ∣ m₀ + off - i := (mem_filter.mp hm0S).2.2
    have hdvd_diff : ∀ m ∈ S, m₀ ≤ m ∧ q ∣ m - m₀ := by
      intro m hm
      have hle : m₀ ≤ m := S.min'_le m hm
      have hm_dvd : q ∣ m + off - i := (mem_filter.mp hm).2.2
      have hsub : (m + off - i) - (m₀ + off - i) = m - m₀ := by omega
      exact ⟨hle, hsub ▸ Nat.dvd_sub hm_dvd hm0_dvd⟩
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
    have himg : S.image (fun m => (m - m₀) / q) ⊆ range (N / q + 1) := by
      intro z hz
      rcases mem_image.mp hz with ⟨m, hmS, rfl⟩
      have hmN : m < N := mem_range.mp (mem_filter.mp hmS).1
      have hle : (m - m₀) / q ≤ N / q := Nat.div_le_div_right (by omega : m - m₀ ≤ N)
      exact mem_range.mpr (by omega)
    calc S.card = (S.image (fun m => (m - m₀) / q)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (range (N / q + 1)).card := Finset.card_le_card himg
      _ = N / q + 1 := Finset.card_range _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

private lemma descFact9_val_unique {n p : ℕ} (hn : 9 ≤ n) (hp : p.Prime) (hp17 : 17 < p)
    (hdvd : p ∣ n.descFactorial 9) :
    ∃ i < 9, (n.descFactorial 9).factorization p = (n - i).factorization p ∧ p ∣ n - i := by
  have hprod : n.descFactorial 9 = ∏ j ∈ range 9, (n - j) := Nat.descFactorial_eq_prod_range n 9
  rw [hprod] at hdvd
  obtain ⟨i, hi_mem, hi_dvd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
  have hi : i < 9 := mem_range.mp hi_mem
  have hother : ∀ j ∈ range 9, j ≠ i → ¬ p ∣ n - j := by
    intro j hj hne hj_dvd
    have hj9 : j < 9 := mem_range.mp hj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hd := Nat.dvd_sub hj_dvd hi_dvd
      have hsub : (n - j) - (n - i) = i - j := by omega
      rw [hsub] at hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    · have hd := Nat.dvd_sub hi_dvd hj_dvd
      have hsub : (n - i) - (n - j) = j - i := by omega
      rw [hsub] at hd
      have := Nat.le_of_dvd (by omega) hd
      omega
  refine ⟨i, hi, ?_, hi_dvd⟩
  rw [hprod, Nat.factorization_prod_apply (fun j hj => by have := mem_range.mp hj; omega)]
  rw [Finset.sum_eq_single i]
  · intro j hj hne
    exact Nat.factorization_eq_zero_of_not_dvd (hother j hj hne)
  · intro hnot; exact False.elim (hnot hi_mem)

private lemma inv_sq_sum_le (a b : ℕ) (ha : 1 ≤ a) :
    ∑ k ∈ Ioc a b, ((1 : ℚ) / (k : ℚ) ^ 2) ≤ 1 / (a : ℚ) := by
  induction b with
  | zero =>
    have : Ioc a 0 = ∅ := by ext x; simp only [mem_Ioc, notMem_empty, iff_false]; omega
    rw [this, Finset.sum_empty]
    positivity
  | succ b ih =>
    by_cases hba : b + 1 ≤ a
    · have : Ioc a (b + 1) = ∅ := by ext x; simp only [mem_Ioc, notMem_empty, iff_false]; omega
      rw [this, Finset.sum_empty]
      positivity
    · have hIoc : Ioc a (b + 1) = insert (b + 1) (Ioc a b) := by
        ext x; simp only [mem_Ioc, mem_insert]; omega
      rw [hIoc, Finset.sum_insert (fun hm => by have := (mem_Ioc.mp hm).2; omega)]
      have htele : ∀ c : ℕ, a ≤ c → ∑ k ∈ Ioc a c, ((1 : ℚ) / (k : ℚ) ^ 2) ≤ 1 / (a : ℚ) - 1 / (c : ℚ) := by
        intro c hc
        induction c with
        | zero => omega
        | succ c ihc =>
          by_cases hca : c + 1 = a
          · rw [hca]; simp
          · have hIoc' : Ioc a (c + 1) = insert (c + 1) (Ioc a c) := by
              ext x; simp only [mem_Ioc, mem_insert]; omega
            rw [hIoc', Finset.sum_insert (fun hm => by have := (mem_Ioc.mp hm).2; omega)]
            have hstep : (1 : ℚ) / ((c + 1 : ℕ) : ℚ) ^ 2 ≤ 1 / (c : ℚ) - 1 / ((c + 1 : ℕ) : ℚ) := by
              have hc_pos : (0 : ℚ) < (c : ℚ) := Nat.cast_pos.mpr (by omega)
              have hc1_pos : (0 : ℚ) < ((c + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
              have hdiff : 1 / (c : ℚ) - 1 / ((c + 1 : ℕ) : ℚ) = 1 / ((c : ℚ) * ((c + 1 : ℕ) : ℚ)) := by
                push_cast; field_simp; ring
              rw [hdiff]
              refine one_div_le_one_div_of_le (mul_pos hc_pos hc1_pos) ?_
              have : (c : ℚ) ≤ ((c + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : c ≤ c + 1)
              nlinarith
            linarith [ihc (by omega)]
      have h1 := htele (b + 1) (by omega)
      rw [hIoc, Finset.sum_insert (fun hm => by have := (mem_Ioc.mp hm).2; omega)] at h1
      have hnn : (0 : ℚ) ≤ 1 / ((b + 1 : ℕ) : ℚ) := by positivity
      linarith

private lemma geom_half_sum_le (K : ℕ) :
    ∑ r ∈ range K, ((1 : ℚ) / 2) ^ r ≤ 2 := by
  have h : ∑ r ∈ range K, ((1 : ℚ) / 2) ^ r = 2 - 2 * ((1 : ℚ) / 2) ^ K := by
    induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [h]
  have : (0 : ℚ) ≤ 2 * ((1 : ℚ) / 2) ^ K := by positivity
  linarith

private lemma single_prime_missing_le {N off p i s : ℕ}
    (hp : p.Prime) (hp17 : 17 < p) (hi : i < 9) (hs : 1 ≤ s) (hps_le : p ^ s ≤ N) :
    (((range N).filter (fun m => 9 ≤ m ∧ p ∣ m + off - i ∧ (m + off).centralBinom.factorization p = 0)).card : ℚ) ≤
      (2 * (N : ℚ) / (p : ℚ)) * ((3 : ℚ) / 5) ^ (s - 1) := by
  let U := lowSet p i s
  let A := (range N).filter (fun m => 9 ≤ m ∧ p ∣ m + off - i ∧ (m + off).centralBinom.factorization p = 0)
  have hps_pos : 0 < p ^ s := pow_pos hp.pos s
  have hsub : A ⊆ U.biUnion (fun u => (range N).filter (fun m => (m + off) % p ^ s = u)) := by
    intro m hm
    rcases mem_filter.mp hm with ⟨hmN, hm9, hdvd, hcb0⟩
    let n := m + off
    let u := n % p ^ s
    have hu_lt : u < p ^ s := Nat.mod_lt n hps_pos
    have hu_mod : u % p = i := by
      have hp_ps : p ∣ p ^ s := dvd_pow_self p (by omega)
      rw [Nat.mod_mod_of_dvd n hp_ps]
      obtain ⟨q, hq⟩ := hdvd
      have hn_eq : n = i + p * q := by dsimp [n]; omega
      rw [hn_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : i < p)]
    have hu_dig : ∀ r ∈ Ico 1 s, 2 * ((u / p ^ r) % p) < p := by
      intro r hr
      rcases mem_Ico.mp hr with ⟨hr1, hrs⟩
      have hhi0 : hiCount p s n = 0 :=
        Nat.le_zero.mp ((hiCount_le_centralBinom_val hp).trans hcb0.le)
      have hndig : 2 * ((n / p ^ r) % p) < p := by
        by_contra hge
        push Not at hge
        have hpos : 0 < hiCount p s n :=
          Finset.card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_range.mpr hrs, hge⟩⟩
        omega
      have hmod_eq : (u / p ^ r) % p = (n / p ^ r) % p := by
        have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
        have hpr_dvd : p ^ (r + 1) ∣ p ^ s := Nat.pow_dvd_pow p (by omega)
        have h1 : u % p ^ (r + 1) = n % p ^ (r + 1) := Nat.mod_mod_of_dvd n hpr_dvd
        have h2 : ∀ a : ℕ, (a % p ^ (r + 1)) / p ^ r = (a / p ^ r) % p := by
          intro a
          have hdiv := Nat.div_add_mod a (p ^ (r + 1))
          have hmlt := Nat.mod_lt a (pow_pos hp.pos (r + 1))
          have ha_div : a / p ^ r = (a % p ^ (r + 1)) / p ^ r + p * (a / p ^ (r + 1)) := by
            have hmul : p ^ (r + 1) * (a / p ^ (r + 1)) = p ^ r * (p * (a / p ^ (r + 1))) := by
              rw [pow_succ]; ring
            conv_lhs => rw [← hdiv, add_comm, hmul]
            exact Nat.add_mul_div_left _ _ hpr_pos
          rw [ha_div, Nat.add_mul_mod_self_left]
          have hltp : (a % p ^ (r + 1)) / p ^ r < p := by
            rw [Nat.div_lt_iff_lt_mul hpr_pos, ← pow_succ']; exact hmlt
          exact (Nat.mod_eq_of_lt hltp).symm
        rw [← h2 u, h1, h2 n]
      rwa [hmod_eq]
    exact mem_biUnion.mpr ⟨u, mem_lowSet.mpr ⟨hu_lt, hu_mod, hu_dig⟩, mem_filter.mpr ⟨hmN, rfl⟩⟩
  have hcard_nat : A.card ≤ U.card * (N / p ^ s + 1) := by
    calc A.card ≤ ∑ u ∈ U, ((range N).filter (fun m => (m + off) % p ^ s = u)).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ U, (N / p ^ s + 1) := Finset.sum_le_sum fun u _ => shift_mod_fiber_le N off (p ^ s) u
      _ = U.card * (N / p ^ s + 1) := by simp
  have hU_card : U.card ≤ ((p + 1) / 2) ^ (s - 1) := low_digits_card p i hp.two_le s hs
  have hNdiv : N / p ^ s + 1 ≤ 2 * (N / p ^ s) := by
    have h1 : 1 ≤ N / p ^ s := (Nat.le_div_iff_mul_le hps_pos).mpr (by simpa using hps_le)
    omega
  have hnat_le : A.card ≤ ((p + 1) / 2) ^ (s - 1) * (2 * (N / p ^ s)) :=
    hcard_nat.trans (Nat.mul_le_mul hU_card hNdiv)
  have hpQ : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos
  have hpsQ : (0 : ℚ) < (p : ℚ) ^ s := pow_pos hpQ s
  have hdivQ : ((N / p ^ s : ℕ) : ℚ) ≤ (N : ℚ) / (p : ℚ) ^ s := by
    rw [le_div_iff₀ hpsQ]; exact_mod_cast Nat.div_mul_le_self N (p ^ s)
  have hratio : (((p + 1) / 2 : ℕ) : ℚ) / (p : ℚ) ≤ (3 : ℚ) / 5 := by
    rw [div_le_div_iff₀ hpQ (by norm_num : (0 : ℚ) < 5)]
    have hnat : ((p + 1) / 2) * 5 ≤ 3 * p := by omega
    exact_mod_cast hnat
  have hpow_split : (p : ℚ) ^ s = (p : ℚ) * (p : ℚ) ^ (s - 1) := by
    conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
  calc (A.card : ℚ)
      ≤ (((p + 1) / 2 : ℕ) : ℚ) ^ (s - 1) * (2 * ((N / p ^ s : ℕ) : ℚ)) := by exact_mod_cast hnat_le
    _ ≤ (((p + 1) / 2 : ℕ) : ℚ) ^ (s - 1) * (2 * ((N : ℚ) / (p : ℚ) ^ s)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdivQ (by norm_num)) (by positivity)
    _ = (2 * (N : ℚ) / (p : ℚ)) * ((((p + 1) / 2 : ℕ) : ℚ) / (p : ℚ)) ^ (s - 1) := by
        rw [hpow_split, div_mul_eq_div_div, div_pow (((p + 1) / 2 : ℕ) : ℚ) (p : ℚ)]; ring
    _ ≤ (2 * (N : ℚ) / (p : ℚ)) * ((3 : ℚ) / 5) ^ (s - 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio _) (by positivity)

private lemma endpoint_E1_bound (h d off N : ℕ) (hd : 4 * h + 58 ≤ d) (hoff : off ≤ 9)
    (hN1 : 2 ^ (2 * d) ≤ N) (hN_pos : 100 ≤ N) :
    (((range N).filter (fun m => ∃ p : ℕ, p.Prime ∧ 17 < p ∧ p ^ d ≤ N ∧
      (∃ i < 9, p ∣ m + off - i) ∧ 9 ≤ m ∧ (m + off).centralBinom.factorization p = 0)).card : ℚ) ≤
      (N : ℚ) / (2 : ℚ) ^ (h + 2) := by
    let E1 := (range N).filter (fun m => ∃ p : ℕ, p.Prime ∧ 17 < p ∧ p ^ d ≤ N ∧
      (∃ i < 9, p ∣ m + off - i) ∧ 9 ≤ m ∧ (m + off).centralBinom.factorization p = 0)
    change (E1.card : ℚ) ≤ (N : ℚ) / (2 : ℚ) ^ (h + 2)
    let L₀ := Nat.log 2 N
    let d' := d / 2
    let L₁ := L₀ / d'
    have hd'_ge : 2 * h + 29 ≤ d' := by dsimp [d']; omega
    have hL0_ge : 2 * d ≤ L₀ := Nat.le_log_of_pow_le (by decide : 1 < 2) hN1
    have hL1_ge : 2 ≤ L₁ := by
      dsimp [L₁, d']
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    let Q (k : ℕ) : Finset ℕ := (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun p => p.Prime ∧ 17 < p)
    let F (p i : ℕ) : Finset ℕ :=
      (range N).filter (fun m => 9 ≤ m ∧ p ∣ m + off - i ∧ (m + off).centralBinom.factorization p = 0)
    have hE1_cov : E1 ⊆ (Ico 1 L₁).biUnion (fun k => (Q k).biUnion (fun p => (range 9).biUnion (fun i => F p i))) := by
      intro m hm
      rcases mem_filter.mp hm with ⟨hmN, p, hp, hp17, hpd_le, ⟨i, hi, hidvd⟩, hm9, hcb0⟩
      let k := Nat.log 2 p
      have hk4 : 4 ≤ k := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 4 ≤ p)
      have hp_lo : 2 ^ k ≤ p := Nat.pow_log_le_self 2 hp.ne_zero
      have hp_hi : p < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) p
      have hkd_le : k * d ≤ L₀ := by
        have hpow : 2 ^ (k * d) ≤ N := by
          calc 2 ^ (k * d) = (2 ^ k) ^ d := pow_mul 2 k d
            _ ≤ p ^ d := Nat.pow_le_pow_left hp_lo d
            _ ≤ N := hpd_le
        exact Nat.le_log_of_pow_le (by decide) hpow
      have hk_lt_L1 : k < L₁ := by
        have hmul : (k + 1) * d' ≤ L₀ := by
          have h1 : 2 * ((k + 1) * d') ≤ (k + 1) * d := by
            have : 2 * d' ≤ d := by dsimp [d']; omega
            calc 2 * ((k + 1) * d') = (k + 1) * (2 * d') := by ring
              _ ≤ (k + 1) * d := Nat.mul_le_mul_left _ this
          have h2 : (k + 1) * d ≤ 2 * (k * d) := by
            have : k + 1 ≤ 2 * k := by omega
            calc (k + 1) * d ≤ (2 * k) * d := Nat.mul_le_mul_right d this
              _ = 2 * (k * d) := by ring
          omega
        have hk1 : k + 1 ≤ L₁ := (Nat.le_div_iff_mul_le (by omega)).mpr hmul
        omega
      refine mem_biUnion.mpr ⟨k, mem_Ico.mpr ⟨by omega, hk_lt_L1⟩,
        mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_Ico.mpr ⟨hp_lo, hp_hi⟩, hp, hp17⟩,
          mem_biUnion.mpr ⟨i, mem_range.mpr hi, mem_filter.mpr ⟨hmN, hm9, hidvd, hcb0⟩⟩⟩⟩
    have hshell : ∀ k ∈ Ico 1 L₁,
        (((Q k).biUnion (fun p => (range 9).biUnion (fun i => F p i))).card : ℚ) ≤
          36 * (N : ℚ) * (1 / (k : ℚ)) * ((3 : ℚ) / 5) ^ (d' * (L₁ / (k + 1)) - 1) := by
      intro k hk
      rcases mem_Ico.mp hk with ⟨hk1, hkL⟩
      let s := d' * (L₁ / (k + 1))
      have hs_ge : d' ≤ s := by
        have hq1 : 1 ≤ L₁ / (k + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        calc d' = d' * 1 := (mul_one d').symm
          _ ≤ d' * (L₁ / (k + 1)) := Nat.mul_le_mul_left d' hq1
      have hper_p : ∀ p ∈ Q k,
          (((range 9).biUnion (fun i => F p i)).card : ℚ) ≤
            9 * (2 * (N : ℚ) / (2 ^ k : ℚ)) * ((3 : ℚ) / 5) ^ (s - 1) := by
        intro p hpQ
        rcases mem_filter.mp hpQ with ⟨hpIco, hp, hp17⟩
        rcases mem_Ico.mp hpIco with ⟨hp_lo, hp_hi⟩
        have hps_le : p ^ s ≤ N := by
          have hexp : (k + 1) * s ≤ L₀ := by
            calc (k + 1) * s = d' * ((k + 1) * (L₁ / (k + 1))) := by dsimp [s]; ring
              _ ≤ d' * L₁ := Nat.mul_le_mul_left d' (Nat.mul_div_le L₁ (k + 1))
              _ ≤ L₀ := Nat.mul_div_le L₀ d'
          calc p ^ s ≤ (2 ^ (k + 1)) ^ s := Nat.pow_le_pow_left hp_hi.le s
            _ = 2 ^ ((k + 1) * s) := (pow_mul 2 (k + 1) s).symm
            _ ≤ 2 ^ L₀ := Nat.pow_le_pow_right (by decide) hexp
            _ ≤ N := Nat.pow_log_le_self 2 (by omega)
        have hcard_le : ((range 9).biUnion (fun i => F p i)).card ≤ ∑ i ∈ range 9, (F p i).card :=
          Finset.card_biUnion_le
        have h2k_pos : (0 : ℚ) < (2 ^ k : ℚ) := by positivity
        have hp_ge_2k : (2 ^ k : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_lo
        calc (((range 9).biUnion (fun i => F p i)).card : ℚ)
            ≤ ∑ i ∈ range 9, ((F p i).card : ℚ) := by exact_mod_cast hcard_le
          _ ≤ ∑ _i ∈ range 9, ((2 * (N : ℚ) / (p : ℚ)) * ((3 : ℚ) / 5) ^ (s - 1)) :=
              Finset.sum_le_sum fun i hi =>
                single_prime_missing_le hp hp17 (mem_range.mp hi) (by omega) hps_le
          _ = 9 * ((2 * (N : ℚ) / (p : ℚ)) * ((3 : ℚ) / 5) ^ (s - 1)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
          _ ≤ 9 * ((2 * (N : ℚ) / (2 ^ k : ℚ)) * ((3 : ℚ) / 5) ^ (s - 1)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) h2k_pos hp_ge_2k)
                  (by positivity)) (by norm_num)
          _ = 9 * (2 * (N : ℚ) / (2 ^ k : ℚ)) * ((3 : ℚ) / 5) ^ (s - 1) := by ring
      have hQk_nat : k * (Q k).card ≤ 2 * 2 ^ k :=
        dyadic_prime_card hk1 fun p hpQ => by
          rcases mem_filter.mp hpQ with ⟨hpIco, hp, _⟩
          exact ⟨hp, (mem_Ico.mp hpIco).1, (mem_Ico.mp hpIco).2⟩
      have hkQ_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (by omega)
      have hQk_div : ((Q k).card : ℚ) / (2 ^ k : ℚ) ≤ 2 / (k : ℚ) := by
        rw [div_le_div_iff₀ (by positivity) hkQ_pos]
        have hcast : (k : ℚ) * ((Q k).card : ℚ) ≤ 2 * (2 ^ k : ℚ) := by exact_mod_cast hQk_nat
        linarith
      have hbiU_le : ((Q k).biUnion (fun p => (range 9).biUnion (fun i => F p i))).card ≤
          ∑ p ∈ Q k, ((range 9).biUnion (fun i => F p i)).card := Finset.card_biUnion_le
      calc (((Q k).biUnion (fun p => (range 9).biUnion (fun i => F p i))).card : ℚ)
          ≤ ∑ p ∈ Q k, (((range 9).biUnion (fun i => F p i)).card : ℚ) := by exact_mod_cast hbiU_le
        _ ≤ ∑ _p ∈ Q k, (9 * (2 * (N : ℚ) / (2 ^ k : ℚ)) * ((3 : ℚ) / 5) ^ (s - 1)) :=
            Finset.sum_le_sum hper_p
        _ = ((Q k).card : ℚ) * (9 * (2 * (N : ℚ) / (2 ^ k : ℚ)) * ((3 : ℚ) / 5) ^ (s - 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (18 * (N : ℚ) * ((3 : ℚ) / 5) ^ (s - 1)) * (((Q k).card : ℚ) / (2 ^ k : ℚ)) := by ring
        _ ≤ (18 * (N : ℚ) * ((3 : ℚ) / 5) ^ (s - 1)) * (2 / (k : ℚ)) :=
            mul_le_mul_of_nonneg_left hQk_div (by positivity)
        _ = 36 * (N : ℚ) * (1 / (k : ℚ)) * ((3 : ℚ) / 5) ^ (s - 1) := by ring
    let R := Nat.log 2 L₁ + 1
    let block (r : ℕ) : Finset ℕ := (Ico 1 L₁).filter (fun k => Nat.log 2 (L₁ / (k + 1)) = r)
    have hpart : (Ico 1 L₁ : Finset ℕ) = (range R).biUnion block := by
      ext k; simp only [mem_biUnion, mem_range, block, mem_filter]
      constructor
      · intro hk
        have hlog : Nat.log 2 (L₁ / (k + 1)) ≤ Nat.log 2 L₁ := Nat.log_mono_right (Nat.div_le_self L₁ (k + 1))
        exact ⟨Nat.log 2 (L₁ / (k + 1)), by omega, hk, rfl⟩
      · rintro ⟨_, _, hk, _⟩; exact hk
    have hdisj : Set.PairwiseDisjoint (↑(range R)) block := by
      intro r₁ _ r₂ _ hne; change Disjoint (block r₁) (block r₂)
      rw [Finset.disjoint_left]; intro k h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have hblock_sum : ∀ r ∈ range R,
        ∑ k ∈ block r, ((1 / (k : ℚ)) * ((3 : ℚ) / 5) ^ (d' * (L₁ / (k + 1)) - 1)) ≤
          2 * ((3 : ℚ) / 5) ^ (d' - 1) * ((1 : ℚ) / 2) ^ r := by
      intro r _
      by_cases hne : (block r).Nonempty
      · let a := L₁ / 2 ^ (r + 1)
        let b := L₁ / 2 ^ r
        have ha1 : 1 ≤ a := by
          obtain ⟨k, hk⟩ := hne
          rcases mem_filter.mp hk with ⟨hkI, hlog⟩
          rcases mem_Ico.mp hkI with ⟨hk1, hkL⟩
          have hpos_div : 0 < L₁ / (k + 1) := Nat.div_pos (by omega) (by omega)
          have h2r_le : 2 ^ r ≤ L₁ / (k + 1) := hlog ▸ Nat.pow_log_le_self 2 hpos_div.ne'
          have hmul : 2 ^ r * (k + 1) ≤ L₁ := (Nat.le_div_iff_mul_le (by omega)).mp h2r_le
          have h2r1_le : 2 ^ (r + 1) ≤ L₁ := by
            have : 2 ^ (r + 1) = 2 ^ r * 2 := pow_succ 2 r
            have : 2 ^ r * 2 ≤ 2 ^ r * (k + 1) := Nat.mul_le_mul_left _ (by omega)
            omega
          exact (Nat.le_div_iff_mul_le (pow_pos (by decide) _)).mpr (by simpa using h2r1_le)
        have hsub_ab : block r ⊆ Ico a b := by
          intro k hk
          rcases mem_filter.mp hk with ⟨hkI, hlog⟩
          rcases mem_Ico.mp hkI with ⟨hk1, hkL⟩
          have hpos_div : 0 < L₁ / (k + 1) := Nat.div_pos (by omega) (by omega)
          have h2r_le : 2 ^ r ≤ L₁ / (k + 1) := hlog ▸ Nat.pow_log_le_self 2 hpos_div.ne'
          have h2r1_gt : L₁ / (k + 1) < 2 ^ (r + 1) := hlog ▸ Nat.lt_pow_succ_log_self (by decide) _
          have hmul_le : 2 ^ r * (k + 1) ≤ L₁ := (Nat.le_div_iff_mul_le (by omega)).mp h2r_le
          have hmul_gt : L₁ < 2 ^ (r + 1) * (k + 1) := by
            have := (Nat.div_lt_iff_lt_mul (by omega : 0 < k + 1)).mp h2r1_gt; linarith
          have hkb : k + 1 ≤ b := (Nat.le_div_iff_mul_le (pow_pos (by decide) _)).mpr (by simpa [mul_comm] using hmul_le)
          have hak : a < k + 1 := (Nat.div_lt_iff_lt_mul (pow_pos (by decide) _)).mpr (by simpa [mul_comm] using hmul_gt)
          exact mem_Ico.mpr ⟨by omega, by omega⟩
        have hb_le : b ≤ 2 * a + 1 := by
          have hdiv_r : 2 ^ r * b + L₁ % 2 ^ r = L₁ := Nat.div_add_mod L₁ (2 ^ r)
          have hdiv_r1 : 2 ^ (r + 1) * a + L₁ % 2 ^ (r + 1) = L₁ := Nat.div_add_mod L₁ (2 ^ (r + 1))
          have hrem_r1 : L₁ % 2 ^ (r + 1) < 2 ^ (r + 1) := Nat.mod_lt L₁ (pow_pos (by decide) _)
          have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := pow_succ 2 r
          have hmul : 2 ^ r * b < 2 ^ r * (2 * a + 2) := by
            have : 2 ^ (r + 1) * a = 2 ^ r * (2 * a) := by rw [hpow]; ring
            have : 2 ^ r * (2 * a + 2) = 2 ^ r * (2 * a) + 2 ^ (r + 1) := by rw [hpow]; ring
            omega
          have := Nat.lt_of_mul_lt_mul_left hmul; omega
        have hterm : ∀ k ∈ block r,
            (1 / (k : ℚ)) * ((3 : ℚ) / 5) ^ (d' * (L₁ / (k + 1)) - 1) ≤
              (1 / (a : ℚ)) * (((3 : ℚ) / 5) ^ (d' - 1) * ((1 : ℚ) / 2) ^ r) := by
          intro k hk
          have hk_ab := mem_Ico.mp (hsub_ab hk)
          rcases mem_filter.mp hk with ⟨hkI, hlog⟩
          rcases mem_Ico.mp hkI with ⟨_, hkL⟩
          have hpos_div : 0 < L₁ / (k + 1) := Nat.div_pos (by omega) (by omega)
          have h2r_le : 2 ^ r ≤ L₁ / (k + 1) := hlog ▸ Nat.pow_log_le_self 2 hpos_div.ne'
          have hr1 : r + 1 ≤ L₁ / (k + 1) := (Nat.succ_le_of_lt Nat.lt_two_pow_self).trans h2r_le
          have hexp_ge : (d' - 1) + d' * r ≤ d' * (L₁ / (k + 1)) - 1 := by
            have h1 : d' * (r + 1) ≤ d' * (L₁ / (k + 1)) := Nat.mul_le_mul_left d' hr1
            have h2 : d' * (r + 1) = d' + d' * r := by ring
            omega
          have hpow_le : ((3 : ℚ) / 5) ^ (d' * (L₁ / (k + 1)) - 1) ≤
              ((3 : ℚ) / 5) ^ (d' - 1) * ((1 : ℚ) / 2) ^ r := by
            have hd2 : ((3 : ℚ) / 5) ^ d' ≤ (1 : ℚ) / 2 :=
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 2 ≤ d')).trans (by norm_num)
            calc ((3 : ℚ) / 5) ^ (d' * (L₁ / (k + 1)) - 1)
                ≤ ((3 : ℚ) / 5) ^ ((d' - 1) + d' * r) :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_ge
              _ = ((3 : ℚ) / 5) ^ (d' - 1) * (((3 : ℚ) / 5) ^ d') ^ r := by rw [pow_add, pow_mul]
              _ ≤ ((3 : ℚ) / 5) ^ (d' - 1) * ((1 : ℚ) / 2) ^ r :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd2 r) (by positivity)
          have haQ_pos : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr (by omega)
          have hk_ge_a : (a : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk_ab.1
          exact mul_le_mul (one_div_le_one_div_of_le haQ_pos hk_ge_a) hpow_le (by positivity) (by positivity)
        have hcard_br : ((block r).card : ℚ) ≤ 2 * (a : ℚ) := by
          have h1 : (block r).card ≤ (Ico a b).card := Finset.card_le_card hsub_ab
          rw [Nat.card_Ico] at h1; exact_mod_cast h1.trans (by omega : b - a ≤ 2 * a)
        have haQ_pos : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr (by omega)
        calc ∑ k ∈ block r, ((1 / (k : ℚ)) * ((3 : ℚ) / 5) ^ (d' * (L₁ / (k + 1)) - 1))
            ≤ ∑ _k ∈ block r, ((1 / (a : ℚ)) * (((3 : ℚ) / 5) ^ (d' - 1) * ((1 : ℚ) / 2) ^ r)) :=
              Finset.sum_le_sum hterm
          _ = ((block r).card : ℚ) * ((1 / (a : ℚ)) * (((3 : ℚ) / 5) ^ (d' - 1) * ((1 : ℚ) / 2) ^ r)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * (a : ℚ)) * ((1 / (a : ℚ)) * (((3 : ℚ) / 5) ^ (d' - 1) * ((1 : ℚ) / 2) ^ r)) :=
              mul_le_mul_of_nonneg_right hcard_br (by positivity)
          _ = 2 * ((3 : ℚ) / 5) ^ (d' - 1) * ((1 : ℚ) / 2) ^ r := by field_simp
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity
    have hsum_Ico : ∑ k ∈ Ico 1 L₁, ((1 / (k : ℚ)) * ((3 : ℚ) / 5) ^ (d' * (L₁ / (k + 1)) - 1)) ≤
        4 * ((3 : ℚ) / 5) ^ (d' - 1) := by
      rw [hpart, Finset.sum_biUnion hdisj]
      calc ∑ r ∈ range R, ∑ k ∈ block r, ((1 / (k : ℚ)) * ((3 : ℚ) / 5) ^ (d' * (L₁ / (k + 1)) - 1))
          ≤ ∑ r ∈ range R, (2 * ((3 : ℚ) / 5) ^ (d' - 1) * ((1 : ℚ) / 2) ^ r) := Finset.sum_le_sum hblock_sum
        _ = (2 * ((3 : ℚ) / 5) ^ (d' - 1)) * ∑ r ∈ range R, ((1 : ℚ) / 2) ^ r := by rw [← Finset.mul_sum]
        _ ≤ (2 * ((3 : ℚ) / 5) ^ (d' - 1)) * 2 := mul_le_mul_of_nonneg_left (geom_half_sum_le R) (by positivity)
        _ = 4 * ((3 : ℚ) / 5) ^ (d' - 1) := by ring
    have hE1_raw : (E1.card : ℚ) ≤ 144 * (N : ℚ) * ((3 : ℚ) / 5) ^ (d' - 1) := by
      have hcard_le : E1.card ≤ ∑ k ∈ Ico 1 L₁, ((Q k).biUnion (fun p => (range 9).biUnion (fun i => F p i))).card :=
        (Finset.card_le_card hE1_cov).trans Finset.card_biUnion_le
      calc (E1.card : ℚ)
          ≤ ∑ k ∈ Ico 1 L₁, (((Q k).biUnion (fun p => (range 9).biUnion (fun i => F p i))).card : ℚ) := by
            exact_mod_cast hcard_le
        _ ≤ ∑ k ∈ Ico 1 L₁, (36 * (N : ℚ) * (1 / (k : ℚ)) * ((3 : ℚ) / 5) ^ (d' * (L₁ / (k + 1)) - 1)) :=
            Finset.sum_le_sum hshell
        _ = (36 * (N : ℚ)) * ∑ k ∈ Ico 1 L₁, ((1 / (k : ℚ)) * ((3 : ℚ) / 5) ^ (d' * (L₁ / (k + 1)) - 1)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ (36 * (N : ℚ)) * (4 * ((3 : ℚ) / 5) ^ (d' - 1)) := mul_le_mul_of_nonneg_left hsum_Ico (by positivity)
        _ = 144 * (N : ℚ) * ((3 : ℚ) / 5) ^ (d' - 1) := by ring
    have h35_le : ((3 : ℚ) / 5) ^ (d' - 1) ≤ ((1 : ℚ) / 2) ^ (h + 14) := by
      calc ((3 : ℚ) / 5) ^ (d' - 1)
          ≤ ((3 : ℚ) / 5) ^ (2 * (h + 14)) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = (((3 : ℚ) / 5) ^ 2) ^ (h + 14) := pow_mul _ 2 _
        _ ≤ ((1 : ℚ) / 2) ^ (h + 14) := pow_le_pow_left₀ (by positivity) (by norm_num) _
    have hcoeff : 144 * ((1 : ℚ) / 2) ^ (h + 14) ≤ 1 / (2 : ℚ) ^ (h + 2) := by
      rw [show h + 14 = (h + 2) + 12 by omega, pow_add, one_div_pow]
      have hnn : (0 : ℚ) ≤ 1 / (2 : ℚ) ^ (h + 2) := by positivity
      nlinarith [show (144 : ℚ) * ((1 : ℚ) / 2) ^ 12 ≤ 1 by norm_num]
    calc (E1.card : ℚ) ≤ 144 * (N : ℚ) * ((3 : ℚ) / 5) ^ (d' - 1) := hE1_raw
      _ ≤ 144 * (N : ℚ) * ((1 : ℚ) / 2) ^ (h + 14) :=
          mul_le_mul_of_nonneg_left h35_le (by positivity)
      _ = (144 * ((1 : ℚ) / 2) ^ (h + 14)) * (N : ℚ) := by ring
      _ ≤ (1 / (2 : ℚ) ^ (h + 2)) * (N : ℚ) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = (N : ℚ) / (2 : ℚ) ^ (h + 2) := by ring

private lemma endpoint_E2_bound (h off N : ℕ) (hoff : off ≤ 9)
    (hN2 : (9 * 2 ^ (h + 4)) ^ 2 + 100 ≤ N) :
    let P₀ : ℕ := 2 ^ (h + 8)
    (((range N).filter (fun m => 9 ≤ m ∧ ∃ p : ℕ, p.Prime ∧ P₀ < p ∧
      ∃ i < 9, p ^ 2 ∣ m + off - i)).card : ℚ) ≤
      (N : ℚ) / (2 : ℚ) ^ (h + 3) + (N : ℚ) / (2 : ℚ) ^ (h + 4) := by
    dsimp only
    let P₀ : ℕ := 2 ^ (h + 8)
    have hP0_ge : 256 ≤ P₀ := by
      dsimp [P₀]
      exact le_trans (by norm_num : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ h + 8))
    let E2 := (range N).filter (fun m => 9 ≤ m ∧ ∃ p : ℕ, p.Prime ∧ P₀ < p ∧ ∃ i < 9, p ^ 2 ∣ m + off - i)
    change (E2.card : ℚ) ≤ (N : ℚ) / (2 : ℚ) ^ (h + 3) + (N : ℚ) / (2 : ℚ) ^ (h + 4)
    let S := Nat.sqrt (N + 9)
    have hE2_cov : E2 ⊆ (Ioc P₀ S).biUnion (fun k => (range 9).biUnion (fun i =>
        (range N).filter (fun m => 9 ≤ m ∧ k ^ 2 ∣ m + off - i))) := by
      intro m hm
      rcases mem_filter.mp hm with ⟨hmN, hm9, p, _, hp_big, i, hi, hp2⟩
      have hm_lt : m < N := mem_range.mp hmN
      have hp2_le : p ^ 2 ≤ N + 9 := (Nat.le_of_dvd (by omega) hp2).trans (by omega)
      have hp_le_S : p ≤ S := Nat.le_sqrt.mpr (by simpa [sq] using hp2_le)
      exact mem_biUnion.mpr ⟨p, mem_Ioc.mpr ⟨hp_big, hp_le_S⟩,
        mem_biUnion.mpr ⟨i, mem_range.mpr hi, mem_filter.mpr ⟨hmN, hm9, hp2⟩⟩⟩
    have hE2_nat : E2.card ≤ ∑ k ∈ Ioc P₀ S, (9 * (N / k ^ 2 + 1)) := by
      calc E2.card
          ≤ ∑ k ∈ Ioc P₀ S, ((range 9).biUnion (fun i =>
              (range N).filter (fun m => 9 ≤ m ∧ k ^ 2 ∣ m + off - i))).card :=
            (Finset.card_le_card hE2_cov).trans Finset.card_biUnion_le
        _ ≤ ∑ k ∈ Ioc P₀ S, (9 * (N / k ^ 2 + 1)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            calc ((range 9).biUnion (fun i => (range N).filter (fun m => 9 ≤ m ∧ k ^ 2 ∣ m + off - i))).card
                ≤ ∑ i ∈ range 9, ((range N).filter (fun m => 9 ≤ m ∧ k ^ 2 ∣ m + off - i)).card :=
                  Finset.card_biUnion_le
              _ ≤ ∑ _i ∈ range 9, (N / k ^ 2 + 1) :=
                  Finset.sum_le_sum fun i hi => shift_sub_dvd_count_le N off i (k ^ 2) (by have := mem_range.mp hi; omega)
              _ = 9 * (N / k ^ 2 + 1) := by simp
    have hE2_Q : (E2.card : ℚ) ≤ 9 * (N : ℚ) / (P₀ : ℚ) + 9 * (S : ℚ) := by
      have hterm : ∀ k ∈ Ioc P₀ S, ((9 * (N / k ^ 2 + 1) : ℕ) : ℚ) ≤ 9 * (N : ℚ) * (1 / (k : ℚ) ^ 2) + 9 := by
        intro k hk
        have hk_pos : 0 < k := by have := (mem_Ioc.mp hk).1; omega
        have hk2_pos : (0 : ℚ) < (k : ℚ) ^ 2 := pow_pos (Nat.cast_pos.mpr hk_pos) 2
        have hdiv : ((N / k ^ 2 : ℕ) : ℚ) ≤ (N : ℚ) / (k : ℚ) ^ 2 := by
          rw [le_div_iff₀ hk2_pos]; exact_mod_cast Nat.div_mul_le_self N (k ^ 2)
        push_cast
        have : 9 * ((N : ℚ) / (k : ℚ) ^ 2) = 9 * (N : ℚ) * (1 / (k : ℚ) ^ 2) := by ring
        linarith
      have hcard_Ioc : ((Ioc P₀ S).card : ℚ) ≤ (S : ℚ) := by
        have : (Ioc P₀ S).card ≤ S := by rw [Nat.card_Ioc]; omega
        exact_mod_cast this
      calc (E2.card : ℚ)
          ≤ ∑ k ∈ Ioc P₀ S, ((9 * (N / k ^ 2 + 1) : ℕ) : ℚ) := by exact_mod_cast hE2_nat
        _ ≤ ∑ k ∈ Ioc P₀ S, (9 * (N : ℚ) * (1 / (k : ℚ) ^ 2) + 9) := Finset.sum_le_sum hterm
        _ = 9 * (N : ℚ) * (∑ k ∈ Ioc P₀ S, (1 / (k : ℚ) ^ 2)) + ((Ioc P₀ S).card : ℚ) * 9 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        _ ≤ 9 * (N : ℚ) * (1 / (P₀ : ℚ)) + (S : ℚ) * 9 :=
            add_le_add (mul_le_mul_of_nonneg_left (inv_sq_sum_le P₀ S (by omega)) (by positivity))
              (mul_le_mul_of_nonneg_right hcard_Ioc (by norm_num))
        _ = 9 * (N : ℚ) / (P₀ : ℚ) + 9 * (S : ℚ) := by ring
    have hpart1 : 9 * (N : ℚ) / (P₀ : ℚ) ≤ (N : ℚ) / (2 : ℚ) ^ (h + 3) := by
      have hP0_eq : (P₀ : ℚ) = (2 : ℚ) ^ (h + 3) * 32 := by
        dsimp [P₀]; push_cast; rw [show h + 8 = (h + 3) + 5 by omega, pow_add]; norm_num
      rw [hP0_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (0 : ℚ) ≤ (N : ℚ) * (2 : ℚ) ^ (h + 3) := by positivity
      linarith
    have hpart2 : 9 * (S : ℚ) ≤ (N : ℚ) / (2 : ℚ) ^ (h + 4) := by
      rw [le_div_iff₀ (by positivity)]
      have hS_nat : 9 * 2 ^ (h + 4) * S ≤ N := by
        set A := 9 * 2 ^ (h + 4)
        have hsq : (A * S) ^ 2 ≤ N ^ 2 := by
          have hS2 : S * S ≤ N + 9 := Nat.sqrt_le (N + 9)
          have hN_geA : A ^ 2 + 100 ≤ N := hN2
          have h9 : 9 * A ^ 2 ≤ 100 * N := by omega
          have h100 : A ^ 2 * N + 100 * N ≤ N * N := by
            rw [← Nat.add_mul]
            exact Nat.mul_le_mul_right N hN_geA
          calc (A * S) ^ 2 = A ^ 2 * (S * S) := by ring
            _ ≤ A ^ 2 * (N + 9) := Nat.mul_le_mul_left _ hS2
            _ = A ^ 2 * N + 9 * A ^ 2 := by ring
            _ ≤ A ^ 2 * N + 100 * N := Nat.add_le_add_left h9 _
            _ ≤ N * N := h100
            _ = N ^ 2 := by ring
        by_contra hgt
        push Not at hgt
        have hlt := Nat.pow_lt_pow_left hgt (by decide : 2 ≠ 0)
        omega
      have hQ : ((9 * 2 ^ (h + 4) * S : ℕ) : ℚ) ≤ (N : ℚ) := by exact_mod_cast hS_nat
      push_cast at hQ; linarith
    linarith

private lemma endpoint_E3_bound (h off N : ℕ) (hoff : off ≤ 9) (hN_pos : 100 ≤ N)
    (hN3 : (2 ^ (h + 8)) ^ (10 * (2 * (h + 4 + Nat.clog 2 (2 ^ (h + 8) * (18 + 2 * 2 ^ (h + 8)) + 1)) + 2)) ≤ N) :
    let P₀ : ℕ := 2 ^ (h + 8)
    (((range N).filter (fun m => 9 ≤ m ∧ ∃ p : ℕ, p.Prime ∧ 17 < p ∧ p ≤ P₀ ∧
      (m + off).centralBinom.factorization p < ((m + off).descFactorial 9).factorization p)).card : ℚ) ≤
      (N : ℚ) / (2 : ℚ) ^ (h + 4) := by
    dsimp only
    let P₀ : ℕ := 2 ^ (h + 8)
    have hP0_ge : 256 ≤ P₀ := by
      dsimp [P₀]
      exact le_trans (by norm_num : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ h + 8))
    let M₃ : ℕ := P₀ * (18 + 2 * P₀)
    let c₃ : ℕ := Nat.clog 2 (M₃ + 1)
    let E3 := (range N).filter (fun m => 9 ≤ m ∧ ∃ p : ℕ, p.Prime ∧ 17 < p ∧ p ≤ P₀ ∧
      (m + off).centralBinom.factorization p < ((m + off).descFactorial 9).factorization p)
    change (E3.card : ℚ) ≤ (N : ℚ) / (2 : ℚ) ^ (h + 4)
    let Pr := (Ioc 17 P₀).filter Nat.Prime
    let G (p : ℕ) := (range N).filter (fun m => 9 ≤ m ∧
      (m + off).centralBinom.factorization p < ((m + off).descFactorial 9).factorization p)
    have hE3_cov : E3 ⊆ Pr.biUnion G := by
      intro m hm
      rcases mem_filter.mp hm with ⟨hmN, hm9, p, hp, hp17, hple, hlt⟩
      exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp17, hple⟩, hp⟩,
        mem_filter.mpr ⟨hmN, hm9, hlt⟩⟩
    let K₀ := Nat.log P₀ (N + 9) + 1
    let t₀ := K₀ / 10
    have hK0_ge : 10 * (2 * (h + 4 + c₃) + 2) + 1 ≤ K₀ := by
      have : 10 * (2 * (h + 4 + c₃) + 2) ≤ Nat.log P₀ (N + 9) :=
        Nat.le_log_of_pow_le (by omega) (hN3.trans (by omega : N ≤ N + 9))
      omega
    have ht0_ge : 2 * (h + 4 + c₃) + 2 ≤ t₀ := by dsimp [t₀]; omega
    have hper_p : ∀ p ∈ Pr, ((G p).card : ℚ) ≤ ((18 + 2 * P₀ : ℕ) : ℚ) * ((2 : ℚ) / 3) ^ t₀ * (N : ℚ) := by
      intro p hpPr
      rcases mem_filter.mp hpPr with ⟨hpIoc, hp⟩
      rcases mem_Ioc.mp hpIoc with ⟨hp17, hp_le⟩
      let K := Nat.log p (N + 9) + 1
      let t := K / 10
      have hK_ge : K₀ ≤ K := by
        have := Nat.log_anti_left (n := N + 9) hp.one_lt hp_le; omega
      have ht_ge : t₀ ≤ t := Nat.div_le_div_right hK_ge
      have hN9_lt : N + 9 < p ^ K := Nat.lt_pow_succ_log_self hp.one_lt (N + 9)
      have hpK1_le : p ^ (K - 1) ≤ N + 9 := by
        simpa only [K, Nat.add_sub_cancel] using Nat.pow_log_le_self p (by omega : N + 9 ≠ 0)
      have hpK_le : p ^ K ≤ 2 * P₀ * N := by
        have h1 : p ^ K = p * p ^ (K - 1) := by
          conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ']
        rw [h1]
        have : p * p ^ (K - 1) ≤ P₀ * (N + 9) := Nat.mul_le_mul hp_le hpK1_le
        have : P₀ * (N + 9) ≤ P₀ * (2 * N) := Nat.mul_le_mul_left P₀ (by omega)
        linarith
      let A := (range 9).biUnion (fun i => (range N).filter (fun m => 9 ≤ m ∧ p ^ (t + 1) ∣ m + off - i))
      let B := (range N).filter (fun m => (m + off).centralBinom.factorization p < t + 1)
      have hG_sub : G p ⊆ A ∪ B := by
        intro m hm
        rcases mem_filter.mp hm with ⟨hmN, hm9, hlt⟩
        by_cases hA : ∃ i < 9, p ^ (t + 1) ∣ m + off - i
        · rcases hA with ⟨i, hi, hdvd⟩
          exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_range.mpr hi, mem_filter.mpr ⟨hmN, hm9, hdvd⟩⟩)
        · push Not at hA
          have hv_le : ((m + off).descFactorial 9).factorization p ≤ t := by
            by_cases hpdvd : p ∣ (m + off).descFactorial 9
            · obtain ⟨i, hi, hveq, _⟩ := descFact9_val_unique (by omega) hp hp17 hpdvd
              rw [hveq]
              by_contra hgt; push Not at hgt
              exact hA i hi ((hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega))
            · rw [Nat.factorization_eq_zero_of_not_dvd hpdvd]; exact Nat.zero_le t
          exact mem_union_right _ (mem_filter.mpr ⟨hmN, by omega⟩)
      have hpt1_le_N : p ^ (t + 1) ≤ N := by
        have ht1 : t + 1 ≤ K - 2 := by omega
        have hp_le_K2 : p ^ (t + 1) * p ≤ p ^ (K - 1) := by
          calc p ^ (t + 1) * p = p ^ (t + 2) := (pow_succ p (t + 1)).symm
            _ ≤ p ^ (K - 1) := Nat.pow_le_pow_right hp.pos (by omega)
        have h18 : p ^ (t + 1) * 18 ≤ N + 9 :=
          (Nat.mul_le_mul_left _ (by omega : 18 ≤ p)).trans (hp_le_K2.trans hpK1_le)
        omega
      have hA_card : (A.card : ℚ) ≤ 18 * ((2 : ℚ) / 3) ^ t * (N : ℚ) := by
        have hpt1_pos : 0 < p ^ (t + 1) := pow_pos hp.pos (t + 1)
        have hdiv_ge1 : 1 ≤ N / p ^ (t + 1) := (Nat.le_div_iff_mul_le hpt1_pos).mpr (by simpa using hpt1_le_N)
        have hA_nat : A.card ≤ 9 * (2 * (N / p ^ (t + 1))) := by
          calc A.card ≤ ∑ i ∈ range 9, ((range N).filter (fun m => 9 ≤ m ∧ p ^ (t + 1) ∣ m + off - i)).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _i ∈ range 9, (N / p ^ (t + 1) + 1) :=
                Finset.sum_le_sum fun i hi => shift_sub_dvd_count_le N off i (p ^ (t + 1)) (by have := mem_range.mp hi; omega)
            _ = 9 * (N / p ^ (t + 1) + 1) := by simp
            _ ≤ 9 * (2 * (N / p ^ (t + 1))) := Nat.mul_le_mul_left 9 (by omega)
        have hpt1_Q : (0 : ℚ) < (p : ℚ) ^ (t + 1) := pow_pos (Nat.cast_pos.mpr hp.pos) (t + 1)
        have hdivQ : ((N / p ^ (t + 1) : ℕ) : ℚ) ≤ (N : ℚ) / (p : ℚ) ^ (t + 1) := by
          rw [le_div_iff₀ hpt1_Q]; exact_mod_cast Nat.div_mul_le_self N (p ^ (t + 1))
        have h2t_le : (2 : ℚ) ^ t ≤ (p : ℚ) ^ (t + 1) := by
          exact_mod_cast (Nat.pow_le_pow_left hp.two_le t).trans (Nat.pow_le_pow_right hp.pos (by omega))
        have hinv_le : (1 : ℚ) / (p : ℚ) ^ (t + 1) ≤ ((2 : ℚ) / 3) ^ t := by
          calc (1 : ℚ) / (p : ℚ) ^ (t + 1) ≤ (1 : ℚ) / (2 : ℚ) ^ t := one_div_le_one_div_of_le (by positivity) h2t_le
            _ = ((1 : ℚ) / 2) ^ t := by rw [one_div_pow]
            _ ≤ ((2 : ℚ) / 3) ^ t := pow_le_pow_left₀ (by positivity) (by norm_num) t
        calc (A.card : ℚ) ≤ 9 * (2 * ((N / p ^ (t + 1) : ℕ) : ℚ)) := by exact_mod_cast hA_nat
          _ ≤ 9 * (2 * ((N : ℚ) / (p : ℚ) ^ (t + 1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdivQ (by norm_num)) (by norm_num)
          _ = 18 * ((1 : ℚ) / (p : ℚ) ^ (t + 1)) * (N : ℚ) := by ring
          _ ≤ 18 * ((2 : ℚ) / 3) ^ t * (N : ℚ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le (by norm_num)) (by positivity)
      have hB_card : (B.card : ℚ) ≤ (2 * (P₀ : ℚ)) * ((2 : ℚ) / 3) ^ t * (N : ℚ) := by
        let B' := B.image (· + off)
        have hB'_card : B'.card = B.card :=
          Finset.card_image_of_injOn fun x _ y _ hxy => by omega
        have hB'_sub : B' ⊆ range (p ^ K) := by
          intro n hn
          rcases mem_image.mp hn with ⟨m, hmB, rfl⟩
          have hmN := mem_range.mp (mem_filter.mp hmB).1
          exact mem_range.mpr (by omega)
        have hmarkov : (B.card : ℚ) * ((1 : ℚ) / 2) ^ t ≤ (((5 : ℚ) / 6) * (p : ℚ)) ^ K := by
          rw [← hB'_card]
          calc (B'.card : ℚ) * ((1 : ℚ) / 2) ^ t
              = ∑ _n ∈ B', ((1 : ℚ) / 2) ^ t := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ n ∈ B', ((1 : ℚ) / 2) ^ (hiCount p K n) := by
                refine Finset.sum_le_sum fun n hn => ?_
                rcases mem_image.mp hn with ⟨m, hmB, rfl⟩
                have hlt := (mem_filter.mp hmB).2
                have hhi : hiCount p K (m + off) ≤ t := by
                  have := hiCount_le_centralBinom_val (K := K) hp (n := m + off); omega
                exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hhi
            _ ≤ ∑ n ∈ range (p ^ K), ((1 : ℚ) / 2) ^ (hiCount p K n) :=
                Finset.sum_le_sum_of_subset_of_nonneg hB'_sub fun _ _ _ => by positivity
            _ ≤ (((5 : ℚ) / 6) * (p : ℚ)) ^ K := exp_tilt_sum_le p hp.two_le K
        have h2_56 : (2 : ℚ) ^ t * ((5 : ℚ) / 6) ^ K ≤ ((2 : ℚ) / 3) ^ t := by
          calc (2 : ℚ) ^ t * ((5 : ℚ) / 6) ^ K
              ≤ (2 : ℚ) ^ t * ((5 : ℚ) / 6) ^ (10 * t) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
            _ = (2 * ((5 : ℚ) / 6) ^ 10) ^ t := by rw [pow_mul, ← mul_pow]
            _ ≤ ((2 : ℚ) / 3) ^ t := pow_le_pow_left₀ (by positivity) (by norm_num) t
        have hB_raw : (B.card : ℚ) ≤ (2 : ℚ) ^ t * ((5 : ℚ) / 6) ^ K * (p : ℚ) ^ K := by
          have h1 := mul_le_mul_of_nonneg_left hmarkov (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ t)
          have h2 : (2 : ℚ) ^ t * ((B.card : ℚ) * ((1 : ℚ) / 2) ^ t) = (B.card : ℚ) := by
            calc (2 : ℚ) ^ t * ((B.card : ℚ) * ((1 : ℚ) / 2) ^ t)
                = (B.card : ℚ) * ((2 : ℚ) ^ t * ((1 : ℚ) / 2) ^ t) := by ring
              _ = (B.card : ℚ) := by rw [← mul_pow]; norm_num
          rw [h2, mul_pow] at h1; linarith
        have hpK_Q : (p : ℚ) ^ K ≤ 2 * (P₀ : ℚ) * (N : ℚ) := by exact_mod_cast hpK_le
        calc (B.card : ℚ) ≤ ((2 : ℚ) ^ t * ((5 : ℚ) / 6) ^ K) * (p : ℚ) ^ K := hB_raw
          _ ≤ ((2 : ℚ) / 3) ^ t * (2 * (P₀ : ℚ) * (N : ℚ)) :=
              mul_le_mul h2_56 hpK_Q (by positivity) (by positivity)
          _ = (2 * (P₀ : ℚ)) * ((2 : ℚ) / 3) ^ t * (N : ℚ) := by ring
      have hG_nat : (G p).card ≤ A.card + B.card :=
        (Finset.card_le_card hG_sub).trans (Finset.card_union_le A B)
      have ht_mono : ((2 : ℚ) / 3) ^ t ≤ ((2 : ℚ) / 3) ^ t₀ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) ht_ge
      calc ((G p).card : ℚ) ≤ (A.card : ℚ) + (B.card : ℚ) := by exact_mod_cast hG_nat
        _ ≤ 18 * ((2 : ℚ) / 3) ^ t * (N : ℚ) + (2 * (P₀ : ℚ)) * ((2 : ℚ) / 3) ^ t * (N : ℚ) :=
            add_le_add hA_card hB_card
        _ = ((18 + 2 * P₀ : ℕ) : ℚ) * ((2 : ℚ) / 3) ^ t * (N : ℚ) := by push_cast; ring
        _ ≤ ((18 + 2 * P₀ : ℕ) : ℚ) * ((2 : ℚ) / 3) ^ t₀ * (N : ℚ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_mono (by positivity)) (by positivity)
    have hPr_le : Pr.card ≤ P₀ := by
      have hsub : Pr ⊆ Ioc 17 P₀ := Finset.filter_subset _ _
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ioc]; omega)
    have hE3_raw : (E3.card : ℚ) ≤ (M₃ : ℚ) * ((2 : ℚ) / 3) ^ t₀ * (N : ℚ) := by
      have hE3_nat : E3.card ≤ ∑ p ∈ Pr, (G p).card :=
        (Finset.card_le_card hE3_cov).trans Finset.card_biUnion_le
      calc (E3.card : ℚ) ≤ ∑ p ∈ Pr, ((G p).card : ℚ) := by exact_mod_cast hE3_nat
        _ ≤ ∑ _p ∈ Pr, (((18 + 2 * P₀ : ℕ) : ℚ) * ((2 : ℚ) / 3) ^ t₀ * (N : ℚ)) := Finset.sum_le_sum hper_p
        _ = (Pr.card : ℚ) * (((18 + 2 * P₀ : ℕ) : ℚ) * ((2 : ℚ) / 3) ^ t₀ * (N : ℚ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (P₀ : ℚ) * (((18 + 2 * P₀ : ℕ) : ℚ) * ((2 : ℚ) / 3) ^ t₀ * (N : ℚ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hPr_le) (by positivity)
        _ = (M₃ : ℚ) * ((2 : ℚ) / 3) ^ t₀ * (N : ℚ) := by dsimp [M₃]; push_cast; ring
    have hM3_le : (M₃ : ℚ) ≤ (2 : ℚ) ^ c₃ := by
      exact_mod_cast (Nat.le_succ M₃).trans (Nat.le_pow_clog (by decide : 1 < 2) (M₃ + 1))
    have h23_le : ((2 : ℚ) / 3) ^ t₀ ≤ ((1 : ℚ) / 2) ^ (h + 4 + c₃) := by
      calc ((2 : ℚ) / 3) ^ t₀
          ≤ ((2 : ℚ) / 3) ^ (2 * (h + 4 + c₃)) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = (((2 : ℚ) / 3) ^ 2) ^ (h + 4 + c₃) := pow_mul _ 2 _
        _ ≤ ((1 : ℚ) / 2) ^ (h + 4 + c₃) := pow_le_pow_left₀ (by positivity) (by norm_num) _
    have hcoeff3 : (M₃ : ℚ) * ((2 : ℚ) / 3) ^ t₀ ≤ 1 / (2 : ℚ) ^ (h + 4) := by
      calc (M₃ : ℚ) * ((2 : ℚ) / 3) ^ t₀
          ≤ (2 : ℚ) ^ c₃ * ((1 : ℚ) / 2) ^ (h + 4 + c₃) :=
            mul_le_mul hM3_le h23_le (by positivity) (by positivity)
        _ = ((2 : ℚ) ^ c₃ * ((1 : ℚ) / 2) ^ c₃) * ((1 : ℚ) / 2) ^ (h + 4) := by rw [pow_add]; ring
        _ = 1 / (2 : ℚ) ^ (h + 4) := by rw [← mul_pow, one_div_pow]; norm_num
    calc (E3.card : ℚ) ≤ ((M₃ : ℚ) * ((2 : ℚ) / 3) ^ t₀) * (N : ℚ) := hE3_raw
      _ ≤ (1 / (2 : ℚ) ^ (h + 4)) * (N : ℚ) := mul_le_mul_of_nonneg_right hcoeff3 (by positivity)
      _ = (N : ℚ) / (2 : ℚ) ^ (h + 4) := by ring

private lemma endpoint_bound (h d off : ℕ) (hd : 4 * h + 58 ≤ d) (hoff : off ≤ 9) :
    ∃ J : ℕ, ∀ N ≥ J,
      let Test : ℕ → ℕ → ℕ → Prop := fun N d n =>
        ∀ p : ℕ, p.Prime → 17 < p → N < p ^ d → p ∣ n.descFactorial 9 → p ∣ n.centralBinom
      (((range N).filter (fun m => 9 ≤ m ∧ Test N d (m + off) ∧
          ∃ p : ℕ, p.Prime ∧ 17 < p ∧
            (m + off).centralBinom.factorization p < ((m + off).descFactorial 9).factorization p)).card : ℚ) ≤
        (N : ℚ) / (2 : ℚ) ^ (h + 1) := by
  let P₀ : ℕ := 2 ^ (h + 8)
  let M₃ : ℕ := P₀ * (18 + 2 * P₀)
  let c₃ : ℕ := Nat.clog 2 (M₃ + 1)
  let J₁ : ℕ := 2 ^ (2 * d)
  let J₂ : ℕ := (9 * 2 ^ (h + 4)) ^ 2 + 100
  let J₃ : ℕ := P₀ ^ (10 * (2 * (h + 4 + c₃) + 2))
  refine ⟨max J₁ (max J₂ J₃), fun N hN => ?_⟩
  dsimp only
  have hN1 : J₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : J₂ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN3 : J₃ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN_pos : 100 ≤ N := by dsimp [J₂] at hN2; omega
  let Test : ℕ → ℕ → ℕ → Prop := fun N d n =>
    ∀ p : ℕ, p.Prime → 17 < p → N < p ^ d → p ∣ n.descFactorial 9 → p ∣ n.centralBinom
  let Bad := (range N).filter (fun m => 9 ≤ m ∧ Test N d (m + off) ∧
    ∃ p : ℕ, p.Prime ∧ 17 < p ∧
      (m + off).centralBinom.factorization p < ((m + off).descFactorial 9).factorization p)
  let E1 := (range N).filter (fun m => ∃ p : ℕ, p.Prime ∧ 17 < p ∧ p ^ d ≤ N ∧
    (∃ i < 9, p ∣ m + off - i) ∧ 9 ≤ m ∧ (m + off).centralBinom.factorization p = 0)
  let E2 := (range N).filter (fun m => 9 ≤ m ∧ ∃ p : ℕ, p.Prime ∧ P₀ < p ∧ ∃ i < 9, p ^ 2 ∣ m + off - i)
  let E3 := (range N).filter (fun m => 9 ≤ m ∧ ∃ p : ℕ, p.Prime ∧ 17 < p ∧ p ≤ P₀ ∧
    (m + off).centralBinom.factorization p < ((m + off).descFactorial 9).factorization p)
  have hcov : Bad ⊆ E1 ∪ (E2 ∪ E3) := by
    intro m hm
    rcases mem_filter.mp hm with ⟨hmN, hm9, htest, p, hp, hp17, hlt⟩
    have hv_pos : 0 < ((m + off).descFactorial 9).factorization p := by omega
    have hpdvd : p ∣ (m + off).descFactorial 9 :=
      Nat.dvd_of_mem_primeFactors (Nat.support_factorization _ ▸ Finsupp.mem_support_iff.mpr hv_pos.ne')
    obtain ⟨i, hi, hveq, hidvd⟩ := descFact9_val_unique (by omega) hp hp17 hpdvd
    by_cases hcb0 : (m + off).centralBinom.factorization p = 0
    · have hndvd_cb : ¬ p ∣ (m + off).centralBinom := fun hd => by
        have := hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero _) hd; omega
      have hpd_le : p ^ d ≤ N := by
        by_contra hgt; push Not at hgt
        exact hndvd_cb (htest p hp hp17 hgt hpdvd)
      exact mem_union_left _ (mem_filter.mpr ⟨hmN, p, hp, hp17, hpd_le, ⟨i, hi, hidvd⟩, hm9, hcb0⟩)
    · by_cases hp_big : P₀ < p
      · have hv2 : 2 ≤ (m + off - i).factorization p := by omega
        have hp2_dvd : p ^ 2 ∣ m + off - i :=
          (hp.pow_dvd_iff_le_factorization (by omega)).mpr hv2
        exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hmN, hm9, p, hp, hp_big, i, hi, hp2_dvd⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hmN, hm9, p, hp, hp17, by omega, hlt⟩))
  have hE1_le : (E1.card : ℚ) ≤ (N : ℚ) / (2 : ℚ) ^ (h + 2) :=
    endpoint_E1_bound h d off N hd hoff hN1 hN_pos
  have hE2_le : (E2.card : ℚ) ≤ (N : ℚ) / (2 : ℚ) ^ (h + 3) + (N : ℚ) / (2 : ℚ) ^ (h + 4) :=
    endpoint_E2_bound h off N hoff hN2
  have hE3_le : (E3.card : ℚ) ≤ (N : ℚ) / (2 : ℚ) ^ (h + 4) :=
    endpoint_E3_bound h off N hoff hN_pos hN3
  -- Combine E1, E2, E3
  have hBad_nat : Bad.card ≤ E1.card + E2.card + E3.card := by
    calc Bad.card ≤ (E1 ∪ (E2 ∪ E3)).card := Finset.card_le_card hcov
      _ ≤ E1.card + (E2 ∪ E3).card := Finset.card_union_le _ _
      _ ≤ E1.card + (E2.card + E3.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = E1.card + E2.card + E3.card := by omega
  have hBad_Q : (Bad.card : ℚ) ≤ (E1.card : ℚ) + (E2.card : ℚ) + (E3.card : ℚ) := by
    exact_mod_cast hBad_nat
  have hsum_pow : (N : ℚ) / (2 : ℚ) ^ (h + 2) + (N : ℚ) / (2 : ℚ) ^ (h + 3) +
      (N : ℚ) / (2 : ℚ) ^ (h + 4) + (N : ℚ) / (2 : ℚ) ^ (h + 4) = (N : ℚ) / (2 : ℚ) ^ (h + 1) := by
    rw [show h + 4 = (h + 1) + 3 by omega, show h + 3 = (h + 1) + 2 by omega,
      show h + 2 = (h + 1) + 1 by omega, pow_add, pow_add, pow_add]
    field_simp; ring
  linarith

theorem solution_aux :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R3_H3_R2.H1 := by
  intro h d hd
  obtain ⟨J₀, hJ₀⟩ := endpoint_bound h d 0 hd (by omega)
  obtain ⟨J₉, hJ₉⟩ := endpoint_bound h d 9 hd (by omega)
  refine ⟨max J₀ J₉, fun N hN => ?_⟩
  let Test : ℕ → ℕ → ℕ → Prop := fun N d n =>
    ∀ p : ℕ, p.Prime → 17 < p → N < p ^ d → p ∣ n.descFactorial 9 → p ∣ n.centralBinom
  let W : ℕ → ℕ → ℕ → Prop := fun N d m => 9 ≤ m ∧ Test N d m ∧ Test N d (m + 9)
  let F : ℕ → Prop := fun m => 9 ≤ m ∧ ∀ p : ℕ, p.Prime → 17 < p →
    (m.descFactorial 9).factorization p ≤ m.centralBinom.factorization p ∧
    ((m + 9).descFactorial 9).factorization p ≤ (m + 9).centralBinom.factorization p
  let Bad := (range N).filter (fun m => W N d m ∧ ¬ F m)
  let B0 := (range N).filter (fun m => 9 ≤ m ∧ Test N d (m + 0) ∧
    ∃ p : ℕ, p.Prime ∧ 17 < p ∧
      (m + 0).centralBinom.factorization p < ((m + 0).descFactorial 9).factorization p)
  let B9 := (range N).filter (fun m => 9 ≤ m ∧ Test N d (m + 9) ∧
    ∃ p : ℕ, p.Prime ∧ 17 < p ∧
      (m + 9).centralBinom.factorization p < ((m + 9).descFactorial 9).factorization p)
  have hcov : Bad ⊆ B0 ∪ B9 := by
    intro m hm
    rcases mem_filter.mp hm with ⟨hmN, ⟨hm9, ht0, ht9⟩, hnotF⟩
    have hfail : ¬ ∀ p : ℕ, p.Prime → 17 < p →
        (m.descFactorial 9).factorization p ≤ m.centralBinom.factorization p ∧
        ((m + 9).descFactorial 9).factorization p ≤ (m + 9).centralBinom.factorization p :=
      fun hall => hnotF ⟨hm9, hall⟩
    push Not at hfail
    obtain ⟨p, hp, hp17, hbad⟩ := hfail
    by_cases h0 : m.centralBinom.factorization p < (m.descFactorial 9).factorization p
    · exact mem_union_left _ (mem_filter.mpr ⟨hmN, hm9, by simpa using ht0, p, hp, hp17, by simpa using h0⟩)
    · have h9 : (m + 9).centralBinom.factorization p < ((m + 9).descFactorial 9).factorization p :=
        hbad (by omega)
      exact mem_union_right _ (mem_filter.mpr ⟨hmN, hm9, ht9, p, hp, hp17, h9⟩)
  have hcard : Bad.card ≤ B0.card + B9.card :=
    (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  have hb0 := hJ₀ N (le_trans (le_max_left _ _) hN)
  have hb9 := hJ₉ N (le_trans (le_max_right _ _) hN)
  have hQ : ((2 ^ h * Bad.card : ℕ) : ℚ) ≤ (N : ℚ) := by
    push_cast
    have hsum : (Bad.card : ℚ) ≤ (N : ℚ) / (2 : ℚ) ^ (h + 1) + (N : ℚ) / (2 : ℚ) ^ (h + 1) := by
      have hc : (Bad.card : ℚ) ≤ (B0.card : ℚ) + (B9.card : ℚ) := by exact_mod_cast hcard
      linarith
    have hmul : (2 : ℚ) ^ h * ((N : ℚ) / (2 : ℚ) ^ (h + 1) + (N : ℚ) / (2 : ℚ) ^ (h + 1)) = (N : ℚ) := by
      rw [pow_succ]; field_simp; ring
    have hle := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ h)
    linarith
  exact_mod_cast hQ

end OMA.Proof_Erdos396_Up92232_H1

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R3_H3_R2.H1 :=
  OMA.Proof_Erdos396_Up92232_H1.solution_aux
