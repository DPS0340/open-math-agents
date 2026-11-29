import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R3_H3_R1
import Mathlib

namespace OMA.Abund47157

private def C : ℕ := 47157455886703

private def Cset : Finset ℕ := {29, 43, 47, 61, 127, 283, 367}

private theorem C_eq_prod : ∏ q ∈ Cset, q = C := by decide

private theorem Cset_spec : ∀ q ∈ Cset, q.Prime ∧ q ≠ 2 ∧ q < 4096 := by
  intro q hq
  simp only [Cset, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem Cset_card : Cset.card = 7 := by decide

private theorem factor_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (q : ℕ) (hq : q.Prime) :
    (∏ p ∈ S, p).factorization q = if q ∈ S then 1 else 0 := by
  classical
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    have ha : a.Prime := hS a (Finset.mem_cons_self a s)
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hS p (Finset.mem_cons_of_mem hp)
    have hprod_ne : (∏ p ∈ s, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hs p hp).ne_zero)
    rw [Finset.prod_cons, Nat.factorization_mul ha.ne_zero hprod_ne, Finsupp.add_apply, ih hs]
    by_cases hqa : q = a
    · subst hqa
      rw [Nat.Prime.factorization_self hq, if_neg has, if_pos (Finset.mem_cons_self q s), add_zero]
    · have hz : a.factorization q = 0 := by
        rw [Nat.Prime.factorization ha, Finsupp.single_apply, if_neg (Ne.symm hqa)]
      rw [hz, zero_add]
      simp [hqa]

private theorem geom_sum_le : ∀ n : ℕ,
    ∑ i ∈ Finset.Ico 13 (13 + n), ((1 : ℝ) / (2 : ℝ) ^ i) ≤ 1 / 4096 := by
  intro n
  have hexact : ∀ m : ℕ,
      ∑ i ∈ Finset.Ico 13 (13 + m), ((1 : ℝ) / (2 : ℝ) ^ i) =
        1 / 4096 - 1 / (2 : ℝ) ^ (12 + m) := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [show 13 + (m + 1) = (13 + m) + 1 by omega, Finset.sum_Ico_succ_top (by omega), ih]
      have h1 : (2 : ℝ) ^ (12 + (m + 1)) = 2 * (2 : ℝ) ^ (12 + m) := by
        rw [show 12 + (m + 1) = (12 + m) + 1 by omega, pow_succ]; ring
      have h2 : (2 : ℝ) ^ (13 + m) = 2 * (2 : ℝ) ^ (12 + m) := by
        rw [show 13 + m = (12 + m) + 1 by omega, pow_succ]; ring
      have hp : (2 : ℝ) ^ (12 + m) ≠ 0 := by positivity
      rw [h1, h2]
      field_simp [hp]
      ring
  rw [hexact n]
  have hpos : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (12 + n) := by positivity
  linarith

private theorem sum_inv_le (b : ℕ) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ 4096 ≤ p ∧ p % 3 = 1)
    (hdvd : (∏ p ∈ T, (p + 1)) ∣ 2 ^ b * C * (∏ p ∈ T, p)) :
    ∑ p ∈ T, ((p : ℝ)⁻¹) ≤ 1 / 220 := by
  classical
  have hT_prime : ∀ p ∈ T, p.Prime := fun p hp => (hT p hp).1
  have hT_prod_ne : (∏ p ∈ T, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hT_prime p hp).ne_zero)
  have hC_ne : C ≠ 0 := by decide
  have hrhs_ne : 2 ^ b * C * (∏ p ∈ T, p) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero b (by decide)) hC_ne) hT_prod_ne
  have hC_fac : ∀ q : ℕ, q.Prime → C.factorization q = if q ∈ Cset then 1 else 0 := by
    intro q hq
    rw [← C_eq_prod]
    exact factor_prod_primes Cset (fun r hr => (Cset_spec r hr).1) q hq
  have hrhs_fac : ∀ q : ℕ, q.Prime → q ≠ 2 →
      (2 ^ b * C * (∏ p ∈ T, p)).factorization q ≤ 1 := by
    intro q hq hq2
    rw [Nat.factorization_mul (mul_ne_zero (pow_ne_zero b (by decide)) hC_ne) hT_prod_ne,
        Nat.factorization_mul (pow_ne_zero b (by decide)) hC_ne,
        Finsupp.add_apply, Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply, if_neg (Ne.symm hq2), mul_zero, zero_add,
        hC_fac q hq, factor_prod_primes T hT_prime q hq]
    by_cases h1 : q ∈ Cset
    · have h2 : q ∉ T := by
        intro hm
        have := (Cset_spec q h1).2.2
        have := (hT q hm).2.1
        omega
      simp [h1, h2]
    · by_cases h2 : q ∈ T <;> simp [h1, h2]
  have huniq : ∀ q : ℕ, q.Prime → q ≠ 2 → ∀ p₁ ∈ T, ∀ p₂ ∈ T, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂ := by
    intro q hq hq2 p₁ hp₁ p₂ hp₂ hd1 hd2
    by_contra hne
    have hsub : ({p₁, p₂} : Finset ℕ) ⊆ T := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hprod2 : (p₁ + 1) * (p₂ + 1) ∣ ∏ p ∈ T, (p + 1) := by
      have h1 := Finset.prod_dvd_prod_of_subset ({p₁, p₂} : Finset ℕ) T (fun p => p + 1) hsub
      rwa [Finset.prod_pair hne] at h1
    have hq2_dvd : q ^ 2 ∣ 2 ^ b * C * (∏ p ∈ T, p) := by
      have hsq : q ^ 2 ∣ (p₁ + 1) * (p₂ + 1) := by rw [sq]; exact mul_dvd_mul hd1 hd2
      exact hsq.trans (hprod2.trans hdvd)
    have h2le := (hq.pow_dvd_iff_le_factorization hrhs_ne).mp hq2_dvd
    have hle1 := hrhs_fac q hq hq2
    omega
  let S0 := T.filter (fun p => ordCompl[2] (p + 1) = 1)
  let SC := T.filter (fun p => ∃ q ∈ Cset, q ∣ p + 1)
  let ST := T.filter (fun p => ordCompl[2] (p + 1) ≠ 1 ∧ ¬ ∃ q ∈ Cset, q ∣ p + 1)
  have hcov : T ⊆ S0 ∪ SC ∪ ST := by
    intro p hp
    simp only [Finset.mem_union, Finset.mem_filter, S0, SC, ST]
    by_cases h1 : ordCompl[2] (p + 1) = 1
    · left; left; exact ⟨hp, h1⟩
    · by_cases h2 : ∃ q ∈ Cset, q ∣ p + 1
      · left; right; exact ⟨hp, h2⟩
      · right; exact ⟨hp, h1, h2⟩
  have hsum_split : ∑ p ∈ T, (p : ℝ)⁻¹ ≤
      (∑ p ∈ S0, (p : ℝ)⁻¹) + (∑ p ∈ SC, (p : ℝ)⁻¹) + (∑ p ∈ ST, (p : ℝ)⁻¹) := by
    have h1 : ∑ p ∈ T, (p : ℝ)⁻¹ ≤ ∑ p ∈ S0 ∪ SC ∪ ST, (p : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
    have h2 := Finset.sum_union_inter (s₁ := S0 ∪ SC) (s₂ := ST) (f := fun p : ℕ => (p : ℝ)⁻¹)
    have h2i : (0 : ℝ) ≤ ∑ p ∈ (S0 ∪ SC) ∩ ST, (p : ℝ)⁻¹ := Finset.sum_nonneg (fun _ _ => by positivity)
    have h3 := Finset.sum_union_inter (s₁ := S0) (s₂ := SC) (f := fun p : ℕ => (p : ℝ)⁻¹)
    have h3i : (0 : ℝ) ≤ ∑ p ∈ S0 ∩ SC, (p : ℝ)⁻¹ := Finset.sum_nonneg (fun _ _ => by positivity)
    linarith
  -- 1. Bound S0
  have hS0 : ∑ p ∈ S0, (p : ℝ)⁻¹ ≤ 1 / 2048 := by
    let k : ℕ → ℕ := fun p => (p + 1).factorization 2
    have hpow_eq : ∀ p ∈ S0, p + 1 = 2 ^ k p := by
      intro p hp
      have hc := (Finset.mem_filter.mp hp).2
      have hself := Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
      rw [hc, mul_one] at hself
      exact hself.symm
    have hk_ge : ∀ p ∈ S0, 13 ≤ k p := by
      intro p hp
      have hge := (hT p (Finset.mem_filter.mp hp).1).2.1
      have hpe := hpow_eq p hp
      by_contra hlt
      have hle12 : k p ≤ 12 := by omega
      have h2le : 2 ^ k p ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) hle12
      omega
    have hk_inj : Set.InjOn k (S0 : Set ℕ) := by
      intro a ha b hb hab
      have h1 := hpow_eq a ha
      have h2 := hpow_eq b hb
      rw [hab] at h1
      omega
    have hterm : ∀ p ∈ S0, (p : ℝ)⁻¹ ≤ 2 * ((1 : ℝ) / (2 : ℝ) ^ (k p)) := by
      intro p hp
      have hpe := hpow_eq p hp
      have hge := (hT p (Finset.mem_filter.mp hp).1).2.1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
      have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (k p) := by positivity
      have hnat : 2 ^ k p ≤ 2 * p := by omega
      have hreal : (2 : ℝ) ^ (k p) ≤ 2 * (p : ℝ) := by exact_mod_cast hnat
      rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ hp_pos h2_pos]
      linarith
    let M := (S0.image k).sup id
    have hsub : S0.image k ⊆ Finset.Ico 13 (13 + (M + 1)) := by
      intro j hj
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
      have h1 := hk_ge p hp
      have h2 : k p ≤ M := Finset.le_sup (f := id) hj
      exact Finset.mem_Ico.mpr ⟨h1, by omega⟩
    calc ∑ p ∈ S0, (p : ℝ)⁻¹
        ≤ ∑ p ∈ S0, 2 * ((1 : ℝ) / (2 : ℝ) ^ (k p)) := Finset.sum_le_sum hterm
      _ = 2 * ∑ p ∈ S0, ((1 : ℝ) / (2 : ℝ) ^ (k p)) := (Finset.mul_sum _ _ _).symm
      _ = 2 * ∑ j ∈ S0.image k, ((1 : ℝ) / (2 : ℝ) ^ j) := by
            rw [Finset.sum_image (fun a ha b hb hab => hk_inj ha hb hab)]
      _ ≤ 2 * ∑ j ∈ Finset.Ico 13 (13 + (M + 1)), ((1 : ℝ) / (2 : ℝ) ^ j) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 2 * (1 / 4096) := mul_le_mul_of_nonneg_left (geom_sum_le (M + 1)) (by norm_num)
      _ = 1 / 2048 := by norm_num
  -- 2. Bound SC
  have hSC : ∑ p ∈ SC, (p : ℝ)⁻¹ ≤ 7 / 4096 := by
    have hcard : SC.card ≤ 7 := by
      let qf : ℕ → ℕ := fun p => if h : ∃ q ∈ Cset, q ∣ p + 1 then Classical.choose h else 0
      have hmaps : Set.MapsTo qf (SC : Set ℕ) (Cset : Set ℕ) := by
        intro p hp
        have hex := (Finset.mem_filter.mp hp).2
        simp only [qf, dif_pos hex]
        exact (Classical.choose_spec hex).1
      have hinj : Set.InjOn qf (SC : Set ℕ) := by
        intro a ha b hb hab
        have h1 := (Finset.mem_filter.mp ha).2
        have h2 := (Finset.mem_filter.mp hb).2
        simp only [qf, dif_pos h1, dif_pos h2] at hab
        set q := Classical.choose h1
        have hqC : q ∈ Cset := (Classical.choose_spec h1).1
        have hqa : q ∣ a + 1 := (Classical.choose_spec h1).2
        have hqb : q ∣ b + 1 := hab ▸ (Classical.choose_spec h2).2
        have hqspec := Cset_spec q hqC
        exact huniq q hqspec.1 hqspec.2.1 a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hqa hqb
      have hle := Finset.card_le_card_of_injOn qf hmaps hinj
      have hc7 := Cset_card
      omega
    calc ∑ p ∈ SC, (p : ℝ)⁻¹
        ≤ ∑ _p ∈ SC, ((4096 : ℝ)⁻¹) := Finset.sum_le_sum (fun p hp => by
            have hge := (hT p (Finset.mem_filter.mp hp).1).2.1
            have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
            rw [inv_le_inv₀ hp_pos (by norm_num)]
            exact_mod_cast hge)
      _ = (SC.card : ℝ) * (4096 : ℝ)⁻¹ := by simp
      _ ≤ 7 * (4096 : ℝ)⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast hcard
      _ = 7 / 4096 := by ring
  -- 3. Bound ST
  have hST : ∑ p ∈ ST, (p : ℝ)⁻¹ ≤ (51 / 100 : ℝ) * ∑ q ∈ T, (q : ℝ)⁻¹ := by
    let qf : ℕ → ℕ := fun p => (ordCompl[2] (p + 1)).minFac
    have hqf_spec : ∀ p ∈ ST, qf p ∈ T ∧ qf p ∣ p + 1 ∧ 2 * qf p ≤ p + 1 := by
      intro p hp
      obtain ⟨hpT, hord_ne, hnotC⟩ := Finset.mem_filter.mp hp
      have hp_spec := hT p hpT
      have hord_ne0 : ordCompl[2] (p + 1) ≠ 0 := by
        have := Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
        intro hz; rw [hz, mul_zero] at this; omega
      have hqP : (qf p).Prime := Nat.minFac_prime hord_ne
      have hq_dvd_ord : qf p ∣ ordCompl[2] (p + 1) := Nat.minFac_dvd _
      have hq2 : qf p ≠ 2 := by
        intro heq
        have h2d : 2 ∣ ordCompl[2] (p + 1) := heq ▸ hq_dvd_ord
        exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : p + 1 ≠ 0) h2d
      have hq_dvd_p1 : qf p ∣ p + 1 := hq_dvd_ord.trans (Nat.ordCompl_dvd (p + 1) 2)
      have hq_dvd_rhs : qf p ∣ 2 ^ b * C * (∏ r ∈ T, r) :=
        hq_dvd_p1.trans ((Finset.dvd_prod_of_mem (fun r => r + 1) hpT).trans hdvd)
      have hq_not_C : ¬ qf p ∣ C := by
        intro hqC
        rw [← C_eq_prod] at hqC
        obtain ⟨r, hrC, hqr⟩ := (Prime.dvd_finsetProd_iff hqP.prime _).mp hqC
        have heq : qf p = r := (Nat.prime_dvd_prime_iff_eq hqP (Cset_spec r hrC).1).mp hqr
        exact hnotC ⟨r, hrC, heq ▸ hq_dvd_p1⟩
      have hq_not_2b : ¬ qf p ∣ 2 ^ b := by
        intro h2b
        exact hq2 ((Nat.prime_dvd_prime_iff_eq hqP Nat.prime_two).mp (hqP.dvd_of_dvd_pow h2b))
      have hq_dvd_prodT : qf p ∣ ∏ r ∈ T, r := by
        rcases hqP.dvd_mul.mp hq_dvd_rhs with hleft | hright
        · rcases hqP.dvd_mul.mp hleft with h1 | h2
          · exact absurd h1 hq_not_2b
          · exact absurd h2 hq_not_C
        · exact hright
      obtain ⟨r, hrT, hqr⟩ := (Prime.dvd_finsetProd_iff hqP.prime _).mp hq_dvd_prodT
      have hq_eq : qf p = r := (Nat.prime_dvd_prime_iff_eq hqP (hT_prime r hrT)).mp hqr
      have hqT : qf p ∈ T := hq_eq ▸ hrT
      have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp_spec.1.odd_of_ne_two (by omega))
      have h2_dvd : 2 ∣ p + 1 := by omega
      have h2q_dvd : 2 * qf p ∣ p + 1 :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hqP).mp h).symm)).mul_dvd_of_dvd_of_dvd h2_dvd hq_dvd_p1
      have h2q_le : 2 * qf p ≤ p + 1 := Nat.le_of_dvd (by omega) h2q_dvd
      exact ⟨hqT, hq_dvd_p1, h2q_le⟩
    have hqf_inj : Set.InjOn qf (ST : Set ℕ) := by
      intro a ha b hb hab
      have hsa := hqf_spec a ha
      have hsb := hqf_spec b hb
      have hqP := hT_prime (qf a) hsa.1
      have hq2 : qf a ≠ 2 := by have := (hT (qf a) hsa.1).2.1; omega
      exact huniq (qf a) hqP hq2 a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hsa.2.1 (hab ▸ hsb.2.1)
    have hterm : ∀ p ∈ ST, (p : ℝ)⁻¹ ≤ (51 / 100 : ℝ) * (qf p : ℝ)⁻¹ := by
      intro p hp
      have hs := hqf_spec p hp
      have hq_ge := (hT (qf p) hs.1).2.1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by have := (hT p (Finset.mem_filter.mp hp).1).2.1; positivity
      have hq_pos : (0 : ℝ) < (qf p : ℝ) := by positivity
      have hnat : 100 * qf p ≤ 51 * p := by omega
      have hreal : 100 * (qf p : ℝ) ≤ 51 * (p : ℝ) := by exact_mod_cast hnat
      rw [inv_eq_one_div, inv_eq_one_div, ← mul_div_mul_comm, mul_one, div_le_div_iff₀ hp_pos (by positivity)]
      linarith
    have hsub : ST.image qf ⊆ T := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact (hqf_spec p hp).1
    calc ∑ p ∈ ST, (p : ℝ)⁻¹
        ≤ ∑ p ∈ ST, (51 / 100 : ℝ) * (qf p : ℝ)⁻¹ := Finset.sum_le_sum hterm
      _ = (51 / 100 : ℝ) * ∑ p ∈ ST, (qf p : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ = (51 / 100 : ℝ) * ∑ q ∈ ST.image qf, (q : ℝ)⁻¹ := by
            rw [Finset.sum_image (fun a ha b hb hab => hqf_inj ha hb hab)]
      _ ≤ (51 / 100 : ℝ) * ∑ q ∈ T, (q : ℝ)⁻¹ := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  linarith

theorem main_bound (b : ℕ) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ 4096 ≤ p ∧ p % 3 = 1)
    (hdvd : (∏ p ∈ T, (p + 1)) ∣ 2 ^ b * 47157455886703 * (∏ p ∈ T, p)) :
    1000 * (∏ p ∈ T, (p + 1)) < 1005 * (∏ p ∈ T, p) := by
  have hsum := sum_inv_le b T hT hdvd
  have hprod_pos : (0 : ℝ) < ∏ p ∈ T, (p : ℝ) :=
    Finset.prod_pos (fun p hp => by have := (hT p hp).2.1; positivity)
  have hratio : (∏ p ∈ T, ((p + 1 : ℕ) : ℝ)) / (∏ p ∈ T, (p : ℝ)) ≤ Real.exp (1 / 220) := by
    rw [← Finset.prod_div_distrib]
    calc ∏ p ∈ T, ((p + 1 : ℕ) : ℝ) / (p : ℝ)
        ≤ ∏ p ∈ T, Real.exp ((p : ℝ)⁻¹) := by
          refine Finset.prod_le_prod (fun p hp => by positivity) (fun p hp => ?_)
          have hp_pos : (0 : ℝ) < (p : ℝ) := by have := (hT p hp).2.1; positivity
          have heq : ((p + 1 : ℕ) : ℝ) / (p : ℝ) = (p : ℝ)⁻¹ + 1 := by
            push_cast; field_simp [hp_pos.ne']; ring
          rw [heq]
          exact Real.add_one_le_exp ((p : ℝ)⁻¹)
      _ = Real.exp (∑ p ∈ T, (p : ℝ)⁻¹) := (Real.exp_sum T _).symm
      _ ≤ Real.exp (1 / 220) := Real.exp_le_exp.mpr hsum
  have hexp_lt : Real.exp (1 / 220 : ℝ) < 1005 / 1000 := by
    have hneg : (219 / 220 : ℝ) ≤ Real.exp (-(1 / 220 : ℝ)) := by
      have h := Real.add_one_le_exp (-(1 / 220 : ℝ))
      linarith
    rw [Real.exp_neg] at hneg
    have hinv : Real.exp (1 / 220 : ℝ) ≤ 220 / 219 := by
      have h1 := (inv_le_inv₀ (inv_pos.mpr (Real.exp_pos (1 / 220 : ℝ))) (by norm_num : (0 : ℝ) < 219 / 220)).mpr hneg
      simp only [inv_inv] at h1
      linarith
    linarith
  have hlt_real : (1000 : ℝ) * (∏ p ∈ T, ((p + 1 : ℕ) : ℝ)) < (1005 : ℝ) * (∏ p ∈ T, (p : ℝ)) := by
    have h1 : (∏ p ∈ T, ((p + 1 : ℕ) : ℝ)) / (∏ p ∈ T, (p : ℝ)) < 1005 / 1000 :=
      lt_of_le_of_lt hratio hexp_lt
    rw [div_lt_iff₀ hprod_pos] at h1
    linarith
  have hcast : ((1000 * ∏ p ∈ T, (p + 1) : ℕ) : ℝ) < ((1005 * ∏ p ∈ T, p : ℕ) : ℝ) := by
    simpa [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one] using hlt_real
  exact_mod_cast hcast

end OMA.Abund47157

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R3_H3_R1.H1 := OMA.Abund47157.main_bound
