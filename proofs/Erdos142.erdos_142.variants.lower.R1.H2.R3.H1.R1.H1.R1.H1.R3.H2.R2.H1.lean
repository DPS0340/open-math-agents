import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R3_H2_R2

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R1.H1.R3.H2.R2.H1

With `b = 2 ^ k`, `Q = b ^ 2`, and `h = m / (2 * k)`, write `x - 1 = q * Q ^ h + y` for
`x ∈ Icc 1 (2 ^ m)` where `q < 2 ^ (m % (2 * k))` and `y < Q ^ h`. The first `h` base-`Q` digits
of `x - 1` depend only on `y`. Weighting each good digit in `good ⊆ range Q` (`|good| = b`) by
`1 / 2` gives exact exponential-tilt sum `(Q * (1 - 1 / (2 * b))) ^ h ≤ Q ^ h * exp (-h / (2 * b))`,
while every `y` with `4 * b * hits y ≤ h` has weight `(1 / 2) ^ hits y ≥ exp (-h / (4 * b))`
(since `log 2 ≤ 1`). Hence at most `2 ^ m * exp (-h / (4 * b)) ≤ C * 2 ^ m * exp (-c * m)`
elements of `Icc 1 (2 ^ m)` have `4 * b * hits x ≤ h`.
-/

namespace OMA.Proof_Erdos142_Up92814_H1

open Finset Real

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have hexp : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) hexp
    _ = 1 := Real.log_exp 1

private lemma exp_tilt_base_sum (Q : ℕ) (hQ : 0 < Q) (good : Finset ℕ) (hgood_sub : good ⊆ range Q) :
    ∀ h : ℕ,
      ∑ y ∈ range (Q ^ h),
        ((1 / 2 : ℝ) ^ (((range h).filter (fun i => (y / Q ^ i) % Q ∈ good)).card)) =
        ((Q : ℝ) - (good.card : ℝ) / 2) ^ h := by
  intro h
  induction h with
  | zero => simp
  | succ h ih =>
    have hsplit : range (Q ^ (h + 1)) = (range (Q ^ h) ×ˢ range Q).image (fun p => p.1 * Q + p.2) := by
      ext y
      simp only [mem_range, mem_image, mem_product]
      constructor
      · intro hy
        refine ⟨(y / Q, y % Q), ⟨?_, Nat.mod_lt y hQ⟩, ?_⟩
        · rw [Nat.div_lt_iff_lt_mul hQ]
          simpa [pow_succ] using hy
        · rw [mul_comm, Nat.div_add_mod]
      · rintro ⟨⟨a, d⟩, ⟨ha, hd⟩, rfl⟩
        rw [pow_succ]
        nlinarith
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * Q + p.2)
        ((range (Q ^ h) ×ˢ range Q : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨a₁, d₁⟩ h₁ ⟨a₂, d₂⟩ h₂ heq
      simp only [mem_coe, mem_product, mem_range] at h₁ h₂
      dsimp only at heq
      have hd : d₁ = d₂ := by
        have h1 : (a₁ * Q + d₁) % Q = d₁ := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h₁.2]
        have h2 : (a₂ * Q + d₂) % Q = d₂ := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h₂.2]
        rw [← h1, heq, h2]
      have ha : a₁ = a₂ := by nlinarith
      exact Prod.ext ha hd
    have hcard_step : ∀ a d : ℕ, d < Q →
        ((range (h + 1)).filter (fun i => ((a * Q + d) / Q ^ i) % Q ∈ good)).card =
          ((range h).filter (fun i => (a / Q ^ i) % Q ∈ good)).card + (if d ∈ good then 1 else 0) := by
      intro a d hd
      have h0 : ((a * Q + d) / Q ^ 0) % Q = d := by
        rw [pow_zero, Nat.div_one, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
      have hsucc : ∀ i : ℕ, ((a * Q + d) / Q ^ (i + 1)) % Q = (a / Q ^ i) % Q := by
        intro i
        have hdiv : (a * Q + d) / Q = a := by
          rw [mul_comm, Nat.mul_add_div hQ, Nat.div_eq_of_lt hd, add_zero]
        rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
      let f : ℕ → ℕ := fun i => i + 1
      have himg_eq :
          (range (h + 1)).filter (fun i => ((a * Q + d) / Q ^ i) % Q ∈ good) =
            (((range h).filter (fun i => (a / Q ^ i) % Q ∈ good)).image f) ∪
              (if d ∈ good then {0} else ∅) := by
        ext i
        simp only [mem_filter, mem_range, mem_union, mem_image]
        cases i with
        | zero =>
          simp only [Nat.zero_lt_succ, true_and, h0, f, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, exists_false, false_or]
          split_ifs with hdg
          · simp [hdg]
          · simp [hdg]
        | succ j =>
          have h0ne : j + 1 ∉ (if d ∈ good then ({0} : Finset ℕ) else ∅) := by
            split_ifs <;> simp
          simp only [h0ne, or_false, hsucc, Nat.succ_lt_succ_iff, f, Nat.add_right_cancel_iff,
            exists_eq_right]
      have hdisj : Disjoint
          (((range h).filter (fun i => (a / Q ^ i) % Q ∈ good)).image f)
          (if d ∈ good then ({0} : Finset ℕ) else ∅) := by
        rw [Finset.disjoint_left]
        intro x hx
        rcases mem_image.mp hx with ⟨j, _, rfl⟩
        split_ifs <;> simp [f]
      rw [himg_eq, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => Nat.succ.inj h)]
      split_ifs <;> simp
    have hone : ∑ d ∈ range Q, (if d ∈ good then (1 / 2 : ℝ) else (1 : ℝ)) =
        (Q : ℝ) - (good.card : ℝ) / 2 := by
      have hrewrite : ∀ d ∈ range Q,
          (if d ∈ good then (1 / 2 : ℝ) else (1 : ℝ)) =
            (1 : ℝ) - (if d ∈ good then (1 / 2 : ℝ) else (0 : ℝ)) := by
        intro d _
        split_ifs <;> norm_num
      rw [Finset.sum_congr rfl hrewrite, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hgood_sub,
        Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsplit, Finset.sum_image hinj, Finset.sum_product]
    have hinner : ∀ a ∈ range (Q ^ h),
        ∑ d ∈ range Q,
          (1 / 2 : ℝ) ^ (((range (h + 1)).filter (fun i => ((a * Q + d) / Q ^ i) % Q ∈ good)).card) =
          (1 / 2 : ℝ) ^ (((range h).filter (fun i => (a / Q ^ i) % Q ∈ good)).card) *
            ((Q : ℝ) - (good.card : ℝ) / 2) := by
      intro a _
      rw [← hone, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [hcard_step a d (mem_range.mp hd), pow_add]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ih, pow_succ]

theorem solution_aux :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R3_H2_R2.H1 := by
  intro k hk
  let b : ℕ := 2 ^ k
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have hb_rpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  let C : ℝ := Real.exp ((1 : ℝ) / (4 * (b : ℝ)))
  let c : ℝ := (1 : ℝ) / (8 * (k : ℝ) * (b : ℝ))
  refine ⟨C, c, Real.exp_pos _, by dsimp [c]; positivity, fun m hm => ?_⟩
  dsimp only
  change (((Icc 1 (2 ^ m)).filter (fun x =>
    4 * b * ((range (m / (2 * k))).filter (fun i => (x - 1) / (b ^ 2) ^ i % (b ^ 2) ∈
      (range b).image (fun u => (b - 1) * (u + 1)))).card ≤ m / (2 * k))).card : ℝ) ≤
    C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ))
  let h : ℕ := m / (2 * k)
  let r : ℕ := m % (2 * k)
  let Q : ℕ := b ^ 2
  let good : Finset ℕ := (range b).image (fun u => (b - 1) * (u + 1))
  let hits0 : ℕ → ℕ := fun n => ((range h).filter (fun i => (n / Q ^ i) % Q ∈ good)).card
  have hQ_pos : 0 < Q := by dsimp [Q]; positivity
  have hgood_card : good.card = b := by
    have hinj : Function.Injective (fun u : ℕ => (b - 1) * (u + 1)) := by
      intro u₁ u₂ heq
      have hbm : 0 < b - 1 := by
        have : 2 ≤ b := by
          dsimp [b]
          exact Nat.le_self_pow (by omega : k ≠ 0) 2
        omega
      have := Nat.eq_of_mul_eq_mul_left hbm heq
      omega
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hgood_sub : good ⊆ range Q := by
    intro z hz
    rcases mem_image.mp hz with ⟨u, hu, rfl⟩
    have hu' : u < b := mem_range.mp hu
    refine mem_range.mpr ?_
    dsimp [Q]
    have h1 : (b - 1) * (u + 1) ≤ (b - 1) * b := Nat.mul_le_mul_left _ (by omega)
    have h2 : (b - 1) * b < b * b := Nat.mul_lt_mul_of_pos_right (by omega) hb_pos
    nlinarith
  have h2m_eq : 2 ^ m = 2 ^ r * Q ^ h := by
    have hdiv : 2 * k * h + r = m := Nat.div_add_mod m (2 * k)
    have hQh : Q ^ h = 2 ^ (2 * k * h) := by
      dsimp [Q, b]
      simp only [← pow_mul]
      congr 1
      ring
    rw [hQh, ← pow_add, add_comm, hdiv]
  let S_Icc := (Icc 1 (2 ^ m)).filter (fun x => 4 * b * hits0 (x - 1) ≤ h)
  let S_rng := (range (2 ^ m)).filter (fun n => 4 * b * hits0 n ≤ h)
  let F := (range (Q ^ h)).filter (fun y => 4 * b * hits0 y ≤ h)
  have hS_eq : S_Icc.card = S_rng.card := by
    have himg : S_Icc.image (fun x => x - 1) = S_rng := by
      ext n
      simp only [S_Icc, S_rng, mem_image, mem_filter, mem_Icc, mem_range]
      constructor
      · rintro ⟨x, ⟨⟨hx1, hxm⟩, hhit⟩, rfl⟩
        exact ⟨by omega, hhit⟩
      · rintro ⟨hn, hhit⟩
        refine ⟨n + 1, ⟨⟨by omega, by omega⟩, ?_⟩, Nat.add_sub_cancel n 1⟩
        simpa [Nat.add_sub_cancel] using hhit
    have hinj : Set.InjOn (fun x => x - 1) (S_Icc : Set ℕ) := by
      intro x₁ hx₁ x₂ hx₂ heq
      have h1 : 1 ≤ x₁ := (mem_Icc.mp (mem_filter.mp hx₁).1).1
      have h2 : 1 ≤ x₂ := (mem_Icc.mp (mem_filter.mp hx₂).1).1
      dsimp only at heq
      omega
    rw [← himg, Finset.card_image_of_injOn hinj]
  have hS_rng_le : S_rng.card ≤ 2 ^ r * F.card := by
    have hsub : S_rng ⊆ (range (2 ^ r) ×ˢ F).image (fun p => p.1 * Q ^ h + p.2) := by
      intro n hn
      rcases mem_filter.mp hn with ⟨hn_rng, hhit⟩
      have hn_lt : n < 2 ^ r * Q ^ h := h2m_eq ▸ mem_range.mp hn_rng
      have hQh_pos : 0 < Q ^ h := pow_pos hQ_pos h
      let q := n / Q ^ h
      let y := n % Q ^ h
      have hq_lt : q < 2 ^ r := (Nat.div_lt_iff_lt_mul hQh_pos).mpr hn_lt
      have hy_lt : y < Q ^ h := Nat.mod_lt n hQh_pos
      have hn_eq : q * Q ^ h + y = n := by rw [mul_comm]; exact Nat.div_add_mod n (Q ^ h)
      have hhits_eq : hits0 y = hits0 n := by
        dsimp only [hits0]
        congr 1
        refine Finset.filter_congr fun i hi => ?_
        have hi_lt : i < h := mem_range.mp hi
        have hpow_split : Q ^ h = Q ^ i * (Q * Q ^ (h - 1 - i)) := by
          rw [← pow_succ', ← pow_add]
          congr 1
          omega
        have hmod_eq : (n / Q ^ i) % Q = (y / Q ^ i) % Q := by
          rw [← hn_eq, hpow_split, show q * (Q ^ i * (Q * Q ^ (h - 1 - i))) + y =
              y + Q ^ i * (q * Q ^ (h - 1 - i) * Q) by ring,
            Nat.add_mul_div_left _ _ (pow_pos hQ_pos i),
            Nat.add_mul_mod_self_right]
        rw [hmod_eq]
      refine mem_image.mpr ⟨(q, y), mem_product.mpr ⟨mem_range.mpr hq_lt,
        mem_filter.mpr ⟨mem_range.mpr hy_lt, hhits_eq.symm ▸ hhit⟩⟩, hn_eq⟩
    calc S_rng.card
        ≤ ((range (2 ^ r) ×ˢ F).image (fun p => p.1 * Q ^ h + p.2)).card := Finset.card_le_card hsub
      _ ≤ (range (2 ^ r) ×ˢ F).card := Finset.card_image_le
      _ = 2 ^ r * F.card := by rw [Finset.card_product, Finset.card_range]
  have hF_bound : (F.card : ℝ) ≤ (Q : ℝ) ^ h * Real.exp (-(h : ℝ) / (4 * (b : ℝ))) := by
    have hlow : (F.card : ℝ) * Real.exp (-(h : ℝ) / (4 * (b : ℝ))) ≤
        ∑ y ∈ F, (1 / 2 : ℝ) ^ (hits0 y) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun y hy => ?_
      have hhy : 4 * b * hits0 y ≤ h := (mem_filter.mp hy).2
      have hhyR : (hits0 y : ℝ) ≤ (h : ℝ) / (4 * (b : ℝ)) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (b : ℝ))]
        have : (4 * b * hits0 y : ℝ) ≤ (h : ℝ) := by exact_mod_cast hhy
        linarith
      have hlog : Real.log 2 * (hits0 y : ℝ) ≤ (h : ℝ) / (4 * (b : ℝ)) := by
        calc Real.log 2 * (hits0 y : ℝ) ≤ 1 * (hits0 y : ℝ) :=
              mul_le_mul_of_nonneg_right log_two_le_one (Nat.cast_nonneg _)
          _ = (hits0 y : ℝ) := one_mul _
          _ ≤ (h : ℝ) / (4 * (b : ℝ)) := hhyR
      have hpow_exp : (1 / 2 : ℝ) ^ (hits0 y) = Real.exp (-(Real.log 2 * (hits0 y : ℝ))) := by
        rw [show -(Real.log 2 * (hits0 y : ℝ)) = ((hits0 y : ℕ) : ℝ) * (-Real.log 2) by ring,
          Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
      rw [hpow_exp]
      exact Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
    have hsum_le : ∑ y ∈ F, (1 / 2 : ℝ) ^ (hits0 y) ≤
        ((Q : ℝ) - (b : ℝ) / 2) ^ h := by
      calc ∑ y ∈ F, (1 / 2 : ℝ) ^ (hits0 y)
          ≤ ∑ y ∈ range (Q ^ h), (1 / 2 : ℝ) ^ (hits0 y) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity)
        _ = ((Q : ℝ) - (good.card : ℝ) / 2) ^ h := exp_tilt_base_sum Q hQ_pos good hgood_sub h
        _ = ((Q : ℝ) - (b : ℝ) / 2) ^ h := by rw [hgood_card]
    have hbase_le : (Q : ℝ) - (b : ℝ) / 2 ≤ (Q : ℝ) * Real.exp (-((1 : ℝ) / (2 * (b : ℝ)))) := by
      have hQ_eq : (Q : ℝ) = (b : ℝ) ^ 2 := by dsimp [Q]; push_cast; rfl
      have hfactor : (Q : ℝ) - (b : ℝ) / 2 = (Q : ℝ) * (1 - (1 : ℝ) / (2 * (b : ℝ))) := by
        rw [hQ_eq]
        field_simp
      rw [hfactor]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg Q)
      have hexp := Real.add_one_le_exp (-((1 : ℝ) / (2 * (b : ℝ))))
      linarith
    have hnn_base : (0 : ℝ) ≤ (Q : ℝ) - (b : ℝ) / 2 := by
      have hQ_eq : (Q : ℝ) = (b : ℝ) ^ 2 := by dsimp [Q]; push_cast; rfl
      have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_pos
      nlinarith
    have hupper : ((Q : ℝ) - (b : ℝ) / 2) ^ h ≤ (Q : ℝ) ^ h * Real.exp (-(h : ℝ) / (2 * (b : ℝ))) := by
      calc ((Q : ℝ) - (b : ℝ) / 2) ^ h
          ≤ ((Q : ℝ) * Real.exp (-((1 : ℝ) / (2 * (b : ℝ))))) ^ h :=
            pow_le_pow_left₀ hnn_base hbase_le h
        _ = (Q : ℝ) ^ h * (Real.exp (-((1 : ℝ) / (2 * (b : ℝ))))) ^ h := mul_pow _ _ h
        _ = (Q : ℝ) ^ h * Real.exp (-(h : ℝ) / (2 * (b : ℝ))) := by
            rw [← Real.exp_nat_mul]
            congr 2
            ring
    have hcomb : (F.card : ℝ) * Real.exp (-(h : ℝ) / (4 * (b : ℝ))) ≤
        (Q : ℝ) ^ h * Real.exp (-(h : ℝ) / (2 * (b : ℝ))) :=
      (hlow.trans hsum_le).trans hupper
    have hpos_e : (0 : ℝ) < Real.exp ((h : ℝ) / (4 * (b : ℝ))) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right hcomb hpos_e.le
    have hL : (F.card : ℝ) * Real.exp (-(h : ℝ) / (4 * (b : ℝ))) * Real.exp ((h : ℝ) / (4 * (b : ℝ))) =
        (F.card : ℝ) := by
      rw [mul_assoc, ← Real.exp_add]
      have : -(h : ℝ) / (4 * (b : ℝ)) + (h : ℝ) / (4 * (b : ℝ)) = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    have hR : (Q : ℝ) ^ h * Real.exp (-(h : ℝ) / (2 * (b : ℝ))) * Real.exp ((h : ℝ) / (4 * (b : ℝ))) =
        (Q : ℝ) ^ h * Real.exp (-(h : ℝ) / (4 * (b : ℝ))) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    linarith
  have hexp_cmp : Real.exp (-(h : ℝ) / (4 * (b : ℝ))) ≤ C * Real.exp (-c * (m : ℝ)) := by
    dsimp only [C, c]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hm_le : m ≤ 2 * k * h + 2 * k := by
      have hdiv := Nat.div_add_mod m (2 * k)
      have hmod := Nat.mod_lt m (show 0 < 2 * k by omega)
      dsimp [h]
      omega
    have hm_leR : (m : ℝ) ≤ 2 * (k : ℝ) * (h : ℝ) + 2 * (k : ℝ) := by exact_mod_cast hm_le
    have hden : (0 : ℝ) < 8 * (k : ℝ) * (b : ℝ) := by positivity
    rw [show -(h : ℝ) / (4 * (b : ℝ)) = (-2 * (k : ℝ) * (h : ℝ)) / (8 * (k : ℝ) * (b : ℝ)) by
          field_simp; ring,
        show 1 / (4 * (b : ℝ)) + -(1 / (8 * (k : ℝ) * (b : ℝ))) * (m : ℝ) =
          (2 * (k : ℝ) - (m : ℝ)) / (8 * (k : ℝ) * (b : ℝ)) by field_simp; ring]
    exact div_le_div_of_nonneg_right (by linarith) hden.le
  have h2mR : ((2 : ℝ) ^ r) * ((Q : ℝ) ^ h) = (2 : ℝ) ^ m := by
    have : ((2 ^ r * Q ^ h : ℕ) : ℝ) = ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast h2m_eq.symm
    simpa [Nat.cast_mul, Nat.cast_pow] using this
  calc (S_Icc.card : ℝ)
      = (S_rng.card : ℝ) := by exact_mod_cast hS_eq
    _ ≤ ((2 ^ r * F.card : ℕ) : ℝ) := by exact_mod_cast hS_rng_le
    _ = (2 : ℝ) ^ r * (F.card : ℝ) := by push_cast; rfl
    _ ≤ (2 : ℝ) ^ r * ((Q : ℝ) ^ h * Real.exp (-(h : ℝ) / (4 * (b : ℝ)))) :=
        mul_le_mul_of_nonneg_left hF_bound (by positivity)
    _ = (2 : ℝ) ^ m * Real.exp (-(h : ℝ) / (4 * (b : ℝ))) := by rw [← mul_assoc, h2mR]
    _ ≤ (2 : ℝ) ^ m * (C * Real.exp (-c * (m : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp_cmp (by positivity)
    _ = C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ)) := by ring

end OMA.Proof_Erdos142_Up92814_H1

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R3_H2_R2.H1 :=
  OMA.Proof_Erdos142_Up92814_H1.solution_aux
