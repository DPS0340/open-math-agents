import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3_H2_R2

/-!
# Proof of Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R1.H2.R3.H2.R2.H1

Large prime-square sieve across shifted progressions `M * (t + 1) - d` (`1 ≤ d ≤ L`):
1. Any prime `p > B` with `p ^ 2 ∣ M * (t + 1) - d` (`t < T`, `1 ≤ d ≤ L < M`) satisfies
   `p ^ 2 ≤ M * T`, hence `p = B + j + 1` for some `j ∈ P`.
2. Since `p > B`, `¬ p ∣ M`, so `Nat.Coprime (p ^ 2) M`. Thus solutions `t < T` to
   `p ^ 2 ∣ M * (t + 1) - d` are pairwise spaced by multiples of `p ^ 2`, giving at most
   `T / p ^ 2 + 1` solutions.
3. Telescoping `∑_{k=B+1}^S 1 / k^2 ≤ ∑ (1/(k-1) - 1/k) ≤ 1/B` in `ℚ` yields
   `∑_{j ∈ P} (T / (B + j + 1) ^ 2) ≤ T / B`, so summing over `1 ≤ d ≤ L` bounds `bad.card`
   by `L * (T / B + P.card)`.
-/

namespace OMA.Proof_Erdos396_Up89353_H1

open Finset
open scoped BigOperators

private lemma coprime_ap_count_le {M T d q : ℕ} (hd : d ≤ M) (hq : 0 < q) (hcop : Nat.Coprime q M) :
    ((Finset.range T).filter (fun t => q ∣ M * (t + 1) - d)).card ≤ T / q + 1 := by
  have hinj : Set.InjOn (fun t => t / q)
      (((Finset.range T).filter (fun t => q ∣ M * (t + 1) - d)) : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hd1 : q ∣ M * (t₁ + 1) - d := (Finset.mem_filter.mp ht₁).2
    have hd2 : q ∣ M * (t₂ + 1) - d := (Finset.mem_filter.mp ht₂).2
    have hdiff : ∀ a b : ℕ, a ≤ b → q ∣ M * (a + 1) - d → q ∣ M * (b + 1) - d → q ∣ b - a := by
      intro a b hab ha hb
      have hMa : d ≤ M * (a + 1) := hd.trans (Nat.le_mul_of_pos_right M (Nat.succ_pos a))
      have hsum : (M * (a + 1) - d) + M * (b - a) = M * (b + 1) - d := by
        have hmul : M * (a + 1) + M * (b - a) = M * (b + 1) := by
          rw [← Nat.mul_add]; congr 1; omega
        omega
      have hMd : q ∣ M * (b - a) := (Nat.dvd_add_right ha).mp (hsum.symm ▸ hb)
      exact hcop.dvd_of_dvd_mul_left hMd
    have hmod : ∀ a b : ℕ, a ≤ b → a / q = b / q → q ∣ b - a → a = b := by
      intro a b hab hqeq hdvd
      have ha_eq := Nat.div_add_mod a q
      have hb_eq := Nat.div_add_mod b q
      have ha_lt := Nat.mod_lt a hq
      have hb_lt := Nat.mod_lt b hq
      rw [hqeq] at ha_eq
      have hsub_lt : b - a < q := by omega
      obtain ⟨k, hk⟩ := hdvd
      cases k with
      | zero => omega
      | succ k' =>
        have : q ≤ q * (k' + 1) := Nat.le_mul_of_pos_right q (Nat.succ_pos k')
        omega
    rcases le_total t₁ t₂ with hle | hle
    · exact hmod t₁ t₂ hle heq (hdiff t₁ t₂ hle hd1 hd2)
    · exact (hmod t₂ t₁ hle heq.symm (hdiff t₂ t₁ hle hd2 hd1)).symm
  have hmaps : ∀ t ∈ (Finset.range T).filter (fun t => q ∣ M * (t + 1) - d),
      t / q ∈ Finset.range (T / q + 1) := by
    intro t ht
    have htT : t < T := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right htT.le))
  have hcard := Finset.card_le_card_of_injOn (fun t => t / q) hmaps hinj
  rwa [Finset.card_range] at hcard

private lemma inv_sq_sum_le (B S : ℕ) (hB : 0 < B) :
    ∑ k ∈ Finset.Ioc B S, (1 : ℚ) / (k : ℚ) ^ 2 ≤ 1 / (B : ℚ) := by
  induction S with
  | zero =>
    have hempty : Finset.Ioc B 0 = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    positivity
  | succ S ih =>
    by_cases hBS : B ≤ S
    · have htel : ∀ m : ℕ, B ≤ m →
          ∑ k ∈ Finset.Ioc B m, ((1 : ℚ) / ((k - 1 : ℕ) : ℚ) - 1 / (k : ℚ)) =
            1 / (B : ℚ) - 1 / (m : ℚ) := by
        intro m
        induction m with
        | zero => intro h; omega
        | succ m ihm =>
          intro hBm
          by_cases hBm' : B ≤ m
          · rw [Finset.sum_Ioc_succ_top hBm', ihm hBm']
            simp only [Nat.add_sub_cancel]; ring
          · have heq : m + 1 = B := by omega
            subst heq
            rw [Finset.Ioc_self, Finset.sum_empty, sub_self]
      have hle_tel : ∑ k ∈ Finset.Ioc B (S + 1), (1 : ℚ) / (k : ℚ) ^ 2 ≤
          ∑ k ∈ Finset.Ioc B (S + 1), ((1 : ℚ) / ((k - 1 : ℕ) : ℚ) - 1 / (k : ℚ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkB : B < k := (Finset.mem_Ioc.mp hk).1
        have hk1 : 1 ≤ k - 1 := by omega
        have hk0 : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (by omega)
        have hkm0 : (0 : ℚ) < ((k - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
        have hkm_eq : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        have hk1_pos : (0 : ℚ) < (k : ℚ) - 1 := by linarith
        rw [hkm_eq]
        rw [div_sub_div _ _ hk1_pos.ne' hk0.ne']
        rw [div_le_div_iff₀ (pow_pos hk0 2) (mul_pos hk1_pos hk0)]
        nlinarith
      rw [htel (S + 1) (by omega)] at hle_tel
      have hpos : (0 : ℚ) ≤ 1 / ((S + 1 : ℕ) : ℚ) := by positivity
      linarith
    · have hempty : Finset.Ioc B (S + 1) = ∅ := Finset.Ioc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]
      positivity

theorem solution_aux :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3_H2_R2.H1 := by
  intro L B M T hLM hB hsmooth
  let P := (Finset.range (Nat.sqrt (M * T) - B)).filter (fun j => (B + j + 1).Prime)
  let bad : Finset ℕ := (Finset.Icc 1 L).biUnion fun d => P.biUnion fun j =>
    (Finset.range T).filter (fun t => (B + j + 1) ^ 2 ∣ M * (t + 1) - d)
  refine ⟨bad, ?_, ?_⟩
  · -- Bound bad.card ≤ L * (T / B + P.card)
    have hcard_sum : bad.card ≤ ∑ d ∈ Finset.Icc 1 L, ∑ j ∈ P, (T / (B + j + 1) ^ 2 + 1) := by
      calc bad.card
          ≤ ∑ d ∈ Finset.Icc 1 L, (P.biUnion fun j =>
              (Finset.range T).filter (fun t => (B + j + 1) ^ 2 ∣ M * (t + 1) - d)).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ d ∈ Finset.Icc 1 L, ∑ j ∈ P,
              ((Finset.range T).filter (fun t => (B + j + 1) ^ 2 ∣ M * (t + 1) - d)).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
        _ ≤ ∑ d ∈ Finset.Icc 1 L, ∑ j ∈ P, (T / (B + j + 1) ^ 2 + 1) := by
              refine Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun j hj => ?_
              have hdL : d ≤ L := (Finset.mem_Icc.mp hd).2
              have hp : (B + j + 1).Prime := (Finset.mem_filter.mp hj).2
              have hnd : ¬ (B + j + 1) ∣ M := hsmooth (B + j + 1) hp (by omega)
              have hcop : Nat.Coprime ((B + j + 1) ^ 2) M :=
                (hp.coprime_iff_not_dvd.mpr hnd).pow_left 2
              exact coprime_ap_count_le (by omega) (pow_pos (by omega) 2) hcop
    have hS_nat : ∑ j ∈ P, (T / (B + j + 1) ^ 2) ≤ T / B := by
      have hQ : ((∑ j ∈ P, (T / (B + j + 1) ^ 2) : ℕ) : ℚ) ≤ (T : ℚ) / (B : ℚ) := by
        push_cast
        have hterm : ∀ j ∈ P, ((T / (B + j + 1) ^ 2 : ℕ) : ℚ) ≤ (T : ℚ) / ((B + j + 1 : ℕ) : ℚ) ^ 2 := by
          intro j _
          have hpos : (0 : ℚ) < ((B + j + 1 : ℕ) : ℚ) ^ 2 := by positivity
          rw [le_div_iff₀ hpos]
          exact_mod_cast Nat.div_mul_le_self T ((B + j + 1) ^ 2)
        have himg : ∑ j ∈ P, (1 : ℚ) / ((B + j + 1 : ℕ) : ℚ) ^ 2 ≤
            ∑ k ∈ Finset.Ioc B (Nat.sqrt (M * T)), (1 : ℚ) / (k : ℚ) ^ 2 := by
          have hinj : Set.InjOn (fun j : ℕ => B + j + 1) (P : Set ℕ) := by
            intro a _ b _ h; dsimp only at h; omega
          have hsub : P.image (fun j => B + j + 1) ⊆ Finset.Ioc B (Nat.sqrt (M * T)) := by
            intro k hk
            rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
            have hjr : j < Nat.sqrt (M * T) - B := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
            exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
          have hsum_eq : ∑ k ∈ P.image (fun j => B + j + 1), (1 : ℚ) / (k : ℚ) ^ 2 =
              ∑ j ∈ P, (1 : ℚ) / ((B + j + 1 : ℕ) : ℚ) ^ 2 :=
            Finset.sum_image (fun a ha b hb h => hinj ha hb h)
          rw [← hsum_eq]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        calc ∑ j ∈ P, ((T / (B + j + 1) ^ 2 : ℕ) : ℚ)
            ≤ ∑ j ∈ P, ((T : ℚ) / ((B + j + 1 : ℕ) : ℚ) ^ 2) := Finset.sum_le_sum hterm
          _ = (T : ℚ) * ∑ j ∈ P, (1 : ℚ) / ((B + j + 1 : ℕ) : ℚ) ^ 2 := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring
          _ ≤ (T : ℚ) * ∑ k ∈ Finset.Ioc B (Nat.sqrt (M * T)), (1 : ℚ) / (k : ℚ) ^ 2 :=
                mul_le_mul_of_nonneg_left himg (Nat.cast_nonneg T)
          _ ≤ (T : ℚ) * (1 / (B : ℚ)) :=
                mul_le_mul_of_nonneg_left (inv_sq_sum_le B (Nat.sqrt (M * T)) hB) (Nat.cast_nonneg T)
          _ = (T : ℚ) / (B : ℚ) := by ring
      have hmulQ : ((∑ j ∈ P, (T / (B + j + 1) ^ 2) : ℕ) : ℚ) * (B : ℚ) ≤ (T : ℚ) :=
        (le_div_iff₀ (Nat.cast_pos.mpr hB)).mp hQ
      have hmulN : (∑ j ∈ P, (T / (B + j + 1) ^ 2)) * B ≤ T := by exact_mod_cast hmulQ
      exact (Nat.le_div_iff_mul_le hB).mpr hmulN
    have hinner : ∑ j ∈ P, (T / (B + j + 1) ^ 2 + 1) ≤ T / B + P.card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      omega
    calc bad.card
        ≤ ∑ _d ∈ Finset.Icc 1 L, (T / B + P.card) :=
            hcard_sum.trans (Finset.sum_le_sum fun _ _ => hinner)
      _ = L * (T / B + P.card) := by
            rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
            simp
  · -- Membership: every failing t < T lies in bad
    intro t htT d hdpos hdL p hp hpB hp2
    have hMt_ge : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    have hMt_le : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
    have hval_pos : 0 < M * (t + 1) - d := by omega
    have hval_le : M * (t + 1) - d ≤ M * T := by omega
    have hp2_le : p ^ 2 ≤ M * T := (Nat.le_of_dvd hval_pos hp2).trans hval_le
    have hp_le : p ≤ Nat.sqrt (M * T) := Nat.le_sqrt.mpr (by simpa [sq] using hp2_le)
    let j := p - B - 1
    have hj_eq : B + j + 1 = p := by dsimp only [j]; omega
    have hjP : j ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only [j]; omega), hj_eq ▸ hp⟩
    refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_Icc.mpr ⟨hdpos, hdL⟩,
      Finset.mem_biUnion.mpr ⟨j, hjP, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htT, ?_⟩⟩⟩
    rwa [hj_eq]

end OMA.Proof_Erdos396_Up89353_H1

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3_H2_R2.H1 :=
  OMA.Proof_Erdos396_Up89353_H1.solution_aux
