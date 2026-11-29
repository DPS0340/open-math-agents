import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H1_R2

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H1.R1.H1.R2.H1

By the divisibility `(∏ p ∈ S, (1 + p)) ∣ (2 * (2^a * c)) * (∏ p ∈ S, p)` and the condition
`∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 * (2^a * c)`, every prime `r ∈ S` divides `1 + p` for at most one
`p ∈ S` (otherwise `r ^ 2` would divide the RHS despite `r` dividing it only to the first power).
Hence the sets `V.filter (fun r => r ∣ 1 + p)` are pairwise disjoint as `p` ranges over `S`,
so the entries `E` from `S \ V` are disjoint from the internal children `F` of `V`, giving
`E.card ≤ V.card - F.card ≤ L.card`. Partitioning the terminal set `L` into `o p = 1` (`⊆ M`),
`o p ≠ 1 ∧ q p ∈ S` (`= W`, on which `q` is injective by unique parent), and `o p ≠ 1 ∧ q p ∉ S`
(`L₃`, whose product `∏ p ∈ L₃, q p` divides `c`, so `L₃.card ≤ 2 ^ L₃.card ≤ c`), gives
`E.card ≤ c + M.card + (W.image q).card`.
-/

namespace OMA.Proof_Erdos1052_Up90911_H1

open Finset

private lemma unique_parent {a c : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 * (2 ^ a * c))
    (hdvd : (∏ p ∈ S, (1 + p)) ∣ (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    {r p₁ p₂ : ℕ} (hr : r ∈ S) (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S)
    (h1 : r ∣ 1 + p₁) (h2 : r ∣ 1 + p₂) : p₁ = p₂ := by
  by_contra hne
  have hr_prime : r.Prime := (hS r hr).1
  have hr_ndvd : ¬ r ∣ 2 * (2 ^ a * c) := (hS r hr).2
  have hsub : ({p₁, p₂} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hprod_pair : (1 + p₁) * (1 + p₂) ∣ ∏ p ∈ S, (1 + p) := by
    rw [← Finset.prod_pair hne]
    exact Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p) hsub
  have hr2_dvd : r * r ∣ (2 * (2 ^ a * c)) * (∏ p ∈ S, p) :=
    (Nat.mul_dvd_mul h1 h2).trans (hprod_pair.trans hdvd)
  have hrhs_split : (2 * (2 ^ a * c)) * (∏ p ∈ S, p) =
      r * ((2 * (2 ^ a * c)) * (∏ p ∈ S.erase r, p)) := by
    rw [← Finset.mul_prod_erase S (fun x => x) hr]
    ring
  rw [hrhs_split] at hr2_dvd
  have hr_dvd_rest : r ∣ (2 * (2 ^ a * c)) * (∏ p ∈ S.erase r, p) :=
    (Nat.mul_dvd_mul_iff_left hr_prime.pos).mp hr2_dvd
  rcases hr_prime.dvd_mul.mp hr_dvd_rest with h | h
  · exact hr_ndvd h
  · obtain ⟨x, hx, hrx⟩ := (hr_prime.prime.dvd_finsetProd_iff _).mp h
    have hx_ne : x ≠ r := (mem_erase.mp hx).1
    have hx_prime : x.Prime := (hS x (mem_erase.mp hx).2).1
    exact hx_ne ((Nat.prime_dvd_prime_iff_eq hr_prime hx_prime).mp hrx).symm

theorem solution_aux :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H1_R2.H1 := by
  classical
  intro a c S V hc hVS hS hdvd
  dsimp only
  set o : ℕ → ℕ := fun p => ordCompl[2] (1 + p)
  set q : ℕ → ℕ := fun p => (o p).minFac
  set L := V.filter (fun p => ∀ r ∈ V, ¬ r ∣ 1 + p)
  set M := V.filter (fun p => o p = 1)
  set W := L.filter (fun p => o p ≠ 1 ∧ q p ∈ S)
  set E := (S \ V).biUnion (fun p => V.filter (fun r => r ∣ 1 + p))
  set F := V.biUnion (fun p => V.filter (fun r => r ∣ 1 + p))
  have hE_sub : E ⊆ V := by
    intro r hr
    rcases mem_biUnion.mp hr with ⟨_, _, hrV⟩
    exact (mem_filter.mp hrV).1
  have hF_sub : F ⊆ V := by
    intro r hr
    rcases mem_biUnion.mp hr with ⟨_, _, hrV⟩
    exact (mem_filter.mp hrV).1
  have hEF_disj : Disjoint E F := by
    rw [Finset.disjoint_left]
    intro r hrE hrF
    rcases mem_biUnion.mp hrE with ⟨p₁, hp₁, hr₁⟩
    rcases mem_biUnion.mp hrF with ⟨p₂, hp₂, hr₂⟩
    have heq := unique_parent hS hdvd (hVS (mem_filter.mp hr₁).1)
      (mem_sdiff.mp hp₁).1 (hVS hp₂) (mem_filter.mp hr₁).2 (mem_filter.mp hr₂).2
    exact (mem_sdiff.mp hp₁).2 (heq ▸ hp₂)
  have hF_disj : Set.PairwiseDisjoint (V : Set ℕ) (fun p => V.filter (fun r => r ∣ 1 + p)) := by
    intro p₁ hp₁ p₂ hp₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    exact hne (unique_parent hS hdvd (hVS (mem_filter.mp hr₁).1)
      (hVS (mem_coe.mp hp₁)) (hVS (mem_coe.mp hp₂))
      (mem_filter.mp hr₁).2 (mem_filter.mp hr₂).2)
  have hF_ge : (V \ L).card ≤ F.card := by
    rw [Finset.card_biUnion hF_disj]
    calc (V \ L).card = ∑ _p ∈ V \ L, 1 := by simp
      _ ≤ ∑ p ∈ V \ L, (V.filter (fun r => r ∣ 1 + p)).card := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpV : p ∈ V := (mem_sdiff.mp hp).1
          have hpL : p ∉ L := (mem_sdiff.mp hp).2
          have hex : ∃ r ∈ V, r ∣ 1 + p := by
            by_contra hnone
            push_neg at hnone
            exact hpL (mem_filter.mpr ⟨hpV, hnone⟩)
          obtain ⟨r, hrV, hrp⟩ := hex
          exact Finset.card_pos.mpr ⟨r, mem_filter.mpr ⟨hrV, hrp⟩⟩
      _ ≤ ∑ p ∈ V, (V.filter (fun r => r ∣ 1 + p)).card :=
          Finset.sum_le_sum_of_subset Finset.sdiff_subset
  have hE_le_L : E.card ≤ L.card := by
    have hEF_le : E.card + F.card ≤ V.card := by
      rw [← Finset.card_union_of_disjoint hEF_disj]
      exact Finset.card_le_card (Finset.union_subset hE_sub hF_sub)
    have hVL : (V \ L).card + L.card = V.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    omega
  -- Partition L into L₁ (o p = 1), W (o p ≠ 1 ∧ q p ∈ S), and L₃ (o p ≠ 1 ∧ q p ∉ S)
  let L₁ := L.filter (fun p => o p = 1)
  let L₃ := L.filter (fun p => o p ≠ 1 ∧ q p ∉ S)
  have hL_cov : L ⊆ L₁ ∪ (W ∪ L₃) := by
    intro p hp
    by_cases ho1 : o p = 1
    · exact mem_union_left _ (mem_filter.mpr ⟨hp, ho1⟩)
    · by_cases hqS : q p ∈ S
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hp, ho1, hqS⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hp, ho1, hqS⟩))
  have hL1_le : L₁.card ≤ M.card :=
    Finset.card_le_card fun p hp =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
  have hW_eq : W.card = (W.image q).card := by
    refine (Finset.card_image_of_injOn ?_).symm
    intro p₁ hp₁ p₂ hp₂ hq_eq
    have hp1W : p₁ ∈ W := mem_coe.mp hp₁
    have hp2W : p₂ ∈ W := mem_coe.mp hp₂
    have ho1 : o p₁ ≠ 1 := (mem_filter.mp hp1W).2.1
    have ho2 : o p₂ ≠ 1 := (mem_filter.mp hp2W).2.1
    have hqS : q p₁ ∈ S := (mem_filter.mp hp1W).2.2
    have hd1 : q p₁ ∣ 1 + p₁ := (Nat.minFac_dvd (o p₁)).trans (Nat.ordCompl_dvd (1 + p₁) 2)
    have hd2 : q p₁ ∣ 1 + p₂ := by
      rw [hq_eq]
      exact (Nat.minFac_dvd (o p₂)).trans (Nat.ordCompl_dvd (1 + p₂) 2)
    exact unique_parent hS hdvd hqS
      (hVS (mem_filter.mp (mem_filter.mp hp1W).1).1)
      (hVS (mem_filter.mp (mem_filter.mp hp2W).1).1) hd1 hd2
  have hL3_le : L₃.card ≤ c := by
    have hL3_sub : L₃ ⊆ S := fun p hp => hVS (mem_filter.mp (mem_filter.mp hp).1).1
    have hq_props : ∀ p ∈ L₃, (q p).Prime ∧ q p ∣ 1 + p ∧ q p ≠ 2 ∧ q p ∉ S := by
      intro p hp
      rcases mem_filter.mp hp with ⟨_, ho1, hqS⟩
      have hqp : (q p).Prime := Nat.minFac_prime ho1
      have hqd_o : q p ∣ o p := Nat.minFac_dvd (o p)
      have hqd : q p ∣ 1 + p := hqd_o.trans (Nat.ordCompl_dvd (1 + p) 2)
      have hq_ne2 : q p ≠ 2 := by
        intro h2
        have h2o : 2 ∣ o p := h2 ▸ hqd_o
        exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + p ≠ 0) h2o
      exact ⟨hqp, hqd, hq_ne2, hqS⟩
    have hprod_dvd : (∏ p ∈ L₃, q p) ∣ (2 * (2 ^ a * c)) * (∏ x ∈ S, x) := by
      have h1 : (∏ p ∈ L₃, q p) ∣ (∏ p ∈ L₃, (1 + p)) :=
        Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => (hq_props p hp).2.1)
      have h2 : (∏ p ∈ L₃, (1 + p)) ∣ (∏ p ∈ S, (1 + p)) :=
        Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p) hL3_sub
      exact h1.trans (h2.trans hdvd)
    have hcop_rest : Nat.Coprime (∏ p ∈ L₃, q p) (2 * 2 ^ a * ∏ x ∈ S, x) := by
      refine Nat.Coprime.prod_left fun p hp => ?_
      obtain ⟨hqp, _, hq_ne2, hqS⟩ := hq_props p hp
      have hcop2 : (q p).Coprime 2 := (Nat.coprime_primes hqp Nat.prime_two).mpr hq_ne2
      have hcopS : (q p).Coprime (∏ x ∈ S, x) :=
        Nat.Coprime.prod_right fun x hx =>
          (Nat.coprime_primes hqp (hS x hx).1).mpr fun heq => hqS (heq ▸ hx)
      exact (hcop2.mul_right (hcop2.pow_right a)).mul_right hcopS
    have hprod_dvd_c : (∏ p ∈ L₃, q p) ∣ c := by
      have hrhs : (2 * (2 ^ a * c)) * (∏ x ∈ S, x) = (2 * 2 ^ a * ∏ x ∈ S, x) * c := by ring
      rw [hrhs] at hprod_dvd
      exact hcop_rest.dvd_of_dvd_mul_left hprod_dvd
    have hprod_le_c : ∏ p ∈ L₃, q p ≤ c := Nat.le_of_dvd hc hprod_dvd_c
    have h2pow_le : 2 ^ L₃.card ≤ ∏ p ∈ L₃, q p := by
      simpa only [Finset.prod_const] using
        Finset.prod_le_prod' fun p hp => (hq_props p hp).1.two_le
    exact (Nat.le_of_lt Nat.lt_two_pow_self).trans (h2pow_le.trans hprod_le_c)
  have hL_le : L.card ≤ L₁.card + W.card + L₃.card := by
    calc L.card ≤ (L₁ ∪ (W ∪ L₃)).card := Finset.card_le_card hL_cov
      _ ≤ L₁.card + (W ∪ L₃).card := Finset.card_union_le _ _
      _ ≤ L₁.card + (W.card + L₃.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = L₁.card + W.card + L₃.card := by omega
  change E.card ≤ c + M.card + (W.image q).card
  omega

end OMA.Proof_Erdos1052_Up90911_H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H1_R2.H1 :=
  OMA.Proof_Erdos1052_Up90911_H1.solution_aux
