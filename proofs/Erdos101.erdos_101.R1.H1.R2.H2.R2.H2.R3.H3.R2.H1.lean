import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R3_H3_R2
import Mathlib

open scoped Classical BigOperators

private lemma exists_orth_vec {ι : Type} [DecidableEq ι] [Fintype ι]
    (v : EuclideanSpace ℝ (Fin 2) → ι → ℝ) (W : Finset (EuclideanSpace ℝ (Fin 2)))
    (k : ι) (z : {j : ι // j ≠ k} → ↥W) :
    ∃ a : ι → ℝ, a ≠ 0 ∧ ∀ r : {j : ι // j ≠ k}, ∑ j : ι, a j * v (z r).val j = 0 := by
  let T : (ι → ℝ) →ₗ[ℝ] ({j : ι // j ≠ k} → ℝ) :=
    { toFun := fun a r => ∑ j : ι, a j * v (z r).val j
      map_add' := fun a b => by ext r; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => by ext r; simp [mul_assoc, Finset.mul_sum] }
  have hcard_lt : Fintype.card {j : ι // j ≠ k} < Fintype.card ι := by
    have h1 : Fintype.card {j : ι // j ≠ k} = (Finset.univ.erase k).card := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun (r : {j : ι // j ≠ k}) _ => r.val)
        (fun r _ => Finset.mem_erase.mpr ⟨r.prop, Finset.mem_univ _⟩)
        (fun r₁ _ r₂ _ h => Subtype.ext h)
        (fun j hj => ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
    rw [h1]
    exact Finset.card_erase_lt_of_mem (Finset.mem_univ k)
  have hdim_dom : Module.finrank ℝ (ι → ℝ) = Fintype.card ι := Module.finrank_pi (R := ℝ)
  have hdim_cod : Module.finrank ℝ ({j : ι // j ≠ k} → ℝ) = Fintype.card {j : ι // j ≠ k} :=
    Module.finrank_pi (R := ℝ)
  have hrng : Module.finrank ℝ (LinearMap.range T) ≤ Fintype.card {j : ι // j ≠ k} := by
    simpa [hdim_cod] using Submodule.finrank_le (LinearMap.range T)
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker T) := by omega
  have hne_bot : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    have h0 := Submodule.finrank_eq_zero.mpr hbot
    omega
  obtain ⟨a, ha_ker, ha_ne⟩ := (Submodule.ne_bot_iff (LinearMap.ker T)).mp hne_bot
  exact ⟨a, ha_ne, fun r => congr_fun (LinearMap.mem_ker.mp ha_ker) r⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R3_H3_R2.H1 := by
  intro ι _ _ _ W v δ hδ hcard
  rcases Nat.eq_zero_or_pos W.card with hW0 | hWpos
  · let i₀ : ι := Classical.arbitrary ι
    refine ⟨Pi.single i₀ 1, ?_, ?_⟩
    · intro h0
      have := congr_fun h0 i₀
      simp at this
    · rw [hW0]
      simp
  · by_contra! hlt
    let a_of : ∀ (k : ι), ({j : ι // j ≠ k} → ↥W) → (ι → ℝ) :=
      fun k z => Classical.choose (exists_orth_vec v W k z)
    have ha_ne : ∀ k z, a_of k z ≠ 0 :=
      fun k z => (Classical.choose_spec (exists_orth_vec v W k z)).1
    have ha_orth : ∀ k z (r : {j : ι // j ≠ k}), ∑ j : ι, a_of k z j * v (z r).val j = 0 :=
      fun k z => (Classical.choose_spec (exists_orth_vec v W k z)).2
    let Sing := Finset.univ.filter (fun x : ι → ↥W =>
      Function.Injective x ∧ (Matrix.of (fun i j => v (x i) j)).det = 0)
    let Fib : ι → Finset (ι → ↥W) := fun k =>
      Finset.univ.filter (fun x : ι → ↥W =>
        ∑ j : ι, a_of k (fun r => x r.val) j * v (x k).val j = 0)
    have hsub : Sing ⊆ Finset.univ.biUnion Fib := by
      intro x hx
      have hdet : (Matrix.of (fun i j => v (x i).val j)).det = 0 :=
        (Finset.mem_filter.mp hx).2.2
      obtain ⟨u, hu_ne, hu_vec⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
      obtain ⟨k, huk⟩ := Function.ne_iff.mp hu_ne
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩⟩
      let z : {j : ι // j ≠ k} → ↥W := fun r => x r.val
      have htot : ∑ i : ι, u i * (∑ j : ι, a_of k z j * v (x i).val j) = 0 := by
        calc ∑ i : ι, u i * (∑ j : ι, a_of k z j * v (x i).val j)
            = ∑ i : ι, ∑ j : ι, a_of k z j * (u i * v (x i).val j) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ j : ι, a_of k z j * (∑ i : ι, u i * v (x i).val j) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ j : ι, a_of k z j * ((Matrix.vecMul u (Matrix.of (fun i j => v (x i).val j))) j) := by
                rfl
          _ = 0 := by
                rw [hu_vec]
                simp
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at htot
      have herase : ∑ i ∈ Finset.univ.erase k, u i * (∑ j : ι, a_of k z j * v (x i).val j) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hik : i ≠ k := (Finset.mem_erase.mp hi).1
        rw [ha_orth k z ⟨i, hik⟩, mul_zero]
      rw [herase, add_zero] at htot
      exact (mul_eq_zero.mp htot).resolve_left huk
    have : Nonempty ↥W := (Finset.card_pos.mp hWpos).coe_sort
    have hfib_lt : ∀ k : ι,
        ((Fib k).card : ℝ) < (δ / Fintype.card ι) * (W.card : ℝ) ^ Fintype.card ι := by
      intro k
      let e := (Equiv.funSplitAt k ↥W).symm
      have hcnt : (Fib k).card =
          ∑ z : {j : ι // j ≠ k} → ↥W,
            ((Finset.univ : Finset ↥W).filter (fun w => ∑ j : ι, a_of k z j * v w.val j = 0)).card := by
        rw [Finset.card_filter, ← e.sum_comp]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hk_eq : e (w, z) k = w := by
          simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
        have hr_eq : (fun r : {j : ι // j ≠ k} => e (w, z) r.val) = z := by
          ext r
          simp [e, Equiv.funSplitAt, Equiv.piSplitAt, r.prop]
        rw [hk_eq, hr_eq]
      have hle_W : ∀ z : {j : ι // j ≠ k} → ↥W,
          ((Finset.univ : Finset ↥W).filter (fun w => ∑ j : ι, a_of k z j * v w.val j = 0)).card ≤
            (W.filter (fun p => ∑ j : ι, a_of k z j * v p j = 0)).card := by
        intro z
        exact Finset.card_le_card_of_injOn Subtype.val
          (fun w hw => Finset.mem_filter.mpr ⟨w.prop, (Finset.mem_filter.mp hw).2⟩)
          Subtype.val_injective.injOn
      have hcard_rest : Fintype.card ({j : ι // j ≠ k} → ↥W) = W.card ^ (Fintype.card ι - 1) := by
        have h1 : Fintype.card {j : ι // j ≠ k} = Fintype.card ι - 1 := by
          have heq : Fintype.card {j : ι // j ≠ k} = (Finset.univ.erase k).card := by
            rw [← Finset.card_univ]
            refine Finset.card_bij (fun (r : {j : ι // j ≠ k}) _ => r.val)
              (fun r _ => Finset.mem_erase.mpr ⟨r.prop, Finset.mem_univ _⟩)
              (fun r₁ _ r₂ _ h => Subtype.ext h)
              (fun j hj => ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
          rw [heq, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ]
        rw [Fintype.card_fun, Fintype.card_coe, h1]
      have hsum_lt :
          ((Fib k).card : ℝ) <
            ∑ _z : {j : ι // j ≠ k} → ↥W, ((δ / Fintype.card ι) * (W.card : ℝ)) := by
        rw [hcnt]
        push_cast
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun z _ => ?_
        exact (Nat.cast_le.mpr (hle_W z)).trans_lt (hlt (a_of k z) (ha_ne k z))
      have hι_pos : 1 ≤ Fintype.card ι := Fintype.card_pos
      calc ((Fib k).card : ℝ)
          < ∑ _z : {j : ι // j ≠ k} → ↥W, ((δ / Fintype.card ι) * (W.card : ℝ)) := hsum_lt
        _ = (Fintype.card ({j : ι // j ≠ k} → ↥W) : ℝ) * ((δ / Fintype.card ι) * (W.card : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ((W.card : ℝ) ^ (Fintype.card ι - 1)) * ((δ / Fintype.card ι) * (W.card : ℝ)) := by
              rw [hcard_rest]; push_cast; rfl
        _ = (δ / Fintype.card ι) * ((W.card : ℝ) ^ (Fintype.card ι - 1) * (W.card : ℝ)) := by ring
        _ = (δ / Fintype.card ι) * (W.card : ℝ) ^ Fintype.card ι := by
              rw [← pow_succ, Nat.sub_add_cancel hι_pos]
    have htot_lt : (Sing.card : ℝ) < δ * (W.card : ℝ) ^ Fintype.card ι := by
      have h1 : (Sing.card : ℝ) ≤ ∑ k : ι, ((Fib k).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have h2 : ∑ k : ι, ((Fib k).card : ℝ) <
          ∑ _k : ι, ((δ / Fintype.card ι) * (W.card : ℝ) ^ Fintype.card ι) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ => hfib_lt k
      have hι_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      calc (Sing.card : ℝ) ≤ ∑ k : ι, ((Fib k).card : ℝ) := h1
        _ < ∑ _k : ι, ((δ / Fintype.card ι) * (W.card : ℝ) ^ Fintype.card ι) := h2
        _ = (Fintype.card ι : ℝ) * ((δ / Fintype.card ι) * (W.card : ℝ) ^ Fintype.card ι) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = δ * (W.card : ℝ) ^ Fintype.card ι := by
              field_simp [hι_ne]
    exact htot_lt.not_ge hcard
