import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R1_H3_R1_H2_R1

/-!
# Proof of Erdos101.erdos_101.R3.H2.R3.H2.R2.H2.R1.H3.R1.H2.R1.H1

Averaging over all `12 ^ B.card` colorings `c : ↥B → Fin 12`:
For each `s ∈ F`, since `(U s).card ≤ 12`, choose an injection `tag : P → Fin 12` on `U s`.
Because `{W p | p ∈ U s}` are pairwise disjoint subsets of `B` with `|W p| ≤ 4`, their union
`M s ⊆ B` has cardinality at most `12 * 4 = 48`, and every coloring agreeing with the unique
induced color on `M s` (freely choosing colors on `B \ M s`) satisfies `s`. Thus at least
`12 ^ (B.card - (M s).card) ≥ 12 ^ B.card / 12 ^ 48` colorings work for `s`. Double counting
over `(c, s)` yields a coloring `c` with `F.card ≤ 12 ^ 48 * G.card`.
-/

namespace OMA.Proof_Erdos101_Up107026_H1

open Finset
open scoped Classical BigOperators

theorem solution_aux :
    OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R1_H3_R1_H2_R1.H1 := by
  intro P A _ _ B F U W hF
  let Ω : Finset (↥B → Fin 12) := Finset.univ
  have hΩcard : Ω.card = 12 ^ B.card := by
    simp [Ω, Fintype.card_fun, Fintype.card_coe]
  let extC (c : ↥B → Fin 12) (x : P) : Fin 12 :=
    if h : x ∈ B then c ⟨x, h⟩ else 0
  let good (c : ↥B → Fin 12) (s : A) : Prop :=
    ∃ tag : P → Fin 12, Set.InjOn tag (U s : Set P) ∧
      ∀ p ∈ U s, ∀ a ∈ W p, extC c a = tag p
  have hper_s : ∀ s ∈ F, Ω.card ≤ 12 ^ 48 * (Ω.filter (fun c => good c s)).card := by
    intro s hs
    obtain ⟨hUcard, hW, hdisj⟩ := hF s hs
    -- Choose an injective tag : P → Fin 12 on U s using equivFin
    let e := (U s).equivFin
    let tag (p : P) : Fin 12 :=
      if hp : p ∈ U s then ⟨(e ⟨p, hp⟩).val, by have := (e ⟨p, hp⟩).isLt; omega⟩ else 0
    have htag_inj : Set.InjOn tag (U s : Set P) := by
      intro p hp q hq heq
      have hp' : p ∈ U s := Finset.mem_coe.mp hp
      have hq' : q ∈ U s := Finset.mem_coe.mp hq
      dsimp only [tag] at heq
      rw [dif_pos hp', dif_pos hq'] at heq
      have hval : (e ⟨p, hp'⟩).val = (e ⟨q, hq'⟩).val := congrArg (Fin.val : Fin 12 → ℕ) heq
      have hfin : e ⟨p, hp'⟩ = e ⟨q, hq'⟩ := Fin.ext hval
      exact congrArg Subtype.val (e.injective hfin)
    let M : Finset P := (U s).biUnion W
    have hMB : M ⊆ B := by
      intro a ha
      rcases mem_biUnion.mp ha with ⟨p, hp, hap⟩
      exact (hW p hp).1 hap
    have hMcard : M.card ≤ 48 := by
      calc M.card ≤ ∑ p ∈ U s, (W p).card := card_biUnion_le
        _ ≤ ∑ _p ∈ U s, 4 := sum_le_sum fun p hp => (hW p hp).2
        _ = (U s).card * 4 := by simp
        _ ≤ 12 * 4 := Nat.mul_le_mul_right 4 hUcard
        _ = 48 := by norm_num
    -- Assign each a ∈ M the tag of its unique owner p ∈ U s
    let owner (a : P) : P :=
      if h : ∃ p ∈ U s, a ∈ W p then Classical.choose h else a
    have howner_spec : ∀ p ∈ U s, ∀ a ∈ W p, owner a = p := by
      intro p hp a ha
      have hex : ∃ q ∈ U s, a ∈ W q := ⟨p, hp, ha⟩
      dsimp only [owner]
      rw [dif_pos hex]
      obtain ⟨hqU, haWq⟩ := Classical.choose_spec hex
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj _ hqU p hp hne) haWq ha
    let req (a : P) : Fin 12 := tag (owner a)
    -- Map free colorings on B \ M into good colorings on B
    let φ (f : ↥(B \ M) → Fin 12) : ↥B → Fin 12 := fun x =>
      if h : x.val ∈ B \ M then f ⟨x.val, h⟩ else req x.val
    have hφ_inj : Function.Injective φ := by
      intro f₁ f₂ heq
      funext ⟨x, hx⟩
      have hxB : x ∈ B := (mem_sdiff.mp hx).1
      have h := congrFun heq ⟨x, hxB⟩
      dsimp only [φ] at h
      rwa [dif_pos hx, dif_pos hx] at h
    have hφ_good : ∀ f : ↥(B \ M) → Fin 12, φ f ∈ Ω.filter (fun c => good c s) := by
      intro f
      refine mem_filter.mpr ⟨mem_univ _, ⟨tag, htag_inj, ?_⟩⟩
      intro p hp a ha
      have haB : a ∈ B := (hW p hp).1 ha
      have haM : a ∈ M := mem_biUnion.mpr ⟨p, hp, ha⟩
      have ha_not : a ∉ B \ M := fun h => (mem_sdiff.mp h).2 haM
      dsimp only [extC, φ]
      rw [dif_pos haB, dif_neg ha_not]
      dsimp only [req]
      rw [howner_spec p hp a ha]
    have hcount : 12 ^ (B \ M).card ≤ (Ω.filter (fun c => good c s)).card := by
      have hsub : (Finset.univ : Finset (↥(B \ M) → Fin 12)).image φ ⊆
          Ω.filter (fun c => good c s) := by
        intro c hc
        rcases mem_image.mp hc with ⟨f, _, rfl⟩
        exact hφ_good f
      have hc := card_le_card hsub
      rw [card_image_of_injective _ hφ_inj, card_univ, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_coe] at hc
      exact hc
    have hBM : (B \ M).card + M.card = B.card := card_sdiff_add_card_eq_card hMB
    rw [hΩcard]
    calc 12 ^ B.card = 12 ^ M.card * 12 ^ (B \ M).card := by
          rw [← pow_add, add_comm, hBM]
      _ ≤ 12 ^ 48 * 12 ^ (B \ M).card := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hMcard)
      _ ≤ 12 ^ 48 * (Ω.filter (fun c => good c s)).card := Nat.mul_le_mul_left _ hcount
  -- Double count ∑ c ∈ Ω, |F.filter (good c)| = ∑ s ∈ F, |Ω.filter (fun c => good c s)|
  have hdouble : ∑ c ∈ Ω, (F.filter (good c)).card =
      ∑ s ∈ F, (Ω.filter (fun c => good c s)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hsum_ge : Ω.card * F.card ≤ ∑ c ∈ Ω, (12 ^ 48 * (F.filter (good c)).card) := by
    rw [← Finset.mul_sum, hdouble, Finset.mul_sum]
    calc Ω.card * F.card = ∑ _s ∈ F, Ω.card := by simp [mul_comm]
      _ ≤ ∑ s ∈ F, (12 ^ 48 * (Ω.filter (fun c => good c s)).card) :=
          Finset.sum_le_sum hper_s
  have hΩne : Ω.Nonempty := ⟨fun _ => 0, mem_univ _⟩
  obtain ⟨c₀, hc₀, hmax⟩ := Finset.exists_max_image Ω (fun c => (F.filter (good c)).card) hΩne
  have hle_max : ∑ c ∈ Ω, (12 ^ 48 * (F.filter (good c)).card) ≤
      Ω.card * (12 ^ 48 * (F.filter (good c₀)).card) := by
    calc ∑ c ∈ Ω, (12 ^ 48 * (F.filter (good c)).card)
        ≤ ∑ _c ∈ Ω, (12 ^ 48 * (F.filter (good c₀)).card) :=
            Finset.sum_le_sum fun c hc => Nat.mul_le_mul_left _ (hmax c hc)
      _ = Ω.card * (12 ^ 48 * (F.filter (good c₀)).card) := by simp
  have hΩpos : 0 < Ω.card := by rw [hΩcard]; positivity
  have hfinal : F.card ≤ 12 ^ 48 * (F.filter (good c₀)).card :=
    Nat.le_of_mul_le_mul_left (hsum_ge.trans hle_max) hΩpos
  refine ⟨extC c₀, F.filter (good c₀), filter_subset _ _, hfinal, ?_⟩
  intro s hs
  exact (mem_filter.mp hs).2

end OMA.Proof_Erdos101_Up107026_H1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R1_H3_R1_H2_R1.H1 :=
  OMA.Proof_Erdos101_Up107026_H1.solution_aux
