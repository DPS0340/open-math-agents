import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R2_H1_R2

/-!
# Proof of Erdos101.erdos_101.R1.H1.R3.H2.R2.H4.R2.H2.R2.H1.R2.H1

Every ray `L = line[ℝ, q2, p]` (`p ∈ W`) lies in `linesWithPointsFor 4 (S : Set ℝ²)` and passes
through `q2 ∈ S \ W`, so `W.filter (· ∈ L) ⊆ (S.filter (· ∈ L)).erase q2` has card ≤ 3, and
`W.filter (fun r => line[ℝ, q2, r] = L) = W.filter (· ∈ L)`. Partitioning the pencil `P` into
fibers of size 3 (`P_heavy`) and size ≤ 2 (`P_light`) yields `W₀ := P_light.biUnion fib` with
`W.card ≤ 4 * W₀.card`. For every `p ∈ W₀`, `(S.filter (· ∈ line[ℝ, q2, p])).erase q2` has card 3
while `W.filter (· ∈ line[ℝ, q2, p])` has card ≤ 2, supplying `r ∈ S \ W` with `r ≠ q2` on the ray.
-/

namespace OMA.Proof_Erdos101_Up95164_H1

open EuclideanGeometry Finset
open scoped Classical

private lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

theorem solution_aux :
    OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R2_H1_R2.H1 := by
  intro S W q2 hWS hq2S hW havg
  let P := W.image (fun p => line[ℝ, q2, p])
  let fib (L : AffineSubspace ℝ ℝ²) : Finset ℝ² := W.filter (fun p => line[ℝ, q2, p] = L)
  have hfib_eq : ∀ L ∈ P, fib L = W.filter (fun p => p ∈ L) := by
    intro L hLP
    rcases mem_image.mp hLP with ⟨p₀, hp₀W, rfl⟩
    have hL4 := (hW p₀ hp₀W).2
    ext r
    simp only [fib, mem_filter]
    constructor
    · rintro ⟨hrW, heq⟩
      exact ⟨hrW, heq ▸ right_mem_affineSpan_pair ℝ q2 r⟩
    · rintro ⟨hrW, hrL⟩
      refine ⟨hrW, line_through hL4 (left_mem_affineSpan_pair ℝ q2 p₀) hrL (hW r hrW).1.symm⟩
  have hcap : ∀ L ∈ P, (fib L).card ≤ 3 := by
    intro L hLP
    rw [hfib_eq L hLP]
    rcases mem_image.mp hLP with ⟨p₀, hp₀W, rfl⟩
    have hsub : W.filter (fun p => p ∈ line[ℝ, q2, p₀]) ⊆
        (S.filter (fun p => p ∈ line[ℝ, q2, p₀])).erase q2 := by
      intro r hr
      rcases mem_filter.mp hr with ⟨hrW, hrL⟩
      exact mem_erase.mpr ⟨(hW r hrW).1, mem_filter.mpr ⟨hWS hrW, hrL⟩⟩
    have hq2_mem : q2 ∈ S.filter (fun p => p ∈ line[ℝ, q2, p₀]) :=
      mem_filter.mpr ⟨hq2S, left_mem_affineSpan_pair ℝ q2 p₀⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hq2_mem, four_points (hW p₀ hp₀W).2] at hcard
    exact hcard
  let P_heavy := P.filter (fun L => (fib L).card = 3)
  let P_light := P.filter (fun L => (fib L).card ≤ 2)
  have hP_disj : Disjoint P_heavy P_light :=
    Finset.disjoint_filter.mpr fun L _ h3 h2 => by omega
  have hP_union : P_heavy ∪ P_light = P := by
    ext L
    simp only [P_heavy, P_light, mem_union, mem_filter]
    constructor
    · rintro (⟨hL, _⟩ | ⟨hL, _⟩) <;> exact hL
    · intro hL
      have hle := hcap L hL
      by_cases h3 : (fib L).card = 3
      · exact Or.inl ⟨hL, h3⟩
      · exact Or.inr ⟨hL, by omega⟩
  have hP_part : P_heavy.card + P_light.card = P.card := by
    rw [← Finset.card_union_of_disjoint hP_disj, hP_union]
  let W₀ := W.filter (fun p => (fib line[ℝ, q2, p]).card ≤ 2)
  have hW_sum : W.card = ∑ L ∈ P, (fib L).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun p => line[ℝ, q2, p]) (s := W) (t := P)
      (fun p hp => Finset.mem_image_of_mem _ hp)
  have hW0_eq : W₀ = P_light.biUnion fib := by
    ext p
    simp only [W₀, P_light, fib, P, mem_filter, mem_biUnion, mem_image]
    constructor
    · rintro ⟨hpW, hle⟩
      exact ⟨line[ℝ, q2, p], ⟨⟨p, hpW, rfl⟩, hle⟩, hpW, rfl⟩
    · rintro ⟨L, ⟨_, hle⟩, hpW, rfl⟩
      exact ⟨hpW, hle⟩
  have hdisj_fib : (P : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint fib := by
    intro L₁ _ L₂ _ hne
    change Disjoint (fib L₁) (fib L₂)
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact hne ((mem_filter.mp hp1).2.symm.trans (mem_filter.mp hp2).2)
  have hW0_sum : W₀.card = ∑ L ∈ P_light, (fib L).card := by
    rw [hW0_eq]
    exact Finset.card_biUnion (hdisj_fib.subset (Finset.filter_subset _ _))
  have hW_split : W.card = 3 * P_heavy.card + W₀.card := by
    rw [hW_sum, ← hP_union, Finset.sum_union hP_disj, ← hW0_sum]
    have h3 : ∑ L ∈ P_heavy, (fib L).card = 3 * P_heavy.card := by
      calc ∑ L ∈ P_heavy, (fib L).card
          = ∑ _L ∈ P_heavy, 3 := Finset.sum_congr rfl fun L hL => (mem_filter.mp hL).2
        _ = 3 * P_heavy.card := by simp [mul_comm]
    rw [h3]
  have hlight_le : P_light.card ≤ W₀.card := by
    rw [hW0_sum]
    calc P_light.card = ∑ _L ∈ P_light, 1 := by simp
      _ ≤ ∑ L ∈ P_light, (fib L).card := by
          refine Finset.sum_le_sum fun L hL => ?_
          rcases mem_image.mp (mem_filter.mp hL).1 with ⟨p, hpW, rfl⟩
          exact Finset.card_pos.mpr ⟨p, mem_filter.mpr ⟨hpW, rfl⟩⟩
  have havg' : W.card ≤ 2 * P.card := havg
  refine ⟨W₀, Finset.filter_subset _ _, by omega, ?_⟩
  intro p hp0
  rcases mem_filter.mp hp0 with ⟨hpW, hle2⟩
  have hLP : line[ℝ, q2, p] ∈ P := Finset.mem_image_of_mem _ hpW
  have hcard_W : (W.filter (fun q => q ∈ line[ℝ, q2, p])).card ≤ 2 := by
    rwa [← hfib_eq _ hLP]
  refine ⟨hcard_W, ?_⟩
  let A := (S.filter (fun q => q ∈ line[ℝ, q2, p])).erase q2
  let B := W.filter (fun q => q ∈ line[ℝ, q2, p])
  have hA_card : A.card = 3 := by
    have hq2_mem : q2 ∈ S.filter (fun q => q ∈ line[ℝ, q2, p]) :=
      mem_filter.mpr ⟨hq2S, left_mem_affineSpan_pair ℝ q2 p⟩
    dsimp only [A]
    rw [Finset.card_erase_of_mem hq2_mem, four_points (hW p hpW).2]
  have hB_card : B.card ≤ 2 := hcard_W
  have hne : (A \ B).Nonempty := by
    have hle : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
    have hsum := Finset.card_sdiff_add_card_inter A B
    exact Finset.card_pos.mp (by omega)
  obtain ⟨r, hr⟩ := hne
  rcases mem_sdiff.mp hr with ⟨hrA, hrNotB⟩
  rcases mem_erase.mp hrA with ⟨hrq2, hrSL⟩
  rcases mem_filter.mp hrSL with ⟨hrS, hrL⟩
  have hrNotW : r ∉ W := fun hrW => hrNotB (mem_filter.mpr ⟨hrW, hrL⟩)
  exact ⟨r, mem_sdiff.mpr ⟨hrS, hrNotW⟩, hrq2, hrL⟩

end OMA.Proof_Erdos101_Up95164_H1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R2_H1_R2.H1 :=
  OMA.Proof_Erdos101_Up95164_H1.solution_aux
