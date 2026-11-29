import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R2
import Mathlib

open EuclideanGeometry
open scoped Classical BigOperators

namespace IncidencePair

private lemma affineSpan_pair_eq_of_mem {a b p q : ℝ²} (hpq : p ≠ q) (hab : a ≠ b)
    (ha : a ∈ affineSpan ℝ ({p, q} : Set ℝ²)) (hb : b ∈ affineSpan ℝ ({p, q} : Set ℝ²)) :
    affineSpan ℝ ({a, b} : Set ℝ²) = affineSpan ℝ ({p, q} : Set ℝ²) := by
  have hle : affineSpan ℝ ({a, b} : Set ℝ²) ≤ affineSpan ℝ ({p, q} : Set ℝ²) := by
    rw [affineSpan_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  have hdir_le : (affineSpan ℝ ({a, b} : Set ℝ²)).direction ≤
      (affineSpan ℝ ({p, q} : Set ℝ²)).direction :=
    AffineSubspace.direction_le hle
  have hfin1 : Module.finrank ℝ (affineSpan ℝ ({a, b} : Set ℝ²)).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hab)
  have hfin2 : Module.finrank ℝ (affineSpan ℝ ({p, q} : Set ℝ²)).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hpq)
  have hdir_eq : (affineSpan ℝ ({a, b} : Set ℝ²)).direction =
      (affineSpan ℝ ({p, q} : Set ℝ²)).direction :=
    Submodule.eq_of_le_of_finrank_eq hdir_le (hfin1.trans hfin2.symm)
  refine le_antisymm hle fun x hx => ?_
  have hmem : x -ᵥ a ∈ (affineSpan ℝ ({a, b} : Set ℝ²)).direction := by
    rw [hdir_eq]
    exact AffineSubspace.vsub_mem_direction hx ha
  simpa [vsub_vadd] using
    AffineSubspace.vadd_mem_of_mem_direction hmem
      (subset_affineSpan ℝ ({a, b} : Set ℝ²) (Set.mem_insert a {b}))

private lemma determined_line_eq_of_two_mem {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ { affineSpan ℝ ({p, q} : Set ℝ²) | (p ∈ S) (q ∈ S) (_ : p ≠ q) })
    {a b : ℝ²} (hab : a ≠ b) (ha : a ∈ L) (hb : b ∈ L) :
    line[ℝ, a, b] = L := by
  rcases hL with ⟨p, _, q, _, hpq, rfl⟩
  exact affineSpan_pair_eq_of_mem hpq hab ha hb

private lemma filter_line_card_eq_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (· ∈ L)).card = 4 := by
  have hset : ((S.filter (· ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext x
    simp [and_comm]
  have hnc := hL.2
  rw [← hset, Set.ncard_coe_finset] at hnc
  exact hnc

private noncomputable def ordPairs (A : Finset ℝ²) : Finset (ℝ² × ℝ²) :=
  A.biUnion (fun a => (A.erase a).image (fun b => (a, b)))

private lemma mem_ordPairs {A : Finset ℝ²} {pq : ℝ² × ℝ²} :
    pq ∈ ordPairs A ↔ pq.1 ∈ A ∧ pq.2 ∈ A ∧ pq.1 ≠ pq.2 := by
  rcases pq with ⟨a, b⟩
  simp only [ordPairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha', b', ⟨hb'ne, hb'A⟩, rfl, rfl⟩
    exact ⟨ha', hb'A, hb'ne.symm⟩
  · rintro ⟨ha, hb, hab⟩
    exact ⟨a, ha, b, ⟨hab.symm, hb⟩, rfl, rfl⟩

private lemma card_ordPairs (A : Finset ℝ²) :
    (ordPairs A).card = A.card * (A.card - 1) := by
  rw [ordPairs, Finset.card_biUnion]
  · calc ∑ a ∈ A, ((A.erase a).image (fun b => (a, b))).card
        = ∑ a ∈ A, (A.erase a).card := by
            refine Finset.sum_congr rfl fun a _ => ?_
            exact Finset.card_image_of_injective _ (fun b₁ b₂ h => (Prod.mk.inj h).2)
      _ = ∑ _a ∈ A, (A.card - 1) := by
            refine Finset.sum_congr rfl fun a ha => Finset.card_erase_of_mem ha
      _ = A.card * (A.card - 1) := by
            rw [Finset.sum_const, smul_eq_mul]
  · intro a₁ _ a₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro pq h₁ h₂
    obtain ⟨b₁, _, heq₁⟩ := Finset.mem_image.mp h₁
    obtain ⟨b₂, _, heq₂⟩ := Finset.mem_image.mp h₂
    rw [← heq₁] at heq₂
    exact hne (Prod.mk.inj heq₂).1.symm

end IncidencePair

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R2.H1 := by
  intro U L hL
  refine ⟨?_, ?_⟩
  · calc ∑ p ∈ U, (L.filter (p ∈ ·)).card
        = ∑ p ∈ U, ∑ l ∈ L, if p ∈ l then 1 else 0 := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.card_filter]
      _ = ∑ l ∈ L, ∑ p ∈ U, if p ∈ l then 1 else 0 := Finset.sum_comm
      _ = ∑ l ∈ L, (U.filter (· ∈ l)).card := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.card_filter]
      _ = ∑ _l ∈ L, 4 := by
            refine Finset.sum_congr rfl fun l hl =>
              IncidencePair.filter_line_card_eq_four (hL l hl)
      _ = 4 * L.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · let S := L.sigma (fun l => IncidencePair.ordPairs (U.filter (· ∈ l)))
    have hScard : S.card = 12 * L.card := by
      rw [Finset.card_sigma]
      calc ∑ l ∈ L, (IncidencePair.ordPairs (U.filter (· ∈ l))).card
          = ∑ _l ∈ L, 12 := by
              refine Finset.sum_congr rfl fun l hl => ?_
              rw [IncidencePair.card_ordPairs, IncidencePair.filter_line_card_eq_four (hL l hl)]
        _ = 12 * L.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hmaps : ∀ x ∈ S, x.2 ∈ IncidencePair.ordPairs U := by
      intro x hx
      obtain ⟨_, hx2⟩ := Finset.mem_sigma.mp hx
      obtain ⟨h1, h2, hne⟩ := IncidencePair.mem_ordPairs.mp hx2
      exact IncidencePair.mem_ordPairs.mpr
        ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1, hne⟩
    have hinj : Set.InjOn (fun x : Σ _ : AffineSubspace ℝ ℝ², ℝ² × ℝ² => x.2) (S : Set _) := by
      rintro ⟨l₁, a₁, b₁⟩ hx₁ ⟨l₂, a₂, b₂⟩ hx₂ heq
      dsimp only at heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      obtain ⟨hl₁, hpq₁⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp hx₁)
      obtain ⟨hl₂, hpq₂⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp hx₂)
      obtain ⟨ha₁, hb₁, hab⟩ := IncidencePair.mem_ordPairs.mp hpq₁
      obtain ⟨ha₂, hb₂, _⟩ := IncidencePair.mem_ordPairs.mp hpq₂
      have heq₁ := IncidencePair.determined_line_eq_of_two_mem (hL l₁ hl₁).1 hab
        (Finset.mem_filter.mp ha₁).2 (Finset.mem_filter.mp hb₁).2
      have heq₂ := IncidencePair.determined_line_eq_of_two_mem (hL l₂ hl₂).1 hab
        (Finset.mem_filter.mp ha₂).2 (Finset.mem_filter.mp hb₂).2
      have hl_eq : l₁ = l₂ := heq₁.symm.trans heq₂
      subst hl_eq
      rfl
    have hle := Finset.card_le_card_of_injOn
      (s := S) (t := IncidencePair.ordPairs U)
      (fun x : Σ _ : AffineSubspace ℝ ℝ², ℝ² × ℝ² => x.2) hmaps hinj
    rw [hScard, IncidencePair.card_ordPairs] at hle
    exact hle
