import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R1_H1_R2

/-!
# Proof of Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R1.H2.R1.H1.R2.H1

Counting bad pairs `(y, z) ∈ V × V` (`y ≠ z`, `V = T \ B`):
1. `NonCollinearFor 5 T` implies every line `line[ℝ, u, v]` (`u ≠ v`) contains at most `4`
   points of `T` (hence at most `4` points of `V`).
2. Part 1 (`∃ a ∈ B, a ∈ line[ℝ, y, z]`): for each `y ∈ V` and `a ∈ B`, `y ≠ a` and
   `z ∈ V ∩ line[ℝ, y, a]`, giving at most `|V| * |B| * 4 = 4 * |V| * |B|` pairs.
3. Part 2 (`∃ p q ∈ V, p ≠ q, p ∈ line[ℝ, y, z], q ∈ line[ℝ, y, z], ¬ Disjoint (W p) (W q)`):
   for each `p ∈ V`, each `a ∈ W p` (`|W p| = 4`), and each `b ∈ B` (`b ≠ a`), any `q ∈ V`
   with `a ∈ W q` lies on `line[ℝ, a, b]` for some `b ∈ B \ {a}` (at most `4` choices of `q`
   per `(a, b)`), and `line[ℝ, y, z] = line[ℝ, p, q]` forces `(y, z) ∈ (V ∩ line[ℝ, p, q])^2`
   (at most `4 * 4 = 16` choices). Thus Part 2 has at most `|V| * 4 * |B| * 4 * 16 = 256 * |V| * |B|` pairs.
4. Summing gives at most `(4 + 256) * |V| * |B| = 260 * |V| * |B|`.
-/

namespace OMA.Proof_Erdos101_Up94893_H1

open EuclideanGeometry Finset
open scoped BigOperators Classical

private lemma affineSubspace_eq_of_direction_eq {s₁ s₂ : AffineSubspace ℝ ℝ²}
    {p : ℝ²} (hp1 : p ∈ s₁) (hp2 : p ∈ s₂) (hdir : s₁.direction = s₂.direction) :
    s₁ = s₂ := by
  ext q
  constructor
  · intro hq
    have hv : q -ᵥ p ∈ s₂.direction := hdir ▸ AffineSubspace.vsub_mem_direction hq hp1
    simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hv hp2
  · intro hq
    have hv : q -ᵥ p ∈ s₁.direction := hdir.symm ▸ AffineSubspace.vsub_mem_direction hq hp2
    simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hv hp1

private lemma line_eq_of_mem_of_mem {u v x y : ℝ²}
    (hx : x ∈ line[ℝ, u, v]) (hy : y ∈ line[ℝ, u, v]) (hxy : x ≠ y) :
    line[ℝ, x, y] = line[ℝ, u, v] := by
  have hsub : line[ℝ, x, y] ≤ line[ℝ, u, v] := affineSpan_le.mpr (Set.pair_subset hx hy)
  have hfin1 : Module.finrank ℝ line[ℝ, x, y].direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hxy)]
  have hdir_le : line[ℝ, x, y].direction ≤ line[ℝ, u, v].direction := AffineSubspace.direction_le hsub
  have hfinL_le : Module.finrank ℝ line[ℝ, u, v].direction ≤ 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    by_cases huv : u = v
    · subst huv; rw [vsub_self, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
    · rw [finrank_span_singleton (vsub_ne_zero.mpr huv)]
  have hfinL_ge : 1 ≤ Module.finrank ℝ line[ℝ, u, v].direction := by
    rw [← hfin1]; exact Submodule.finrank_mono hdir_le
  have hdir_eq : line[ℝ, x, y].direction = line[ℝ, u, v].direction :=
    Submodule.eq_of_le_of_finrank_eq hdir_le (by omega)
  exact affineSubspace_eq_of_direction_eq (left_mem_affineSpan_pair ℝ x y) hx hdir_eq

private lemma collinear_of_subset_line {a b : ℝ²} {S : Set ℝ²}
    (hS : ∀ c ∈ S, c ∈ line[ℝ, a, b]) : Collinear ℝ S := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, a -ᵥ b, fun c hc => ?_⟩
  have hdir : c -ᵥ a ∈ line[ℝ, a, b].direction :=
    AffineSubspace.vsub_mem_direction (hS c hc) (left_mem_affineSpan_pair ℝ a b)
  rw [direction_affineSpan, vectorSpan_pair] at hdir
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hdir
  exact ⟨r, by rw [hr, vsub_vadd]⟩

private lemma line_cap_four {T : Finset ℝ²} (h5 : NonCollinearFor 5 (T : Set ℝ²)) (a b : ℝ²) :
    (T.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨S, hSL, hScard⟩ := Finset.exists_subset_card_eq hgt
  have hST : (S : Set ℝ²) ⊆ (T : Set ℝ²) := fun x hx => (Finset.mem_filter.mp (hSL hx)).1
  have hScol : Collinear ℝ (S : Set ℝ²) :=
    collinear_of_subset_line fun c hc => (Finset.mem_filter.mp (hSL hc)).2
  have hncard : (S : Set ℝ²).ncard = 5 := by rw [Set.ncard_coe_finset]; exact hScard
  exact h5 (S : Set ℝ²) hST S.finite_toSet hncard hScol

theorem solution_aux :
    OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R1_H1_R2.H1 := by
  intro T B W h5 hBT hW
  let V : Finset ℝ² := T \ B
  have hVT : V ⊆ T := Finset.sdiff_subset
  have hV_cap : ∀ a b : ℝ², (V.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := fun a b =>
    (Finset.card_le_card (Finset.filter_subset_filter _ hVT)).trans (line_cap_four h5 a b)
  let P1 : Finset (ℝ² × ℝ²) :=
    V.biUnion fun y => B.biUnion fun a =>
      (V.filter (fun z => z ∈ line[ℝ, y, a])).image (fun z => (y, z))
  let P2 : Finset (ℝ² × ℝ²) :=
    V.biUnion fun p => (W p).biUnion fun a => B.biUnion fun b =>
      (V.filter (fun q => q ∈ line[ℝ, a, b])).biUnion fun q =>
        (V.filter (fun y => y ∈ line[ℝ, p, q])) ×ˢ (V.filter (fun z => z ∈ line[ℝ, p, q]))
  have hsub : (V ×ˢ V).filter (fun yz => yz.1 ≠ yz.2 ∧
      ((∃ a ∈ B, a ∈ line[ℝ, yz.1, yz.2]) ∨
       (∃ p ∈ V, ∃ q ∈ V, p ≠ q ∧ p ∈ line[ℝ, yz.1, yz.2] ∧ q ∈ line[ℝ, yz.1, yz.2] ∧
         ¬ Disjoint (W p) (W q)))) ⊆ P1 ∪ P2 := by
    rintro ⟨y, z⟩ hyz
    rcases Finset.mem_filter.mp hyz with ⟨hprod, hne, h1 | h2⟩
    · rcases Finset.mem_product.mp hprod with ⟨hyV, hzV⟩
      rcases h1 with ⟨a, haB, haL⟩
      have hya : y ≠ a := fun h => (Finset.mem_sdiff.mp hyV).2 (h ▸ haB)
      have hline : line[ℝ, y, a] = line[ℝ, y, z] :=
        line_eq_of_mem_of_mem (left_mem_affineSpan_pair ℝ y z) haL hya
      have hzL : z ∈ line[ℝ, y, a] := hline.symm ▸ right_mem_affineSpan_pair ℝ y z
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨y, hyV,
        Finset.mem_biUnion.mpr ⟨a, haB, Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzV, hzL⟩, rfl⟩⟩⟩)
    · rcases Finset.mem_product.mp hprod with ⟨hyV, hzV⟩
      rcases h2 with ⟨p, hpV, q, hqV, hpq, hpL, hqL, hnd⟩
      obtain ⟨a, haWp, haWq⟩ := Finset.not_disjoint_iff.mp hnd
      rcases hW q hqV with ⟨_, a₁, ha₁B, b₁, hb₁B, c₁, hc₁B, d₁, hd₁B, hWq_eq, _, _, _, hq1, hq2⟩
      have ha_in : a ∈ ({a₁, b₁, c₁, d₁} : Finset ℝ²) := hWq_eq ▸ haWq
      have hb_ex : ∃ b ∈ B, q ∈ line[ℝ, a, b] := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
        rcases ha_in with rfl | rfl | rfl | rfl
        · exact ⟨b₁, hb₁B, hq1⟩
        · exact ⟨a₁, ha₁B, by rwa [Set.pair_comm] at hq1⟩
        · exact ⟨d₁, hd₁B, hq2⟩
        · exact ⟨c₁, hc₁B, by rwa [Set.pair_comm] at hq2⟩
      obtain ⟨b, hbB, hqab⟩ := hb_ex
      have hline : line[ℝ, p, q] = line[ℝ, y, z] := line_eq_of_mem_of_mem hpL hqL hpq
      have hy_pq : y ∈ line[ℝ, p, q] := hline.symm ▸ left_mem_affineSpan_pair ℝ y z
      have hz_pq : z ∈ line[ℝ, p, q] := hline.symm ▸ right_mem_affineSpan_pair ℝ y z
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hpV,
        Finset.mem_biUnion.mpr ⟨a, haWp,
          Finset.mem_biUnion.mpr ⟨b, hbB,
            Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨hqV, hqab⟩,
              Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hyV, hy_pq⟩,
                Finset.mem_filter.mpr ⟨hzV, hz_pq⟩⟩⟩⟩⟩⟩)
  have hP1 : P1.card ≤ 4 * V.card * B.card := by
    calc P1.card
        ≤ ∑ y ∈ V, (B.biUnion fun a => (V.filter (fun z => z ∈ line[ℝ, y, a])).image (fun z => (y, z))).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ y ∈ V, ∑ a ∈ B, ((V.filter (fun z => z ∈ line[ℝ, y, a])).image (fun z => (y, z))).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ V, ∑ _a ∈ B, 4 :=
            Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun a _ =>
              Finset.card_image_le.trans (hV_cap y a)
      _ = 4 * V.card * B.card := by simp [Finset.sum_const, smul_eq_mul]; ring
  have hP2 : P2.card ≤ 256 * V.card * B.card := by
    calc P2.card
        ≤ ∑ p ∈ V, ((W p).biUnion fun a => B.biUnion fun b =>
            (V.filter (fun q => q ∈ line[ℝ, a, b])).biUnion fun q =>
              (V.filter (fun y => y ∈ line[ℝ, p, q])) ×ˢ (V.filter (fun z => z ∈ line[ℝ, p, q]))).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ p ∈ V, ∑ a ∈ W p, ∑ b ∈ B, ∑ q ∈ V.filter (fun q => q ∈ line[ℝ, a, b]),
            ((V.filter (fun y => y ∈ line[ℝ, p, q])) ×ˢ (V.filter (fun z => z ∈ line[ℝ, p, q]))).card := by
            refine Finset.sum_le_sum fun p _ => Finset.card_biUnion_le.trans ?_
            refine Finset.sum_le_sum fun a _ => Finset.card_biUnion_le.trans ?_
            refine Finset.sum_le_sum fun b _ => Finset.card_biUnion_le
      _ ≤ ∑ p ∈ V, ∑ _a ∈ W p, ∑ _b ∈ B, 64 := by
            refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            have hinner : ∑ q ∈ V.filter (fun q => q ∈ line[ℝ, a, b]),
                ((V.filter (fun y => y ∈ line[ℝ, p, q])) ×ˢ (V.filter (fun z => z ∈ line[ℝ, p, q]))).card ≤
                ∑ _q ∈ V.filter (fun q => q ∈ line[ℝ, a, b]), 16 := by
              refine Finset.sum_le_sum fun q _ => ?_
              rw [Finset.card_product]
              have hc := hV_cap p q
              nlinarith
            have hq4 := hV_cap a b
            calc _ ≤ ∑ _q ∈ V.filter (fun q => q ∈ line[ℝ, a, b]), 16 := hinner
              _ = (V.filter (fun q => q ∈ line[ℝ, a, b])).card * 16 := by simp [Finset.sum_const, smul_eq_mul]
              _ ≤ 4 * 16 := Nat.mul_le_mul_right 16 hq4
              _ = 64 := by decide
      _ = ∑ p ∈ V, (W p).card * (B.card * 64) := by
            refine Finset.sum_congr rfl fun p _ => by simp [Finset.sum_const, smul_eq_mul]
      _ = ∑ _p ∈ V, 4 * (B.card * 64) := by
            refine Finset.sum_congr rfl fun p hp => by rw [(hW p hp).1]
      _ = 256 * V.card * B.card := by simp [Finset.sum_const, smul_eq_mul]; ring
  calc ((V ×ˢ V).filter _).card
      ≤ (P1 ∪ P2).card := Finset.card_le_card hsub
    _ ≤ P1.card + P2.card := Finset.card_union_le P1 P2
    _ ≤ 4 * V.card * B.card + 256 * V.card * B.card := Nat.add_le_add hP1 hP2
    _ = 260 * V.card * B.card := by ring

end OMA.Proof_Erdos101_Up94893_H1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R1_H1_R2.H1 :=
  OMA.Proof_Erdos101_Up94893_H1.solution_aux
