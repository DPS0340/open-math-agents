import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1_H3_R2
import Mathlib

namespace OMA.E101AnchorPencil

open EuclideanGeometry
open scoped Classical

private lemma collinear_of_subset_line {a b : ℝ²} {s : Set ℝ²}
    (hs : s ⊆ (line[ℝ, a, b] : Set ℝ²)) : Collinear ℝ s := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b -ᵥ a, fun x hx => ?_⟩
  have hx' : x ∈ line[ℝ, a, b] := hs hx
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hx'
  obtain ⟨r, hr⟩ := hx'
  refine ⟨r, ?_⟩
  rw [← hr, AffineMap.lineMap_apply]

private lemma line_pair_eq {a b p q : ℝ²} (hab : a ≠ b)
    (hp : p ∈ line[ℝ, a, b]) (hq : q ∈ line[ℝ, a, b]) (hpq : p ≠ q) :
    line[ℝ, p, q] = line[ℝ, a, b] := by
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ p q) hp).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem hp hq)
  · rw [direction_affineSpan, vectorSpan_pair, direction_affineSpan, vectorSpan_pair,
      finrank_span_singleton (vsub_ne_zero.mpr hpq), finrank_span_singleton (vsub_ne_zero.mpr hab)]

private lemma line_eq_of_four {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, hab, rfl⟩, _⟩ := hL
  exact line_pair_eq hab hp hq hpq

private lemma four_points {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    (T.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((T.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ T := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

theorem step_proof : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1_H3_R2.H1 := by
  intro T B W hT5 hBT hW
  let AllL4 : Finset (AffineSubspace ℝ ℝ²) :=
    (T.offDiag.image (fun xy => line[ℝ, xy.1, xy.2])).filter
      (fun L => L ∈ linesWithPointsFor 4 (T : Set ℝ²))
  have hmem_AllL4 : ∀ L, L ∈ AllL4 ↔ L ∈ linesWithPointsFor 4 (T : Set ℝ²) := by
    intro L
    simp only [AllL4, Finset.mem_filter, Finset.mem_image, Finset.mem_offDiag]
    constructor
    · exact fun h => h.2
    · intro hL
      refine ⟨?_, hL⟩
      obtain ⟨⟨p, hp, q, hq, hpq, rfl⟩, _⟩ := hL
      exact ⟨(p, q), ⟨hp, hq, hpq⟩, rfl⟩
  let GoodL : Finset (AffineSubspace ℝ ℝ²) :=
    AllL4.filter (fun L =>
      (∀ a ∈ B, a ∉ L) ∧
      ∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q → p ∈ L → q ∈ L → Disjoint (W p) (W q))
  let Tris : Finset (Finset ℝ²) :=
    (T.powersetCard 3).filter (fun s : Finset ℝ² =>
      ¬ Collinear ℝ (s : Set ℝ²) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → x 0 ≠ y 0 ∧ x 1 ≠ y 1 ∧ x 0 - x 1 ≠ y 0 - y 1) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
        line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
        (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
          p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))
  change 12 * Tris.card ≤ B.card ^ 2 * T.card ^ 2
  -- STEP A: 3 * Tris.card <= 6 * GoodL.card * T.card  (so Tris.card <= 2 * GoodL.card * T.card)
  let TriInc : Finset (Finset ℝ² × AffineSubspace ℝ ℝ²) :=
    (Tris ×ˢ GoodL).filter (fun sL => ∃ x ∈ sL.1, ∃ y ∈ sL.1, x ≠ y ∧ line[ℝ, x, y] = sL.2)
  have hTri_lb : 3 * Tris.card ≤ TriInc.card := by
    have hsum : TriInc.card = ∑ s ∈ Tris,
        (GoodL.filter (fun L => ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ line[ℝ, x, y] = L)).card := by
      rw [Finset.card_eq_sum_ones]
      simp only [TriInc, Finset.sum_filter, Finset.sum_product]
      congr 1; ext s
      rw [Finset.card_filter]
    rw [hsum]
    calc 3 * Tris.card = ∑ _s ∈ Tris, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ s ∈ Tris, (GoodL.filter (fun L => ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ line[ℝ, x, y] = L)).card := by
        apply Finset.sum_le_sum
        intro s hs
        obtain ⟨hs3, hncol, _, hlines⟩ := Finset.mem_filter.mp hs
        obtain ⟨_, hcard3⟩ := Finset.mem_powersetCard.mp hs3
        obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard3
        have hx : x ∈ ({x, y, z} : Finset ℝ²) := by simp
        have hy : y ∈ ({x, y, z} : Finset ℝ²) := by simp
        have hz : z ∈ ({x, y, z} : Finset ℝ²) := by simp
        have hLxy_g : line[ℝ, x, y] ∈ GoodL := by
          have h := hlines x hx y hy hxy
          exact Finset.mem_filter.mpr ⟨(hmem_AllL4 _).mpr h.1, h.2.1, h.2.2⟩
        have hLxz_g : line[ℝ, x, z] ∈ GoodL := by
          have h := hlines x hx z hz hxz
          exact Finset.mem_filter.mpr ⟨(hmem_AllL4 _).mpr h.1, h.2.1, h.2.2⟩
        have hLyz_g : line[ℝ, y, z] ∈ GoodL := by
          have h := hlines y hy z hz hyz
          exact Finset.mem_filter.mpr ⟨(hmem_AllL4 _).mpr h.1, h.2.1, h.2.2⟩
        have hne1 : line[ℝ, x, y] ≠ line[ℝ, x, z] := by
          intro heq
          apply hncol
          apply collinear_of_subset_line (a := x) (b := y)
          intro w hw
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          rcases hw with hw | hw | hw
          · rw [hw]; exact left_mem_affineSpan_pair ℝ x y
          · rw [hw]; exact right_mem_affineSpan_pair ℝ x y
          · rw [hw, heq]; exact right_mem_affineSpan_pair ℝ x z
        have hne2 : line[ℝ, x, y] ≠ line[ℝ, y, z] := by
          intro heq
          apply hncol
          apply collinear_of_subset_line (a := x) (b := y)
          intro w hw
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          rcases hw with hw | hw | hw
          · rw [hw]; exact left_mem_affineSpan_pair ℝ x y
          · rw [hw]; exact right_mem_affineSpan_pair ℝ x y
          · rw [hw, heq]; exact right_mem_affineSpan_pair ℝ y z
        have hne3 : line[ℝ, x, z] ≠ line[ℝ, y, z] := by
          intro heq
          apply hncol
          apply collinear_of_subset_line (a := x) (b := z)
          intro w hw
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          rcases hw with hw | hw | hw
          · rw [hw]; exact left_mem_affineSpan_pair ℝ x z
          · rw [hw, heq]; exact left_mem_affineSpan_pair ℝ y z
          · rw [hw]; exact right_mem_affineSpan_pair ℝ x z
        have hsub : ({line[ℝ, x, y], line[ℝ, x, z], line[ℝ, y, z]} : Finset (AffineSubspace ℝ ℝ²)) ⊆
            GoodL.filter (fun L => ∃ u ∈ ({x, y, z} : Finset ℝ²), ∃ v ∈ ({x, y, z} : Finset ℝ²), u ≠ v ∧ line[ℝ, u, v] = L) := by
          intro L hL
          simp only [Finset.mem_insert, Finset.mem_singleton] at hL
          rcases hL with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hLxy_g, x, hx, y, hy, hxy, rfl⟩
          · exact Finset.mem_filter.mpr ⟨hLxz_g, x, hx, z, hz, hxz, rfl⟩
          · exact Finset.mem_filter.mpr ⟨hLyz_g, y, hy, z, hz, hyz, rfl⟩
        have h3 : ({line[ℝ, x, y], line[ℝ, x, z], line[ℝ, y, z]} : Finset (AffineSubspace ℝ ℝ²)).card = 3 :=
          Finset.card_eq_three.mpr ⟨_, _, _, hne1, hne2, hne3, rfl⟩
        rw [← h3]
        exact Finset.card_le_card hsub
  have hTri_ub : TriInc.card ≤ 6 * GoodL.card * T.card := by
    have hsum : TriInc.card = ∑ L ∈ GoodL,
        (Tris.filter (fun s => ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ line[ℝ, x, y] = L)).card := by
      rw [Finset.card_eq_sum_ones]
      simp only [TriInc, Finset.sum_filter, Finset.sum_product_right]
      congr 1; ext L
      rw [Finset.card_filter]
    rw [hsum]
    calc ∑ L ∈ GoodL, (Tris.filter (fun s => ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ line[ℝ, x, y] = L)).card
        ≤ ∑ _L ∈ GoodL, 6 * T.card := by
          apply Finset.sum_le_sum
          intro L hL
          have hL4 : L ∈ linesWithPointsFor 4 (T : Set ℝ²) :=
            (hmem_AllL4 L).mp (Finset.mem_filter.mp hL).1
          let TL := T.filter (fun p => p ∈ L)
          have hTL4 : TL.card = 4 := four_points hL4
          have hsub : Tris.filter (fun s => ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ line[ℝ, x, y] = L) ⊆
              ((TL.powersetCard 2) ×ˢ T).image (fun pz => insert pz.2 pz.1) := by
            intro s hs
            obtain ⟨hsT, x, hx, y, hy, hxy, hLxy⟩ := Finset.mem_filter.mp hs
            obtain ⟨hs3, _⟩ := Finset.mem_filter.mp hsT
            obtain ⟨hsSub, hscard⟩ := Finset.mem_powersetCard.mp hs3
            obtain ⟨z, hzs, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
              (s := ({x, y} : Finset ℝ²)) (t := s)
              (by rw [hscard, Finset.card_pair hxy]; decide)
            have hzx : z ≠ x := fun h => hz_not (by simp [h])
            have hzy : z ≠ y := fun h => hz_not (by simp [h])
            have h3 : (insert z ({x, y} : Finset ℝ²)).card = 3 := by
              rw [Finset.card_insert_of_notMem hz_not, Finset.card_pair hxy]
            have hsub_s : insert z ({x, y} : Finset ℝ²) ⊆ s := by
              intro w hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl <;> assumption
            have heq : insert z ({x, y} : Finset ℝ²) = s :=
              Finset.eq_of_subset_of_card_le hsub_s (by rw [hscard, h3])
            refine Finset.mem_image.mpr ⟨({x, y}, z), Finset.mem_product.mpr ⟨?_, hsSub hzs⟩, heq⟩
            refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hxy⟩
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with hw | hw
            · rw [hw]; exact Finset.mem_filter.mpr ⟨hsSub hx, hLxy ▸ left_mem_affineSpan_pair ℝ x y⟩
            · rw [hw]; exact Finset.mem_filter.mpr ⟨hsSub hy, hLxy ▸ right_mem_affineSpan_pair ℝ x y⟩
          calc (Tris.filter (fun s => ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ line[ℝ, x, y] = L)).card
              ≤ (((TL.powersetCard 2) ×ˢ T).image (fun pz => insert pz.2 pz.1)).card := Finset.card_le_card hsub
            _ ≤ ((TL.powersetCard 2) ×ˢ T).card := Finset.card_image_le
            _ = (TL.powersetCard 2).card * T.card := Finset.card_product _ _
            _ = Nat.choose 4 2 * T.card := by rw [Finset.card_powersetCard, hTL4]
            _ = 6 * T.card := by rw [show Nat.choose 4 2 = 6 by decide]
      _ = 6 * GoodL.card * T.card := by rw [Finset.sum_const, smul_eq_mul]; ring
  have hTri_bound : Tris.card ≤ 2 * GoodL.card * T.card := by linarith [hTri_lb, hTri_ub]
  -- STEP B: 24 * GoodL.card <= B.card ^ 2 * T.card
  -- Double count Inc = { (L, (a, b)) in GoodL x B.offDiag | exists p in T \ B, p in L /\ a in W p /\ b in W p /\ p in line[a, b] }
  let P : AffineSubspace ℝ ℝ² → ℝ² × ℝ² → Prop := fun L ab =>
    ∃ p ∈ T \ B, p ∈ L ∧ ab.1 ∈ W p ∧ ab.2 ∈ W p ∧ p ∈ line[ℝ, ab.1, ab.2]
  let AncInc : Finset (AffineSubspace ℝ ℝ² × (ℝ² × ℝ²)) :=
    (GoodL ×ˢ B.offDiag).filter (fun Lab => P Lab.1 Lab.2)
  have hAnc_lb : 16 * GoodL.card ≤ AncInc.card := by
    have hsum : AncInc.card = ∑ L ∈ GoodL, (B.offDiag.filter (fun ab => P L ab)).card := by
      rw [Finset.card_eq_sum_ones]
      simp only [AncInc, Finset.sum_filter, Finset.sum_product]
      congr 1; ext L
      rw [Finset.card_filter]
    rw [hsum]
    calc 16 * GoodL.card = ∑ _L ∈ GoodL, 16 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ L ∈ GoodL, (B.offDiag.filter (fun ab => P L ab)).card := by
        apply Finset.sum_le_sum
        intro L hL
        obtain ⟨hL_all, hL_noB, hL_disj⟩ := Finset.mem_filter.mp hL
        have hL4 : L ∈ linesWithPointsFor 4 (T : Set ℝ²) := (hmem_AllL4 L).mp hL_all
        let TL := T.filter (fun p => p ∈ L)
        have hTL4 : TL.card = 4 := four_points hL4
        have hTL_sub : TL ⊆ T \ B := by
          intro p hp
          obtain ⟨hpT, hpL⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_sdiff.mpr ⟨hpT, fun hpB => hL_noB p hpB hpL⟩
        let Pairs : ℝ² → Finset (ℝ² × ℝ²) := fun p =>
          B.offDiag.filter (fun ab => ab.1 ∈ W p ∧ ab.2 ∈ W p ∧ p ∈ line[ℝ, ab.1, ab.2])
        have hPairs_ge4 : ∀ p ∈ TL, 4 ≤ (Pairs p).card := by
          intro p hp
          have hpTB := hTL_sub hp
          obtain ⟨a, haB, b, hbB, c₁, hcB, d, hdB, hWp, hab, hcd, hline_ne, hpab, hpcd⟩ := hW p hpTB
          have hne_ab_ba : (a, b) ≠ (b, a) := fun h => hab (congrArg Prod.fst h)
          have hne_cd_dc : (c₁, d) ≠ (d, c₁) := fun h => hcd (congrArg Prod.fst h)
          have hne_ab_cd : (a, b) ≠ (c₁, d) := fun h => by
            cases h; exact hline_ne rfl
          have hne_ab_dc : (a, b) ≠ (d, c₁) := fun h => by
            cases h; exact hline_ne (by rw [Set.pair_comm])
          have hne_ba_cd : (b, a) ≠ (c₁, d) := fun h => by
            cases h; exact hline_ne (by rw [Set.pair_comm])
          have hne_ba_dc : (b, a) ≠ (d, c₁) := fun h => by
            cases h; exact hline_ne rfl
          have h4set : ({(a, b), (b, a), (c₁, d), (d, c₁)} : Finset (ℝ² × ℝ²)) ⊆ Pairs p := by
            intro ab habm
            simp only [Finset.mem_insert, Finset.mem_singleton] at habm
            rcases habm with rfl | rfl | rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨haB, hbB, hab⟩,
                by simp [hWp], by simp [hWp], hpab⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hbB, haB, hab.symm⟩,
                by simp [hWp], by simp [hWp], by rwa [Set.pair_comm]⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hcB, hdB, hcd⟩,
                by simp [hWp], by simp [hWp], hpcd⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hdB, hcB, hcd.symm⟩,
                by simp [hWp], by simp [hWp], by rwa [Set.pair_comm]⟩
          have hcard4 : ({(a, b), (b, a), (c₁, d), (d, c₁)} : Finset (ℝ² × ℝ²)).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hne_ab_ba, hne_ab_cd, hne_ab_dc]),
                Finset.card_insert_of_notMem (by simp [hne_ba_cd, hne_ba_dc]),
                Finset.card_pair hne_cd_dc]
          rw [← hcard4]
          exact Finset.card_le_card h4set
        have hdisj_Pairs : (TL : Set ℝ²).PairwiseDisjoint Pairs := by
          intro p hp q hq hpq
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro ab habp habq
          have hu1 : ab.1 ∈ W p := (Finset.mem_filter.mp habp).2.1
          have hu2 : ab.1 ∈ W q := (Finset.mem_filter.mp habq).2.1
          exact Finset.disjoint_left.mp
            (hL_disj p (hTL_sub hp) q (hTL_sub hq) hpq (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2)
            hu1 hu2
        have hsub_u : TL.biUnion Pairs ⊆ B.offDiag.filter (fun ab => P L ab) := by
          intro ab hab
          obtain ⟨p, hpTL, habp⟩ := Finset.mem_biUnion.mp hab
          obtain ⟨hab_od, h1, h2, h3⟩ := Finset.mem_filter.mp habp
          exact Finset.mem_filter.mpr ⟨hab_od, p, hTL_sub hpTL, (Finset.mem_filter.mp hpTL).2, h1, h2, h3⟩
        calc 16 = ∑ _p ∈ TL, 4 := by rw [Finset.sum_const, hTL4]; norm_num
          _ ≤ ∑ p ∈ TL, (Pairs p).card := Finset.sum_le_sum hPairs_ge4
          _ = (TL.biUnion Pairs).card := (Finset.card_biUnion hdisj_Pairs).symm
          _ ≤ (B.offDiag.filter (fun ab => P L ab)).card := Finset.card_le_card hsub_u
  have hLines_through : ∀ p ∈ T, 3 * (AllL4.filter (fun L => p ∈ L)).card ≤ T.card := by
    intro p hpT
    let Lp := AllL4.filter (fun L => p ∈ L)
    let F : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (T.filter (fun q => q ∈ L)).erase p
    have hF3 : ∀ L ∈ Lp, (F L).card = 3 := by
      intro L hL
      obtain ⟨hLall, hpL⟩ := Finset.mem_filter.mp hL
      have h4 := four_points ((hmem_AllL4 L).mp hLall)
      have hp_in : p ∈ T.filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨hpT, hpL⟩
      rw [Finset.card_erase_of_mem hp_in, h4]
    have hF_disj : (Lp : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint F := by
      intro L₁ hL₁ L₂ hL₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      have hqp : q ≠ p := Finset.ne_of_mem_erase hq1
      have hqL1 : q ∈ L₁ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq1)).2
      have hqL2 : q ∈ L₂ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq2)).2
      have hpL1 : p ∈ L₁ := (Finset.mem_filter.mp hL₁).2
      have hpL2 : p ∈ L₂ := (Finset.mem_filter.mp hL₂).2
      have hL14 := (hmem_AllL4 L₁).mp (Finset.mem_filter.mp hL₁).1
      have hL24 := (hmem_AllL4 L₂).mp (Finset.mem_filter.mp hL₂).1
      exact hne ((line_eq_of_four hL14 hpL1 hqL1 hqp.symm).symm.trans
        (line_eq_of_four hL24 hpL2 hqL2 hqp.symm))
    have hF_sub : Lp.biUnion F ⊆ T := by
      intro q hq
      obtain ⟨L, _, hqL⟩ := Finset.mem_biUnion.mp hq
      exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hqL)).1
    calc 3 * Lp.card = ∑ _L ∈ Lp, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ L ∈ Lp, (F L).card := Finset.sum_congr rfl fun L hL => (hF3 L hL).symm
      _ = (Lp.biUnion F).card := (Finset.card_biUnion hF_disj).symm
      _ ≤ T.card := Finset.card_le_card hF_sub
  have hQ_le2 : ∀ ab ∈ B.offDiag, ((T \ B).filter (fun p => p ∈ line[ℝ, ab.1, ab.2])).card ≤ 2 := by
    intro ab hab
    obtain ⟨haB, hbB, hab_ne⟩ := Finset.mem_offDiag.mp hab
    let Q := (T \ B).filter (fun p => p ∈ line[ℝ, ab.1, ab.2])
    change Q.card ≤ 2
    by_contra hgt
    have hge3 : 3 ≤ Q.card := by omega
    obtain ⟨S3, hS3_sub, hS3_card⟩ := Finset.exists_subset_card_eq hge3
    have ha_not : ab.1 ∉ S3 := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hS3_sub h)).1).2 haB
    have hb_not : ab.2 ∉ S3 := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hS3_sub h)).1).2 hbB
    let A : Finset ℝ² := insert ab.1 (insert ab.2 S3)
    have hA_card : A.card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [hab_ne, ha_not]),
          Finset.card_insert_of_notMem hb_not, hS3_card]
    have hA_subT : (A : Set ℝ²) ⊆ (T : Set ℝ²) := by
      intro x hx
      simp only [A, Finset.mem_coe, Finset.mem_insert] at hx ⊢
      rcases hx with hx | hx | hx
      · rw [hx]; exact hBT haB
      · rw [hx]; exact hBT hbB
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hS3_sub hx)).1).1
    have hA_col : Collinear ℝ (A : Set ℝ²) := by
      apply collinear_of_subset_line (a := ab.1) (b := ab.2)
      intro x hx
      simp only [A, Finset.mem_coe, Finset.mem_insert] at hx
      rcases hx with hx | hx | hx
      · rw [hx]; exact left_mem_affineSpan_pair ℝ ab.1 ab.2
      · rw [hx]; exact right_mem_affineSpan_pair ℝ ab.1 ab.2
      · exact (Finset.mem_filter.mp (hS3_sub hx)).2
    exact hT5 (A : Set ℝ²) hA_subT A.finite_toSet (by rw [Set.ncard_coe_finset, hA_card]) hA_col
  have hAnc_ub : 3 * AncInc.card ≤ 2 * B.card ^ 2 * T.card := by
    have hsum : AncInc.card = ∑ ab ∈ B.offDiag, (GoodL.filter (fun L => P L ab)).card := by
      rw [Finset.card_eq_sum_ones]
      simp only [AncInc, Finset.sum_filter, Finset.sum_product_right]
      congr 1; ext ab
      rw [Finset.card_filter]
    rw [hsum, Finset.mul_sum]
    have hper : ∀ ab ∈ B.offDiag, 3 * (GoodL.filter (fun L => P L ab)).card ≤ 2 * T.card := by
      intro ab hab
      let Q := (T \ B).filter (fun p => p ∈ line[ℝ, ab.1, ab.2])
      have hsub : GoodL.filter (fun L => P L ab) ⊆ Q.biUnion (fun p => AllL4.filter (fun L => p ∈ L)) := by
        intro L hL
        obtain ⟨hLg, p, hpTB, hpL, _, _, hpline⟩ := Finset.mem_filter.mp hL
        exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hpTB, hpline⟩,
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hLg).1, hpL⟩⟩
      calc 3 * (GoodL.filter (fun L => P L ab)).card
          ≤ 3 * (Q.biUnion (fun p => AllL4.filter (fun L => p ∈ L))).card :=
            Nat.mul_le_mul_left 3 (Finset.card_le_card hsub)
        _ ≤ 3 * ∑ p ∈ Q, (AllL4.filter (fun L => p ∈ L)).card :=
            Nat.mul_le_mul_left 3 Finset.card_biUnion_le
        _ = ∑ p ∈ Q, 3 * (AllL4.filter (fun L => p ∈ L)).card := Finset.mul_sum _ _ _
        _ ≤ ∑ _p ∈ Q, T.card := Finset.sum_le_sum fun p hp =>
            hLines_through p (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
        _ = Q.card * T.card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 2 * T.card := Nat.mul_le_mul_right T.card (hQ_le2 ab hab)
    have hB_od : B.offDiag.card ≤ B.card ^ 2 := by
      rw [Finset.offDiag_card, sq]
      exact Nat.sub_le _ _
    calc ∑ ab ∈ B.offDiag, 3 * (GoodL.filter (fun L => P L ab)).card
        ≤ ∑ _ab ∈ B.offDiag, 2 * T.card := Finset.sum_le_sum hper
      _ = B.offDiag.card * (2 * T.card) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ B.card ^ 2 * (2 * T.card) := Nat.mul_le_mul_right _ hB_od
      _ = 2 * B.card ^ 2 * T.card := by ring
  have hGood_bound : 24 * GoodL.card ≤ B.card ^ 2 * T.card := by linarith [hAnc_lb, hAnc_ub]
  calc 12 * Tris.card ≤ 12 * (2 * GoodL.card * T.card) := Nat.mul_le_mul_left 12 hTri_bound
    _ = (24 * GoodL.card) * T.card := by ring
    _ ≤ (B.card ^ 2 * T.card) * T.card := Nat.mul_le_mul_right T.card hGood_bound
    _ = B.card ^ 2 * T.card ^ 2 := by ring

end OMA.E101AnchorPencil

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1_H3_R2.H1 := OMA.E101AnchorPencil.step_proof
