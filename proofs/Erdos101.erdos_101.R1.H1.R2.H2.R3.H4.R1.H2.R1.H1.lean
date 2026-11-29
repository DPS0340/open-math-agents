import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R1_H2_R1
import Mathlib

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R1_H2_R1.H1 := by
  intro S W0 W1 W2 W3 h0S h1S h2S h3S d01 d02 d03 d12 d13 d23 B hB
  have hpair : ∀ (U V : Finset ℝ²), Disjoint U V →
      (∀ L ∈ B, (U.filter (fun p => p ∈ L)).card = 1 ∧ (V.filter (fun p => p ∈ L)).card = 1) →
      B.card ≤ U.card * V.card := by
    intro U V hUV hUVcard
    have hex : ∀ L ∈ B, ∃ pq ∈ U ×ˢ V, pq.1 ∈ L ∧ pq.2 ∈ L := by
      intro L hL
      obtain ⟨hU1, hV1⟩ := hUVcard L hL
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hU1
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hV1
      have hp' := Finset.mem_filter.mp (hp ▸ Finset.mem_singleton_self p)
      have hq' := Finset.mem_filter.mp (hq ▸ Finset.mem_singleton_self q)
      exact ⟨(p, q), Finset.mem_product.mpr ⟨hp'.1, hq'.1⟩, hp'.2, hq'.2⟩
    choose f hfmem hfp using hex
    have hinj : ∀ L1 (h1 : L1 ∈ B) L2 (h2 : L2 ∈ B), f L1 h1 = f L2 h2 → L1 = L2 := by
      intro L1 h1 L2 h2 heq
      have hm1 := Finset.mem_product.mp (hfmem L1 h1)
      have hp1 := hfp L1 h1
      have hp2 := hfp L2 h2
      rw [← heq] at hp2
      have hne : (f L1 h1).1 ≠ (f L1 h1).2 :=
        fun h => Finset.disjoint_left.mp hUV hm1.1 (h ▸ hm1.2)
      set p := (f L1 h1).1
      set q := (f L1 h1).2
      rcases (hB L1 h1).1.1 with ⟨x1, _, y1, _, _, rfl⟩
      rcases (hB L2 h2).1.1 with ⟨x2, _, y2, _, _, rfl⟩
      have e1 : line[ℝ, p, q] = line[ℝ, x1, y1] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne hp1.1 hp1.2 hne
      have e2 : line[ℝ, p, q] = line[ℝ, x2, y2] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne hp2.1 hp2.2 hne
      exact e1.symm.trans e2
    calc
      B.card ≤ (U ×ˢ V).card := Finset.card_le_card_of_injOn (fun L => if h : L ∈ B then f L h else (0, 0))
        (fun L hL => by dsimp; rw [dif_pos (Finset.mem_coe.mp hL)]; exact Finset.mem_coe.mpr (hfmem L (Finset.mem_coe.mp hL)))
        (fun L1 h1 L2 h2 heq => by
          dsimp at heq
          have h1' : L1 ∈ B := Finset.mem_coe.mp h1
          have h2' : L2 ∈ B := Finset.mem_coe.mp h2
          rw [dif_pos h1', dif_pos h2'] at heq
          exact hinj L1 h1' L2 h2' heq)
      _ = U.card * V.card := Finset.card_product U V
  have hB01 : B.card ≤ W0.card * W1.card := hpair W0 W1 d01 (fun L hL => ⟨(hB L hL).2.1, (hB L hL).2.2.1⟩)
  have hB23 : B.card ≤ W2.card * W3.card := hpair W2 W3 d23 (fun L hL => ⟨(hB L hL).2.2.2.1, (hB L hL).2.2.2.2⟩)
  have hU01 : (W0 ∪ W1).card = W0.card + W1.card := Finset.card_union_of_disjoint d01
  have hU23 : (W2 ∪ W3).card = W2.card + W3.card := Finset.card_union_of_disjoint d23
  have hd0123 : Disjoint (W0 ∪ W1) (W2 ∪ W3) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨d02, d03⟩, ⟨d12, d13⟩⟩
  have hsum : W0.card + W1.card + W2.card + W3.card ≤ S.card := by
    have hsub : (W0 ∪ W1) ∪ (W2 ∪ W3) ⊆ S :=
      Finset.union_subset (Finset.union_subset h0S h1S) (Finset.union_subset h2S h3S)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd0123, hU01, hU23] at hc
    omega
  have hsq01 : 4 * B.card ≤ (W0.card + W1.card) ^ 2 := by
    have : 4 * (W0.card * W1.card) ≤ (W0.card + W1.card) ^ 2 := by
      zify; nlinarith [sq_nonneg ((W0.card : ℤ) - W1.card)]
    omega
  have hsq23 : 4 * B.card ≤ (W2.card + W3.card) ^ 2 := by
    have : 4 * (W2.card * W3.card) ≤ (W2.card + W3.card) ^ 2 := by
      zify; nlinarith [sq_nonneg ((W2.card : ℤ) - W3.card)]
    omega
  have hprod : 4 * ((W0.card + W1.card) * (W2.card + W3.card)) ≤ (W0.card + W1.card + W2.card + W3.card) ^ 2 := by
    zify; nlinarith [sq_nonneg ((W0.card + W1.card : ℤ) - (W2.card + W3.card))]
  have h16 : 16 * B.card ≤ 4 * ((W0.card + W1.card) * (W2.card + W3.card)) := by
    by_cases hle : W0.card + W1.card ≤ W2.card + W3.card
    · have : (W0.card + W1.card) ^ 2 ≤ (W0.card + W1.card) * (W2.card + W3.card) := by nlinarith
      omega
    · have : (W2.card + W3.card) ^ 2 ≤ (W0.card + W1.card) * (W2.card + W3.card) := by nlinarith
      omega
  have hS : (W0.card + W1.card + W2.card + W3.card) ^ 2 ≤ S.card ^ 2 := Nat.pow_le_pow_left hsum 2
  omega
