import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R2
import Mathlib

-- Credit: @DPS0340

namespace OMA.Proof_Erdos142_Up75473_H1

open Finset Erdos142

private theorem choose_three_factor (b : ℕ) :
    6 * b.choose 3 = b * (b - 1) * (b - 2) := by
  simpa [Nat.descFactorial_succ, Nat.factorial_succ, Nat.mul_comm, Nat.mul_left_comm,
    Nat.mul_assoc] using (Nat.descFactorial_eq_factorial_mul_choose b 3).symm

private theorem triple_alteration {α ι : Type*} [DecidableEq α]
    (B : Finset α) (G : Finset ι) (edge : ι → Finset α) (A : ℕ)
    (hsub : ∀ e ∈ G, edge e ⊆ B) (hcard : ∀ e ∈ G, (edge e).card = 3)
    (hremove : ∀ S ⊆ B, S.card ≤ A + (G.filter (fun e => edge e ⊆ S)).card) :
    B.card ^ 3 ≤ 64 * A ^ 2 * (B.card + G.card) := by
  classical
  by_cases hsmall : B.card ≤ 4 * A
  · have h := Nat.mul_le_mul_left B.card (Nat.pow_le_pow_left hsmall 2)
    nlinarith
  have ha : 0 < A := by
    by_contra! h
    have hz : A = 0 := by omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
    have hempty : G.filter (fun e => edge e ⊆ {v}) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨heg, hs⟩ := Finset.mem_filter.mp he
      have hle := Finset.card_le_card hs
      simp [hcard e heg] at hle
    have hbad := hremove {v} (Finset.singleton_subset_iff.mpr hv)
    rw [hempty, hz] at hbad
    simp at hbad
  let t := 3 * A
  have ht : 3 ≤ t := by dsimp [t]; omega
  have htb : t ≤ B.card := by dsimp [t]; omega
  have hdouble :
      ∑ S ∈ B.powersetCard t, (G.filter (fun e => edge e ⊆ S)).card =
      ∑ e ∈ G, ((B.powersetCard t).filter (fun S => edge e ⊆ S)).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
  have hmass : 2 * A * B.card.choose t ≤ G.card * (B.card - 3).choose (t - 3) := by
    calc
      _ = ∑ _S ∈ B.powersetCard t, 2 * A := by simp [Nat.mul_comm]
      _ ≤ ∑ S ∈ B.powersetCard t, (G.filter (fun e => edge e ⊆ S)).card := by
        apply Finset.sum_le_sum
        intro S hS
        obtain ⟨hs, hsize⟩ := Finset.mem_powersetCard.mp hS
        have hu := hremove S hs
        dsimp [t] at hsize
        omega
      _ = _ := by
        rw [hdouble]
        apply Finset.sum_const_nat
        intro e he
        rw [Finset.card_filter_powersetCard_subset _ _ _ (hsub e he) (by simpa [hcard e he] using ht)]
        rw [hcard e he]
  have htriple : 2 * A * B.card.choose 3 ≤ G.card * t.choose 3 := by
    refine Nat.le_of_mul_le_mul_right (c := (B.card - 3).choose (t - 3)) ?_
      (Nat.choose_pos (by omega))
    calc
      _ = 2 * A * (B.card.choose t * t.choose 3) := by rw [Nat.choose_mul ht]; ring
      _ ≤ _ := by
        have hi := Nat.mul_le_mul_right (t.choose 3) hmass
        simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hi
  have hfall : 2 * A * (B.card * (B.card - 1) * (B.card - 2)) ≤ G.card * t ^ 3 := by
    calc
      _ = 6 * (2 * A * B.card.choose 3) := by rw [← choose_three_factor]; ring
      _ ≤ 6 * (G.card * t.choose 3) := Nat.mul_le_mul_left _ htriple
      _ = G.card * (t * (t - 1) * (t - 2)) := by rw [← choose_three_factor]; ring
      _ ≤ G.card * t ^ 3 := by
        apply Nat.mul_le_mul_left
        rw [pow_succ, pow_two]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.sub_le _ _)
  have hscale : B.card ^ 3 ≤ 4 * (B.card * (B.card - 1) * (B.card - 2)) := by
    have h1 : B.card ≤ 2 * (B.card - 1) := by omega
    have h2 : B.card ≤ 2 * (B.card - 2) := by omega
    have hh := Nat.mul_le_mul_left B.card (Nat.mul_le_mul h1 h2)
    nlinarith
  have hbound : B.card ^ 3 ≤ 54 * A ^ 2 * G.card := by
    refine Nat.le_of_mul_le_mul_left (c := 2 * A) ?_ (by omega)
    calc
      _ ≤ 2 * A * (4 * (B.card * (B.card - 1) * (B.card - 2))) := Nat.mul_le_mul_left _ hscale
      _ = 4 * (2 * A * (B.card * (B.card - 1) * (B.card - 2))) := by ring
      _ ≤ 4 * (G.card * t ^ 3) := Nat.mul_le_mul_left _ hfall
      _ = _ := by dsimp [t]; ring
  nlinarith

private theorem card_no_triple {N : ℕ} (X : Finset ℕ) (hX : X ⊆ Finset.Icc 1 N)
    (hfree : ∀ a d : ℕ, 0 < d → a ∈ X → a + d ∈ X → a + 2 * d ∉ X) :
    X.card ≤ Erdos142.r 3 N := by
  apply le_csSup
  · refine ⟨(Finset.Icc 1 N).card, ?_⟩
    rintro x ⟨s, hs, -, rfl⟩
    exact Finset.card_le_card hs
  refine ⟨X, hX, ?_, rfl⟩
  rintro s hs ⟨a, d, hsize, heq⟩
  exfalso
  have hin (j : ℕ) (hj : j < 3) : a + j * d ∈ s := by
    rw [heq]
    exact ⟨j, by exact_mod_cast hj, by simp [smul_eq_mul]⟩
  by_cases hd : d = 0
  · subst d
    have hone : s = {a} := by
      apply Set.Subset.antisymm
      · rw [heq]
        rintro z ⟨i, -, rfl⟩
        simp
      · simpa using hin 0 (by omega)
    rw [hone] at hsize
    norm_num at hsize
  apply hfree a d (by omega)
  · simpa using hs (hin 0 (by omega))
  · simpa using hs (hin 1 (by omega))
  · exact hs (hin 2 (by omega))

private theorem one_color_alteration (N : ℕ) (A : Finset ℕ) (E : Finset (ℕ × ℕ))
    (hA : A ⊆ Finset.Icc 1 N)
    (hcover : ∀ x d : ℕ, 0 < d → x ∈ A → x + d ∈ A → x + 2 * d ∈ A → (x, d) ∈ E) :
    A.card ^ 3 ≤ 64 * (Erdos142.r 3 N) ^ 2 * (A.card + E.card) := by
  classical
  let edge (e : ℕ × ℕ) : Finset ℕ := {e.1, e.1 + e.2, e.1 + 2 * e.2}
  let G := E.filter fun e => 0 < e.2 ∧ edge e ⊆ A
  have hsub (e) (he : e ∈ G) : edge e ⊆ A := (Finset.mem_filter.mp he).2.2
  have hcard (e) (he : e ∈ G) : (edge e).card = 3 := by
    have hd : 0 < e.2 := (Finset.mem_filter.mp he).2.1
    have h1 : e.1 ≠ e.1 + e.2 := by omega
    have h2 : e.1 ≠ e.1 + 2 * e.2 := by omega
    have h3 : e.1 + e.2 ≠ e.1 + 2 * e.2 := by omega
    dsimp [edge]
    rw [Finset.card_insert_of_notMem (by simpa only [Finset.mem_insert, Finset.mem_singleton] using not_or_intro h1 h2),
      Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using h3)]
    simp
  have hremove (S : Finset ℕ) (hS : S ⊆ A) :
      S.card ≤ Erdos142.r 3 N + (G.filter (fun e => edge e ⊆ S)).card := by
    let bad := G.filter fun e => edge e ⊆ S
    let T := S \ bad.image Prod.fst
    have hTS : T ⊆ S := Finset.sdiff_subset
    have hT : T.card ≤ Erdos142.r 3 N := by
      apply card_no_triple _ (hTS.trans (hS.trans hA))
      intro a d hd ha hb hc
      have hex : (a, d) ∈ E := hcover a d hd (hS (hTS ha)) (hS (hTS hb)) (hS (hTS hc))
      have hsEdge : edge (a, d) ⊆ S := by
        simpa only [edge, Finset.insert_subset_iff, Finset.singleton_subset_iff] using
          (And.intro (hTS ha) (And.intro (hTS hb) (hTS hc)))
      have hbad : (a, d) ∈ bad := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hex, hd, hsEdge.trans hS⟩, hsEdge⟩
      exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_image.mpr ⟨(a, d), hbad, rfl⟩)
    exact (Finset.card_le_card_sdiff_add_card (s := S) (t := bad.image Prod.fst)).trans
      (Nat.add_le_add hT Finset.card_image_le)
  exact (triple_alteration A G edge _ hsub hcard hremove).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Finset.card_le_card (Finset.filter_subset _ _)) _))

private theorem cubic_of_fiber_bound {N L : ℕ}
    (altBound : ∀ (N : ℕ) (A : Finset ℕ) (E : Finset (ℕ × ℕ)), A ⊆ Icc 1 N →
      (∀ x d : ℕ, 0 < d → x ∈ A → x + d ∈ A → x + 2 * d ∈ A → (x, d) ∈ E) →
      A.card ^ 3 ≤ 64 * (r 3 N) ^ 2 * (A.card + E.card))
    (A T : Finset ℕ) (nt : T.card ≤ L) (pos : 0 < N) (bounds : A ⊆ Icc 1 N)
    (cap : ∀ h < 2 * N + 1, h ∉ T → ∀ b < 2,
      ((((range (N + 1)).filter (fun d =>
      0 < d ∧ 3 * d ≤ h ∧ h - 3 * d ∈ A ∧ h - 2 * d ∈ A ∧ h - d ∈ A))).filter (fun d => d.factorization 3 % 2 = b)).card ≤ L) :
    A.card ^ 3 ≤ 64 * (1 + 8 * L) * N * (Erdos142.r 3 N) ^ 2 := by
  classical
  let F (h : ℕ) := (((range (N + 1)).filter (fun d =>
      0 < d ∧ 3 * d ≤ h ∧ h - 3 * d ∈ A ∧ h - 2 * d ∈ A ∧ h - d ∈ A))).image fun d => (h - 3 * d, d)
  let E := (range (2 * N + 1)).biUnion F
  have bound (h : ℕ) (hh : h < 2 * N + 1) (ht : h ∉ T) : (((range (N + 1)).filter (fun d =>
      0 < d ∧ 3 * d ≤ h ∧ h - 3 * d ∈ A ∧ h - 2 * d ∈ A ∧ h - d ∈ A))).card ≤ 2 * L := by
    let G := ((range (N + 1)).filter (fun d =>
      0 < d ∧ 3 * d ≤ h ∧ h - 3 * d ∈ A ∧ h - 2 * d ∈ A ∧ h - d ∈ A))
    have split := G.card_filter_add_card_filter_not (fun d => d.factorization 3 % 2 = 0)
    have equality : G.filter (fun d => ¬ d.factorization 3 % 2 = 0) = G.filter (fun d => d.factorization 3 % 2 = 1) := by
      ext d
      simp only [mem_filter, show (¬ d.factorization 3 % 2 = 0) ↔ d.factorization 3 % 2 = 1 by omega]
    rw [equality] at split
    have g0 := cap h hh ht 0 (by decide)
    have g1 := cap h hh ht 1 (by decide)
    change (G.filter _).card ≤ L at g0 g1
    change G.card ≤ 2 * L
    omega
  have outside : E ⊆ ((range (2 * N + 1) \ T).biUnion F) ∪ (T.biUnion F) := by
    intro u hu
    obtain ⟨h, hh, hf⟩ := mem_biUnion.mp hu
    by_cases ht : h ∈ T
    · exact mem_union_right _ (mem_biUnion.mpr ⟨h, ht, hf⟩)
    · exact mem_union_left _ (mem_biUnion.mpr ⟨h, mem_sdiff.mpr ⟨hh, ht⟩, hf⟩)
  have low : ((range (2 * N + 1) \ T).biUnion F).card ≤ (2 * N + 1) * (2 * L) := calc
    _ ≤ ∑ h ∈ range (2 * N + 1) \ T, (F h).card := card_biUnion_le
    _ ≤ ∑ _h ∈ range (2 * N + 1) \ T, 2 * L := by
      apply sum_le_sum
      intro h hh
      obtain ⟨hr, ht⟩ := mem_sdiff.mp hh
      exact card_image_le.trans (bound _ (mem_range.mp hr) ht)
    _ = (range (2 * N + 1) \ T).card * (2 * L) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans_eq (card_range _))
  have high : (T.biUnion F).card ≤ L * (N + 1) := calc
    _ ≤ ∑ h ∈ T, (F h).card := card_biUnion_le
    _ ≤ ∑ _h ∈ T, (N + 1) := by
      apply sum_le_sum
      intro h _
      exact card_image_le.trans ((card_filter_le ..).trans_eq (card_range _))
    _ = T.card * (N + 1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ nt
  have total : E.card ≤ (2 * N + 1) * (2 * L) + L * (N + 1) :=
    (card_le_card outside).trans ((card_union_le ..).trans (Nat.add_le_add low high))
  have cover (x d : ℕ) (hd : 0 < d) (hx : x ∈ A) (h1 : x + d ∈ A) (h2 : x + 2 * d ∈ A) : (x, d) ∈ E := by
    have xmax := (mem_Icc.mp (bounds h2)).2
    apply mem_biUnion.mpr
    refine ⟨x + 3 * d, mem_range.mpr (by omega), ?_⟩
    apply mem_image.mpr
    refine ⟨d, mem_filter.mpr ⟨mem_range.mpr (by omega), hd, by omega, ?_, ?_, ?_⟩, ?_⟩
    · simpa only [show x + 3 * d - 3 * d = x by omega] using hx
    · simpa only [show x + 3 * d - 2 * d = x + d by omega] using h1
    · simpa only [show x + 3 * d - d = x + 2 * d by omega] using h2
    · simp
  have alt := altBound N A E bounds cover
  have card := Finset.card_le_card bounds
  have small : A.card ≤ N := by simpa using card
  have lim : A.card + E.card ≤ (1 + 8 * L) * N := calc
    _ ≤ N + ((2 * N + 1) * (2 * L) + L * (N + 1)) := Nat.add_le_add small total
    _ ≤ N + ((3 * N) * (2 * L) + L * (2 * N)) := Nat.add_le_add_left
      (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_left _ (by omega))) _
    _ = _ := by ring
  calc
    _ ≤ 64 * (Erdos142.r 3 N) ^ 2 * (A.card + E.card) := by simpa using alt
    _ ≤ 64 * (Erdos142.r 3 N) ^ 2 * ((1 + 8 * L) * N) := Nat.mul_le_mul_left _ lim
    _ = _ := by ring

theorem solution_aux :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R2.H1 := by
  intro N L A T nt pos bounds cap
  exact cubic_of_fiber_bound one_color_alteration A T nt pos bounds cap

end OMA.Proof_Erdos142_Up75473_H1

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R2.H1 :=
  OMA.Proof_Erdos142_Up75473_H1.solution_aux
