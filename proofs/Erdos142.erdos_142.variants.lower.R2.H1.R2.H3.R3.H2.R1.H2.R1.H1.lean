import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3_H2_R1_H2_R1

/-!
# Proof of Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R3.H2.R1.H2.R1.H1

By Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`), for any `j ≥ 1` there is a prime
`p ∈ (2 ^ (j + 1), 2 ^ (j + 2)]`. Since `Erdos142.r k (2 ^ j)` is the supremum of a nonempty
bounded set of cardinalities, it is attained by a `k`-AP-free subset `S ⊆ Finset.Icc 1 (2 ^ j)`.
Reducing `S` modulo `p` is injective (`2 ^ j < p`), producing `E ⊆ ZMod p` with
`E.card = Erdos142.r k (2 ^ j)`. Any nontrivial `k`-AP in `E` can be oriented so its step `d'`
satisfies `0 < d'.val ≤ p / 2`; since `2 ^ j + p / 2 < p`, consecutive steps never wrap modulo `p`,
yielding an ordinary `k`-AP inside `S` and contradicting `(S : Set ℕ).IsAPOfLengthFree k`.
-/

namespace OMA.Proof_Erdos142_Up92927_H1

open Erdos142 Finset

theorem solution_aux :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3_H2_R1_H2_R1.H1 := by
  classical
  intro k j hk hj
  obtain ⟨p, hp_prime, hp_gt, hp_le2⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (2 ^ (j + 1)) (by positivity)
  have hp_le : p ≤ 2 ^ (j + 2) := by
    have h2 : 2 * 2 ^ (j + 1) = 2 ^ (j + 2) := by ring
    omega
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  have h2j_pos : 0 < 2 ^ j := by positivity
  have h2j1 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  have h2j_lt_p : 2 ^ j < p := by omega
  have hno_wrap : 2 ^ j + p / 2 < p := by omega
  have hattain : ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 (2 ^ j) ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = Erdos142.r k (2 ^ j) := by
    unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
    let Mset : Set ℕ := {x | ∃ S : Finset ℕ,
      ∃ (_ : S ⊆ Finset.Icc 1 (2 ^ j)) (_ : (S : Set ℕ).IsAPOfLengthFree k), S.card = x}
    have hne : Mset.Nonempty := by
      refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
      intro t ht hAP
      obtain ⟨a, d, _, heq⟩ := hAP
      have ha_t : a ∈ t := by
        rw [heq]
        exact ⟨0, by exact_mod_cast (by omega : 0 < k), by simp⟩
      exact False.elim (Set.notMem_empty a (by simpa using ht ha_t))
    have hbdd : BddAbove Mset := by
      refine ⟨2 ^ j, ?_⟩
      rintro _ ⟨U, hU, -, rfl⟩
      exact (Finset.card_le_card hU).trans_eq (by simp [Nat.card_Icc])
    obtain ⟨S, hSsub, hSfree, hScard⟩ := Nat.sSup_mem hne hbdd
    exact ⟨S, hSsub, hSfree, hScard⟩
  obtain ⟨S, hSsub, hSfree, hScard⟩ := hattain
  let E : Finset (ZMod p) := S.image (fun x : ℕ => (x : ZMod p))
  have hinj_mod : Set.InjOn (fun x : ℕ => (x : ZMod p)) (S : Set ℕ) := by
    intro x hx y hy hxy
    dsimp only at hxy
    have hx_le : x ≤ 2 ^ j := (Finset.mem_Icc.mp (hSsub (Finset.mem_coe.mp hx))).2
    have hy_le : y ≤ 2 ^ j := (Finset.mem_Icc.mp (hSsub (Finset.mem_coe.mp hy))).2
    have hval := congrArg ZMod.val hxy
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    exact hval
  have hE_card : E.card = Erdos142.r k (2 ^ j) := by
    rw [Finset.card_image_of_injOn hinj_mod, hScard]
  refine ⟨p, hp_prime, hp_gt, hp_le, E, hE_card, ?_⟩
  rintro ⟨a, d, hd_ne, hmem⟩
  have horiented : ∃ a' d' : ZMod p, d' ≠ 0 ∧ d'.val ≤ p / 2 ∧
      ∀ i : ℕ, i < k → a' + (i : ZMod p) * d' ∈ E := by
    by_cases hle : d.val ≤ p / 2
    · exact ⟨a, d, hd_ne, hle, hmem⟩
    · refine ⟨a + ((k - 1 : ℕ) : ZMod p) * d, -d, neg_ne_zero.mpr hd_ne, ?_, ?_⟩
      · have hd_lt : d.val < p := d.val_lt
        have hneg_lt : (-d).val < p := (-d).val_lt
        have hd_pos : 0 < d.val := by
          by_contra h0
          have hv0 : d.val = 0 := by omega
          exact hd_ne (by simpa [hv0] using (ZMod.natCast_zmod_val d).symm)
        have hneg_pos : 0 < (-d).val := by
          by_contra h0
          have hv0 : (-d).val = 0 := by omega
          exact (neg_ne_zero.mpr hd_ne) (by simpa [hv0] using (ZMod.natCast_zmod_val (-d)).symm)
        have hsum_mod : (d.val + (-d).val) % p = 0 := by
          have h0 : (d + -d).val = 0 := by simp
          rwa [ZMod.val_add] at h0
        have hdvd : p ∣ d.val + (-d).val := Nat.dvd_of_mod_eq_zero hsum_mod
        obtain ⟨q, hq⟩ := hdvd
        have hq1 : q = 1 := by nlinarith
        rw [hq1, mul_one] at hq
        omega
      · intro i hi
        have hidx : a + ((k - 1 : ℕ) : ZMod p) * d + (i : ZMod p) * (-d) =
            a + ((k - 1 - i : ℕ) : ZMod p) * d := by
          rw [Nat.cast_sub (by omega : i ≤ k - 1)]
          ring
        rw [hidx]
        exact hmem (k - 1 - i) (by omega)
  obtain ⟨a', d', hd'_ne, hd'_le, hmem'⟩ := horiented
  have hd'_pos : 0 < d'.val := by
    by_contra h0
    have hv0 : d'.val = 0 := by omega
    exact hd'_ne (by simpa [hv0] using (ZMod.natCast_zmod_val d').symm)
  have hval_mem : ∀ z ∈ E, z.val ∈ S ∧ z.val ≤ 2 ^ j := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hxS, rfl⟩
    have hx_le : x ≤ 2 ^ j := (Finset.mem_Icc.mp (hSsub hxS)).2
    rw [ZMod.val_natCast_of_lt (by omega)]
    exact ⟨hxS, hx_le⟩
  have hlift : ∀ i : ℕ, i < k → (a' + (i : ZMod p) * d').val = a'.val + i * d'.val := by
    intro i
    induction i with
    | zero =>
      intro _
      simp
    | succ i ih =>
      intro hi
      have hi_lt : i < k := by omega
      have hprev := ih hi_lt
      have hprev_le : (a' + (i : ZMod p) * d').val ≤ 2 ^ j :=
        (hval_mem _ (hmem' i hi_lt)).2
      have hstep_eq : a' + ((i + 1 : ℕ) : ZMod p) * d' = (a' + (i : ZMod p) * d') + d' := by
        push_cast
        ring
      rw [hstep_eq, ZMod.val_add, Nat.mod_eq_of_lt (by omega), hprev]
      ring
  have hS_ap : ∀ i < k, a'.val + i * d'.val ∈ S := by
    intro i hi
    rw [← hlift i hi]
    exact (hval_mem _ (hmem' i hi)).1
  let f : ℕ → ℕ := fun i => a'.val + i * d'.val
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ heq
    dsimp only [f] at heq
    exact Nat.eq_of_mul_eq_mul_right hd'_pos (by omega)
  let U : Finset ℕ := (Finset.range k).image f
  have hU_sub : (U : Set ℕ) ⊆ (S : Set ℕ) := by
    intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i, hi, rfl⟩
    exact Finset.mem_coe.mpr (hS_ap i (Finset.mem_range.mp hi))
  have hU_card : U.card = k := by
    rw [Finset.card_image_of_injOn (fun x _ y _ h => hf_inj h), Finset.card_range]
  have hU_AP : (U : Set ℕ).IsAPOfLength k := by
    refine ⟨a'.val, d'.val, by simp [hU_card], ?_⟩
    ext x
    simp [U, f]
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast (by omega : 1 < k)
  exact hk'.not_ge (hSfree (U : Set ℕ) hU_sub hU_AP)

end OMA.Proof_Erdos142_Up92927_H1

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3_H2_R1_H2_R1.H1 :=
  OMA.Proof_Erdos142_Up92927_H1.solution_aux
