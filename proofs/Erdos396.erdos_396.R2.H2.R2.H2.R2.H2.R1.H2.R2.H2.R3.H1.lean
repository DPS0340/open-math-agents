import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R3

/-!
# Proof of Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R2.H2.R3.H1

Counting base-`p` numbers `< p ^ d` whose digits all satisfy `2 * digit < p`
by induction on `d` using the injective split `c ↦ (c / p ^ d, c % p ^ d)`.
-/

namespace OMA.Proof_Erdos396_Up91752_H1

open Finset
open scoped Classical

private lemma digit_mod_pow (p d r u : ℕ) (hp : 0 < p) (hr : r < d) :
    ((u % p ^ d) / p ^ r) % p = (u / p ^ r) % p := by
  have hpr_pos : 0 < p ^ r := pow_pos hp r
  have hpr_dvd : p ^ (r + 1) ∣ p ^ d := Nat.pow_dvd_pow p (by omega)
  have h1 : (u % p ^ d) % p ^ (r + 1) = u % p ^ (r + 1) := Nat.mod_mod_of_dvd u hpr_dvd
  have h2 : ∀ a : ℕ, (a % p ^ (r + 1)) / p ^ r = (a / p ^ r) % p := by
    intro a
    have hdiv := Nat.div_add_mod a (p ^ (r + 1))
    have hmod_lt := Nat.mod_lt a (pow_pos hp (r + 1))
    have ha_div : a / p ^ r = (a % p ^ (r + 1)) / p ^ r + p * (a / p ^ (r + 1)) := by
      have hmul : p ^ (r + 1) * (a / p ^ (r + 1)) = p ^ r * (p * (a / p ^ (r + 1))) := by
        rw [pow_succ]; ring
      conv_lhs => rw [← hdiv, add_comm, hmul]
      exact Nat.add_mul_div_left _ _ hpr_pos
    rw [ha_div, Nat.add_mul_mod_self_left]
    have hlt_p : (a % p ^ (r + 1)) / p ^ r < p := by
      rw [Nat.div_lt_iff_lt_mul hpr_pos, ← pow_succ']; exact hmod_lt
    exact (Nat.mod_eq_of_lt hlt_p).symm
  rw [← h2 (u % p ^ d), h1, h2 u]

private lemma low_digits_card (p d : ℕ) (hp : 2 ≤ p) :
    ((range (p ^ d)).filter fun c => ∀ r ∈ range d, 2 * ((c / p ^ r) % p) < p).card ≤
      ((p + 1) / 2) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    let P1 (c : ℕ) : Prop := ∀ r ∈ range (d + 1), 2 * ((c / p ^ r) % p) < p
    let P0 (c : ℕ) : Prop := ∀ r ∈ range d, 2 * ((c / p ^ r) % p) < p
    let S1 := @Finset.filter ℕ P1 (fun _ => Classical.propDecidable _) (range (p ^ (d + 1)))
    let S0 := @Finset.filter ℕ P0 (fun _ => Classical.propDecidable _) (range (p ^ d))
    have hmem1 : ∀ c, c ∈ S1 ↔ c < p ^ (d + 1) ∧ P1 c := by
      intro c; dsimp only [S1]
      rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _), Finset.mem_range]
    have hmem0 : ∀ c, c ∈ S0 ↔ c < p ^ d ∧ P0 c := by
      intro c; dsimp only [S0]
      rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _), Finset.mem_range]
    have hpd_pos : 0 < p ^ d := pow_pos (by omega) d
    have hinj : Set.InjOn (fun c => (c / p ^ d, c % p ^ d)) (S1 : Set ℕ) := by
      intro c₁ _ c₂ _ heq
      have h1 : c₁ / p ^ d = c₂ / p ^ d := (Prod.mk.inj heq).1
      have h2 : c₁ % p ^ d = c₂ % p ^ d := (Prod.mk.inj heq).2
      have hd1 := Nat.div_add_mod c₁ (p ^ d)
      have hd2 := Nat.div_add_mod c₂ (p ^ d)
      rw [h1, h2] at hd1
      exact hd1.symm.trans hd2
    have himg : S1.image (fun c => (c / p ^ d, c % p ^ d)) ⊆ range ((p + 1) / 2) ×ˢ S0 := by
      intro x hx
      rcases mem_image.mp hx with ⟨c, hcS1, rfl⟩
      rcases (hmem1 c).mp hcS1 with ⟨hc_lt', hc_dig⟩
      have hq_lt : c / p ^ d < p := by
        rw [pow_succ] at hc_lt'
        exact (Nat.div_lt_iff_lt_mul hpd_pos).mpr (by simpa [mul_comm] using hc_lt')
      have htop : 2 * (c / p ^ d) < p := by
        have h := hc_dig d (mem_range.mpr (Nat.lt_succ_self d))
        rwa [Nat.mod_eq_of_lt hq_lt] at h
      refine mem_product.mpr ⟨mem_range.mpr (by omega),
        (hmem0 (c % p ^ d)).mpr ⟨Nat.mod_lt c hpd_pos, ?_⟩⟩
      intro r hr
      have hrd : r < d := mem_range.mp hr
      rw [digit_mod_pow p d r c (by omega) hrd]
      exact hc_dig r (mem_range.mpr (by omega))
    have hS0_le : S0.card ≤ ((p + 1) / 2) ^ d := by
      convert ih using 2
      ext c; simp only [hmem0, P0, Finset.mem_filter, Finset.mem_range]
    have hS1 : S1.card ≤ ((p + 1) / 2) ^ (d + 1) :=
      calc S1.card = (S1.image (fun c => (c / p ^ d, c % p ^ d))).card :=
            (card_image_of_injOn hinj).symm
        _ ≤ (range ((p + 1) / 2) ×ˢ S0).card := card_le_card himg
        _ = ((p + 1) / 2) * S0.card := by rw [card_product, card_range]
        _ ≤ ((p + 1) / 2) * ((p + 1) / 2) ^ d := Nat.mul_le_mul_left _ hS0_le
        _ = ((p + 1) / 2) ^ (d + 1) := (pow_succ' _ _).symm
    convert hS1 using 2
    ext c; simp only [hmem1, P1, Finset.mem_filter, Finset.mem_range]

theorem solution_aux :
    OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R3.H1 := by
  intro p d hp
  convert low_digits_card p d hp using 2
  try (ext c; simp only [Finset.mem_filter, Finset.mem_range])

end OMA.Proof_Erdos396_Up91752_H1

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R3.H1 :=
  OMA.Proof_Erdos396_Up91752_H1.solution_aux
