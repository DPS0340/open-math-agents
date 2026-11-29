import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R3
import Mathlib

namespace OMA.Batch28_DigitAP

private lemma mod_pow_succ_ge (m p s : ℕ) (hp : 0 < p) :
    p ^ s * ((m / p ^ s) % p) ≤ m % p ^ (s + 1) := by
  have hps : 0 < p ^ s := pow_pos hp s
  have h1 : m = p ^ s * (m / p ^ s) + m % p ^ s := (Nat.div_add_mod m (p ^ s)).symm
  have h2 : m / p ^ s = p * ((m / p ^ s) / p) + (m / p ^ s) % p := (Nat.div_add_mod (m / p ^ s) p).symm
  have h3 : m = p ^ (s + 1) * ((m / p ^ s) / p) + (p ^ s * ((m / p ^ s) % p) + m % p ^ s) := by
    calc m = p ^ s * (p * ((m / p ^ s) / p) + (m / p ^ s) % p) + m % p ^ s := by rw [← h2, ← h1]
      _ = p ^ (s + 1) * ((m / p ^ s) / p) + (p ^ s * ((m / p ^ s) % p) + m % p ^ s) := by rw [pow_succ]; ring
  have hlt : p ^ s * ((m / p ^ s) % p) + m % p ^ s < p ^ (s + 1) := by
    have hm1 : m % p ^ s < p ^ s := Nat.mod_lt m hps
    have hm2 : (m / p ^ s) % p + 1 ≤ p := Nat.mod_lt _ hp
    have : p ^ s * ((m / p ^ s) % p) + p ^ s ≤ p ^ s * p := by
      calc p ^ s * ((m / p ^ s) % p) + p ^ s = p ^ s * ((m / p ^ s) % p + 1) := by ring
        _ ≤ p ^ s * p := Nat.mul_le_mul_left _ hm2
    rw [pow_succ]; omega
  conv_rhs => rw [h3, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  exact Nat.le_add_right _ _

end OMA.Batch28_DigitAP

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R3.H1 := by
  classical
  constructor
  · intro m p hp hm
    refine Finset.card_le_card_of_injOn (fun s => s + 1) ?_ (fun _ _ _ _ h => by dsimp only at h; omega)
    intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hs ⊢
    obtain ⟨hs_lt, hdig⟩ := hs
    have hcarry : p ^ (s + 1) ≤ 2 * (m % p ^ (s + 1)) := by
      have h1 := OMA.Batch28_DigitAP.mod_pow_succ_ge m p s hp.pos
      have h2 : p ^ (s + 1) = p ^ s * p := pow_succ p s
      have h3 : p ^ s * p ≤ p ^ s * (2 * ((m / p ^ s) % p)) := Nat.mul_le_mul_left _ hdig
      linarith
    have hlog : s + 1 ≤ Nat.log p (2 * m) :=
      Nat.le_log_of_pow_le hp.one_lt (le_trans hcarry (Nat.mul_le_mul_left 2 (Nat.mod_le m (p ^ (s + 1)))))
    exact ⟨⟨by omega, by omega⟩, hcarry⟩
  · intro k Q r d M hQ hd hT
    obtain ⟨T, hTM, hTcard⟩ := hT
    have hT1 : 1 ≤ T := le_trans (le_max_right M 1) hTM
    have hTM' : M ≤ T := le_trans (le_max_left M 1) hTM
    refine ⟨Q * T + r, ?_, ?_⟩
    · have : T ≤ Q * T := Nat.le_mul_of_pos_left T hQ
      omega
    · have hinj :
          ((Finset.range T).filter fun t => ∀ i ∈ Finset.range (k + 2),
            ∀ p : ℕ, p.Prime → p ∣ Q * t + r + i + 1 →
              (Q * t + r + i + 1).factorization p ≤
                ((Finset.Ico 1 (Nat.log p (2 * (Q * t + r + i + 1)) + 1)).filter
                  (fun j => p ^ j ≤ 2 * ((Q * t + r + i + 1) % p ^ j))).card).card ≤
          ((Finset.range (Q * T + r)).filter fun a => ∀ i ∈ Finset.range (k + 2),
            ∀ p : ℕ, p.Prime → p ∣ a + i + 1 →
              (a + i + 1).factorization p ≤
                ((Finset.Ico 1 (Nat.log p (2 * (a + i + 1)) + 1)).filter
                  (fun j => p ^ j ≤ 2 * ((a + i + 1) % p ^ j))).card).card := by
        refine Finset.card_le_card_of_injOn (fun t => Q * t + r) ?_ ?_
        · intro t ht
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht ⊢
          refine ⟨?_, ht.2⟩
          have : Q * t < Q * T := Nat.mul_lt_mul_of_pos_left ht.1 hQ
          omega
        · intro t1 _ t2 _ h
          dsimp only at h
          exact Nat.eq_of_mul_eq_mul_left hQ (by omega)
      have hQT : Q * T + r ≤ (Q + r) * T := by
        have hrT : r ≤ r * T := Nat.le_mul_of_pos_right r hT1
        nlinarith
      calc Q * T + r ≤ (Q + r) * T := hQT
        _ ≤ (Q + r) * (d * ((Finset.range T).filter _).card) := Nat.mul_le_mul_left _ hTcard
        _ = (Q + r) * d * ((Finset.range T).filter _).card := by ring
        _ ≤ (Q + r) * d * ((Finset.range (Q * T + r)).filter _).card :=
            Nat.mul_le_mul_left _ hinj
