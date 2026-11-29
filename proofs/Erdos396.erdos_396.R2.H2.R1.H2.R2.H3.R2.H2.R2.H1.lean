import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R2
import Mathlib


namespace OMA.Mod396Master

theorem mod_eq_of_dvd_sub : ∀ n p i : ℕ, i < p → i ≤ n → p ∣ n - i → n % p = i := by
  intro n p i hip hin ⟨c, hc⟩
  have hn : n = i + p * c := by omega
  rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hip]

end OMA.Mod396Master


theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R2.H1 := OMA.Mod396Master.mod_eq_of_dvd_sub
