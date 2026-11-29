import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H1_R1_H3_R1
import Mathlib

/-!
Proof of `Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R3.H1.R1.H3.R1.H2`:
Positivity of normalized density `(E.card : ℝ) / (q : ℝ)` for `2 ≤ q` and `0 < (E.card : ℝ)`.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H1_R1_H3_R1.H2 :=
  fun q hq _ _ hE => div_pos hE (by exact_mod_cast (show 0 < q by omega))
