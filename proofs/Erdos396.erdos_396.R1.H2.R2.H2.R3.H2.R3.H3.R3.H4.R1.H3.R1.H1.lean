import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R1_H3_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R3.H3.R3.H4.R1.H3.R1.H1

Credit: @DPS0340
-/

namespace W56P_Erdos396_R1H2R2H2R3H2R3H3R3H4R1H3R1H1

theorem sol : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R1_H3_R1.H1 :=
  fun _p _m _a hp hm hdvd => (hp.pow_dvd_iff_le_factorization hm.ne').mp hdvd

end W56P_Erdos396_R1H2R2H2R3H2R3H3R3H4R1H3R1H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R1_H3_R1.H1 :=
  W56P_Erdos396_R1H2R2H2R3H2R3H3R3H4R1H3R1H1.sol
