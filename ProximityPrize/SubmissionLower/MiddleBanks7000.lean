import ProximityPrize.SubmissionLower.MiddleWitness7029
import ProximityPrize.SubmissionLower.MiddleBanks7000W1
import ProximityPrize.SubmissionLower.MiddleBanks7000W2
import ProximityPrize.SubmissionLower.MiddleBanks7000W3
import ProximityPrize.SubmissionLower.MiddleBanks7000W4
import ProximityPrize.SubmissionLower.MiddleBanks7000W5
import ProximityPrize.SubmissionLower.MiddleBanks7000W6
import ProximityPrize.SubmissionLower.MiddleBanks7000W7
import ProximityPrize.SubmissionLower.MiddleBanks7000W8
import ProximityPrize.SubmissionLower.MiddleBanks7000W9

set_option autoImplicit false
namespace Koala7000.MiddleBanks
open K1 (K)

theorem win_ok (i : Fin 9) : windowCheck (win i) = true := by
  fin_cases i
  · exact win1_ok
  · exact win2_ok
  · exact win3_ok
  · exact win4_ok
  · exact win5_ok
  · exact win6_ok
  · exact win7_ok
  · exact win8_ok
  · exact win9_ok

private lemma skew_okI (i : Fin 9) : skewCheck (win i).lo (win i).hi 25000 (win i).mI (win i).skI = true := by
  fin_cases i
  · exact win1_skewI
  · exact win2_skewI
  · exact win3_skewI
  · exact win4_skewI
  · exact win5_skewI
  · exact win6_skewI
  · exact win7_skewI
  · exact win8_skewI
  · exact win9_skewI

private lemma skew_okT (i : Fin 9) : skewCheck (win i).lo (win i).hi 25000 (win i).mT (win i).skT = true := by
  fin_cases i
  · exact win1_skewT
  · exact win2_skewT
  · exact win3_skewT
  · exact win4_skewT
  · exact win5_skewT
  · exact win6_skewT
  · exact win7_skewT
  · exact win8_skewT
  · exact win9_skewT

private lemma skew_okU (i : Fin 9) : skewCheck (win i).lo (win i).hi 25000 (win i).mU (win i).skU = true := by
  fin_cases i
  · exact win1_skewU
  · exact win2_skewU
  · exact win3_skewU
  · exact win4_skewU
  · exact win5_skewU
  · exact win6_skewU
  · exact win7_skewU
  · exact win8_skewU
  · exact win9_skewU

theorem middle_banks_7000 {u del} (M : P1.ModelAt 34901 u del) {Γ : Finset K}
    (F : P1.FamilyAt 179157 M Γ)
    (hlo_int : 901 ≤ M.overhead) (hhi_int : M.overhead ≤ 3726) :
    Nonempty (MiddleBanksData M F) :=
  middle_banks_of_checks win_ok skew_okI skew_okT skew_okU M F hlo_int hhi_int

end Koala7000.MiddleBanks
