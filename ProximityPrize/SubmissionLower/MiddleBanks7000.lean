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
import ProximityPrize.SubmissionLower.MiddleBanks7000W10
import ProximityPrize.SubmissionLower.MiddleBanks7000W11
import ProximityPrize.SubmissionLower.MiddleBanks7000W12
import ProximityPrize.SubmissionLower.MiddleBanks7000W13
import ProximityPrize.SubmissionLower.MiddleBanks7000W14
import ProximityPrize.SubmissionLower.MiddleBanks7000W15
import ProximityPrize.SubmissionLower.MiddleBanks7000W16
import ProximityPrize.SubmissionLower.MiddleBanks7000W17
import ProximityPrize.SubmissionLower.MiddleBanks7000W18
import ProximityPrize.SubmissionLower.MiddleBanks7000W19
import ProximityPrize.SubmissionLower.MiddleBanks7000W20
import ProximityPrize.SubmissionLower.MiddleBanks7000W21
import ProximityPrize.SubmissionLower.MiddleBanks7000W22
import ProximityPrize.SubmissionLower.MiddleBanks7000W23
import ProximityPrize.SubmissionLower.MiddleBanks7000W24
import ProximityPrize.SubmissionLower.MiddleBanks7000W25
import ProximityPrize.SubmissionLower.MiddleBanks7000W26
import ProximityPrize.SubmissionLower.MiddleBanks7000W27
import ProximityPrize.SubmissionLower.MiddleBanks7000W28

set_option autoImplicit false
namespace Koala7000.MiddleBanks
open K1 (K)

theorem win_ok (i : Fin 28) : windowCheck (win i) = true := by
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
  · exact win10_ok
  · exact win11_ok
  · exact win12_ok
  · exact win13_ok
  · exact win14_ok
  · exact win15_ok
  · exact win16_ok
  · exact win17_ok
  · exact win18_ok
  · exact win19_ok
  · exact win20_ok
  · exact win21_ok
  · exact win22_ok
  · exact win23_ok
  · exact win24_ok
  · exact win25_ok
  · exact win26_ok
  · exact win27_ok
  · exact win28_ok

private lemma skew_okI (i : Fin 28) : skewCheck (win i).lo (win i).hi 25000 (win i).mI (win i).skI = true := by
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
  · exact win10_skewI
  · exact win11_skewI
  · exact win12_skewI
  · exact win13_skewI
  · exact win14_skewI
  · exact win15_skewI
  · exact win16_skewI
  · exact win17_skewI
  · exact win18_skewI
  · exact win19_skewI
  · exact win20_skewI
  · exact win21_skewI
  · exact win22_skewI
  · exact win23_skewI
  · exact win24_skewI
  · exact win25_skewI
  · exact win26_skewI
  · exact win27_skewI
  · exact win28_skewI

private lemma skew_okT (i : Fin 28) : skewCheck (win i).lo (win i).hi 25000 (win i).mT (win i).skT = true := by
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
  · exact win10_skewT
  · exact win11_skewT
  · exact win12_skewT
  · exact win13_skewT
  · exact win14_skewT
  · exact win15_skewT
  · exact win16_skewT
  · exact win17_skewT
  · exact win18_skewT
  · exact win19_skewT
  · exact win20_skewT
  · exact win21_skewT
  · exact win22_skewT
  · exact win23_skewT
  · exact win24_skewT
  · exact win25_skewT
  · exact win26_skewT
  · exact win27_skewT
  · exact win28_skewT

private lemma skew_okU (i : Fin 28) : skewCheck (win i).lo (win i).hi 25000 (win i).mU (win i).skU = true := by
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
  · exact win10_skewU
  · exact win11_skewU
  · exact win12_skewU
  · exact win13_skewU
  · exact win14_skewU
  · exact win15_skewU
  · exact win16_skewU
  · exact win17_skewU
  · exact win18_skewU
  · exact win19_skewU
  · exact win20_skewU
  · exact win21_skewU
  · exact win22_skewU
  · exact win23_skewU
  · exact win24_skewU
  · exact win25_skewU
  · exact win26_skewU
  · exact win27_skewU
  · exact win28_skewU

theorem middle_banks_7000 {u del} (M : P1.ModelAt 34921 u del) {Γ : Finset K}
    (F : P1.FamilyAt 179147 M Γ)
    (hlo_int : 859 ≤ M.overhead) (hhi_int : M.overhead ≤ 3747) :
    Nonempty (MiddleBanksData M F) :=
  middle_banks_of_checks win_ok skew_okI skew_okT skew_okU M F hlo_int hhi_int

end Koala7000.MiddleBanks
