import ProximityPrize.SubmissionLower.AnchorRankGroup0
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup32
import ProximityPrize.SubmissionLower.AnchorRankGroup34
import ProximityPrize.SubmissionLower.AnchorRankGroup38
import ProximityPrize.SubmissionLower.AnchorRankGroup41
import ProximityPrize.SubmissionLower.AnchorRankGroup43
import ProximityPrize.SubmissionLower.AnchorRankGroup45
import ProximityPrize.SubmissionLower.AnchorRankGroup47
import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 62000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l
private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

private theorem baseStats_70_34 : tailBase 70 34 = (45325, 2217040, 1827280, 117531610) := by decide +kernel
private theorem plateStats_70_34 : tailPlate 70 34 = (1295, 60200) := by decide +kernel
theorem scalarA_259_70_34 : statsWU 259 70 34 = (291375, 42692265, 13265280, 7515886035) :=
  statsWU_of_cached (by decide) baseStats_70_34 plateStats_70_34 (by decide +kernel)
private theorem baseStats_71_32 : tailBase 71 32 = (46860, 2324080, 1905288, 124963300) := by decide +kernel
private theorem plateStats_71_32 : tailPlate 71 32 = (1320, 61996) := by decide +kernel
theorem scalarA_191_71_32 : statsWU 191 71 32 = (206580, 23247400, 9406804, 3060776620) :=
  statsWU_of_cached (by decide) baseStats_71_32 plateStats_71_32 (by decide +kernel)
private theorem baseStats_71_35 : tailBase 71 35 = (47286, 2346540, 1934730, 126192570) := by decide +kernel
private theorem plateStats_71_35 : tailPlate 71 35 = (1332, 62826) := by decide +kernel
theorem scalarA_254_71_35 : statsWU 254 71 35 = (292374, 42173340, 13494714, 7289502090) :=
  statsWU_of_cached (by decide) baseStats_71_35 plateStats_71_35 (by decide +kernel)
theorem scalarA_267_71_35 : statsWU 267 71 35 = (309690, 46692816, 14311452, 8469327750) :=
  statsWU_of_cached (by decide) baseStats_71_35 plateStats_71_35 (by decide +kernel)
theorem scalarA_268_71_35 : statsWU 268 71 35 = (311022, 47049792, 14374278, 8564997318) :=
  statsWU_of_cached (by decide) baseStats_71_35 plateStats_71_35 (by decide +kernel)
private theorem baseStats_72_35 : tailBase 72 35 = (49248, 2478702, 2042916, 135194082) := by decide +kernel
private theorem plateStats_72_35 : tailPlate 72 35 = (1368, 65418) := by decide +kernel
theorem scalarA_258_72_35 : statsWU 258 72 35 = (305064, 44688342, 14276082, 7845232506) :=
  statsWU_of_cached (by decide) baseStats_72_35 plateStats_72_35 (by decide +kernel)
private theorem baseStats_73_36 : tailBase 73 36 = (51319, 2619378, 2159616, 144871428) := by decide +kernel
private theorem plateStats_73_36 : tailPlate 73 36 = (1406, 68191) := by decide +kernel
theorem scalarA_269_73_36 : statsWU 269 73 36 = (328301, 49983300, 15593243, 9139861878) :=
  statsWU_of_cached (by decide) baseStats_73_36 plateStats_73_36 (by decide +kernel)
private theorem baseStats_74_36 : tailBase 74 36 = (53391, 2762864, 2277091, 154918556) := by decide +kernel
private theorem plateStats_74_36 : tailPlate 74 36 = (1443, 70929) := by decide +kernel
theorem scalarA_259_74_36 : statsWU 259 74 36 = (321789, 47451131, 15469885, 8369284079) :=
  statsWU_of_cached (by decide) baseStats_74_36 plateStats_74_36 (by decide +kernel)
private theorem baseStats_74_37 : tailBase 74 37 = (53428, 2764899, 2279829, 155034699) := by decide +kernel
private theorem plateStats_74_37 : tailPlate 74 37 = (1444, 71003) := by decide +kernel
theorem scalarA_264_74_37 : statsWU 264 74 37 = (329232, 49375775, 15841402, 8870716903) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
private theorem baseStats_75_34 : tailBase 75 34 = (55125, 2890265, 2370655, 164248735) := by decide +kernel
private theorem plateStats_75_34 : tailPlate 75 34 = (1470, 72975) := by decide +kernel
theorem scalarA_219_75_34 : statsWU 219 75 34 = (268275, 34223315, 12952030, 5143645885) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
theorem scalarA_220_75_34 : statsWU 220 75 34 = (269745, 34546715, 13025005, 5214793885) :=
  statsWU_of_cached (by decide) baseStats_75_34 plateStats_75_34 (by decide +kernel)
private theorem baseStats_76_35 : tailBase 76 35 = (57456, 3053610, 2508240, 175873950) := by decide +kernel
private theorem plateStats_76_35 : tailPlate 76 35 = (1512, 76146) := by decide +kernel
theorem scalarA_269_76_35 : statsWU 269 76 35 = (350784, 53652690, 17280564, 9824165190) :=
  statsWU_of_cached (by decide) baseStats_76_35 plateStats_76_35 (by decide +kernel)
private theorem baseStats_77_35 : tailBase 77 35 = (59598, 3209262, 2632896, 187285812) := by decide +kernel
private theorem plateStats_77_35 : tailPlate 77 35 = (1548, 78918) := by decide +kernel
theorem scalarA_223_77_35 : statsWU 223 77 35 = (287154, 37342662, 14233842, 5717048316) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem scalarA_272_77_35 : statsWU 272 77 35 = (363006, 56153958, 18100824, 10397420124) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
theorem scalarA_273_77_35 : statsWU 273 77 35 = (364554, 56576562, 18179742, 10512791016) :=
  statsWU_of_cached (by decide) baseStats_77_35 plateStats_77_35 (by decide +kernel)
private theorem baseStats_77_38 : tailBase 77 38 = (60060, 3235700, 2667600, 188856200) := by decide +kernel
private theorem plateStats_77_38 : tailPlate 77 38 = (1560, 79820) := by decide +kernel
theorem scalarA_269_77_38 : statsWU 269 77 38 = (361140, 55322540, 18072860, 10134431840) :=
  statsWU_of_cached (by decide) baseStats_77_38 plateStats_77_38 (by decide +kernel)
private theorem baseStats_79_36 : tailBase 79 36 = (64306, 3553924, 2916266, 212835766) := by decide +kernel
private theorem plateStats_79_36 : tailPlate 79 36 = (1628, 85174) := by decide +kernel
theorem scalarA_274_79_36 : statsWU 274 79 36 = (383394, 59872956, 19610370, 11174625374) :=
  statsWU_of_cached (by decide) baseStats_79_36 plateStats_79_36 (by decide +kernel)

end Koala7000.Anchor25QCert
