import ProximityPrize.SubmissionLower.AnchorRankGroup12
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup37
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup42
import ProximityPrize.SubmissionLower.AnchorRankGroup6
import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 62000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l
private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

private theorem baseStats_81_37 : tailBase 81 37 = (69255, 3925590, 3221868, 241098600) := by decide +kernel
private theorem plateStats_81_37 : tailPlate 81 37 = (1710, 91751) := by decide +kernel
theorem scalarA_213_81_37 : statsWU 213 81 37 = (296685, 37357800, 15424751, 5490865290) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem scalarA_214_81_37 : statsWU 214 81 37 = (298395, 37723740, 15516502, 5569176450) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem scalarA_215_81_37 : statsWU 215 81 37 = (300105, 38091390, 15608253, 5648221200) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem scalarA_283_81_37 : statsWU 283 81 37 = (416385, 67103250, 21847321, 12931477140) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
private theorem baseStats_81_40 : tailBase 81 40 = (69741, 3954860, 3260320, 242928280) := by decide +kernel
private theorem plateStats_81_40 : tailPlate 81 40 = (1722, 92701) := by decide +kernel
theorem scalarA_299_81_40 : statsWU 299 81 40 = (446859, 75607280, 23561839, 15364103020) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
private theorem baseStats_83_38 : tailBase 83 38 = (74451, 4325633, 3550833, 272284649) := by decide +kernel
private theorem plateStats_83_38 : tailPlate 83 38 = (1794, 98657) := by decide +kernel
theorem scalarA_223_83_38 : statsWU 223 83 38 = (327405, 43027595, 17461470, 6612745295) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem scalarA_287_83_38 : statsWU 287 83 38 = (442221, 72363083, 23775518, 14147143439) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
private theorem baseStats_83_39 : tailBase 83 39 = (74700, 4341000, 3570860, 273269100) := by decide +kernel
private theorem plateStats_83_39 : tailPlate 83 39 = (1800, 99140) := by decide +kernel
theorem scalarA_296_83_39 : statsWU 296 83 39 = (459900, 77336400, 24786820, 15575916900) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
private theorem baseStats_85_40 : tailBase 85 40 = (80155, 4771580, 3925340, 307672610) := by decide +kernel
private theorem plateStats_85_40 : tailPlate 85 40 = (1886, 106395) := by decide +kernel
theorem scalarA_299_85_40 : statsWU 299 85 40 = (485645, 82625660, 26800265, 16817603450) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
private theorem baseStats_89_41 : tailBase 89 41 = (91581, 5710264, 4689636, 385645876) := by decide +kernel
private theorem plateStats_89_41 : tailPlate 89 41 = (2058, 121429) := by decide +kernel
theorem scalarA_265_89_41 : statsWU 265 89 41 = (455847, 70185346, 26182569, 12748712494) :=
  statsWU_of_cached (by decide) baseStats_89_41 plateStats_89_41 (by decide +kernel)

end Koala7000.Anchor25QCert
