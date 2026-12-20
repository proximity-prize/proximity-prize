import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle004
import ProximityPrize.SubmissionLower.AnchorStatsTail7034
import ProximityPrize.SubmissionLower.PackedRankData7040Part002
import ProximityPrize.SubmissionLower.PackedRankData7040Part000

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularTail7040

open BTree renaming node → n, leaf → l
private abbrev q0 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

private theorem baseStats_83_40 : tailBase 83 40 = (74866, 4351248, 3584384, 273925674) := by decide +kernel
private theorem plateStats_83_40 : tailPlate 83 40 = (1804, 99466) := by decide +kernel
theorem groupStats_259_83_40 : statsWU 259 83 40 = (394174, 58952916, 21189866, 10444417654) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)
theorem groupStats_260_83_40 : statsWU 260 83 40 = (395978, 59421956, 21289332, 10566368054) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)

private theorem baseStats_83_41 : tailBase 83 41 = (74949, 4356373, 3591231, 274254043) := by decide +kernel
private theorem plateStats_83_41 : tailPlate 83 41 = (1806, 99631) := by decide +kernel
theorem groupStats_259_83_41 : statsWU 259 83 41 = (394611, 59018575, 21225918, 10456021513) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_260_83_41 : statsWU 260 83 41 = (396417, 59488135, 21325549, 10578107113) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_272_83_41 : statsWU 272 83 41 = (418089, 65263723, 22521121, 12117559573) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_273_83_41 : statsWU 273 83 41 = (419895, 65756761, 22620752, 12252158947) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_277_83_41 : statsWU 277 83 41 = (427119, 67746973, 23019276, 12800471383) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)

private theorem baseStats_83_42 : tailBase 83 42 = (74949, 4356373, 3591231, 274254043) := by decide +kernel
private theorem plateStats_83_42 : tailPlate 83 42 = (1806, 99631) := by decide +kernel
theorem groupStats_259_83_42 : statsWU 259 83 42 = (394611, 59018575, 21225918, 10456021513) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_260_83_42 : statsWU 260 83 42 = (396417, 59488135, 21325549, 10578107113) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_272_83_42 : statsWU 272 83 42 = (418089, 65263723, 22521121, 12117559573) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularTail7040

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularTail7040

open BTree renaming node → n, leaf → l
private abbrev q1 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_84_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData133
def tailRank_84_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData25
theorem rank_eq_84_38 : buildWUTables 84 38 = (baseRank_84_38, tailRank_84_38) := by decide +kernel
private theorem baseStats_84_38 : tailBase 84 38 = (76986, 4526899, 3711734, 288404831) := by decide +kernel
private theorem plateStats_84_38 : tailPlate 84 38 = (1833, 101933) := by decide +kernel
theorem groupStats_267_84_38 : statsWU 267 84 38 = (414258, 63718135, 22467406, 11627995379) :=
  statsWU_of_cached (by decide) baseStats_84_38 plateStats_84_38 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularTail7040

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularTail7040

open BTree renaming node → n, leaf → l
private abbrev q2 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

private theorem baseStats_84_42 : tailBase 84 42 = (77658, 4568879, 3766714, 291126899) := by decide +kernel
private theorem plateStats_84_42 : tailPlate 84 42 = (1849, 103243) := by decide +kernel
theorem groupStats_279_84_42 : statsWU 279 84 42 = (440062, 70345205, 24002342, 13389675873) :=
  statsWU_of_cached (by decide) baseStats_84_42 plateStats_84_42 (by decide +kernel)
theorem groupStats_281_84_42 : statsWU 281 84 42 = (443760, 71382494, 24208828, 13680636362) :=
  statsWU_of_cached (by decide) baseStats_84_42 plateStats_84_42 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularTail7040

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularTail7040

open BTree renaming node → n, leaf → l
private abbrev q3 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

private theorem baseStats_85_40 : tailBase 85 40 = (80155, 4771580, 3925340, 307672610) := by decide +kernel
private theorem plateStats_85_40 : tailPlate 85 40 = (1886, 106395) := by decide +kernel
theorem groupStats_286_85_40 : statsWU 286 85 40 = (461127, 75441886, 25417130, 14712414416) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_287_85_40 : statsWU 287 85 40 = (463013, 75983168, 25523525, 14867762350) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)

private theorem baseStats_85_41 : tailBase 85 41 = (80325, 4782330, 3939530, 308378070) := by decide +kernel
private theorem plateStats_85_41 : tailPlate 85 41 = (1890, 106729) := by decide +kernel
theorem groupStats_285_85_41 : statsWU 285 85 41 = (460215, 75061980, 25392059, 14589076320) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_287_85_41 : statsWU 287 85 41 = (463995, 76144950, 25605517, 14899348170) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_293_85_41 : statsWU 293 85 41 = (475335, 79439220, 26245891, 15856366680) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)

private theorem baseStats_85_42 : tailBase 85 42 = (80410, 4787706, 3946712, 308730884) := by decide +kernel
private theorem plateStats_85_42 : tailPlate 85 42 = (1892, 106898) := by decide +kernel
theorem groupStats_285_85_42 : statsWU 285 85 42 = (460702, 75141726, 25433210, 14604540984) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem groupStats_287_85_42 : statsWU 287 85 42 = (464486, 76225842, 25647006, 14915141164) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularTail7040

end BundlePiece3

section BundlePiece4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularTail7040

open BTree renaming node → n, leaf → l
private abbrev q4 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

private theorem baseStats_86_40 : tailBase 86 40 = (82861, 4990930, 4102255, 325624460) := by decide +kernel
private theorem plateStats_86_40 : tailPlate 86 40 = (1927, 109921) := by decide +kernel
theorem groupStats_296_86_40 : statsWU 296 86 40 = (489458, 82650957, 27295586, 16667164487) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)

private theorem baseStats_86_41 : tailBase 86 41 = (83076, 5004685, 4120305, 326537785) := by decide +kernel
private theorem plateStats_86_41 : tailPlate 86 41 = (1932, 110341) := by decide +kernel
theorem groupStats_280_86_41 : statsWU 280 86 41 = (459816, 73948105, 25636800, 14136947125) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularTail7040

end BundlePiece4

section BundlePiece5

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularTail7040

open BTree renaming node → n, leaf → l
private abbrev q5 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

private theorem baseStats_87_40 : tailBase 87 40 = (85608, 5216512, 4283516, 344320952) := by decide +kernel
private theorem plateStats_87_40 : tailPlate 87 40 = (1968, 113488) := by decide +kernel
theorem groupStats_291_87_40 : statsWU 291 87 40 = (489048, 81466672, 27548556, 16168448072) :=
  statsWU_of_cached (by decide) baseStats_87_40 plateStats_87_40 (by decide +kernel)
theorem groupStats_292_87_40 : statsWU 292 87 40 = (491016, 82041328, 27662044, 16336247624) :=
  statsWU_of_cached (by decide) baseStats_87_40 plateStats_87_40 (by decide +kernel)

private theorem baseStats_87_41 : tailBase 87 41 = (85869, 5233403, 4305553, 345455593) := by decide +kernel
private theorem plateStats_87_41 : tailPlate 87 41 = (1974, 113995) := by decide +kernel
theorem groupStats_270_87_41 : statsWU 270 87 41 = (449085, 70067459, 25280633, 12943057729) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_271_87_41 : statsWU 271 87 41 = (451059, 70602413, 25394628, 13088030263) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_272_87_41 : statsWU 272 87 41 = (453033, 71139341, 25508623, 13234074679) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_273_87_41 : statsWU 273 87 41 = (455007, 71678243, 25622618, 13381194925) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_274_87_41 : statsWU 274 87 41 = (456981, 72219119, 25736613, 13529394949) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_275_87_41 : statsWU 275 87 41 = (458955, 72761969, 25850608, 13678678699) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_291_87_41 : statsWU 291 87 41 = (490539, 81716033, 27674528, 16217827003) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_292_87_41 : statsWU 292 87 41 = (492513, 82292441, 27788523, 16386138139) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)

private theorem baseStats_87_42 : tailBase 87 42 = (86043, 5244667, 4320425, 346212307) := by decide +kernel
private theorem plateStats_87_42 : tailPlate 87 42 = (1978, 114337) := by decide +kernel
theorem groupStats_270_87_42 : statsWU 270 87 42 = (449995, 70210099, 25358433, 12969341499) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_271_87_42 : statsWU 271 87 42 = (451973, 70746137, 25472770, 13114607797) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_272_87_42 : statsWU 272 87 42 = (453951, 71284153, 25587107, 13260948149) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_273_87_42 : statsWU 273 87 42 = (455929, 71824147, 25701444, 13408366511) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_274_87_42 : statsWU 274 87 42 = (457907, 72366119, 25815781, 13556866839) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_285_87_42 : statsWU 285 87 42 = (479665, 78458359, 27073488, 15262911619) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_291_87_42 : statsWU 291 87 42 = (491533, 81882277, 27759510, 16250746577) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularTail7040

end BundlePiece5

section BundlePiece6

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularTail7040

open BTree renaming node → n, leaf → l
private abbrev q6 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_87_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData136
def tailRank_87_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData34
theorem rank_eq_87_43 : buildWUTables 87 43 = (baseRank_87_43, tailRank_87_43) := by decide +kernel
private theorem baseStats_87_43 : tailBase 87 43 = (86130, 5250300, 4327950, 346590750) := by decide +kernel
private theorem plateStats_87_43 : tailPlate 87 43 = (1980, 114510) := by decide +kernel
theorem groupStats_270_87_43 : statsWU 270 87 43 = (450450, 70281420, 25397790, 12982483470) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_271_87_43 : statsWU 271 87 43 = (452430, 70818000, 25512300, 13127896650) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_272_87_43 : statsWU 272 87 43 = (454410, 71356560, 25626810, 13274384970) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_273_87_43 : statsWU 273 87 43 = (456390, 71897100, 25741320, 13421952390) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_274_87_43 : statsWU 274 87 43 = (458370, 72439620, 25855830, 13570602870) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)

def baseRank_87_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData136
def tailRank_87_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData34
theorem rank_eq_87_44 : buildWUTables 87 44 = (baseRank_87_44, tailRank_87_44) := by decide +kernel
private theorem baseStats_87_44 : tailBase 87 44 = (86130, 5250300, 4327950, 346590750) := by decide +kernel
private theorem plateStats_87_44 : tailPlate 87 44 = (1980, 114510) := by decide +kernel
theorem groupStats_270_87_44 : statsWU 270 87 44 = (450450, 70281420, 25397790, 12982483470) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_271_87_44 : statsWU 271 87 44 = (452430, 70818000, 25512300, 13127896650) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_272_87_44 : statsWU 272 87 44 = (454410, 71356560, 25626810, 13274384970) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_273_87_44 : statsWU 273 87 44 = (456390, 71897100, 25741320, 13421952390) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_274_87_44 : statsWU 274 87 44 = (458370, 72439620, 25855830, 13570602870) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)

def baseRank_87_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData136
def tailRank_87_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData34
theorem rank_eq_87_45 : buildWUTables 87 45 = (baseRank_87_45, tailRank_87_45) := by decide +kernel
private theorem baseStats_87_45 : tailBase 87 45 = (86130, 5250300, 4327950, 346590750) := by decide +kernel
private theorem plateStats_87_45 : tailPlate 87 45 = (1980, 114510) := by decide +kernel
theorem groupStats_270_87_45 : statsWU 270 87 45 = (450450, 70281420, 25397790, 12982483470) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_271_87_45 : statsWU 271 87 45 = (452430, 70818000, 25512300, 13127896650) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_272_87_45 : statsWU 272 87 45 = (454410, 71356560, 25626810, 13274384970) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_273_87_45 : statsWU 273 87 45 = (456390, 71897100, 25741320, 13421952390) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_274_87_45 : statsWU 274 87 45 = (458370, 72439620, 25855830, 13570602870) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularTail7040

end BundlePiece6

section BundlePiece7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularTail7040

open BTree renaming node → n, leaf → l
private abbrev q7 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_87_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData136
def tailRank_87_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData34
theorem rank_eq_87_46 : buildWUTables 87 46 = (baseRank_87_46, tailRank_87_46) := by decide +kernel
private theorem baseStats_87_46 : tailBase 87 46 = (86130, 5250300, 4327950, 346590750) := by decide +kernel
private theorem plateStats_87_46 : tailPlate 87 46 = (1980, 114510) := by decide +kernel
theorem groupStats_270_87_46 : statsWU 270 87 46 = (450450, 70281420, 25397790, 12982483470) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_271_87_46 : statsWU 271 87 46 = (452430, 70818000, 25512300, 13127896650) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_272_87_46 : statsWU 272 87 46 = (454410, 71356560, 25626810, 13274384970) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_273_87_46 : statsWU 273 87 46 = (456390, 71897100, 25741320, 13421952390) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_274_87_46 : statsWU 274 87 46 = (458370, 72439620, 25855830, 13570602870) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)

private theorem baseStats_88_41 : tailBase 88 41 = (88704, 5468568, 4495316, 365151528) := by decide +kernel
private theorem plateStats_88_41 : tailPlate 88 41 = (2016, 117691) := by decide +kernel
theorem groupStats_267_88_41 : statsWU 267 88 41 = (451584, 69879768, 25679696, 12777885288) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_268_88_41 : statsWU 268 88 41 = (453600, 70420056, 25797387, 12922682472) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_269_88_41 : statsWU 269 88 41 = (455616, 70962360, 25915078, 13068562248) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_270_88_41 : statsWU 270 88 41 = (457632, 71506680, 26032769, 13215528648) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_271_88_41 : statsWU 271 88 41 = (459648, 72053016, 26150460, 13363585704) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_291_88_41 : statsWU 291 88 41 = (499968, 83403096, 28504280, 16559973864) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_295_88_41 : statsWU 295 88 41 = (508032, 85769880, 28975044, 17254635048) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)

private theorem baseStats_88_42 : tailBase 88 42 = (88924, 5482973, 4514226, 366130423) := by decide +kernel
private theorem plateStats_88_42 : tailPlate 88 42 = (2021, 118121) := by decide +kernel
theorem groupStats_267_88_42 : statsWU 267 88 42 = (452704, 70053923, 25776006, 12809649733) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_268_88_42 : statsWU 268 88 42 = (454725, 70595551, 25894127, 12954806037) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_269_88_42 : statsWU 269 88 42 = (456746, 71139200, 26012248, 13101047618) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_291_88_42 : statsWU 291 88 42 = (501208, 83610791, 28610910, 16601118489) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularTail7040

end BundlePiece7
