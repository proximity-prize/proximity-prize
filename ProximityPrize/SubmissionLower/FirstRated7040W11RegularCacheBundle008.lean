import ProximityPrize.SubmissionLower.FirstRated7040W10RouteCacheBundle000
import ProximityPrize.SubmissionLower.AnchorStatsTail7034
import ProximityPrize.SubmissionLower.PackedRankData7040Part004
import ProximityPrize.SubmissionLower.PackedRankData7040Part001
import ProximityPrize.SubmissionLower.PackedRankData7040Part002

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

open BTree renaming node → n, leaf → l
private abbrev q0 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_123_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData201
def tailRank_123_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData98
theorem rank_eq_123_60 : buildWUTables 123 60 = (baseRank_123_60, tailRank_123_60) := by decide +kernel
private theorem baseStats_123_60 : tailBase 123 60 = (240096, 20757568, 17100374, 1941707104) := by decide +kernel
private theorem plateStats_123_60 : tailPlate 123 60 = (3904, 319396) := by decide +kernel
theorem groupStats_347_123_60 : statsWU 347 123 60 = (1118496, 227181568, 88964474, 54157023904) :=
  statsWU_of_cached (by decide) baseStats_123_60 plateStats_123_60 (by decide +kernel)
theorem groupStats_348_123_60 : statsWU 348 123 60 = (1122400, 228540160, 89283870, 54629813920) :=
  statsWU_of_cached (by decide) baseStats_123_60 plateStats_123_60 (by decide +kernel)
theorem groupStats_349_123_60 : statsWU 349 123 60 = (1126304, 229902656, 89603266, 55105325024) :=
  statsWU_of_cached (by decide) baseStats_123_60 plateStats_123_60 (by decide +kernel)
theorem groupStats_362_123_60 : statsWU 362 123 60 = (1177056, 247970368, 93755414, 61538141024) :=
  statsWU_of_cached (by decide) baseStats_123_60 plateStats_123_60 (by decide +kernel)
theorem groupStats_363_123_60 : statsWU 363 123 60 = (1180960, 249387520, 94074810, 62052567200) :=
  statsWU_of_cached (by decide) baseStats_123_60 plateStats_123_60 (by decide +kernel)
theorem groupStats_368_123_60 : statsWU 368 123 60 = (1200480, 256531840, 95671790, 64667427360) :=
  statsWU_of_cached (by decide) baseStats_123_60 plateStats_123_60 (by decide +kernel)
theorem groupStats_369_123_60 : statsWU 369 123 60 = (1204384, 257972416, 95991186, 65198999904) :=
  statsWU_of_cached (by decide) baseStats_123_60 plateStats_123_60 (by decide +kernel)
theorem groupStats_370_123_60 : statsWU 370 123 60 = (1208288, 259416896, 96310582, 65733457504) :=
  statsWU_of_cached (by decide) baseStats_123_60 plateStats_123_60 (by decide +kernel)
theorem groupStats_371_123_60 : statsWU 371 123 60 = (1212192, 260865280, 96629978, 66270807968) :=
  statsWU_of_cached (by decide) baseStats_123_60 plateStats_123_60 (by decide +kernel)
theorem groupStats_373_123_60 : statsWU 373 123 60 = (1220000, 263773760, 97268770, 67354218720) :=
  statsWU_of_cached (by decide) baseStats_123_60 plateStats_123_60 (by decide +kernel)

def baseRank_123_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData202
def tailRank_123_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData102
theorem rank_eq_123_61 : buildWUTables 123 61 = (baseRank_123_61, tailRank_123_61) := by decide +kernel
private theorem baseStats_123_61 : tailBase 123 61 = (240219, 20768853, 17115441, 1942781253) := by decide +kernel
private theorem plateStats_123_61 : tailPlate 123 61 = (3906, 319641) := by decide +kernel
theorem groupStats_346_123_61 : statsWU 346 123 61 = (1115163, 225943221, 88715025, 53714530149) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_347_123_61 : statsWU 347 123 61 = (1119069, 227298603, 89034666, 54184847703) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_348_123_61 : statsWU 348 123 61 = (1122975, 228657891, 89354307, 54657879927) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_349_123_61 : statsWU 349 123 61 = (1126881, 230021085, 89673948, 55133634633) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_357_123_61 : statsWU 357 123 61 = (1158129, 241067253, 92231076, 59038619073) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_361_123_61 : statsWU 361 123 61 = (1173753, 246684081, 93509640, 61057888269) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_362_123_61 : statsWU 362 123 61 = (1177659, 248098053, 93829281, 61569746133) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_363_123_61 : statsWU 363 123 61 = (1181565, 249515931, 94148922, 62084435847) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_364_123_61 : statsWU 364 123 61 = (1185471, 250937715, 94468563, 62601965223) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_367_123_61 : statsWU 367 123 61 = (1197189, 255226503, 95427486, 64171669443) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_369_123_61 : statsWU 369 123 61 = (1205001, 258105225, 96066768, 65232480453) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_370_123_61 : statsWU 370 123 61 = (1208907, 259550445, 96386409, 65767211853) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_371_123_61 : statsWU 371 123 61 = (1212813, 260999571, 96706050, 66304837599) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_373_123_61 : statsWU 373 123 61 = (1220625, 263909541, 97345332, 67388803377) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_374_123_61 : statsWU 374 123 61 = (1224531, 265370385, 97664973, 67935159033) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_376_123_61 : statsWU 376 123 61 = (1232343, 268303791, 98304255, 69036654939) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)

def baseRank_124_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData203
def tailRank_124_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData99
theorem rank_eq_124_60 : buildWUTables 124 60 = (baseRank_124_60, tailRank_124_60) := by decide +kernel
private theorem baseStats_124_60 : tailBase 124 60 = (245830, 21426860, 17646690, 2020682950) := by decide +kernel
private theorem plateStats_124_60 : tailPlate 124 60 = (3965, 326960) := by decide +kernel
theorem groupStats_347_124_60 : statsWU 347 124 60 = (1133990, 230588540, 90885730, 54991877590) :=
  statsWU_of_cached (by decide) baseStats_124_60 plateStats_124_60 (by decide +kernel)
theorem groupStats_348_124_60 : statsWU 348 124 60 = (1137955, 231968360, 91212690, 55472054950) :=
  statsWU_of_cached (by decide) baseStats_124_60 plateStats_124_60 (by decide +kernel)
theorem groupStats_359_124_60 : statsWU 359 124 60 = (1181570, 247408070, 94809250, 60938148440) :=
  statsWU_of_cached (by decide) baseStats_124_60 plateStats_124_60 (by decide +kernel)
theorem groupStats_360_124_60 : statsWU 360 124 60 = (1185535, 248835470, 95136210, 61452012440) :=
  statsWU_of_cached (by decide) baseStats_124_60 plateStats_124_60 (by decide +kernel)
theorem groupStats_363_124_60 : statsWU 363 124 60 = (1197430, 253141460, 96117090, 63010788750) :=
  statsWU_of_cached (by decide) baseStats_124_60 plateStats_124_60 (by decide +kernel)
theorem groupStats_367_124_60 : statsWU 367 124 60 = (1213290, 258938290, 97424930, 65129549940) :=
  statsWU_of_cached (by decide) baseStats_124_60 plateStats_124_60 (by decide +kernel)
theorem groupStats_369_124_60 : statsWU 369 124 60 = (1221220, 261860495, 98078850, 66206384465) :=
  statsWU_of_cached (by decide) baseStats_124_60 plateStats_124_60 (by decide +kernel)
theorem groupStats_370_124_60 : statsWU 370 124 60 = (1225185, 263327545, 98405810, 66749192965) :=
  statsWU_of_cached (by decide) baseStats_124_60 plateStats_124_60 (by decide +kernel)
theorem groupStats_371_124_60 : statsWU 371 124 60 = (1229150, 264798560, 98732770, 67294939530) :=
  statsWU_of_cached (by decide) baseStats_124_60 plateStats_124_60 (by decide +kernel)
theorem groupStats_372_124_60 : statsWU 372 124 60 = (1233115, 266273540, 99059730, 67843632090) :=
  statsWU_of_cached (by decide) baseStats_124_60 plateStats_124_60 (by decide +kernel)


end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

open BTree renaming node → n, leaf → l
private abbrev q1 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_124_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData204
def tailRank_124_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData103
theorem rank_eq_124_61 : buildWUTables 124 61 = (baseRank_124_61, tailRank_124_61) := by decide +kernel
private theorem baseStats_124_61 : tailBase 124 61 = (246016, 21444064, 17669566, 2022333856) := by decide +kernel
private theorem plateStats_124_61 : tailPlate 124 61 = (3968, 327329) := by decide +kernel
theorem groupStats_347_124_61 : statsWU 347 124 61 = (1134848, 230764000, 90991262, 55033607584) :=
  statsWU_of_cached (by decide) baseStats_124_61 plateStats_124_61 (by decide +kernel)
theorem groupStats_359_124_61 : statsWU 359 124 61 = (1182464, 247596256, 94919210, 60984377504) :=
  statsWU_of_cached (by decide) baseStats_124_61 plateStats_124_61 (by decide +kernel)
theorem groupStats_362_124_61 : statsWU 362 124 61 = (1194368, 251893600, 95901197, 62535726624) :=
  statsWU_of_cached (by decide) baseStats_124_61 plateStats_124_61 (by decide +kernel)
theorem groupStats_366_124_61 : statsWU 366 124 61 = (1210240, 257678944, 97210513, 64644504352) :=
  statsWU_of_cached (by decide) baseStats_124_61 plateStats_124_61 (by decide +kernel)
theorem groupStats_368_124_61 : statsWU 368 124 61 = (1218176, 260595424, 97865171, 65716312736) :=
  statsWU_of_cached (by decide) baseStats_124_61 plateStats_124_61 (by decide +kernel)
theorem groupStats_369_124_61 : statsWU 369 124 61 = (1222144, 262059616, 98192500, 66256599584) :=
  statsWU_of_cached (by decide) baseStats_124_61 plateStats_124_61 (by decide +kernel)
theorem groupStats_370_124_61 : statsWU 370 124 61 = (1226112, 263527776, 98519829, 66799818784) :=
  statsWU_of_cached (by decide) baseStats_124_61 plateStats_124_61 (by decide +kernel)
theorem groupStats_372_124_61 : statsWU 372 124 61 = (1234048, 266476000, 99174487, 67895085984) :=
  statsWU_of_cached (by decide) baseStats_124_61 plateStats_124_61 (by decide +kernel)
theorem groupStats_374_124_61 : statsWU 374 124 61 = (1241984, 269440096, 99829145, 69002177824) :=
  statsWU_of_cached (by decide) baseStats_124_61 plateStats_124_61 (by decide +kernel)

def baseRank_125_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData206
def tailRank_125_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData104
theorem rank_eq_125_61 : buildWUTables 125 61 = (baseRank_125_61, tailRank_125_61) := by decide +kernel
private theorem baseStats_125_61 : tailBase 125 61 = (251875, 22132760, 18233270, 2104195990) := by decide +kernel
private theorem plateStats_125_61 : tailPlate 125 61 = (4030, 335079) := by decide +kernel
theorem groupStats_355_125_61 : statsWU 355 125 61 = (1182805, 245555960, 95636519, 59865299390) :=
  statsWU_of_cached (by decide) baseStats_125_61 plateStats_125_61 (by decide +kernel)
theorem groupStats_361_125_61 : statsWU 361 125 61 = (1206985, 254224490, 97646993, 62973037920) :=
  statsWU_of_cached (by decide) baseStats_125_61 plateStats_125_61 (by decide +kernel)
theorem groupStats_362_125_61 : statsWU 362 125 61 = (1211015, 255683350, 97982072, 63501145240) :=
  statsWU_of_cached (by decide) baseStats_125_61 plateStats_125_61 (by decide +kernel)
theorem groupStats_363_125_61 : statsWU 363 125 61 = (1215045, 257146240, 98317151, 64032174310) :=
  statsWU_of_cached (by decide) baseStats_125_61 plateStats_125_61 (by decide +kernel)
theorem groupStats_369_125_61 : statsWU 369 125 61 = (1239225, 266008210, 100327625, 67280156840) :=
  statsWU_of_cached (by decide) baseStats_125_61 plateStats_125_61 (by decide +kernel)

private theorem baseStats_126_61 : tailBase 126 61 = (257796, 22835065, 18806615, 2188410125) := by decide +kernel
private theorem plateStats_126_61 : tailPlate 126 61 = (4092, 342891) := by decide +kernel
theorem groupStats_372_126_61 : statsWU 372 126 61 = (1268520, 274505341, 103500692, 69992829665) :=
  statsWU_of_cached (by decide) baseStats_126_61 plateStats_126_61 (by decide +kernel)


end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

open BTree renaming node → n, leaf → l
private abbrev q2 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_128_62 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData209
def tailRank_128_62 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData107
theorem rank_eq_128_62 : buildWUTables 128 62 = (baseRank_128_62, tailRank_128_62) := by decide +kernel
private theorem baseStats_128_62 : tailBase 128 62 = (270144, 24311553, 20022786, 2367093183) := by decide +kernel
private theorem plateStats_128_62 : tailPlate 128 62 = (4221, 359331) := by decide +kernel
theorem groupStats_384_128_62 : statsWU 384 128 62 = (1354941, 302019585, 112370853, 79431072063) :=
  statsWU_of_cached (by decide) baseStats_128_62 plateStats_128_62 (by decide +kernel)


end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece2
