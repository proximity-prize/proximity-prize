import ProximityPrize.SubmissionLower.FirstRated7040HighRouteCacheBundle000
import ProximityPrize.SubmissionLower.AnchorStatsTail7034
import ProximityPrize.SubmissionLower.PackedRankData7040Part003
import ProximityPrize.SubmissionLower.PackedRankData7040Part002
import ProximityPrize.SubmissionLower.PackedRankData7040Part004
import ProximityPrize.SubmissionLower.PackedRankData7040Part001

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateHighRegular7040

open BTree renaming node → n, leaf → l
private abbrev q0 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_122_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData199
def tailRank_122_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData101
theorem rank_eq_122_61 : buildWUTables 122 61 = (baseRank_122_61, tailRank_122_61) := by decide +kernel
private theorem baseStats_122_61 : tailBase 122 61 = (234484, 20107003, 16570833, 1865496083) := by decide +kernel
private theorem plateStats_122_61 : tailPlate 122 61 = (3844, 312015) := by decide +kernel
theorem groupStats_345_122_61 : statsWU 345 122 61 = (1095540, 221163579, 86462193, 52412496979) :=
  statsWU_of_cached (by decide) baseStats_122_61 plateStats_122_61 (by decide +kernel)
theorem groupStats_348_122_61 : statsWU 348 122 61 = (1107072, 225165183, 87398238, 53801061255) :=
  statsWU_of_cached (by decide) baseStats_122_61 plateStats_122_61 (by decide +kernel)
theorem groupStats_349_122_61 : statsWU 349 122 61 = (1110916, 226506739, 87710253, 54269264299) :=
  statsWU_of_cached (by decide) baseStats_122_61 plateStats_122_61 (by decide +kernel)
theorem groupStats_350_122_61 : statsWU 350 122 61 = (1114760, 227852139, 88022268, 54740154299) :=
  statsWU_of_cached (by decide) baseStats_122_61 plateStats_122_61 (by decide +kernel)
theorem groupStats_351_122_61 : statsWU 351 122 61 = (1118604, 229201383, 88334283, 55213738943) :=
  statsWU_of_cached (by decide) baseStats_122_61 plateStats_122_61 (by decide +kernel)
theorem groupStats_352_122_61 : statsWU 352 122 61 = (1122448, 230554471, 88646298, 55690025919) :=
  statsWU_of_cached (by decide) baseStats_122_61 plateStats_122_61 (by decide +kernel)
theorem groupStats_353_122_61 : statsWU 353 122 61 = (1126292, 231911403, 88958313, 56169022915) :=
  statsWU_of_cached (by decide) baseStats_122_61 plateStats_122_61 (by decide +kernel)
theorem groupStats_354_122_61 : statsWU 354 122 61 = (1130136, 233272179, 89270328, 56650737619) :=
  statsWU_of_cached (by decide) baseStats_122_61 plateStats_122_61 (by decide +kernel)
theorem groupStats_358_122_61 : statsWU 358 122 61 = (1145512, 238753723, 90518388, 58604927275) :=
  statsWU_of_cached (by decide) baseStats_122_61 plateStats_122_61 (by decide +kernel)
theorem groupStats_359_122_61 : statsWU 359 122 61 = (1149356, 240133719, 90830403, 59100345839) :=
  statsWU_of_cached (by decide) baseStats_122_61 plateStats_122_61 (by decide +kernel)
theorem groupStats_360_122_61 : statsWU 360 122 61 = (1153200, 241517559, 91142418, 59598528239) :=
  statsWU_of_cached (by decide) baseStats_122_61 plateStats_122_61 (by decide +kernel)
theorem groupStats_361_122_61 : statsWU 361 122 61 = (1157044, 242905243, 91454433, 60099482163) :=
  statsWU_of_cached (by decide) baseStats_122_61 plateStats_122_61 (by decide +kernel)
theorem groupStats_362_122_61 : statsWU 362 122 61 = (1160888, 244296771, 91766448, 60603215299) :=
  statsWU_of_cached (by decide) baseStats_122_61 plateStats_122_61 (by decide +kernel)
theorem groupStats_371_122_61 : statsWU 371 122 61 = (1195484, 256993503, 94574583, 65263146583) :=
  statsWU_of_cached (by decide) baseStats_122_61 plateStats_122_61 (by decide +kernel)
theorem groupStats_376_122_61 : statsWU 376 122 61 = (1214704, 264181783, 96134658, 67951601743) :=
  statsWU_of_cached (by decide) baseStats_122_61 plateStats_122_61 (by decide +kernel)

def baseRank_123_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData200
def tailRank_123_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData94
theorem rank_eq_123_59 : buildWUTables 123 59 = (baseRank_123_59, tailRank_123_59) := by decide +kernel
private theorem baseStats_123_59 : tailBase 123 59 = (239850, 20735000, 17070490, 1939559050) := by decide +kernel
private theorem plateStats_123_59 : tailPlate 123 59 = (3900, 318910) := by decide +kernel
theorem groupStats_347_123_59 : statsWU 347 123 59 = (1117350, 226947500, 88825240, 54101376550) :=
  statsWU_of_cached (by decide) baseStats_123_59 plateStats_123_59 (by decide +kernel)
theorem groupStats_348_123_59 : statsWU 348 123 59 = (1121250, 228304700, 89144150, 54573682150) :=
  statsWU_of_cached (by decide) baseStats_123_59 plateStats_123_59 (by decide +kernel)
theorem groupStats_349_123_59 : statsWU 349 123 59 = (1125150, 229665800, 89463060, 55048706050) :=
  statsWU_of_cached (by decide) baseStats_123_59 plateStats_123_59 (by decide +kernel)
theorem groupStats_350_123_59 : statsWU 350 123 59 = (1129050, 231030800, 89781970, 55526456050) :=
  statsWU_of_cached (by decide) baseStats_123_59 plateStats_123_59 (by decide +kernel)
theorem groupStats_351_123_59 : statsWU 351 123 59 = (1132950, 232399700, 90100880, 56006939950) :=
  statsWU_of_cached (by decide) baseStats_123_59 plateStats_123_59 (by decide +kernel)
theorem groupStats_354_123_59 : statsWU 354 123 59 = (1144650, 236529800, 91057610, 57464873050) :=
  statsWU_of_cached (by decide) baseStats_123_59 plateStats_123_59 (by decide +kernel)
theorem groupStats_355_123_59 : statsWU 355 123 59 = (1148550, 237914300, 91376520, 57956370550) :=
  statsWU_of_cached (by decide) baseStats_123_59 plateStats_123_59 (by decide +kernel)
theorem groupStats_356_123_59 : statsWU 356 123 59 = (1152450, 239302700, 91695430, 58450640950) :=
  statsWU_of_cached (by decide) baseStats_123_59 plateStats_123_59 (by decide +kernel)
theorem groupStats_357_123_59 : statsWU 357 123 59 = (1156350, 240695000, 92014340, 58947692050) :=
  statsWU_of_cached (by decide) baseStats_123_59 plateStats_123_59 (by decide +kernel)
theorem groupStats_358_123_59 : statsWU 358 123 59 = (1160250, 242091200, 92333250, 59447531650) :=
  statsWU_of_cached (by decide) baseStats_123_59 plateStats_123_59 (by decide +kernel)
theorem groupStats_359_123_59 : statsWU 359 123 59 = (1164150, 243491300, 92652160, 59950167550) :=
  statsWU_of_cached (by decide) baseStats_123_59 plateStats_123_59 (by decide +kernel)
theorem groupStats_360_123_59 : statsWU 360 123 59 = (1168050, 244895300, 92971070, 60455607550) :=
  statsWU_of_cached (by decide) baseStats_123_59 plateStats_123_59 (by decide +kernel)
theorem groupStats_365_123_59 : statsWU 365 123 59 = (1187550, 251973800, 94565620, 63025142050) :=
  statsWU_of_cached (by decide) baseStats_123_59 plateStats_123_59 (by decide +kernel)
theorem groupStats_366_123_59 : statsWU 366 123 59 = (1191450, 253401200, 94884530, 63547570450) :=
  statsWU_of_cached (by decide) baseStats_123_59 plateStats_123_59 (by decide +kernel)
theorem groupStats_369_123_59 : statsWU 369 123 59 = (1203150, 257706800, 95841260, 65132039050) :=
  statsWU_of_cached (by decide) baseStats_123_59 plateStats_123_59 (by decide +kernel)
theorem groupStats_370_123_59 : statsWU 370 123 59 = (1207050, 259149800, 96160170, 65665949050) :=
  statsWU_of_cached (by decide) baseStats_123_59 plateStats_123_59 (by decide +kernel)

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
theorem groupStats_350_123_60 : statsWU 350 123 60 = (1130208, 231269056, 89922662, 55583565024) :=
  statsWU_of_cached (by decide) baseStats_123_60 plateStats_123_60 (by decide +kernel)
theorem groupStats_351_123_60 : statsWU 351 123 60 = (1134112, 232639360, 90242058, 56064541728) :=
  statsWU_of_cached (by decide) baseStats_123_60 plateStats_123_60 (by decide +kernel)
theorem groupStats_354_123_60 : statsWU 354 123 60 = (1145824, 236773696, 91200246, 57523970144) :=
  statsWU_of_cached (by decide) baseStats_123_60 plateStats_123_60 (by decide +kernel)
theorem groupStats_355_123_60 : statsWU 355 123 60 = (1149728, 238159616, 91519642, 58015971744) :=
  statsWU_of_cached (by decide) baseStats_123_60 plateStats_123_60 (by decide +kernel)
theorem groupStats_356_123_60 : statsWU 356 123 60 = (1153632, 239549440, 91839038, 58510749088) :=
  statsWU_of_cached (by decide) baseStats_123_60 plateStats_123_60 (by decide +kernel)
theorem groupStats_358_123_60 : statsWU 358 123 60 = (1161440, 242340800, 92477830, 59508662240) :=
  statsWU_of_cached (by decide) baseStats_123_60 plateStats_123_60 (by decide +kernel)
theorem groupStats_359_123_60 : statsWU 359 123 60 = (1165344, 243742336, 92797226, 60011813664) :=
  statsWU_of_cached (by decide) baseStats_123_60 plateStats_123_60 (by decide +kernel)
theorem groupStats_360_123_60 : statsWU 360 123 60 = (1169248, 245147776, 93116622, 60517772064) :=
  statsWU_of_cached (by decide) baseStats_123_60 plateStats_123_60 (by decide +kernel)
theorem groupStats_364_123_60 : statsWU 364 123 60 = (1184864, 250808576, 94394206, 62569831584) :=
  statsWU_of_cached (by decide) baseStats_123_60 plateStats_123_60 (by decide +kernel)
theorem groupStats_365_123_60 : statsWU 365 123 60 = (1188768, 252233536, 94713602, 63089941984) :=
  statsWU_of_cached (by decide) baseStats_123_60 plateStats_123_60 (by decide +kernel)
theorem groupStats_369_123_60 : statsWU 369 123 60 = (1204384, 257972416, 95991186, 65198999904) :=
  statsWU_of_cached (by decide) baseStats_123_60 plateStats_123_60 (by decide +kernel)
theorem groupStats_370_123_60 : statsWU 370 123 60 = (1208288, 259416896, 96310582, 65733457504) :=
  statsWU_of_cached (by decide) baseStats_123_60 plateStats_123_60 (by decide +kernel)
theorem groupStats_372_123_60 : statsWU 372 123 60 = (1216096, 262317568, 96949374, 66811059104) :=
  statsWU_of_cached (by decide) baseStats_123_60 plateStats_123_60 (by decide +kernel)


end Koala7000.Anchor25QCert.LateHighRegular7040

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateHighRegular7040

open BTree renaming node → n, leaf → l
private abbrev q1 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_123_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData202
def tailRank_123_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData102
theorem rank_eq_123_61 : buildWUTables 123 61 = (baseRank_123_61, tailRank_123_61) := by decide +kernel
private theorem baseStats_123_61 : tailBase 123 61 = (240219, 20768853, 17115441, 1942781253) := by decide +kernel
private theorem plateStats_123_61 : tailPlate 123 61 = (3906, 319641) := by decide +kernel
theorem groupStats_347_123_61 : statsWU 347 123 61 = (1119069, 227298603, 89034666, 54184847703) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_348_123_61 : statsWU 348 123 61 = (1122975, 228657891, 89354307, 54657879927) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_349_123_61 : statsWU 349 123 61 = (1126881, 230021085, 89673948, 55133634633) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_350_123_61 : statsWU 350 123 61 = (1130787, 231388185, 89993589, 55612119633) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_354_123_61 : statsWU 354 123 61 = (1146411, 236895645, 91272153, 57553518813) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_355_123_61 : statsWU 355 123 61 = (1150317, 238282275, 91591794, 58045772463) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_356_123_61 : statsWU 356 123 61 = (1154223, 239672811, 91911435, 58540803279) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_358_123_61 : statsWU 358 123 61 = (1162035, 242465601, 92550717, 59539227657) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_359_123_61 : statsWU 359 123 61 = (1165941, 243867855, 92870358, 60042636843) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_360_123_61 : statsWU 360 123 61 = (1169847, 245274015, 93189999, 60548854443) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_364_123_61 : statsWU 364 123 61 = (1185471, 250937715, 94468563, 62601965223) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_365_123_61 : statsWU 365 123 61 = (1189377, 252363405, 94788204, 63122342073) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_368_123_61 : statsWU 368 123 61 = (1201095, 256663911, 95747127, 64700635587) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_369_123_61 : statsWU 369 123 61 = (1205001, 258105225, 96066768, 65232480453) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_370_123_61 : statsWU 370 123 61 = (1208907, 259550445, 96386409, 65767211853) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_372_123_61 : statsWU 372 123 61 = (1216719, 262452603, 97025691, 66845365503) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_373_123_61 : statsWU 373 123 61 = (1220625, 263909541, 97345332, 67388803377) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)

def baseRank_124_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData203
def tailRank_124_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData99
theorem rank_eq_124_60 : buildWUTables 124 60 = (baseRank_124_60, tailRank_124_60) := by decide +kernel
private theorem baseStats_124_60 : tailBase 124 60 = (245830, 21426860, 17646690, 2020682950) := by decide +kernel
private theorem plateStats_124_60 : tailPlate 124 60 = (3965, 326960) := by decide +kernel
theorem groupStats_346_124_60 : statsWU 346 124 60 = (1130025, 229212685, 90558770, 54514455905) :=
  statsWU_of_cached (by decide) baseStats_124_60 plateStats_124_60 (by decide +kernel)
theorem groupStats_347_124_60 : statsWU 347 124 60 = (1133990, 230588540, 90885730, 54991877590) :=
  statsWU_of_cached (by decide) baseStats_124_60 plateStats_124_60 (by decide +kernel)
theorem groupStats_348_124_60 : statsWU 348 124 60 = (1137955, 231968360, 91212690, 55472054950) :=
  statsWU_of_cached (by decide) baseStats_124_60 plateStats_124_60 (by decide +kernel)
theorem groupStats_349_124_60 : statsWU 349 124 60 = (1141920, 233352145, 91539650, 55954995915) :=
  statsWU_of_cached (by decide) baseStats_124_60 plateStats_124_60 (by decide +kernel)
theorem groupStats_357_124_60 : statsWU 357 124 60 = (1173640, 244565165, 94155330, 59918965015) :=
  statsWU_of_cached (by decide) baseStats_124_60 plateStats_124_60 (by decide +kernel)
theorem groupStats_362_124_60 : statsWU 362 124 60 = (1193465, 251702165, 95790130, 62488324665) :=
  statsWU_of_cached (by decide) baseStats_124_60 plateStats_124_60 (by decide +kernel)
theorem groupStats_363_124_60 : statsWU 363 124 60 = (1197430, 253141460, 96117090, 63010788750) :=
  statsWU_of_cached (by decide) baseStats_124_60 plateStats_124_60 (by decide +kernel)
theorem groupStats_364_124_60 : statsWU 364 124 60 = (1201395, 254584720, 96444050, 63536135390) :=
  statsWU_of_cached (by decide) baseStats_124_60 plateStats_124_60 (by decide +kernel)
theorem groupStats_369_124_60 : statsWU 369 124 60 = (1221220, 261860495, 98078850, 66206384465) :=
  statsWU_of_cached (by decide) baseStats_124_60 plateStats_124_60 (by decide +kernel)
theorem groupStats_370_124_60 : statsWU 370 124 60 = (1225185, 263327545, 98405810, 66749192965) :=
  statsWU_of_cached (by decide) baseStats_124_60 plateStats_124_60 (by decide +kernel)

def baseRank_124_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData204
def tailRank_124_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData103
theorem rank_eq_124_61 : buildWUTables 124 61 = (baseRank_124_61, tailRank_124_61) := by decide +kernel
private theorem baseStats_124_61 : tailBase 124 61 = (246016, 21444064, 17669566, 2022333856) := by decide +kernel
private theorem plateStats_124_61 : tailPlate 124 61 = (3968, 327329) := by decide +kernel
theorem groupStats_346_124_61 : statsWU 346 124 61 = (1130880, 229387104, 90663933, 54555824672) :=
  statsWU_of_cached (by decide) baseStats_124_61 plateStats_124_61 (by decide +kernel)
theorem groupStats_347_124_61 : statsWU 347 124 61 = (1134848, 230764000, 90991262, 55033607584) :=
  statsWU_of_cached (by decide) baseStats_124_61 plateStats_124_61 (by decide +kernel)
theorem groupStats_348_124_61 : statsWU 348 124 61 = (1138816, 232144864, 91318591, 55514148256) :=
  statsWU_of_cached (by decide) baseStats_124_61 plateStats_124_61 (by decide +kernel)
theorem groupStats_349_124_61 : statsWU 349 124 61 = (1142784, 233529696, 91645920, 55997454624) :=
  statsWU_of_cached (by decide) baseStats_124_61 plateStats_124_61 (by decide +kernel)
theorem groupStats_357_124_61 : statsWU 357 124 61 = (1174528, 244751200, 94264552, 59964422944) :=
  statsWU_of_cached (by decide) baseStats_124_61 plateStats_124_61 (by decide +kernel)
theorem groupStats_361_124_61 : statsWU 361 124 61 = (1190400, 250457184, 95573868, 62015744032) :=
  statsWU_of_cached (by decide) baseStats_124_61 plateStats_124_61 (by decide +kernel)
theorem groupStats_362_124_61 : statsWU 362 124 61 = (1194368, 251893600, 95901197, 62535726624) :=
  statsWU_of_cached (by decide) baseStats_124_61 plateStats_124_61 (by decide +kernel)
theorem groupStats_363_124_61 : statsWU 363 124 61 = (1198336, 253333984, 96228526, 63058586016) :=
  statsWU_of_cached (by decide) baseStats_124_61 plateStats_124_61 (by decide +kernel)
theorem groupStats_364_124_61 : statsWU 364 124 61 = (1202304, 254778336, 96555855, 63584330144) :=
  statsWU_of_cached (by decide) baseStats_124_61 plateStats_124_61 (by decide +kernel)
theorem groupStats_367_124_61 : statsWU 367 124 61 = (1214208, 259135200, 97537842, 65178950304) :=
  statsWU_of_cached (by decide) baseStats_124_61 plateStats_124_61 (by decide +kernel)
theorem groupStats_369_124_61 : statsWU 369 124 61 = (1222144, 262059616, 98192500, 66256599584) :=
  statsWU_of_cached (by decide) baseStats_124_61 plateStats_124_61 (by decide +kernel)
theorem groupStats_370_124_61 : statsWU 370 124 61 = (1226112, 263527776, 98519829, 66799818784) :=
  statsWU_of_cached (by decide) baseStats_124_61 plateStats_124_61 (by decide +kernel)


end Koala7000.Anchor25QCert.LateHighRegular7040

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateHighRegular7040

open BTree renaming node → n, leaf → l
private abbrev q2 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_125_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData205
def tailRank_125_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData100
theorem rank_eq_125_60 : buildWUTables 125 60 = (baseRank_125_60, tailRank_125_60) := by decide +kernel
private theorem baseStats_125_60 : tailBase 125 60 = (251625, 22109450, 18202400, 2101941050) := by decide +kernel
private theorem plateStats_125_60 : tailPlate 125 60 = (4026, 334585) := by decide +kernel
theorem groupStats_347_125_60 : statsWU 347 125 60 = (1149423, 233989778, 92814855, 55826173370) :=
  statsWU_of_cached (by decide) baseStats_125_60 plateStats_125_60 (by decide +kernel)
theorem groupStats_348_125_60 : statsWU 348 125 60 = (1153449, 235390826, 93149440, 56313738074) :=
  statsWU_of_cached (by decide) baseStats_125_60 plateStats_125_60 (by decide +kernel)
theorem groupStats_359_125_60 : statsWU 359 125 60 = (1197735, 251068070, 96829875, 61863925310) :=
  statsWU_of_cached (by decide) baseStats_125_60 plateStats_125_60 (by decide +kernel)
theorem groupStats_360_125_60 : statsWU 360 125 60 = (1201761, 252517430, 97164460, 62385694910) :=
  statsWU_of_cached (by decide) baseStats_125_60 plateStats_125_60 (by decide +kernel)
theorem groupStats_362_125_60 : statsWU 362 125 60 = (1209813, 255428228, 97833630, 63437950400) :=
  statsWU_of_cached (by decide) baseStats_125_60 plateStats_125_60 (by decide +kernel)
theorem groupStats_363_125_60 : statsWU 363 125 60 = (1213839, 256889666, 98168215, 63968452394) :=
  statsWU_of_cached (by decide) baseStats_125_60 plateStats_125_60 (by decide +kernel)
theorem groupStats_367_125_60 : statsWU 367 125 60 = (1229943, 262775678, 99506555, 66119809910) :=
  statsWU_of_cached (by decide) baseStats_125_60 plateStats_125_60 (by decide +kernel)
theorem groupStats_369_125_60 : statsWU 369 125 60 = (1237995, 265742840, 100175725, 67213211120) :=
  statsWU_of_cached (by decide) baseStats_125_60 plateStats_125_60 (by decide +kernel)
theorem groupStats_370_125_60 : statsWU 370 125 60 = (1242021, 267232460, 100510310, 67764370520) :=
  statsWU_of_cached (by decide) baseStats_125_60 plateStats_125_60 (by decide +kernel)
theorem groupStats_372_125_60 : statsWU 372 125 60 = (1250073, 270223778, 101179480, 68875647170) :=
  statsWU_of_cached (by decide) baseStats_125_60 plateStats_125_60 (by decide +kernel)

def baseRank_125_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData206
def tailRank_125_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData104
theorem rank_eq_125_61 : buildWUTables 125 61 = (baseRank_125_61, tailRank_125_61) := by decide +kernel
private theorem baseStats_125_61 : tailBase 125 61 = (251875, 22132760, 18233270, 2104195990) := by decide +kernel
private theorem plateStats_125_61 : tailPlate 125 61 = (4030, 335079) := by decide +kernel
theorem groupStats_347_125_61 : statsWU 347 125 61 = (1150565, 234223600, 92955887, 55881805590) :=
  statsWU_of_cached (by decide) baseStats_125_61 plateStats_125_61 (by decide +kernel)
theorem groupStats_356_125_61 : statsWU 356 125 61 = (1186835, 246990640, 95971598, 60376045470) :=
  statsWU_of_cached (by decide) baseStats_125_61 plateStats_125_61 (by decide +kernel)
theorem groupStats_359_125_61 : statsWU 359 125 61 = (1198925, 251318860, 96976835, 61925556290) :=
  statsWU_of_cached (by decide) baseStats_125_61 plateStats_125_61 (by decide +kernel)
theorem groupStats_361_125_61 : statsWU 361 125 61 = (1206985, 254224490, 97646993, 62973037920) :=
  statsWU_of_cached (by decide) baseStats_125_61 plateStats_125_61 (by decide +kernel)
theorem groupStats_362_125_61 : statsWU 362 125 61 = (1211015, 255683350, 97982072, 63501145240) :=
  statsWU_of_cached (by decide) baseStats_125_61 plateStats_125_61 (by decide +kernel)
theorem groupStats_366_125_61 : statsWU 366 125 61 = (1227135, 261559090, 99322388, 65642872620) :=
  statsWU_of_cached (by decide) baseStats_125_61 plateStats_125_61 (by decide +kernel)
theorem groupStats_368_125_61 : statsWU 368 125 61 = (1235195, 264521140, 99992546, 66731428010) :=
  statsWU_of_cached (by decide) baseStats_125_61 plateStats_125_61 (by decide +kernel)
theorem groupStats_369_125_61 : statsWU 369 125 61 = (1239225, 266008210, 100327625, 67280156840) :=
  statsWU_of_cached (by decide) baseStats_125_61 plateStats_125_61 (by decide +kernel)
theorem groupStats_372_125_61 : statsWU 372 125 61 = (1251315, 270493600, 101332862, 68944244590) :=
  statsWU_of_cached (by decide) baseStats_125_61 plateStats_125_61 (by decide +kernel)

private theorem baseStats_126_61 : tailBase 126 61 = (257796, 22835065, 18806615, 2188410125) := by decide +kernel
private theorem plateStats_126_61 : tailPlate 126 61 = (4092, 342891) := by decide +kernel
theorem groupStats_355_126_61 : statsWU 355 126 61 = (1198956, 249184045, 97671545, 60774208385) :=
  statsWU_of_cached (by decide) baseStats_126_61 plateStats_126_61 (by decide +kernel)
theorem groupStats_361_126_61 : statsWU 361 126 61 = (1223508, 257985937, 99728891, 63929758277) :=
  statsWU_of_cached (by decide) baseStats_126_61 plateStats_126_61 (by decide +kernel)
theorem groupStats_362_126_61 : statsWU 362 126 61 = (1227600, 259467241, 100071782, 64465990325) :=
  statsWU_of_cached (by decide) baseStats_126_61 plateStats_126_61 (by decide +kernel)
theorem groupStats_363_126_61 : statsWU 363 126 61 = (1231692, 260952637, 100414673, 65005189073) :=
  statsWU_of_cached (by decide) baseStats_126_61 plateStats_126_61 (by decide +kernel)
theorem groupStats_369_126_61 : statsWU 369 126 61 = (1256244, 269950945, 102472019, 68303140565) :=
  statsWU_of_cached (by decide) baseStats_126_61 plateStats_126_61 (by decide +kernel)


end Koala7000.Anchor25QCert.LateHighRegular7040

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateHighRegular7040

open BTree renaming node → n, leaf → l
private abbrev q3 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_127_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData208
def tailRank_127_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData106
theorem rank_eq_127_61 : buildWUTables 127 61 = (baseRank_127_61, tailRank_127_61) := by decide +kernel
private theorem baseStats_127_61 : tailBase 127 61 = (263779, 23551103, 19389663, 2275019103) := by decide +kernel
private theorem plateStats_127_61 : tailPlate 127 61 = (4154, 350765) := by decide +kernel
theorem groupStats_367_127_61 : statsWU 367 127 61 = (1264893, 270826261, 103924028, 68197374889) :=
  statsWU_of_cached (by decide) baseStats_127_61 plateStats_127_61 (by decide +kernel)
theorem groupStats_372_127_61 : statsWU 372 127 61 = (1285663, 278511161, 105677853, 71040829429) :=
  statsWU_of_cached (by decide) baseStats_127_61 plateStats_127_61 (by decide +kernel)

def baseRank_127_62 : BTree Nat := (n (n (n (n (n (n (n (n (q3 0 4157 8375 12656) (q3 21088 29641 38316 51134)) (n (q3 64130 77304 94610 112148) (q3 129917 151804 173974 196425))) (n (n (q3 222977 249860 277071 308363) (q3 340031 372071 408169 444685)) (n (q3 481614 522575 563993 605862) (q3 651734 698099 744950 795772)))) (n (n (n (q3 847120 898986 954788 1011146) (q3 1068051 1128854 1190240 1252199)) (n (q3 1318015 1384438 1451457 1522289) (q3 1593749 1665825 1741667 1818155))) (n (n (q3 1895276 1976113 2057611 2139756) (q3 2225564 2312045 2399184 2489930)) (n (q3 2581358 2673452 2769094 2865424) (q3 2962425 3062912 3164090 3265941))))) (n (n (n (n (q3 3371214 3477179 3583819 3693815) (q3 3804505 3915869 4030525 4145874)) (n (q3 4261899 4381149 4501094 4621714) (q3 4745495 4869970 4995122 5123368))) (n (n (q3 5252310 5381928 5514576 5647919) (q3 5781940 5918924 6056605 6194963)) (n (q3 6336220 6478173 6620805 6766269) (q3 6912431 7059271 7208879 7359184)))) (n (n (n (q3 7510169 7663855 7818240 7973304) (q3 8131005 8289404 8448484 8610134)) (n (q3 8772484 8935514 9101050 9267285) (q3 9434202 9603558 9773615 9944353))) (n (n (q3 10117466 10291279 10465775 10642579) (q3 10820085 10998273 11178705 11359838)) (n (q3 11541655 11725649 11910346 12095726) (q3 12283219 12471414 12660294 12851220)))))) (n (n (n (n (n (q3 13042850 13235164 13429460 13624459) (q3 13820144 14017744 14216049 14415039)) (n (q3 14615880 14817425 15019657 15223673) (q3 15428395 15633803 15840931 16048764))) (n (n (q3 16257285 16467459 16678340 16889908) (q3 17103065 17316928 17531480 17747554)) (n (q3 17964336 18181806 18400734 18620369) (q3 18840694 19062410 19284835 19507949)))) (n (n (n (q3 19732390 19957539 20183379 20410479) (q3 20638289 20866789 21096485 21326890)) (n (q3 21557987 21790213 22023150 22256778) (q3 22491471 22726874 22962970 23200064))) (n (n (q3 23437870 23676368 23915800 24155943) (q3 24396780 24638484 24880901 25124011)) (n (q3 25367924 25612549 25857869 26103925) (q3 26350695 26598159 26846295 27095145))))) (n (n (n (n (q3 27344625 27594777 27845580 28097013) (q3 28349056 28601689 28854892 29108646)) (n (q3 29362932 29617731 29873025 30128796) (q3 30385026 30641698 30898795 31156300))) (n (n (q3 31414197 31672470 31931103 32190081) (q3 32449389 32709012 32968936 33229147)) (n (q3 33489631 33750375 34011366 34272591) (q3 34534038 34795695 35057550 35319592)))) (n (n (n (q3 35581810 35844193 36106731 36369414) (q3 36632232 36895176 37158237 37421406)) (n (q3 37684675 37948036 38211481 38475003) (q3 38738595 39002250 39265962 39529725))) (n (n (q3 39793533 40057381 40321264 40585177) (q3 40849116 41113077 41377056 41641050)) (n (q3 41905056 42169071 42433093 42697120) (q3 42961150 43225182 43489215 43753248))))))) (n (n (n (n (n (n (q3 44017281 44281314 44545347 44809380) (q3 45073413 45337446 45601479 45865512)) (n (q3 46129545 46393578 46657611 46921644) (q3 47185677 47449710 47713743 47977776))) (n (n (q3 48241809 48505842 48769875 49033908) (q3 49297941 49561974 49826007 50090040)) (n (q3 50354073 50618106 50882139 51146172) (q3 51410205 51674238 51938271 52202304)))) (n (n (n (q3 52466337 52730370 52994403 53258436) (q3 53522469 53786502 54050535 54314568)) (n (q3 54578601 54842634 55106667 55370700) (q3 55634733 55898766 56162799 56426832))) (n (n (q3 56690865 56954898 57218931 57482964) (q3 57746997 58011030 58275063 58539096)) (n (q3 58803129 59067162 59331195 59595228) (q3 59859261 60123294 60387327 60651360))))) (n (n (n (n (q3 60915393 61179426 61443459 61707492) (q3 61971525 62235558 62499591 62763624)) (n (q3 63027657 63291690 63555723 63819756) (q3 64083789 64347822 64611855 64875888))) (n (n (q3 65139921 65403954 65667987 65932020) (q3 66196053 66460086 66724119 66988152)) (n (q3 67252185 67516218 67780251 68044284) (q3 68308317 68572350 68836383 69100416)))) (n (n (n (q3 69364449 69628482 69892515 70156548) (q3 70420581 70684614 70948647 71212680)) (n (q3 71476713 71740746 72004779 72268812) (q3 72532845 72796878 73060911 73324944))) (n (n (q3 73588977 73853010 74117043 74381076) (q3 74645109 74909142 75173175 75437208)) (n (q3 75701241 75965274 76229307 76493340) (q3 76757373 77021406 77285439 77549472)))))) (n (n (n (n (n (q3 77813505 78077538 78341571 78605604) (q3 78869637 79133670 79397703 79661736)) (n (q3 79925769 80189802 80453835 80717868) (q3 80981901 81245934 81509967 81774000))) (n (n (q3 82038033 82302066 82566099 82830132) (q3 83094165 83358198 83622231 83886264)) (n (q3 84150297 84414330 84678363 84942396) (q3 85206429 85470462 85734495 85998528)))) (n (n (n (q3 86262561 86526594 86790627 87054660) (q3 87318693 87582726 87846759 88110792)) (n (q3 88374825 88638858 88902891 89166924) (q3 89430957 89694990 89959023 90223056))) (n (n (q3 90487089 90751122 91015155 91279188) (q3 91543221 91807254 92071287 92335320)) (n (q3 92599353 92863386 93127419 93391452) (q3 93655485 93919518 94183551 94447584))))) (n (n (n (n (q3 94711617 94975650 95239683 95503716) (q3 95767749 96031782 96295815 96559848)) (n (q3 96823881 97087914 97351947 97615980) (q3 97880013 98144046 98408079 98672112))) (n (n (q3 98936145 99200178 99464211 99728244) (q3 99992277 100256310 100520343 100784376)) (n (q3 101048409 101312442 101576475 101840508) (q3 102104541 102368574 102632607 102896640)))) (n (n (n (q3 103160673 103424706 103688739 103952772) (q3 104216805 104480838 104744871 105008904)) (n (q3 105272937 105536970 105801003 106065036) (q3 106329069 106593102 106857135 107121168))) (n (n (q3 107385201 107649234 107913267 108177300) (q3 108441333 108705366 108969399 109233432)) (n (q3 109497465 109761498 110025531 110289564) (q3 110553597 110817630 111081663 111345696)))))))) (n (n (n (n (n (n (n (q3 111609729 111873762 112137795 112401828) (q3 112665861 112929894 113193927 113457960)) (n (q3 113721993 113986026 114250059 114514092) (q3 114778125 115042158 115306191 115570224))) (n (n (q3 115834257 116098290 116362323 116626356) (q3 116890389 117154422 117418455 117682488)) (n (q3 117946521 118210554 118474587 118738620) (q3 119002653 119266686 119530719 119794752)))) (n (n (n (q3 120058785 120322818 120586851 120850884) (q3 121114917 121378950 121642983 121907016)) (n (q3 122171049 122435082 122699115 122963148) (q3 123227181 123491214 123755247 124019280))) (n (n (q3 124283313 124547346 124811379 125075412) (q3 125339445 125603478 125867511 126131544)) (n (q3 126395577 126659610 126923643 127187676) (q3 127451709 127715742 127979775 128243808))))) (n (n (n (n (q3 128507841 128771874 129035907 129299940) (q3 129563973 129828006 130092039 130356072)) (n (q3 130620105 130884138 131148171 131412204) (q3 131676237 131940270 132204303 132468336))) (n (n (q3 132732369 132996402 133260435 133524468) (q3 133788501 134052534 134316567 134580600)) (n (q3 134844633 135108666 135372699 135636732) (q3 135900765 136164798 136428831 136692864)))) (n (n (n (q3 136956897 137220930 137484963 137748996) (q3 138013029 138277062 138541095 138805128)) (n (q3 139069161 139333194 139597227 139861260) (q3 140125293 140389326 140653359 140917392))) (n (n (q3 141181425 141445458 141709491 141973524) (q3 142237557 142501590 142765623 143029656)) (n (q3 143293689 143557722 143821755 144085788) (q3 144349821 144613854 144877887 145141920)))))) (n (n (n (n (n (q3 145405953 145669986 145934019 146198052) (q3 146462085 146726118 146990151 147254184)) (n (q3 147518217 147782250 148046283 148310316) (q3 148574349 148838382 149102415 149366448))) (n (n (q3 149630481 149894514 150158547 150422580) (q3 150686613 150950646 151214679 151478712)) (n (q3 151742745 152006778 152270811 152534844) (q3 152798877 153062910 153326943 153590976)))) (n (n (n (q3 153855009 154119042 154383075 154647108) (q3 154911141 155175174 155439207 155703240)) (n (q3 155967273 156231306 156495339 156759372) (q3 157023405 157287438 157551471 157815504))) (n (n (q3 158079537 158343570 158607603 158871636) (q3 159135669 159399702 159663735 159927768)) (n (q3 160191801 160455834 160719867 160983900) (q3 161247933 161511966 161775999 162040032))))) (n (n (n (n (q3 162304065 162568098 162832131 163096164) (q3 163360197 163624230 163888263 164152296)) (n (q3 164416329 164680362 164944395 165208428) (q3 165472461 165736494 166000527 166264560))) (n (n (q3 166528593 166792626 167056659 167320692) (q3 167584725 167848758 168112791 168376824)) (n (q3 168640857 168904890 169168923 169432956) (q3 169696989 169961022 170225055 170489088)))) (n (n (n (q3 170753121 171017154 171281187 171545220) (q3 171809253 172073286 172337319 172601352)) (n (q3 172865385 173129418 173393451 173657484) (q3 173921517 174185550 174449583 174713616))) (n (n (q3 174977649 175241682 175505715 175769748) (q3 176033781 176297814 176561847 176825880)) (n (q3 177089913 177353946 177617979 177882012) (q3 178146045 178410078 178674111 178938144))))))) (n (n (n (n (n (n (q3 179202177 179466210 179730243 179994276) (q3 180258309 180522342 180786375 181050408)) (n (q3 181314441 181578474 181842507 182106540) (q3 182370573 182634606 182898639 183162672))) (n (n (q3 183426705 183690738 183954771 184218804) (q3 184482837 184746870 185010903 185274936)) (n (q3 185538969 185803002 186067035 186331068) (q3 186595101 186859134 187123167 187387200)))) (n (n (n (q3 187651233 187915266 188179299 188443332) (q3 188707365 188971398 189235431 189499464)) (n (q3 189763497 190027530 190291563 190555596) (q3 190819629 191083662 191347695 191611728))) (n (n (q3 191875761 192139794 192403827 192667860) (q3 192931893 193195926 193459959 193723992)) (n (q3 193988025 194252058 194516091 194780124) (q3 195044157 195308190 195572223 195836256))))) (n (n (n (n (q3 196100289 196364322 196628355 196892388) (q3 197156421 197420454 197684487 197948520)) (n (q3 198212553 198476586 198740619 199004652) (q3 199268685 199532718 199796751 200060784))) (n (n (q3 200324817 200588850 200852883 201116916) (q3 201380949 201644982 201909015 202173048)) (n (q3 202437081 202701114 202965147 203229180) (q3 203493213 203757246 204021279 204285312)))) (n (n (n (q3 204549345 204813378 205077411 205341444) (q3 205605477 205869510 206133543 206397576)) (n (q3 206661609 206925642 207189675 207453708) (q3 207717741 207981774 208245807 208509840))) (n (n (q3 208773873 209037906 209301939 209565972) (q3 209830005 210094038 210358071 210622104)) (n (q3 210886137 211150170 211414203 211678236) (q3 211942269 212206302 212470335 212734368)))))) (n (n (n (n (n (q3 212998401 213262434 213526467 213790500) (q3 214054533 214318566 214582599 214846632)) (n (q3 215110665 215374698 215638731 215902764) (q3 216166797 216430830 216694863 216958896))) (n (n (q3 217222929 217486962 217750995 218015028) (q3 218279061 218543094 218807127 219071160)) (n (q3 219335193 219599226 219863259 220127292) (q3 220391325 220655358 220919391 221183424)))) (n (n (n (q3 221447457 221711490 221975523 222239556) (q3 222503589 222767622 223031655 223295688)) (n (q3 223559721 223823754 224087787 224351820) (q3 224615853 224879886 225143919 225407952))) (n (n (q3 225671985 225936018 226200051 226464084) (q3 226728117 226992150 227256183 227520216)) (n (q3 227784249 228048282 228312315 228576348) (q3 228840381 229104414 229368447 229632480))))) (n (n (n (n (q3 229896513 230160546 230424579 230688612) (q3 230952645 231216678 231480711 231744744)) (n (q3 232008777 232272810 232536843 232800876) (q3 233064909 233328942 233592975 233857008))) (n (n (q3 234121041 234385074 234649107 234913140) (q3 235177173 235441206 235705239 235969272)) (n (q3 236233305 236497338 236761371 237025404) (q3 237289437 237553470 237817503 238081536)))) (n (n (n (q3 238345569 238609602 238873635 239137668) (q3 239401701 239665734 239929767 240193800)) (n (q3 240457833 240721866 240985899 241249932) (q3 241513965 241777998 242042031 242306064))) (n (n (q3 242570097 242834130 243098163 243362196) (q3 243626229 243890262 244154295 244418328)) (n (q3 244682361 244946394 245210427 245474460) (q3 245738493 246002526 246266559 246530592)))))))))
def tailRank_127_62 : BTree Nat := (n (n (n (n (n (n (n (n (q3 0 1 4 10) (q3 21 39 66 105)) (n (q3 159 231 325 445) (q3 595 780 1005 1275))) (n (n (q3 1596 1974 2415 2926) (q3 3514 4186 4950 5814)) (n (q3 6786 7875 9090 10440) (q3 11935 13585 15400 17391)))) (n (n (n (q3 19569 21945 24531 27339) (q3 30381 33670 37219 41041)) (n (q3 45150 49560 54285 59340) (q3 64740 70500 76636 83164))) (n (n (q3 90100 97461 105264 113526) (q3 122265 131499 141246 151525)) (n (q3 162355 173755 185745 198345) (q3 211575 225456 240009 255255))))) (n (n (n (n (q3 271215 287911 305363 323594) (q3 342624 362476 383170 404729)) (n (q3 427173 450525 474805 500036) (q3 526238 553434 581644 610891))) (n (n (q3 641195 672579 705063 738670) (q3 773420 809336 846438 884749)) (n (q3 924289 965081 1007145 1050504) (q3 1095178 1141190 1188560 1237311)))) (n (n (n (q3 1287463 1339039 1392059 1446546) (q3 1502520 1560004 1619018 1679585)) (n (q3 1741725 1805461 1870813 1937804) (q3 2006454 2076786 2148820 2222579))) (n (n (q3 2298083 2375355 2454415 2535286) (q3 2617988 2702544 2788974 2877301)) (n (q3 2967545 3059729 3153873 3250000) (q3 3348130 3448286 3550488 3654759)))))) (n (n (n (n (n (q3 3761119 3869591 3980195 4092954) (q3 4207888 4325020 4444370 4565961)) (n (q3 4689813 4815949 4944389 5075156) (q3 5208270 5343754 5481628 5621915))) (n (n (q3 5764635 5909811 6057463 6207614) (q3 6360284 6515496 6673270 6833629)) (n (q3 6996593 7162185 7330425 7501336) (q3 7674938 7851254 8030304 8212111)))) (n (n (n (q3 8396695 8584079 8774283 8967330) (q3 9163240 9362036 9563738 9768369)) (n (q3 9975949 10186501 10400045 10616604) (q3 10836198 11058850 11284580 11513411))) (n (n (q3 11745363 11980459 12218719 12460166) (q3 12704820 12952704 13203838 13458245)) (n (q3 13715945 13976961 14241313 14509024) (q3 14780114 15054606 15332520 15613878))))) (n (n (n (n (q3 15898701 16187010 16478826 16774170) (q3 17073062 17375522 17681570 17991225)) (n (q3 18304506 18621432 18942021 19266291) (q3 19594260 19925945 20261363 20600531))) (n (n (q3 20943465 21290181 21640695 21995022) (q3 22353177 22715175 23081030 23450756)) (n (q3 23824367 24201876 24583296 24968640) (q3 25357920 25751148 26148336 26549495)))) (n (n (n (q3 26954636 27363770 27776907 28194057) (q3 28615230 29040435 29469681 29902977)) (n (q3 30340331 30781751 31227245 31676820) (q3 32130483 32588241 33050100 33516066))) (n (n (q3 33986145 34460342 34938662 35421110) (q3 35907690 36398406 36893262 37392261)) (n (q3 37895406 38402700 38914145 39429743) (q3 39949496 40473405 41001471 41533695))))))) (n (n (n (n (n (n (q3 42070077 42610617 43155315 43704171) (q3 44257185 44814357 45375687 45941175)) (n (q3 46510821 47084625 47662587 48244707) (q3 48830985 49421421 50016015 50614767))) (n (n (q3 51217677 51824745 52435971 53051355) (q3 53670897 54294597 54922455 55554471)) (n (q3 56190645 56830977 57475467 58124115) (q3 58776921 59433885 60095007 60760287)))) (n (n (n (q3 61429725 62103321 62781075 63462987) (q3 64149057 64839285 65533671 66232215)) (n (q3 66934917 67641777 68352795 69067971) (q3 69787305 70510797 71238447 71970255))) (n (n (q3 72706221 73446345 74190627 74939067) (q3 75691665 76448421 77209335 77974407)) (n (q3 78743637 79517025 80294571 81076275) (q3 81862137 82652157 83446335 84244671))))) (n (n (n (n (q3 85047165 85853817 86664627 87479595) (q3 88298721 89122005 89949447 90781047)) (n (q3 91616805 92456721 93300795 94149027) (q3 95001417 95857965 96718671 97583535))) (n (n (q3 98452557 99325737 100203075 101084571) (q3 101970225 102860037 103754007 104652135)) (n (q3 105554421 106460865 107371467 108286227) (q3 109205145 110128221 111055455 111986847)))) (n (n (n (q3 112922397 113862105 114805971 115753995) (q3 116706177 117662517 118623015 119587671)) (n (q3 120556485 121529457 122506587 123487875) (q3 124473321 125462925 126456687 127454607))) (n (n (q3 128456685 129462921 130473315 131487867) (q3 132506577 133529445 134556471 135587655)) (n (q3 136622997 137662497 138706155 139753971) (q3 140805945 141862077 142922367 143986815)))))) (n (n (n (n (n (q3 145055421 146128185 147205107 148286187) (q3 149371425 150460821 151554375 152652087)) (n (q3 153753957 154859985 155970171 157084515) (q3 158203017 159325677 160452495 161583471))) (n (n (q3 162718605 163857897 165001347 166148955) (q3 167300721 168456645 169616727 170780967)) (n (q3 171949365 173121921 174298635 175479507) (q3 176664537 177853725 179047071 180244575)))) (n (n (n (q3 181446237 182652057 183862035 185076171) (q3 186294465 187516917 188743527 189974295)) (n (q3 191209221 192448305 193691547 194938947) (q3 196190505 197446221 198706095 199970127))) (n (n (q3 201238317 202510665 203787171 205067835) (q3 206352657 207641637 208934775 210232071)) (n (q3 211533525 212839137 214148907 215462835) (q3 216780921 218103165 219429567 220760127))))) (n (n (n (n (q3 222094845 223433721 224776755 226123947) (q3 227475297 228830805 230190471 231554295)) (n (q3 232922277 234294417 235670715 237051171) (q3 238435785 239824557 241217487 242614575))) (n (n (q3 244015821 245421225 246830787 248244507) (q3 249662385 251084421 252510615 253940967)) (n (q3 255375477 256814145 258256971 259703955) (q3 261155097 262610397 264069855 265533471)))) (n (n (n (q3 267001245 268473177 269949267 271429515) (q3 272913921 274402485 275895207 277392087)) (n (q3 278893125 280398321 281907675 283421187) (q3 284938857 286460685 287986671 289516815))) (n (n (q3 291051117 292589577 294132195 295678971) (q3 297229905 298784997 300344247 301907655)) (n (q3 303475221 305046945 306622827 308202867) (q3 309787065 311375421 312967935 314564607)))))))) (n (n (n (n (n (n (n (q3 316165437 317770425 319379571 320992875) (q3 322610337 324231957 325857735 327487671)) (n (q3 329121765 330760017 332402427 334048995) (q3 335699721 337354605 339013647 340676847))) (n (n (q3 342344205 344015721 345691395 347371227) (q3 349055217 350743365 352435671 354132135)) (n (q3 355832757 357537537 359246475 360959571) (q3 362676825 364398237 366123807 367853535)))) (n (n (n (q3 369587421 371325465 373067667 374814027) (q3 376564545 378319221 380078055 381841047)) (n (q3 383608197 385379505 387154971 388934595) (q3 390718377 392506317 394298415 396094671))) (n (n (q3 397895085 399699657 401508387 403321275) (q3 405138321 406959525 408784887 410614407)) (n (q3 412448085 414285921 416127915 417974067) (q3 419824377 421678845 423537471 425400255))))) (n (n (n (n (q3 427267197 429138297 431013555 432892971) (q3 434776545 436664277 438556167 440452215)) (n (q3 442352421 444256785 446165307 448077987) (q3 449994825 451915821 453840975 455770287))) (n (n (q3 457703757 459641385 461583171 463529115) (q3 465479217 467433477 469391895 471354471)) (n (q3 473321205 475292097 477267147 479246355) (q3 481229721 483217245 485208927 487204767)))) (n (n (n (q3 489204765 491208921 493217235 495229707) (q3 497246337 499267125 501292071 503321175)) (n (q3 505354437 507391857 509433435 511479171) (q3 513529065 515583117 517641327 519703695))) (n (n (q3 521770221 523840905 525915747 527994747) (q3 530077905 532165221 534256695 536352327)) (n (q3 538452117 540556065 542664171 544776435) (q3 546892857 549013437 551138175 553267071)))))) (n (n (n (n (n (q3 555400125 557537337 559678707 561824235) (q3 563973921 566127765 568285767 570447927)) (n (q3 572614245 574784721 576959355 579138147) (q3 581321097 583508205 585699471 587894895))) (n (n (q3 590094477 592298217 594506115 596718171) (q3 598934385 601154757 603379287 605607975)) (n (q3 607840821 610077825 612318987 614564307) (q3 616813785 619067421 621325215 623587167)))) (n (n (n (q3 625853277 628123545 630397971 632676555) (q3 634959297 637246197 639537255 641832471)) (n (q3 644131845 646435377 648743067 651054915) (q3 653370921 655691085 658015407 660343887))) (n (n (q3 662676525 665013321 667354275 669699387) (q3 672048657 674402085 676759671 679121415)) (n (q3 681487317 683857377 686231595 688609971) (q3 690992505 693379197 695770047 698165055))))) (n (n (n (n (q3 700564221 702967545 705375027 707786667) (q3 710202465 712622421 715046535 717474807)) (n (q3 719907237 722343825 724784571 727229475) (q3 729678537 732131757 734589135 737050671))) (n (n (q3 739516365 741986217 744460227 746938395) (q3 749420721 751907205 754397847 756892647)) (n (q3 759391605 761894721 764401995 766913427) (q3 769429017 771948765 774472671 777000735)))) (n (n (n (q3 779532957 782069337 784609875 787154571) (q3 789703425 792256437 794813607 797374935)) (n (q3 799940421 802510065 805083867 807661827) (q3 810243945 812830221 815420655 818015247))) (n (n (q3 820613997 823216905 825823971 828435195) (q3 831050577 833670117 836293815 838921671)) (n (q3 841553685 844189857 846830187 849474675) (q3 852123321 854776125 857433087 860094207))))))) (n (n (n (n (n (n (q3 862759485 865428921 868102515 870780267) (q3 873462177 876148245 878838471 881532855)) (n (q3 884231397 886934097 889640955 892351971) (q3 895067145 897786477 900509967 903237615))) (n (n (q3 905969421 908705385 911445507 914189787) (q3 916938225 919690821 922447575 925208487)) (n (q3 927973557 930742785 933516171 936293715) (q3 939075417 941861277 944651295 947445471)))) (n (n (n (q3 950243805 953046297 955852947 958663755) (q3 961478721 964297845 967121127 969948567)) (n (q3 972780165 975615921 978455835 981299907) (q3 984148137 987000525 989857071 992717775))) (n (n (q3 995582637 998451657 1001324835 1004202171) (q3 1007083665 1009969317 1012859127 1015753095)) (n (q3 1018651221 1021553505 1024459947 1027370547) (q3 1030285305 1033204221 1036127295 1039054527))))) (n (n (n (n (q3 1041985917 1044921465 1047861171 1050805035) (q3 1053753057 1056705237 1059661575 1062622071)) (n (q3 1065586725 1068555537 1071528507 1074505635) (q3 1077486921 1080472365 1083461967 1086455727))) (n (n (q3 1089453645 1092455721 1095461955 1098472347) (q3 1101486897 1104505605 1107528471 1110555495)) (n (q3 1113586677 1116622017 1119661515 1122705171) (q3 1125752985 1128804957 1131861087 1134921375)))) (n (n (n (q3 1137985821 1141054425 1144127187 1147204107) (q3 1150285185 1153370421 1156459815 1159553367)) (n (q3 1162651077 1165752945 1168858971 1171969155) (q3 1175083497 1178201997 1181324655 1184451471))) (n (n (q3 1187582445 1190717577 1193856867 1197000315) (q3 1200147921 1203299685 1206455607 1209615687)) (n (q3 1212779925 1215948321 1219120875 1222297587) (q3 1225478457 1228663485 1231852671 1235046015)))))) (n (n (n (n (n (q3 1238243517 1241445177 1244650995 1247860971) (q3 1251075105 1254293397 1257515847 1260742455)) (n (q3 1263973221 1267208145 1270447227 1273690467) (q3 1276937865 1280189421 1283445135 1286705007))) (n (n (q3 1289969037 1293237225 1296509571 1299786075) (q3 1303066737 1306351557 1309640535 1312933671)) (n (q3 1316230965 1319532417 1322838027 1326147795) (q3 1329461721 1332779805 1336102047 1339428447)))) (n (n (n (q3 1342759005 1346093721 1349432595 1352775627) (q3 1356122817 1359474165 1362829671 1366189335)) (n (q3 1369553157 1372921137 1376293275 1379669571) (q3 1383050025 1386434637 1389823407 1393216335))) (n (n (q3 1396613421 1400014665 1403420067 1406829627) (q3 1410243345 1413661221 1417083255 1420509447)) (n (q3 1423939797 1427374305 1430812971 1434255795) (q3 1437702777 1441153917 1444609215 1448068671))))) (n (n (n (n (q3 1451532285 1455000057 1458471987 1461948075) (q3 1465428321 1468912725 1472401287 1475894007)) (n (q3 1479390885 1482891921 1486397115 1489906467) (q3 1493419977 1496937645 1500459471 1503985455))) (n (n (q3 1507515597 1511049897 1514588355 1518130971) (q3 1521677745 1525228677 1528783767 1532343015)) (n (q3 1535906421 1539473985 1543045707 1546621587) (q3 1550201625 1553785821 1557374175 1560966687)))) (n (n (n (q3 1564563357 1568164185 1571769171 1575378315) (q3 1578991617 1582609077 1586230695 1589856471)) (n (q3 1593486405 1597120497 1600758747 1604401155) (q3 1608047721 1611698445 1615353327 1619012367))) (n (n (q3 1622675565 1626342921 1630014435 1633690107) (q3 1637369937 1641053925 1644742071 1648434375)) (n (q3 1652130837 1655831457 1659536235 1663245171) (q3 1666958265 1670675517 1674396927 1678122495)))))))))
theorem rank_eq_127_62 : buildWUTables 127 62 = (baseRank_127_62, tailRank_127_62) := by decide +kernel
private theorem baseStats_127_62 : tailBase 127 62 = (264033, 23575167, 19421535, 2277384417) := by decide +kernel
private theorem plateStats_127_62 : tailPlate 127 62 = (4158, 351267) := by decide +kernel
theorem groupStats_384_127_62 : statsWU 384 127 62 = (1336797, 297666369, 110048421, 78258219039) :=
  statsWU_of_cached (by decide) baseStats_127_62 plateStats_127_62 (by decide +kernel)


end Koala7000.Anchor25QCert.LateHighRegular7040

end BundlePiece3
