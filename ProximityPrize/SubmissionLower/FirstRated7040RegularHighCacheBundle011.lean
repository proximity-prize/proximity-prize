import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle001
import ProximityPrize.SubmissionLower.AnchorStatsTail7034
import ProximityPrize.SubmissionLower.PackedRankData7040Part003
import ProximityPrize.SubmissionLower.PackedRankData7040Part001
import ProximityPrize.SubmissionLower.PackedRankData7040Part002
import ProximityPrize.SubmissionLower.PackedRankData7040Part004

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularHigh7040

open BTree renaming node → n, leaf → l
private abbrev q0 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_119_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData187
def tailRank_119_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData82
theorem rank_eq_119_57 : buildWUTables 119 57 = (baseRank_119_57, tailRank_119_57) := by decide +kernel
private theorem baseStats_119_57 : tailBase 119 57 = (217413, 18179259, 14965769, 1644885249) := by decide +kernel
private theorem plateStats_119_57 : tailPlate 119 57 = (3654, 289043) := by decide +kernel
theorem groupStats_340_119_57 : statsWU 340 119 57 = (1028601, 204346905, 79133315, 47701841523) :=
  statsWU_of_cached (by decide) baseStats_119_57 plateStats_119_57 (by decide +kernel)
theorem groupStats_341_119_57 : statsWU 341 119 57 = (1032255, 205592919, 79422358, 48126732297) :=
  statsWU_of_cached (by decide) baseStats_119_57 plateStats_119_57 (by decide +kernel)
theorem groupStats_342_119_57 : statsWU 342 119 57 = (1035909, 206842587, 79711401, 48554118753) :=
  statsWU_of_cached (by decide) baseStats_119_57 plateStats_119_57 (by decide +kernel)
theorem groupStats_343_119_57 : statsWU 343 119 57 = (1039563, 208095909, 80000444, 48984008199) :=
  statsWU_of_cached (by decide) baseStats_119_57 plateStats_119_57 (by decide +kernel)
theorem groupStats_344_119_57 : statsWU 344 119 57 = (1043217, 209352885, 80289487, 49416407943) :=
  statsWU_of_cached (by decide) baseStats_119_57 plateStats_119_57 (by decide +kernel)
theorem groupStats_345_119_57 : statsWU 345 119 57 = (1046871, 210613515, 80578530, 49851325293) :=
  statsWU_of_cached (by decide) baseStats_119_57 plateStats_119_57 (by decide +kernel)
theorem groupStats_360_119_57 : statsWU 360 119 57 = (1101681, 229961445, 84914175, 56682167703) :=
  statsWU_of_cached (by decide) baseStats_119_57 plateStats_119_57 (by decide +kernel)
theorem groupStats_361_119_57 : statsWU 361 119 57 = (1105335, 231280539, 85203218, 57158360637) :=
  statsWU_of_cached (by decide) baseStats_119_57 plateStats_119_57 (by decide +kernel)
theorem groupStats_362_119_57 : statsWU 362 119 57 = (1108989, 232603287, 85492261, 57637195413) :=
  statsWU_of_cached (by decide) baseStats_119_57 plateStats_119_57 (by decide +kernel)
theorem groupStats_363_119_57 : statsWU 363 119 57 = (1112643, 233929689, 85781304, 58118679339) :=
  statsWU_of_cached (by decide) baseStats_119_57 plateStats_119_57 (by decide +kernel)
theorem groupStats_364_119_57 : statsWU 364 119 57 = (1116297, 235259745, 86070347, 58602819723) :=
  statsWU_of_cached (by decide) baseStats_119_57 plateStats_119_57 (by decide +kernel)
theorem groupStats_372_119_57 : statsWU 372 119 57 = (1145529, 246031737, 88382691, 62572452243) :=
  statsWU_of_cached (by decide) baseStats_119_57 plateStats_119_57 (by decide +kernel)
theorem groupStats_373_119_57 : statsWU 373 119 57 = (1149183, 247394679, 88671734, 63080829609) :=
  statsWU_of_cached (by decide) baseStats_119_57 plateStats_119_57 (by decide +kernel)
theorem groupStats_374_119_57 : statsWU 374 119 57 = (1152837, 248761275, 88960777, 63591936513) :=
  statsWU_of_cached (by decide) baseStats_119_57 plateStats_119_57 (by decide +kernel)
theorem groupStats_375_119_57 : statsWU 375 119 57 = (1156491, 250131525, 89249820, 64105780263) :=
  statsWU_of_cached (by decide) baseStats_119_57 plateStats_119_57 (by decide +kernel)
theorem groupStats_377_119_57 : statsWU 377 119 57 = (1163799, 252882987, 89827906, 65141707533) :=
  statsWU_of_cached (by decide) baseStats_119_57 plateStats_119_57 (by decide +kernel)

def baseRank_119_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData188
def tailRank_119_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData86
theorem rank_eq_119_58 : buildWUTables 119 58 = (baseRank_119_58, tailRank_119_58) := by decide +kernel
private theorem baseStats_119_58 : tailBase 119 58 = (217651, 18200379, 14993729, 1646829771) := by decide +kernel
private theorem plateStats_119_58 : tailPlate 119 58 = (3658, 289513) := by decide +kernel
theorem groupStats_340_119_58 : statsWU 340 119 58 = (1029727, 204571821, 79265615, 47754204169) :=
  statsWU_of_cached (by decide) baseStats_119_58 plateStats_119_58 (by decide +kernel)
theorem groupStats_341_119_58 : statsWU 341 119 58 = (1033385, 205819199, 79555128, 48179560067) :=
  statsWU_of_cached (by decide) baseStats_119_58 plateStats_119_58 (by decide +kernel)
theorem groupStats_342_119_58 : statsWU 342 119 58 = (1037043, 207070235, 79844641, 48607414379) :=
  statsWU_of_cached (by decide) baseStats_119_58 plateStats_119_58 (by decide +kernel)
theorem groupStats_343_119_58 : statsWU 343 119 58 = (1040701, 208324929, 80134154, 49037774421) :=
  statsWU_of_cached (by decide) baseStats_119_58 plateStats_119_58 (by decide +kernel)
theorem groupStats_344_119_58 : statsWU 344 119 58 = (1044359, 209583281, 80423667, 49470647509) :=
  statsWU_of_cached (by decide) baseStats_119_58 plateStats_119_58 (by decide +kernel)
theorem groupStats_347_119_58 : statsWU 347 119 58 = (1055333, 213380285, 81292206, 50784418209) :=
  statsWU_of_cached (by decide) baseStats_119_58 plateStats_119_58 (by decide +kernel)
theorem groupStats_348_119_58 : statsWU 348 119 58 = (1058991, 214653269, 81581719, 51227416641) :=
  statsWU_of_cached (by decide) baseStats_119_58 plateStats_119_58 (by decide +kernel)
theorem groupStats_350_119_58 : statsWU 350 119 58 = (1066307, 217210211, 82160745, 52121069699) :=
  statsWU_of_cached (by decide) baseStats_119_58 plateStats_119_58 (by decide +kernel)
theorem groupStats_359_119_58 : statsWU 359 119 58 = (1099229, 228897521, 84766362, 56270284229) :=
  statsWU_of_cached (by decide) baseStats_119_58 plateStats_119_58 (by decide +kernel)
theorem groupStats_360_119_58 : statsWU 360 119 58 = (1102887, 230214401, 85055875, 56744361029) :=
  statsWU_of_cached (by decide) baseStats_119_58 plateStats_119_58 (by decide +kernel)
theorem groupStats_361_119_58 : statsWU 361 119 58 = (1106545, 231534939, 85345388, 57221075247) :=
  statsWU_of_cached (by decide) baseStats_119_58 plateStats_119_58 (by decide +kernel)
theorem groupStats_362_119_58 : statsWU 362 119 58 = (1110203, 232859135, 85634901, 57700434199) :=
  statsWU_of_cached (by decide) baseStats_119_58 plateStats_119_58 (by decide +kernel)
theorem groupStats_363_119_58 : statsWU 363 119 58 = (1113861, 234186989, 85924414, 58182445201) :=
  statsWU_of_cached (by decide) baseStats_119_58 plateStats_119_58 (by decide +kernel)
theorem groupStats_364_119_58 : statsWU 364 119 58 = (1117519, 235518501, 86213927, 58667115569) :=
  statsWU_of_cached (by decide) baseStats_119_58 plateStats_119_58 (by decide +kernel)
theorem groupStats_372_119_58 : statsWU 372 119 58 = (1146783, 246302285, 88530031, 62641093609) :=
  statsWU_of_cached (by decide) baseStats_119_58 plateStats_119_58 (by decide +kernel)
theorem groupStats_373_119_58 : statsWU 373 119 58 = (1150441, 247666719, 88819544, 63150027491) :=
  statsWU_of_cached (by decide) baseStats_119_58 plateStats_119_58 (by decide +kernel)
theorem groupStats_374_119_58 : statsWU 374 119 58 = (1154099, 249034811, 89109057, 63661693899) :=
  statsWU_of_cached (by decide) baseStats_119_58 plateStats_119_58 (by decide +kernel)
theorem groupStats_375_119_58 : statsWU 375 119 58 = (1157757, 250406561, 89398570, 64176100149) :=
  statsWU_of_cached (by decide) baseStats_119_58 plateStats_119_58 (by decide +kernel)
theorem groupStats_376_119_58 : statsWU 376 119 58 = (1161415, 251781969, 89688083, 64693253557) :=
  statsWU_of_cached (by decide) baseStats_119_58 plateStats_119_58 (by decide +kernel)

def baseRank_119_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData189
def tailRank_119_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData90
theorem rank_eq_119_59 : buildWUTables 119 59 = (baseRank_119_59, tailRank_119_59) := by decide +kernel
private theorem baseStats_119_59 : tailBase 119 59 = (217770, 18210940, 15007830, 1647802150) := by decide +kernel
private theorem plateStats_119_59 : tailPlate 119 59 = (3660, 289750) := by decide +kernel
theorem groupStats_340_119_59 : statsWU 340 119 59 = (1030290, 204684280, 79332330, 47780385610) :=
  statsWU_of_cached (by decide) baseStats_119_59 plateStats_119_59 (by decide +kernel)
theorem groupStats_341_119_59 : statsWU 341 119 59 = (1033950, 205932340, 79622080, 48205974070) :=
  statsWU_of_cached (by decide) baseStats_119_59 plateStats_119_59 (by decide +kernel)
theorem groupStats_342_119_59 : statsWU 342 119 59 = (1037610, 207184060, 79911830, 48634062310) :=
  statsWU_of_cached (by decide) baseStats_119_59 plateStats_119_59 (by decide +kernel)
theorem groupStats_343_119_59 : statsWU 343 119 59 = (1041270, 208439440, 80201580, 49064657650) :=
  statsWU_of_cached (by decide) baseStats_119_59 plateStats_119_59 (by decide +kernel)
theorem groupStats_344_119_59 : statsWU 344 119 59 = (1044930, 209698480, 80491330, 49497767410) :=
  statsWU_of_cached (by decide) baseStats_119_59 plateStats_119_59 (by decide +kernel)
theorem groupStats_350_119_59 : statsWU 350 119 59 = (1066890, 217329580, 82229830, 52149638710) :=
  statsWU_of_cached (by decide) baseStats_119_59 plateStats_119_59 (by decide +kernel)
theorem groupStats_358_119_59 : statsWU 358 119 59 = (1096170, 227709340, 84547830, 55829417350) :=
  statsWU_of_cached (by decide) baseStats_119_59 plateStats_119_59 (by decide +kernel)
theorem groupStats_359_119_59 : statsWU 359 119 59 = (1099830, 229023280, 84837580, 56301121810) :=
  statsWU_of_cached (by decide) baseStats_119_59 plateStats_119_59 (by decide +kernel)
theorem groupStats_360_119_59 : statsWU 360 119 59 = (1103490, 230340880, 85127330, 56775457810) :=
  statsWU_of_cached (by decide) baseStats_119_59 plateStats_119_59 (by decide +kernel)
theorem groupStats_361_119_59 : statsWU 361 119 59 = (1107150, 231662140, 85417080, 57252432670) :=
  statsWU_of_cached (by decide) baseStats_119_59 plateStats_119_59 (by decide +kernel)
theorem groupStats_362_119_59 : statsWU 362 119 59 = (1110810, 232987060, 85706830, 57732053710) :=
  statsWU_of_cached (by decide) baseStats_119_59 plateStats_119_59 (by decide +kernel)
theorem groupStats_363_119_59 : statsWU 363 119 59 = (1114470, 234315640, 85996580, 58214328250) :=
  statsWU_of_cached (by decide) baseStats_119_59 plateStats_119_59 (by decide +kernel)
theorem groupStats_364_119_59 : statsWU 364 119 59 = (1118130, 235647880, 86286330, 58699263610) :=
  statsWU_of_cached (by decide) baseStats_119_59 plateStats_119_59 (by decide +kernel)
theorem groupStats_371_119_59 : statsWU 371 119 59 = (1143750, 245076040, 88314580, 62168928970) :=
  statsWU_of_cached (by decide) baseStats_119_59 plateStats_119_59 (by decide +kernel)
theorem groupStats_372_119_59 : statsWU 372 119 59 = (1147410, 246437560, 88604330, 62675414410) :=
  statsWU_of_cached (by decide) baseStats_119_59 plateStats_119_59 (by decide +kernel)
theorem groupStats_373_119_59 : statsWU 373 119 59 = (1151070, 247802740, 88894080, 63184626550) :=
  statsWU_of_cached (by decide) baseStats_119_59 plateStats_119_59 (by decide +kernel)
theorem groupStats_374_119_59 : statsWU 374 119 59 = (1154730, 249171580, 89183830, 63696572710) :=
  statsWU_of_cached (by decide) baseStats_119_59 plateStats_119_59 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularHigh7040

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularHigh7040

open BTree renaming node → n, leaf → l
private abbrev q1 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_119_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData189
def tailRank_119_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData90
theorem rank_eq_119_60 : buildWUTables 119 60 = (baseRank_119_60, tailRank_119_60) := by decide +kernel
private theorem baseStats_119_60 : tailBase 119 60 = (217770, 18210940, 15007830, 1647802150) := by decide +kernel
private theorem plateStats_119_60 : tailPlate 119 60 = (3660, 289750) := by decide +kernel
theorem groupStats_340_119_60 : statsWU 340 119 60 = (1030290, 204684280, 79332330, 47780385610) :=
  statsWU_of_cached (by decide) baseStats_119_60 plateStats_119_60 (by decide +kernel)
theorem groupStats_341_119_60 : statsWU 341 119 60 = (1033950, 205932340, 79622080, 48205974070) :=
  statsWU_of_cached (by decide) baseStats_119_60 plateStats_119_60 (by decide +kernel)
theorem groupStats_342_119_60 : statsWU 342 119 60 = (1037610, 207184060, 79911830, 48634062310) :=
  statsWU_of_cached (by decide) baseStats_119_60 plateStats_119_60 (by decide +kernel)
theorem groupStats_343_119_60 : statsWU 343 119 60 = (1041270, 208439440, 80201580, 49064657650) :=
  statsWU_of_cached (by decide) baseStats_119_60 plateStats_119_60 (by decide +kernel)
theorem groupStats_344_119_60 : statsWU 344 119 60 = (1044930, 209698480, 80491330, 49497767410) :=
  statsWU_of_cached (by decide) baseStats_119_60 plateStats_119_60 (by decide +kernel)
theorem groupStats_349_119_60 : statsWU 349 119 60 = (1063230, 216048580, 81940080, 51701288710) :=
  statsWU_of_cached (by decide) baseStats_119_60 plateStats_119_60 (by decide +kernel)
theorem groupStats_350_119_60 : statsWU 350 119 60 = (1066890, 217329580, 82229830, 52149638710) :=
  statsWU_of_cached (by decide) baseStats_119_60 plateStats_119_60 (by decide +kernel)
theorem groupStats_358_119_60 : statsWU 358 119 60 = (1096170, 227709340, 84547830, 55829417350) :=
  statsWU_of_cached (by decide) baseStats_119_60 plateStats_119_60 (by decide +kernel)
theorem groupStats_359_119_60 : statsWU 359 119 60 = (1099830, 229023280, 84837580, 56301121810) :=
  statsWU_of_cached (by decide) baseStats_119_60 plateStats_119_60 (by decide +kernel)
theorem groupStats_360_119_60 : statsWU 360 119 60 = (1103490, 230340880, 85127330, 56775457810) :=
  statsWU_of_cached (by decide) baseStats_119_60 plateStats_119_60 (by decide +kernel)
theorem groupStats_361_119_60 : statsWU 361 119 60 = (1107150, 231662140, 85417080, 57252432670) :=
  statsWU_of_cached (by decide) baseStats_119_60 plateStats_119_60 (by decide +kernel)
theorem groupStats_362_119_60 : statsWU 362 119 60 = (1110810, 232987060, 85706830, 57732053710) :=
  statsWU_of_cached (by decide) baseStats_119_60 plateStats_119_60 (by decide +kernel)
theorem groupStats_363_119_60 : statsWU 363 119 60 = (1114470, 234315640, 85996580, 58214328250) :=
  statsWU_of_cached (by decide) baseStats_119_60 plateStats_119_60 (by decide +kernel)
theorem groupStats_364_119_60 : statsWU 364 119 60 = (1118130, 235647880, 86286330, 58699263610) :=
  statsWU_of_cached (by decide) baseStats_119_60 plateStats_119_60 (by decide +kernel)
theorem groupStats_371_119_60 : statsWU 371 119 60 = (1143750, 245076040, 88314580, 62168928970) :=
  statsWU_of_cached (by decide) baseStats_119_60 plateStats_119_60 (by decide +kernel)
theorem groupStats_372_119_60 : statsWU 372 119 60 = (1147410, 246437560, 88604330, 62675414410) :=
  statsWU_of_cached (by decide) baseStats_119_60 plateStats_119_60 (by decide +kernel)
theorem groupStats_373_119_60 : statsWU 373 119 60 = (1151070, 247802740, 88894080, 63184626550) :=
  statsWU_of_cached (by decide) baseStats_119_60 plateStats_119_60 (by decide +kernel)
theorem groupStats_374_119_60 : statsWU 374 119 60 = (1154730, 249171580, 89183830, 63696572710) :=
  statsWU_of_cached (by decide) baseStats_119_60 plateStats_119_60 (by decide +kernel)

def baseRank_119_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData189
def tailRank_119_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData90
theorem rank_eq_119_61 : buildWUTables 119 61 = (baseRank_119_61, tailRank_119_61) := by decide +kernel
private theorem baseStats_119_61 : tailBase 119 61 = (217770, 18210940, 15007830, 1647802150) := by decide +kernel
private theorem plateStats_119_61 : tailPlate 119 61 = (3660, 289750) := by decide +kernel
theorem groupStats_340_119_61 : statsWU 340 119 61 = (1030290, 204684280, 79332330, 47780385610) :=
  statsWU_of_cached (by decide) baseStats_119_61 plateStats_119_61 (by decide +kernel)
theorem groupStats_341_119_61 : statsWU 341 119 61 = (1033950, 205932340, 79622080, 48205974070) :=
  statsWU_of_cached (by decide) baseStats_119_61 plateStats_119_61 (by decide +kernel)
theorem groupStats_342_119_61 : statsWU 342 119 61 = (1037610, 207184060, 79911830, 48634062310) :=
  statsWU_of_cached (by decide) baseStats_119_61 plateStats_119_61 (by decide +kernel)
theorem groupStats_343_119_61 : statsWU 343 119 61 = (1041270, 208439440, 80201580, 49064657650) :=
  statsWU_of_cached (by decide) baseStats_119_61 plateStats_119_61 (by decide +kernel)
theorem groupStats_344_119_61 : statsWU 344 119 61 = (1044930, 209698480, 80491330, 49497767410) :=
  statsWU_of_cached (by decide) baseStats_119_61 plateStats_119_61 (by decide +kernel)
theorem groupStats_349_119_61 : statsWU 349 119 61 = (1063230, 216048580, 81940080, 51701288710) :=
  statsWU_of_cached (by decide) baseStats_119_61 plateStats_119_61 (by decide +kernel)
theorem groupStats_350_119_61 : statsWU 350 119 61 = (1066890, 217329580, 82229830, 52149638710) :=
  statsWU_of_cached (by decide) baseStats_119_61 plateStats_119_61 (by decide +kernel)
theorem groupStats_358_119_61 : statsWU 358 119 61 = (1096170, 227709340, 84547830, 55829417350) :=
  statsWU_of_cached (by decide) baseStats_119_61 plateStats_119_61 (by decide +kernel)
theorem groupStats_359_119_61 : statsWU 359 119 61 = (1099830, 229023280, 84837580, 56301121810) :=
  statsWU_of_cached (by decide) baseStats_119_61 plateStats_119_61 (by decide +kernel)
theorem groupStats_360_119_61 : statsWU 360 119 61 = (1103490, 230340880, 85127330, 56775457810) :=
  statsWU_of_cached (by decide) baseStats_119_61 plateStats_119_61 (by decide +kernel)
theorem groupStats_361_119_61 : statsWU 361 119 61 = (1107150, 231662140, 85417080, 57252432670) :=
  statsWU_of_cached (by decide) baseStats_119_61 plateStats_119_61 (by decide +kernel)
theorem groupStats_362_119_61 : statsWU 362 119 61 = (1110810, 232987060, 85706830, 57732053710) :=
  statsWU_of_cached (by decide) baseStats_119_61 plateStats_119_61 (by decide +kernel)
theorem groupStats_363_119_61 : statsWU 363 119 61 = (1114470, 234315640, 85996580, 58214328250) :=
  statsWU_of_cached (by decide) baseStats_119_61 plateStats_119_61 (by decide +kernel)
theorem groupStats_364_119_61 : statsWU 364 119 61 = (1118130, 235647880, 86286330, 58699263610) :=
  statsWU_of_cached (by decide) baseStats_119_61 plateStats_119_61 (by decide +kernel)
theorem groupStats_371_119_61 : statsWU 371 119 61 = (1143750, 245076040, 88314580, 62168928970) :=
  statsWU_of_cached (by decide) baseStats_119_61 plateStats_119_61 (by decide +kernel)
theorem groupStats_372_119_61 : statsWU 372 119 61 = (1147410, 246437560, 88604330, 62675414410) :=
  statsWU_of_cached (by decide) baseStats_119_61 plateStats_119_61 (by decide +kernel)
theorem groupStats_373_119_61 : statsWU 373 119 61 = (1151070, 247802740, 88894080, 63184626550) :=
  statsWU_of_cached (by decide) baseStats_119_61 plateStats_119_61 (by decide +kernel)
theorem groupStats_374_119_61 : statsWU 374 119 61 = (1154730, 249171580, 89183830, 63696572710) :=
  statsWU_of_cached (by decide) baseStats_119_61 plateStats_119_61 (by decide +kernel)

def baseRank_120_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData190
def tailRank_120_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData87
theorem rank_eq_120_58 : buildWUTables 120 58 = (baseRank_120_58, tailRank_120_58) := by decide +kernel
private theorem baseStats_120_58 : tailBase 120 58 = (223020, 18806781, 15488562, 1716065799) := by decide +kernel
private theorem plateStats_120_58 : tailPlate 120 58 = (3717, 296593) := by decide +kernel
theorem groupStats_341_120_58 : statsWU 341 120 58 = (1048194, 209009388, 81332208, 48946687566) :=
  statsWU_of_cached (by decide) baseStats_120_58 plateStats_120_58 (by decide +kernel)
theorem groupStats_342_120_58 : statsWU 342 120 58 = (1051911, 210280602, 81628801, 49381442754) :=
  statsWU_of_cached (by decide) baseStats_120_58 plateStats_120_58 (by decide +kernel)
theorem groupStats_344_120_58 : statsWU 344 120 58 = (1059345, 212834181, 82221987, 50258598999) :=
  statsWU_of_cached (by decide) baseStats_120_58 plateStats_120_58 (by decide +kernel)
theorem groupStats_348_120_58 : statsWU 348 120 58 = (1074213, 217985943, 83408359, 52043703117) :=
  statsWU_of_cached (by decide) baseStats_120_58 plateStats_120_58 (by decide +kernel)
theorem groupStats_354_120_58 : statsWU 354 120 58 = (1096515, 225825096, 85187917, 54799230444) :=
  statsWU_of_cached (by decide) baseStats_120_58 plateStats_120_58 (by decide +kernel)
theorem groupStats_355_120_58 : statsWU 355 120 58 = (1100232, 227144631, 85484510, 55267665369) :=
  statsWU_of_cached (by decide) baseStats_120_58 plateStats_120_58 (by decide +kernel)
theorem groupStats_356_120_58 : statsWU 356 120 58 = (1103949, 228467883, 85781103, 55738743081) :=
  statsWU_of_cached (by decide) baseStats_120_58 plateStats_120_58 (by decide +kernel)
theorem groupStats_357_120_58 : statsWU 357 120 58 = (1107666, 229794852, 86077696, 56212471014) :=
  statsWU_of_cached (by decide) baseStats_120_58 plateStats_120_58 (by decide +kernel)
theorem groupStats_358_120_58 : statsWU 358 120 58 = (1111383, 231125538, 86374289, 56688856602) :=
  statsWU_of_cached (by decide) baseStats_120_58 plateStats_120_58 (by decide +kernel)
theorem groupStats_359_120_58 : statsWU 359 120 58 = (1115100, 232459941, 86670882, 57167907279) :=
  statsWU_of_cached (by decide) baseStats_120_58 plateStats_120_58 (by decide +kernel)
theorem groupStats_360_120_58 : statsWU 360 120 58 = (1118817, 233798061, 86967475, 57649630479) :=
  statsWU_of_cached (by decide) baseStats_120_58 plateStats_120_58 (by decide +kernel)
theorem groupStats_367_120_58 : statsWU 367 120 58 = (1144836, 243268977, 89043626, 61097147979) :=
  statsWU_of_cached (by decide) baseStats_120_58 plateStats_120_58 (by decide +kernel)
theorem groupStats_368_120_58 : statsWU 368 120 58 = (1148553, 244636833, 89340219, 61600518987) :=
  statsWU_of_cached (by decide) baseStats_120_58 plateStats_120_58 (by decide +kernel)
theorem groupStats_369_120_58 : statsWU 369 120 58 = (1152270, 246008406, 89636812, 62106629424) :=
  statsWU_of_cached (by decide) baseStats_120_58 plateStats_120_58 (by decide +kernel)
theorem groupStats_370_120_58 : statsWU 370 120 58 = (1155987, 247383696, 89933405, 62615486724) :=
  statsWU_of_cached (by decide) baseStats_120_58 plateStats_120_58 (by decide +kernel)
theorem groupStats_377_120_58 : statsWU 377 120 58 = (1182006, 257114802, 92009556, 66255024444) :=
  statsWU_of_cached (by decide) baseStats_120_58 plateStats_120_58 (by decide +kernel)
theorem groupStats_378_120_58 : statsWU 378 120 58 = (1185723, 258519828, 92306149, 66786124272) :=
  statsWU_of_cached (by decide) baseStats_120_58 plateStats_120_58 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularHigh7040

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularHigh7040

open BTree renaming node → n, leaf → l
private abbrev q2 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_120_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData191
def tailRank_120_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData91
theorem rank_eq_120_59 : buildWUTables 120 59 = (baseRank_120_59, tailRank_120_59) := by decide +kernel
private theorem baseStats_120_59 : tailBase 120 59 = (223200, 18822890, 15509980, 1717561510) := by decide +kernel
private theorem plateStats_120_59 : tailPlate 120 59 = (3720, 296950) := by decide +kernel
theorem groupStats_341_120_59 : statsWU 341 120 59 = (1049040, 209179010, 81432880, 48986303230) :=
  statsWU_of_cached (by decide) baseStats_120_59 plateStats_120_59 (by decide +kernel)
theorem groupStats_347_120_59 : statsWU 347 120 59 = (1071360, 216868250, 83214580, 51635311510) :=
  statsWU_of_cached (by decide) baseStats_120_59 plateStats_120_59 (by decide +kernel)
theorem groupStats_348_120_59 : statsWU 348 120 59 = (1075080, 218162810, 83511530, 52085818390) :=
  statsWU_of_cached (by decide) baseStats_120_59 plateStats_120_59 (by decide +kernel)
theorem groupStats_354_120_59 : statsWU 354 120 59 = (1097400, 226008290, 85293230, 54843569710) :=
  statsWU_of_cached (by decide) baseStats_120_59 plateStats_120_59 (by decide +kernel)
theorem groupStats_355_120_59 : statsWU 355 120 59 = (1101120, 227328890, 85590180, 55312382710) :=
  statsWU_of_cached (by decide) baseStats_120_59 plateStats_120_59 (by decide +kernel)
theorem groupStats_356_120_59 : statsWU 356 120 59 = (1104840, 228653210, 85887130, 55783840630) :=
  statsWU_of_cached (by decide) baseStats_120_59 plateStats_120_59 (by decide +kernel)
theorem groupStats_357_120_59 : statsWU 357 120 59 = (1108560, 229981250, 86184080, 56257950910) :=
  statsWU_of_cached (by decide) baseStats_120_59 plateStats_120_59 (by decide +kernel)
theorem groupStats_358_120_59 : statsWU 358 120 59 = (1112280, 231313010, 86481030, 56734720990) :=
  statsWU_of_cached (by decide) baseStats_120_59 plateStats_120_59 (by decide +kernel)
theorem groupStats_359_120_59 : statsWU 359 120 59 = (1116000, 232648490, 86777980, 57214158310) :=
  statsWU_of_cached (by decide) baseStats_120_59 plateStats_120_59 (by decide +kernel)
theorem groupStats_360_120_59 : statsWU 360 120 59 = (1119720, 233987690, 87074930, 57696270310) :=
  statsWU_of_cached (by decide) baseStats_120_59 plateStats_120_59 (by decide +kernel)
theorem groupStats_367_120_59 : statsWU 367 120 59 = (1145760, 243466250, 89153580, 61146570310) :=
  statsWU_of_cached (by decide) baseStats_120_59 plateStats_120_59 (by decide +kernel)
theorem groupStats_368_120_59 : statsWU 368 120 59 = (1149480, 244835210, 89450530, 61650347590) :=
  statsWU_of_cached (by decide) baseStats_120_59 plateStats_120_59 (by decide +kernel)
theorem groupStats_369_120_59 : statsWU 369 120 59 = (1153200, 246207890, 89747480, 62156866510) :=
  statsWU_of_cached (by decide) baseStats_120_59 plateStats_120_59 (by decide +kernel)
theorem groupStats_370_120_59 : statsWU 370 120 59 = (1156920, 247584290, 90044430, 62666134510) :=
  statsWU_of_cached (by decide) baseStats_120_59 plateStats_120_59 (by decide +kernel)
theorem groupStats_376_120_59 : statsWU 376 120 59 = (1179240, 255920810, 91826130, 65779889830) :=
  statsWU_of_cached (by decide) baseStats_120_59 plateStats_120_59 (by decide +kernel)
theorem groupStats_377_120_59 : statsWU 377 120 59 = (1182960, 257323250, 92123080, 66308609710) :=
  statsWU_of_cached (by decide) baseStats_120_59 plateStats_120_59 (by decide +kernel)
theorem groupStats_378_120_59 : statsWU 378 120 59 = (1186680, 258729410, 92420030, 66840138190) :=
  statsWU_of_cached (by decide) baseStats_120_59 plateStats_120_59 (by decide +kernel)

def baseRank_120_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData192
def tailRank_120_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData95
theorem rank_eq_120_60 : buildWUTables 120 60 = (baseRank_120_60, tailRank_120_60) := by decide +kernel
private theorem baseStats_120_60 : tailBase 120 60 = (223260, 18828260, 15517180, 1718060120) := by decide +kernel
private theorem plateStats_120_60 : tailPlate 120 60 = (3721, 297070) := by decide +kernel
theorem groupStats_341_120_60 : statsWU 341 120 60 = (1049322, 209235551, 81466720, 48999508491) :=
  statsWU_of_cached (by decide) baseStats_120_60 plateStats_120_60 (by decide +kernel)
theorem groupStats_347_120_60 : statsWU 347 120 60 = (1071648, 216926858, 83249140, 51649228870) :=
  statsWU_of_cached (by decide) baseStats_120_60 plateStats_120_60 (by decide +kernel)
theorem groupStats_354_120_60 : statsWU 354 120 60 = (1097695, 226069355, 85328630, 54858349505) :=
  statsWU_of_cached (by decide) baseStats_120_60 plateStats_120_60 (by decide +kernel)
theorem groupStats_355_120_60 : statsWU 355 120 60 = (1101416, 227390310, 85625700, 55327288530) :=
  statsWU_of_cached (by decide) baseStats_120_60 plateStats_120_60 (by decide +kernel)
theorem groupStats_356_120_60 : statsWU 356 120 60 = (1105137, 228714986, 85922770, 55798873186) :=
  statsWU_of_cached (by decide) baseStats_120_60 plateStats_120_60 (by decide +kernel)
theorem groupStats_357_120_60 : statsWU 357 120 60 = (1108858, 230043383, 86219840, 56273110915) :=
  statsWU_of_cached (by decide) baseStats_120_60 plateStats_120_60 (by decide +kernel)
theorem groupStats_358_120_60 : statsWU 358 120 60 = (1112579, 231375501, 86516910, 56750009159) :=
  statsWU_of_cached (by decide) baseStats_120_60 plateStats_120_60 (by decide +kernel)
theorem groupStats_359_120_60 : statsWU 359 120 60 = (1116300, 232711340, 86813980, 57229575360) :=
  statsWU_of_cached (by decide) baseStats_120_60 plateStats_120_60 (by decide +kernel)
theorem groupStats_360_120_60 : statsWU 360 120 60 = (1120021, 234050900, 87111050, 57711816960) :=
  statsWU_of_cached (by decide) baseStats_120_60 plateStats_120_60 (by decide +kernel)
theorem groupStats_367_120_60 : statsWU 367 120 60 = (1146068, 243532008, 89190540, 61163044460) :=
  statsWU_of_cached (by decide) baseStats_120_60 plateStats_120_60 (by decide +kernel)
theorem groupStats_368_120_60 : statsWU 368 120 60 = (1149789, 244901336, 89487610, 61666957164) :=
  statsWU_of_cached (by decide) baseStats_120_60 plateStats_120_60 (by decide +kernel)
theorem groupStats_369_120_60 : statsWU 369 120 60 = (1153510, 246274385, 89784680, 62173612245) :=
  statsWU_of_cached (by decide) baseStats_120_60 plateStats_120_60 (by decide +kernel)
theorem groupStats_376_120_60 : statsWU 376 120 60 = (1179557, 255989916, 91864170, 65797609496) :=
  statsWU_of_cached (by decide) baseStats_120_60 plateStats_120_60 (by decide +kernel)
theorem groupStats_377_120_60 : statsWU 377 120 60 = (1183278, 257392733, 92161240, 66326471505) :=
  statsWU_of_cached (by decide) baseStats_120_60 plateStats_120_60 (by decide +kernel)

def baseRank_120_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData192
def tailRank_120_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData95
theorem rank_eq_120_61 : buildWUTables 120 61 = (baseRank_120_61, tailRank_120_61) := by decide +kernel
private theorem baseStats_120_61 : tailBase 120 61 = (223260, 18828260, 15517180, 1718060120) := by decide +kernel
private theorem plateStats_120_61 : tailPlate 120 61 = (3721, 297070) := by decide +kernel
theorem groupStats_341_120_61 : statsWU 341 120 61 = (1049322, 209235551, 81466720, 48999508491) :=
  statsWU_of_cached (by decide) baseStats_120_61 plateStats_120_61 (by decide +kernel)
theorem groupStats_347_120_61 : statsWU 347 120 61 = (1071648, 216926858, 83249140, 51649228870) :=
  statsWU_of_cached (by decide) baseStats_120_61 plateStats_120_61 (by decide +kernel)
theorem groupStats_354_120_61 : statsWU 354 120 61 = (1097695, 226069355, 85328630, 54858349505) :=
  statsWU_of_cached (by decide) baseStats_120_61 plateStats_120_61 (by decide +kernel)
theorem groupStats_355_120_61 : statsWU 355 120 61 = (1101416, 227390310, 85625700, 55327288530) :=
  statsWU_of_cached (by decide) baseStats_120_61 plateStats_120_61 (by decide +kernel)
theorem groupStats_356_120_61 : statsWU 356 120 61 = (1105137, 228714986, 85922770, 55798873186) :=
  statsWU_of_cached (by decide) baseStats_120_61 plateStats_120_61 (by decide +kernel)
theorem groupStats_357_120_61 : statsWU 357 120 61 = (1108858, 230043383, 86219840, 56273110915) :=
  statsWU_of_cached (by decide) baseStats_120_61 plateStats_120_61 (by decide +kernel)
theorem groupStats_358_120_61 : statsWU 358 120 61 = (1112579, 231375501, 86516910, 56750009159) :=
  statsWU_of_cached (by decide) baseStats_120_61 plateStats_120_61 (by decide +kernel)
theorem groupStats_359_120_61 : statsWU 359 120 61 = (1116300, 232711340, 86813980, 57229575360) :=
  statsWU_of_cached (by decide) baseStats_120_61 plateStats_120_61 (by decide +kernel)
theorem groupStats_360_120_61 : statsWU 360 120 61 = (1120021, 234050900, 87111050, 57711816960) :=
  statsWU_of_cached (by decide) baseStats_120_61 plateStats_120_61 (by decide +kernel)
theorem groupStats_367_120_61 : statsWU 367 120 61 = (1146068, 243532008, 89190540, 61163044460) :=
  statsWU_of_cached (by decide) baseStats_120_61 plateStats_120_61 (by decide +kernel)
theorem groupStats_368_120_61 : statsWU 368 120 61 = (1149789, 244901336, 89487610, 61666957164) :=
  statsWU_of_cached (by decide) baseStats_120_61 plateStats_120_61 (by decide +kernel)
theorem groupStats_369_120_61 : statsWU 369 120 61 = (1153510, 246274385, 89784680, 62173612245) :=
  statsWU_of_cached (by decide) baseStats_120_61 plateStats_120_61 (by decide +kernel)
theorem groupStats_376_120_61 : statsWU 376 120 61 = (1179557, 255989916, 91864170, 65797609496) :=
  statsWU_of_cached (by decide) baseStats_120_61 plateStats_120_61 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularHigh7040

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularHigh7040

open BTree renaming node → n, leaf → l
private abbrev q3 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_121_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData193
def tailRank_121_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData88
theorem rank_eq_121_58 : buildWUTables 121 58 = (baseRank_121_58, tailRank_121_58) := by decide +kernel
private theorem baseStats_121_58 : tailBase 121 58 = (228448, 19425632, 15992186, 1787369600) := by decide +kernel
private theorem plateStats_121_58 : tailPlate 121 58 = (3776, 303732) := by decide +kernel
theorem groupStats_340_121_58 : statsWU 340 121 58 = (1059168, 210906592, 82813226, 49274232320) :=
  statsWU_of_cached (by decide) baseStats_121_58 plateStats_121_58 (by decide +kernel)
theorem groupStats_350_121_58 : statsWU 350 121 58 = (1096928, 223952672, 85850546, 53781964480) :=
  statsWU_of_cached (by decide) baseStats_121_58 plateStats_121_58 (by decide +kernel)
theorem groupStats_351_121_58 : statsWU 351 121 58 = (1100704, 225278048, 86154278, 54247171456) :=
  statsWU_of_cached (by decide) baseStats_121_58 plateStats_121_58 (by decide +kernel)
theorem groupStats_352_121_58 : statsWU 352 121 58 = (1104480, 226607200, 86458010, 54715032960) :=
  statsWU_of_cached (by decide) baseStats_121_58 plateStats_121_58 (by decide +kernel)
theorem groupStats_353_121_58 : statsWU 353 121 58 = (1108256, 227940128, 86761742, 55185556544) :=
  statsWU_of_cached (by decide) baseStats_121_58 plateStats_121_58 (by decide +kernel)
theorem groupStats_354_121_58 : statsWU 354 121 58 = (1112032, 229276832, 87065474, 55658749760) :=
  statsWU_of_cached (by decide) baseStats_121_58 plateStats_121_58 (by decide +kernel)
theorem groupStats_355_121_58 : statsWU 355 121 58 = (1115808, 230617312, 87369206, 56134620160) :=
  statsWU_of_cached (by decide) baseStats_121_58 plateStats_121_58 (by decide +kernel)
theorem groupStats_356_121_58 : statsWU 356 121 58 = (1119584, 231961568, 87672938, 56613175296) :=
  statsWU_of_cached (by decide) baseStats_121_58 plateStats_121_58 (by decide +kernel)
theorem groupStats_357_121_58 : statsWU 357 121 58 = (1123360, 233309600, 87976670, 57094422720) :=
  statsWU_of_cached (by decide) baseStats_121_58 plateStats_121_58 (by decide +kernel)
theorem groupStats_363_121_58 : statsWU 363 121 58 = (1146016, 241477088, 89799062, 60038868224) :=
  statsWU_of_cached (by decide) baseStats_121_58 plateStats_121_58 (by decide +kernel)
theorem groupStats_364_121_58 : statsWU 364 121 58 = (1149792, 242851552, 90102794, 60539173120) :=
  statsWU_of_cached (by decide) baseStats_121_58 plateStats_121_58 (by decide +kernel)
theorem groupStats_365_121_58 : statsWU 365 121 58 = (1153568, 244229792, 90406526, 61042230720) :=
  statsWU_of_cached (by decide) baseStats_121_58 plateStats_121_58 (by decide +kernel)
theorem groupStats_366_121_58 : statsWU 366 121 58 = (1157344, 245611808, 90710258, 61548048576) :=
  statsWU_of_cached (by decide) baseStats_121_58 plateStats_121_58 (by decide +kernel)
theorem groupStats_372_121_58 : statsWU 372 121 58 = (1180000, 253983200, 92532650, 64641344000) :=
  statsWU_of_cached (by decide) baseStats_121_58 plateStats_121_58 (by decide +kernel)
theorem groupStats_373_121_58 : statsWU 373 121 58 = (1183776, 255391648, 92836382, 65166695104) :=
  statsWU_of_cached (by decide) baseStats_121_58 plateStats_121_58 (by decide +kernel)
theorem groupStats_377_121_58 : statsWU 377 121 58 = (1198880, 261063200, 94051310, 67296381760) :=
  statsWU_of_cached (by decide) baseStats_121_58 plateStats_121_58 (by decide +kernel)
theorem groupStats_378_121_58 : statsWU 378 121 58 = (1202656, 262490528, 94355042, 67835911744) :=
  statsWU_of_cached (by decide) baseStats_121_58 plateStats_121_58 (by decide +kernel)
theorem groupStats_379_121_58 : statsWU 379 121 58 = (1206432, 263921632, 94658774, 68378300160) :=
  statsWU_of_cached (by decide) baseStats_121_58 plateStats_121_58 (by decide +kernel)

def baseRank_121_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData194
def tailRank_121_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData92
theorem rank_eq_121_59 : buildWUTables 121 59 = (baseRank_121_59, tailRank_121_59) := by decide +kernel
private theorem baseStats_121_59 : tailBase 121 59 = (228690, 19447470, 16021100, 1789414200) := by decide +kernel
private theorem plateStats_121_59 : tailPlate 121 59 = (3780, 304210) := by decide +kernel
theorem groupStats_340_121_59 : statsWU 340 121 59 = (1060290, 211131270, 82947300, 49326580800) :=
  statsWU_of_cached (by decide) baseStats_121_59 plateStats_121_59 (by decide +kernel)
theorem groupStats_350_121_59 : statsWU 350 121 59 = (1098090, 224191170, 85989400, 53839088100) :=
  statsWU_of_cached (by decide) baseStats_121_59 plateStats_121_59 (by decide +kernel)
theorem groupStats_351_121_59 : statsWU 351 121 59 = (1101870, 225517950, 86293610, 54304787880) :=
  statsWU_of_cached (by decide) baseStats_121_59 plateStats_121_59 (by decide +kernel)
theorem groupStats_352_121_59 : statsWU 352 121 59 = (1105650, 226848510, 86597820, 54773145000) :=
  statsWU_of_cached (by decide) baseStats_121_59 plateStats_121_59 (by decide +kernel)
theorem groupStats_353_121_59 : statsWU 353 121 59 = (1109430, 228182850, 86902030, 55244167020) :=
  statsWU_of_cached (by decide) baseStats_121_59 plateStats_121_59 (by decide +kernel)
theorem groupStats_354_121_59 : statsWU 354 121 59 = (1113210, 229520970, 87206240, 55717861500) :=
  statsWU_of_cached (by decide) baseStats_121_59 plateStats_121_59 (by decide +kernel)
theorem groupStats_355_121_59 : statsWU 355 121 59 = (1116990, 230862870, 87510450, 56194236000) :=
  statsWU_of_cached (by decide) baseStats_121_59 plateStats_121_59 (by decide +kernel)
theorem groupStats_356_121_59 : statsWU 356 121 59 = (1120770, 232208550, 87814660, 56673298080) :=
  statsWU_of_cached (by decide) baseStats_121_59 plateStats_121_59 (by decide +kernel)
theorem groupStats_357_121_59 : statsWU 357 121 59 = (1124550, 233558010, 88118870, 57155055300) :=
  statsWU_of_cached (by decide) baseStats_121_59 plateStats_121_59 (by decide +kernel)
theorem groupStats_363_121_59 : statsWU 363 121 59 = (1147230, 241734150, 89944130, 60102619920) :=
  statsWU_of_cached (by decide) baseStats_121_59 plateStats_121_59 (by decide +kernel)
theorem groupStats_364_121_59 : statsWU 364 121 59 = (1151010, 243110070, 90248340, 60603454800) :=
  statsWU_of_cached (by decide) baseStats_121_59 plateStats_121_59 (by decide +kernel)
theorem groupStats_365_121_59 : statsWU 365 121 59 = (1154790, 244489770, 90552550, 61107045300) :=
  statsWU_of_cached (by decide) baseStats_121_59 plateStats_121_59 (by decide +kernel)
theorem groupStats_371_121_59 : statsWU 371 121 59 = (1177470, 252847350, 92377810, 64186879680) :=
  statsWU_of_cached (by decide) baseStats_121_59 plateStats_121_59 (by decide +kernel)
theorem groupStats_372_121_59 : statsWU 372 121 59 = (1181250, 254253510, 92682020, 64709971200) :=
  statsWU_of_cached (by decide) baseStats_121_59 plateStats_121_59 (by decide +kernel)
theorem groupStats_373_121_59 : statsWU 373 121 59 = (1185030, 255663450, 92986230, 65235878820) :=
  statsWU_of_cached (by decide) baseStats_121_59 plateStats_121_59 (by decide +kernel)
theorem groupStats_376_121_59 : statsWU 376 121 59 = (1196370, 259915950, 93898860, 66830573880) :=
  statsWU_of_cached (by decide) baseStats_121_59 plateStats_121_59 (by decide +kernel)
theorem groupStats_378_121_59 : statsWU 378 121 59 = (1203930, 262769850, 94507280, 67907923020) :=
  statsWU_of_cached (by decide) baseStats_121_59 plateStats_121_59 (by decide +kernel)

def baseRank_121_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData195
def tailRank_121_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData96
theorem rank_eq_121_60 : buildWUTables 121 60 = (baseRank_121_60, tailRank_121_60) := by decide +kernel
private theorem baseStats_121_60 : tailBase 121 60 = (228811, 19458390, 16035680, 1790436620) := by decide +kernel
private theorem plateStats_121_60 : tailPlate 121 60 = (3782, 304451) := by decide +kernel
theorem groupStats_340_121_60 : statsWU 340 121 60 = (1060851, 211243610, 83014900, 49352755160) :=
  statsWU_of_cached (by decide) baseStats_121_60 plateStats_121_60 (by decide +kernel)
theorem groupStats_350_121_60 : statsWU 350 121 60 = (1098671, 224310420, 86059410, 53867650030) :=
  statsWU_of_cached (by decide) baseStats_121_60 plateStats_121_60 (by decide +kernel)
theorem groupStats_352_121_60 : statsWU 352 121 60 = (1106235, 226969166, 86668312, 54802201140) :=
  statsWU_of_cached (by decide) baseStats_121_60 plateStats_121_60 (by decide +kernel)
theorem groupStats_353_121_60 : statsWU 353 121 60 = (1110017, 228304212, 86972763, 55273472378) :=
  statsWU_of_cached (by decide) baseStats_121_60 plateStats_121_60 (by decide +kernel)
theorem groupStats_354_121_60 : statsWU 354 121 60 = (1113799, 229643040, 87277214, 55747417490) :=
  statsWU_of_cached (by decide) baseStats_121_60 plateStats_121_60 (by decide +kernel)
theorem groupStats_355_121_60 : statsWU 355 121 60 = (1117581, 230985650, 87581665, 56224044040) :=
  statsWU_of_cached (by decide) baseStats_121_60 plateStats_121_60 (by decide +kernel)
theorem groupStats_356_121_60 : statsWU 356 121 60 = (1121363, 232332042, 87886116, 56703359592) :=
  statsWU_of_cached (by decide) baseStats_121_60 plateStats_121_60 (by decide +kernel)
theorem groupStats_357_121_60 : statsWU 357 121 60 = (1125145, 233682216, 88190567, 57185371710) :=
  statsWU_of_cached (by decide) baseStats_121_60 plateStats_121_60 (by decide +kernel)
theorem groupStats_362_121_60 : statsWU 362 121 60 = (1144055, 240489816, 89712822, 59636145530) :=
  statsWU_of_cached (by decide) baseStats_121_60 plateStats_121_60 (by decide +kernel)
theorem groupStats_363_121_60 : statsWU 363 121 60 = (1147837, 241862682, 90017273, 60134495888) :=
  statsWU_of_cached (by decide) baseStats_121_60 plateStats_121_60 (by decide +kernel)
theorem groupStats_364_121_60 : statsWU 364 121 60 = (1151619, 243239330, 90321724, 60635595760) :=
  statsWU_of_cached (by decide) baseStats_121_60 plateStats_121_60 (by decide +kernel)
theorem groupStats_365_121_60 : statsWU 365 121 60 = (1155401, 244619760, 90626175, 61139452710) :=
  statsWU_of_cached (by decide) baseStats_121_60 plateStats_121_60 (by decide +kernel)
theorem groupStats_371_121_60 : statsWU 371 121 60 = (1178093, 252981762, 92452881, 64220916632) :=
  statsWU_of_cached (by decide) baseStats_121_60 plateStats_121_60 (by decide +kernel)
theorem groupStats_372_121_60 : statsWU 372 121 60 = (1181875, 254388666, 92757332, 64744284920) :=
  statsWU_of_cached (by decide) baseStats_121_60 plateStats_121_60 (by decide +kernel)
theorem groupStats_373_121_60 : statsWU 373 121 60 = (1185657, 255799352, 93061783, 65270470798) :=
  statsWU_of_cached (by decide) baseStats_121_60 plateStats_121_60 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularHigh7040

end BundlePiece3

section BundlePiece4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularHigh7040

open BTree renaming node → n, leaf → l
private abbrev q4 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_121_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData195
def tailRank_121_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData96
theorem rank_eq_121_61 : buildWUTables 121 61 = (baseRank_121_61, tailRank_121_61) := by decide +kernel
private theorem baseStats_121_61 : tailBase 121 61 = (228811, 19458390, 16035680, 1790436620) := by decide +kernel
private theorem plateStats_121_61 : tailPlate 121 61 = (3782, 304451) := by decide +kernel
theorem groupStats_340_121_61 : statsWU 340 121 61 = (1060851, 211243610, 83014900, 49352755160) :=
  statsWU_of_cached (by decide) baseStats_121_61 plateStats_121_61 (by decide +kernel)
theorem groupStats_349_121_61 : statsWU 349 121 61 = (1094889, 222986720, 85754959, 53404355030) :=
  statsWU_of_cached (by decide) baseStats_121_61 plateStats_121_61 (by decide +kernel)
theorem groupStats_350_121_61 : statsWU 350 121 61 = (1098671, 224310420, 86059410, 53867650030) :=
  statsWU_of_cached (by decide) baseStats_121_61 plateStats_121_61 (by decide +kernel)
theorem groupStats_352_121_61 : statsWU 352 121 61 = (1106235, 226969166, 86668312, 54802201140) :=
  statsWU_of_cached (by decide) baseStats_121_61 plateStats_121_61 (by decide +kernel)
theorem groupStats_353_121_61 : statsWU 353 121 61 = (1110017, 228304212, 86972763, 55273472378) :=
  statsWU_of_cached (by decide) baseStats_121_61 plateStats_121_61 (by decide +kernel)
theorem groupStats_354_121_61 : statsWU 354 121 61 = (1113799, 229643040, 87277214, 55747417490) :=
  statsWU_of_cached (by decide) baseStats_121_61 plateStats_121_61 (by decide +kernel)
theorem groupStats_355_121_61 : statsWU 355 121 61 = (1117581, 230985650, 87581665, 56224044040) :=
  statsWU_of_cached (by decide) baseStats_121_61 plateStats_121_61 (by decide +kernel)
theorem groupStats_356_121_61 : statsWU 356 121 61 = (1121363, 232332042, 87886116, 56703359592) :=
  statsWU_of_cached (by decide) baseStats_121_61 plateStats_121_61 (by decide +kernel)
theorem groupStats_357_121_61 : statsWU 357 121 61 = (1125145, 233682216, 88190567, 57185371710) :=
  statsWU_of_cached (by decide) baseStats_121_61 plateStats_121_61 (by decide +kernel)
theorem groupStats_362_121_61 : statsWU 362 121 61 = (1144055, 240489816, 89712822, 59636145530) :=
  statsWU_of_cached (by decide) baseStats_121_61 plateStats_121_61 (by decide +kernel)
theorem groupStats_363_121_61 : statsWU 363 121 61 = (1147837, 241862682, 90017273, 60134495888) :=
  statsWU_of_cached (by decide) baseStats_121_61 plateStats_121_61 (by decide +kernel)
theorem groupStats_364_121_61 : statsWU 364 121 61 = (1151619, 243239330, 90321724, 60635595760) :=
  statsWU_of_cached (by decide) baseStats_121_61 plateStats_121_61 (by decide +kernel)
theorem groupStats_365_121_61 : statsWU 365 121 61 = (1155401, 244619760, 90626175, 61139452710) :=
  statsWU_of_cached (by decide) baseStats_121_61 plateStats_121_61 (by decide +kernel)
theorem groupStats_371_121_61 : statsWU 371 121 61 = (1178093, 252981762, 92452881, 64220916632) :=
  statsWU_of_cached (by decide) baseStats_121_61 plateStats_121_61 (by decide +kernel)
theorem groupStats_372_121_61 : statsWU 372 121 61 = (1181875, 254388666, 92757332, 64744284920) :=
  statsWU_of_cached (by decide) baseStats_121_61 plateStats_121_61 (by decide +kernel)
theorem groupStats_373_121_61 : statsWU 373 121 61 = (1185657, 255799352, 93061783, 65270470798) :=
  statsWU_of_cached (by decide) baseStats_121_61 plateStats_121_61 (by decide +kernel)
theorem groupStats_375_121_61 : statsWU 375 121 61 = (1193221, 258632070, 93670685, 66331325580) :=
  statsWU_of_cached (by decide) baseStats_121_61 plateStats_121_61 (by decide +kernel)

def baseRank_122_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData197
def tailRank_122_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData93
theorem rank_eq_122_59 : buildWUTables 122 59 = (baseRank_122_59, tailRank_122_59) := by decide +kernel
private theorem baseStats_122_59 : tailBase 122 59 = (234240, 20084800, 16541250, 1863400000) := by decide +kernel
private theorem plateStats_122_59 : tailPlate 122 59 = (3840, 311530) := by decide +kernel
theorem groupStats_346_122_59 : statsWU 346 122 59 = (1098240, 222260800, 86635500, 52817512000) :=
  statsWU_of_cached (by decide) baseStats_122_59 plateStats_122_59 (by decide +kernel)
theorem groupStats_347_122_59 : statsWU 347 122 59 = (1102080, 223593280, 86947030, 53279882560) :=
  statsWU_of_cached (by decide) baseStats_122_59 plateStats_122_59 (by decide +kernel)
theorem groupStats_349_122_59 : statsWU 349 122 59 = (1109760, 226269760, 87570090, 54212637760) :=
  statsWU_of_cached (by decide) baseStats_122_59 plateStats_122_59 (by decide +kernel)
theorem groupStats_350_122_59 : statsWU 350 122 59 = (1113600, 227613760, 87881620, 54683037760) :=
  statsWU_of_cached (by decide) baseStats_122_59 plateStats_122_59 (by decide +kernel)
theorem groupStats_351_122_59 : statsWU 351 122 59 = (1117440, 228961600, 88193150, 55156129600) :=
  statsWU_of_cached (by decide) baseStats_122_59 plateStats_122_59 (by decide +kernel)
theorem groupStats_352_122_59 : statsWU 352 122 59 = (1121280, 230313280, 88504680, 55631920960) :=
  statsWU_of_cached (by decide) baseStats_122_59 plateStats_122_59 (by decide +kernel)
theorem groupStats_353_122_59 : statsWU 353 122 59 = (1125120, 231668800, 88816210, 56110419520) :=
  statsWU_of_cached (by decide) baseStats_122_59 plateStats_122_59 (by decide +kernel)
theorem groupStats_358_122_59 : statsWU 358 122 59 = (1144320, 238504000, 90373860, 58543789120) :=
  statsWU_of_cached (by decide) baseStats_122_59 plateStats_122_59 (by decide +kernel)
theorem groupStats_359_122_59 : statsWU 359 122 59 = (1148160, 239882560, 90685390, 59038692160) :=
  statsWU_of_cached (by decide) baseStats_122_59 plateStats_122_59 (by decide +kernel)
theorem groupStats_360_122_59 : statsWU 360 122 59 = (1152000, 241264960, 90996920, 59536356160) :=
  statsWU_of_cached (by decide) baseStats_122_59 plateStats_122_59 (by decide +kernel)
theorem groupStats_361_122_59 : statsWU 361 122 59 = (1155840, 242651200, 91308450, 60036788800) :=
  statsWU_of_cached (by decide) baseStats_122_59 plateStats_122_59 (by decide +kernel)
theorem groupStats_367_122_59 : statsWU 367 122 59 = (1178880, 251049280, 93177630, 63097956160) :=
  statsWU_of_cached (by decide) baseStats_122_59 plateStats_122_59 (by decide +kernel)
theorem groupStats_368_122_59 : statsWU 368 122 59 = (1182720, 252462400, 93489160, 63617984320) :=
  statsWU_of_cached (by decide) baseStats_122_59 plateStats_122_59 (by decide +kernel)
theorem groupStats_369_122_59 : statsWU 369 122 59 = (1186560, 253879360, 93800690, 64140842560) :=
  statsWU_of_cached (by decide) baseStats_122_59 plateStats_122_59 (by decide +kernel)
theorem groupStats_372_122_59 : statsWU 372 122 59 = (1198080, 258153280, 94735280, 65726474560) :=
  statsWU_of_cached (by decide) baseStats_122_59 plateStats_122_59 (by decide +kernel)
theorem groupStats_373_122_59 : statsWU 373 122 59 = (1201920, 259585600, 95046810, 66260729920) :=
  statsWU_of_cached (by decide) baseStats_122_59 plateStats_122_59 (by decide +kernel)
theorem groupStats_377_122_59 : statsWU 377 122 59 = (1217280, 265353280, 96292930, 68426512960) :=
  statsWU_of_cached (by decide) baseStats_122_59 plateStats_122_59 (by decide +kernel)
theorem groupStats_378_122_59 : statsWU 378 122 59 = (1221120, 266804800, 96604460, 68975187520) :=
  statsWU_of_cached (by decide) baseStats_122_59 plateStats_122_59 (by decide +kernel)

def baseRank_122_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData198
def tailRank_122_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData97
theorem rank_eq_122_60 : buildWUTables 122 60 = (baseRank_122_60, tailRank_122_60) := by decide +kernel
private theorem baseStats_122_60 : tailBase 122 60 = (234423, 20101452, 16563391, 1864972032) := by decide +kernel
private theorem plateStats_122_60 : tailPlate 122 60 = (3843, 311893) := by decide +kernel
theorem groupStats_345_122_60 : statsWU 345 122 60 = (1095255, 221105724, 86427423, 52398823344) :=
  statsWU_of_cached (by decide) baseStats_122_60 plateStats_122_60 (by decide +kernel)
theorem groupStats_346_122_60 : statsWU 346 122 60 = (1099098, 222435402, 86739316, 52858891932) :=
  statsWU_of_cached (by decide) baseStats_122_60 plateStats_122_60 (by decide +kernel)
theorem groupStats_348_122_60 : statsWU 348 122 60 = (1106784, 225106287, 87363102, 53787026391) :=
  statsWU_of_cached (by decide) baseStats_122_60 plateStats_122_60 (by decide +kernel)
theorem groupStats_349_122_60 : statsWU 349 122 60 = (1110627, 226447494, 87674995, 54255107634) :=
  statsWU_of_cached (by decide) baseStats_122_60 plateStats_122_60 (by decide +kernel)
theorem groupStats_350_122_60 : statsWU 350 122 60 = (1114470, 227792544, 87986888, 54725875134) :=
  statsWU_of_cached (by decide) baseStats_122_60 plateStats_122_60 (by decide +kernel)
theorem groupStats_351_122_60 : statsWU 351 122 60 = (1118313, 229141437, 88298781, 55199336577) :=
  statsWU_of_cached (by decide) baseStats_122_60 plateStats_122_60 (by decide +kernel)
theorem groupStats_352_122_60 : statsWU 352 122 60 = (1122156, 230494173, 88610674, 55675499649) :=
  statsWU_of_cached (by decide) baseStats_122_60 plateStats_122_60 (by decide +kernel)
theorem groupStats_353_122_60 : statsWU 353 122 60 = (1125999, 231850752, 88922567, 56154372036) :=
  statsWU_of_cached (by decide) baseStats_122_60 plateStats_122_60 (by decide +kernel)
theorem groupStats_354_122_60 : statsWU 354 122 60 = (1129842, 233211174, 89234460, 56635961424) :=
  statsWU_of_cached (by decide) baseStats_122_60 plateStats_122_60 (by decide +kernel)
theorem groupStats_359_122_60 : statsWU 359 122 60 = (1149057, 240070929, 90793925, 59084932389) :=
  statsWU_of_cached (by decide) baseStats_122_60 plateStats_122_60 (by decide +kernel)
theorem groupStats_360_122_60 : statsWU 360 122 60 = (1152900, 241454409, 91105818, 59582985189) :=
  statsWU_of_cached (by decide) baseStats_122_60 plateStats_122_60 (by decide +kernel)
theorem groupStats_362_122_60 : statsWU 362 122 60 = (1160586, 244232898, 91729604, 60587410884) :=
  statsWU_of_cached (by decide) baseStats_122_60 plateStats_122_60 (by decide +kernel)
theorem groupStats_363_122_60 : statsWU 363 122 60 = (1164429, 245627907, 92041497, 61093799151) :=
  statsWU_of_cached (by decide) baseStats_122_60 plateStats_122_60 (by decide +kernel)
theorem groupStats_366_122_60 : statsWU 366 122 60 = (1175958, 249835992, 92977176, 62629757862) :=
  statsWU_of_cached (by decide) baseStats_122_60 plateStats_122_60 (by decide +kernel)
theorem groupStats_367_122_60 : statsWU 367 122 60 = (1179801, 251246373, 93289069, 63147367689) :=
  statsWU_of_cached (by decide) baseStats_122_60 plateStats_122_60 (by decide +kernel)
theorem groupStats_368_122_60 : statsWU 368 122 60 = (1183644, 252660597, 93600962, 63667802121) :=
  statsWU_of_cached (by decide) baseStats_122_60 plateStats_122_60 (by decide +kernel)
theorem groupStats_377_122_60 : statsWU 377 122 60 = (1218231, 265561548, 96407999, 68480087424) :=
  statsWU_of_cached (by decide) baseStats_122_60 plateStats_122_60 (by decide +kernel)
theorem groupStats_378_122_60 : statsWU 378 122 60 = (1222074, 267014202, 96719892, 69029190636) :=
  statsWU_of_cached (by decide) baseStats_122_60 plateStats_122_60 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularHigh7040

end BundlePiece4

section BundlePiece5

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularHigh7040

open BTree renaming node → n, leaf → l
private abbrev q5 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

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
theorem groupStats_362_122_61 : statsWU 362 122 61 = (1160888, 244296771, 91766448, 60603215299) :=
  statsWU_of_cached (by decide) baseStats_122_61 plateStats_122_61 (by decide +kernel)
theorem groupStats_363_122_61 : statsWU 363 122 61 = (1164732, 245692143, 92078463, 61109735335) :=
  statsWU_of_cached (by decide) baseStats_122_61 plateStats_122_61 (by decide +kernel)
theorem groupStats_366_122_61 : statsWU 366 122 61 = (1176264, 249901323, 93014508, 62646093723) :=
  statsWU_of_cached (by decide) baseStats_122_61 plateStats_122_61 (by decide +kernel)
theorem groupStats_367_122_61 : statsWU 367 122 61 = (1180108, 251312071, 93326523, 63163838239) :=
  statsWU_of_cached (by decide) baseStats_122_61 plateStats_122_61 (by decide +kernel)
theorem groupStats_368_122_61 : statsWU 368 122 61 = (1183952, 252726663, 93638538, 63684408095) :=
  statsWU_of_cached (by decide) baseStats_122_61 plateStats_122_61 (by decide +kernel)
theorem groupStats_371_122_61 : statsWU 371 122 61 = (1195484, 256993503, 94574583, 65263146583) :=
  statsWU_of_cached (by decide) baseStats_122_61 plateStats_122_61 (by decide +kernel)
theorem groupStats_376_122_61 : statsWU 376 122 61 = (1214704, 264181783, 96134658, 67951601743) :=
  statsWU_of_cached (by decide) baseStats_122_61 plateStats_122_61 (by decide +kernel)
theorem groupStats_378_122_61 : statsWU 378 122 61 = (1222392, 267084003, 96758688, 69047191715) :=
  statsWU_of_cached (by decide) baseStats_122_61 plateStats_122_61 (by decide +kernel)

def baseRank_123_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData200
def tailRank_123_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData94
theorem rank_eq_123_59 : buildWUTables 123 59 = (baseRank_123_59, tailRank_123_59) := by decide +kernel
private theorem baseStats_123_59 : tailBase 123 59 = (239850, 20735000, 17070490, 1939559050) := by decide +kernel
private theorem plateStats_123_59 : tailPlate 123 59 = (3900, 318910) := by decide +kernel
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
theorem groupStats_360_123_59 : statsWU 360 123 59 = (1168050, 244895300, 92971070, 60455607550) :=
  statsWU_of_cached (by decide) baseStats_123_59 plateStats_123_59 (by decide +kernel)
theorem groupStats_363_123_59 : statsWU 363 123 59 = (1179750, 249130700, 93927800, 61988830150) :=
  statsWU_of_cached (by decide) baseStats_123_59 plateStats_123_59 (by decide +kernel)
theorem groupStats_364_123_59 : statsWU 364 123 59 = (1183650, 250550300, 94246710, 62505564550) :=
  statsWU_of_cached (by decide) baseStats_123_59 plateStats_123_59 (by decide +kernel)
theorem groupStats_365_123_59 : statsWU 365 123 59 = (1187550, 251973800, 94565620, 63025142050) :=
  statsWU_of_cached (by decide) baseStats_123_59 plateStats_123_59 (by decide +kernel)
theorem groupStats_366_123_59 : statsWU 366 123 59 = (1191450, 253401200, 94884530, 63547570450) :=
  statsWU_of_cached (by decide) baseStats_123_59 plateStats_123_59 (by decide +kernel)
theorem groupStats_369_123_59 : statsWU 369 123 59 = (1203150, 257706800, 95841260, 65132039050) :=
  statsWU_of_cached (by decide) baseStats_123_59 plateStats_123_59 (by decide +kernel)
theorem groupStats_370_123_59 : statsWU 370 123 59 = (1207050, 259149800, 96160170, 65665949050) :=
  statsWU_of_cached (by decide) baseStats_123_59 plateStats_123_59 (by decide +kernel)
theorem groupStats_374_123_59 : statsWU 374 123 59 = (1222650, 264960800, 97435810, 67830566050) :=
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
theorem groupStats_359_123_60 : statsWU 359 123 60 = (1165344, 243742336, 92797226, 60011813664) :=
  statsWU_of_cached (by decide) baseStats_123_60 plateStats_123_60 (by decide +kernel)
theorem groupStats_360_123_60 : statsWU 360 123 60 = (1169248, 245147776, 93116622, 60517772064) :=
  statsWU_of_cached (by decide) baseStats_123_60 plateStats_123_60 (by decide +kernel)
theorem groupStats_363_123_60 : statsWU 363 123 60 = (1180960, 249387520, 94074810, 62052567200) :=
  statsWU_of_cached (by decide) baseStats_123_60 plateStats_123_60 (by decide +kernel)
theorem groupStats_364_123_60 : statsWU 364 123 60 = (1184864, 250808576, 94394206, 62569831584) :=
  statsWU_of_cached (by decide) baseStats_123_60 plateStats_123_60 (by decide +kernel)
theorem groupStats_365_123_60 : statsWU 365 123 60 = (1188768, 252233536, 94713602, 63089941984) :=
  statsWU_of_cached (by decide) baseStats_123_60 plateStats_123_60 (by decide +kernel)
theorem groupStats_366_123_60 : statsWU 366 123 60 = (1192672, 253662400, 95032998, 63612906208) :=
  statsWU_of_cached (by decide) baseStats_123_60 plateStats_123_60 (by decide +kernel)
theorem groupStats_369_123_60 : statsWU 369 123 60 = (1204384, 257972416, 95991186, 65198999904) :=
  statsWU_of_cached (by decide) baseStats_123_60 plateStats_123_60 (by decide +kernel)
theorem groupStats_370_123_60 : statsWU 370 123 60 = (1208288, 259416896, 96310582, 65733457504) :=
  statsWU_of_cached (by decide) baseStats_123_60 plateStats_123_60 (by decide +kernel)
theorem groupStats_374_123_60 : statsWU 374 123 60 = (1223904, 265233856, 97588166, 67900294624) :=
  statsWU_of_cached (by decide) baseStats_123_60 plateStats_123_60 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularHigh7040

end BundlePiece5

section BundlePiece6

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularHigh7040

open BTree renaming node → n, leaf → l
private abbrev q6 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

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
theorem groupStats_353_123_61 : statsWU 353 123 61 = (1142505, 235512921, 90952512, 57064034517) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_354_123_61 : statsWU 354 123 61 = (1146411, 236895645, 91272153, 57553518813) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_355_123_61 : statsWU 355 123 61 = (1150317, 238282275, 91591794, 58045772463) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_358_123_61 : statsWU 358 123 61 = (1162035, 242465601, 92550717, 59539227657) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_359_123_61 : statsWU 359 123 61 = (1165941, 243867855, 92870358, 60042636843) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_360_123_61 : statsWU 360 123 61 = (1169847, 245274015, 93189999, 60548854443) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_363_123_61 : statsWU 363 123 61 = (1181565, 249515931, 94148922, 62084435847) :=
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
theorem groupStats_373_123_61 : statsWU 373 123 61 = (1220625, 263909541, 97345332, 67388803377) :=
  statsWU_of_cached (by decide) baseStats_123_61 plateStats_123_61 (by decide +kernel)
theorem groupStats_374_123_61 : statsWU 374 123 61 = (1224531, 265370385, 97664973, 67935159033) :=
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
theorem groupStats_366_124_60 : statsWU 366 124 60 = (1209325, 257483135, 97097970, 64595508055) :=
  statsWU_of_cached (by decide) baseStats_124_60 plateStats_124_60 (by decide +kernel)
theorem groupStats_369_124_60 : statsWU 369 124 60 = (1221220, 261860495, 98078850, 66206384465) :=
  statsWU_of_cached (by decide) baseStats_124_60 plateStats_124_60 (by decide +kernel)
theorem groupStats_370_124_60 : statsWU 370 124 60 = (1225185, 263327545, 98405810, 66749192965) :=
  statsWU_of_cached (by decide) baseStats_124_60 plateStats_124_60 (by decide +kernel)
theorem groupStats_373_124_60 : statsWU 373 124 60 = (1237080, 267752485, 99386690, 68395278575) :=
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
theorem groupStats_366_124_61 : statsWU 366 124 61 = (1210240, 257678944, 97210513, 64644504352) :=
  statsWU_of_cached (by decide) baseStats_124_61 plateStats_124_61 (by decide +kernel)
theorem groupStats_367_124_61 : statsWU 367 124 61 = (1214208, 259135200, 97537842, 65178950304) :=
  statsWU_of_cached (by decide) baseStats_124_61 plateStats_124_61 (by decide +kernel)
theorem groupStats_369_124_61 : statsWU 369 124 61 = (1222144, 262059616, 98192500, 66256599584) :=
  statsWU_of_cached (by decide) baseStats_124_61 plateStats_124_61 (by decide +kernel)
theorem groupStats_370_124_61 : statsWU 370 124 61 = (1226112, 263527776, 98519829, 66799818784) :=
  statsWU_of_cached (by decide) baseStats_124_61 plateStats_124_61 (by decide +kernel)
theorem groupStats_373_124_61 : statsWU 373 124 61 = (1238016, 267956064, 99501816, 68447149856) :=
  statsWU_of_cached (by decide) baseStats_124_61 plateStats_124_61 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularHigh7040

end BundlePiece6

section BundlePiece7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularHigh7040

open BTree renaming node → n, leaf → l
private abbrev q7 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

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
theorem groupStats_373_125_60 : statsWU 373 125 60 = (1254099, 271725476, 101514065, 69435780524) :=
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
theorem groupStats_362_125_61 : statsWU 362 125 61 = (1211015, 255683350, 97982072, 63501145240) :=
  statsWU_of_cached (by decide) baseStats_125_61 plateStats_125_61 (by decide +kernel)
theorem groupStats_366_125_61 : statsWU 366 125 61 = (1227135, 261559090, 99322388, 65642872620) :=
  statsWU_of_cached (by decide) baseStats_125_61 plateStats_125_61 (by decide +kernel)
theorem groupStats_368_125_61 : statsWU 368 125 61 = (1235195, 264521140, 99992546, 66731428010) :=
  statsWU_of_cached (by decide) baseStats_125_61 plateStats_125_61 (by decide +kernel)
theorem groupStats_369_125_61 : statsWU 369 125 61 = (1239225, 266008210, 100327625, 67280156840) :=
  statsWU_of_cached (by decide) baseStats_125_61 plateStats_125_61 (by decide +kernel)
theorem groupStats_370_125_61 : statsWU 370 125 61 = (1243255, 267499310, 100662704, 67831863840) :=
  statsWU_of_cached (by decide) baseStats_125_61 plateStats_125_61 (by decide +kernel)
theorem groupStats_372_125_61 : statsWU 372 125 61 = (1251315, 270493600, 101332862, 68944244590) :=
  statsWU_of_cached (by decide) baseStats_125_61 plateStats_125_61 (by decide +kernel)
theorem groupStats_374_125_61 : statsWU 374 125 61 = (1259375, 273504010, 102003020, 70068634740) :=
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


end Koala7000.Anchor25QCert.RegularHigh7040

end BundlePiece7
