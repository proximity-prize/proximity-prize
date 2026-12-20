import ProximityPrize.SubmissionLower.FirstRated7040LateHighRegularCacheBundle009
import ProximityPrize.SubmissionLower.AnchorStatsTail7034
import ProximityPrize.SubmissionLower.PackedRankData7040Part003
import ProximityPrize.SubmissionLower.PackedRankData7040Part001

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateHighRegular7040

open BTree renaming node → n, leaf → l
private abbrev q0 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_117_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData182
def tailRank_117_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData84
theorem rank_eq_117_58 : buildWUTables 117 58 = (baseRank_117_58, tailRank_117_58) := by decide +kernel
private theorem baseStats_117_58 : tailBase 117 58 = (207090, 17024450, 14030200, 1514406100) := by decide +kernel
private theorem plateStats_117_58 : tailPlate 117 58 = (3540, 275530) := by decide +kernel
theorem groupStats_343_117_58 : statsWU 343 117 58 = (1010670, 201847850, 76575510, 47474360620) :=
  statsWU_of_cached (by decide) baseStats_117_58 plateStats_117_58 (by decide +kernel)
theorem groupStats_344_117_58 : statsWU 344 117 58 = (1014210, 203065610, 76851040, 47893270060) :=
  statsWU_of_cached (by decide) baseStats_117_58 plateStats_117_58 (by decide +kernel)
theorem groupStats_347_117_58 : statsWU 347 117 58 = (1024830, 206740130, 77677630, 49164661060) :=
  statsWU_of_cached (by decide) baseStats_117_58 plateStats_117_58 (by decide +kernel)
theorem groupStats_348_117_58 : statsWU 348 117 58 = (1028370, 207972050, 77953160, 49593369220) :=
  statsWU_of_cached (by decide) baseStats_117_58 plateStats_117_58 (by decide +kernel)
theorem groupStats_349_117_58 : statsWU 349 117 58 = (1031910, 209207510, 78228690, 50024544760) :=
  statsWU_of_cached (by decide) baseStats_117_58 plateStats_117_58 (by decide +kernel)
theorem groupStats_350_117_58 : statsWU 350 117 58 = (1035450, 210446510, 78504220, 50458194760) :=
  statsWU_of_cached (by decide) baseStats_117_58 plateStats_117_58 (by decide +kernel)
theorem groupStats_351_117_58 : statsWU 351 117 58 = (1038990, 211689050, 78779750, 50894326300) :=
  statsWU_of_cached (by decide) baseStats_117_58 plateStats_117_58 (by decide +kernel)
theorem groupStats_352_117_58 : statsWU 352 117 58 = (1042530, 212935130, 79055280, 51332946460) :=
  statsWU_of_cached (by decide) baseStats_117_58 plateStats_117_58 (by decide +kernel)
theorem groupStats_353_117_58 : statsWU 353 117 58 = (1046070, 214184750, 79330810, 51774062320) :=
  statsWU_of_cached (by decide) baseStats_117_58 plateStats_117_58 (by decide +kernel)
theorem groupStats_372_117_58 : statsWU 372 117 58 = (1113330, 238600130, 84565880, 60638863060) :=
  statsWU_of_cached (by decide) baseStats_117_58 plateStats_117_58 (by decide +kernel)
theorem groupStats_373_117_58 : statsWU 373 117 58 = (1116870, 239920550, 84841410, 61131379720) :=
  statsWU_of_cached (by decide) baseStats_117_58 plateStats_117_58 (by decide +kernel)

def baseRank_117_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData182
def tailRank_117_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData84
theorem rank_eq_117_59 : buildWUTables 117 59 = (baseRank_117_59, tailRank_117_59) := by decide +kernel
private theorem baseStats_117_59 : tailBase 117 59 = (207090, 17024450, 14030200, 1514406100) := by decide +kernel
private theorem plateStats_117_59 : tailPlate 117 59 = (3540, 275530) := by decide +kernel
theorem groupStats_348_117_59 : statsWU 348 117 59 = (1028370, 207972050, 77953160, 49593369220) :=
  statsWU_of_cached (by decide) baseStats_117_59 plateStats_117_59 (by decide +kernel)
theorem groupStats_349_117_59 : statsWU 349 117 59 = (1031910, 209207510, 78228690, 50024544760) :=
  statsWU_of_cached (by decide) baseStats_117_59 plateStats_117_59 (by decide +kernel)
theorem groupStats_350_117_59 : statsWU 350 117 59 = (1035450, 210446510, 78504220, 50458194760) :=
  statsWU_of_cached (by decide) baseStats_117_59 plateStats_117_59 (by decide +kernel)
theorem groupStats_351_117_59 : statsWU 351 117 59 = (1038990, 211689050, 78779750, 50894326300) :=
  statsWU_of_cached (by decide) baseStats_117_59 plateStats_117_59 (by decide +kernel)
theorem groupStats_352_117_59 : statsWU 352 117 59 = (1042530, 212935130, 79055280, 51332946460) :=
  statsWU_of_cached (by decide) baseStats_117_59 plateStats_117_59 (by decide +kernel)
theorem groupStats_353_117_59 : statsWU 353 117 59 = (1046070, 214184750, 79330810, 51774062320) :=
  statsWU_of_cached (by decide) baseStats_117_59 plateStats_117_59 (by decide +kernel)
theorem groupStats_371_117_59 : statsWU 371 117 59 = (1109790, 237283250, 84290350, 60148983700) :=
  statsWU_of_cached (by decide) baseStats_117_59 plateStats_117_59 (by decide +kernel)
theorem groupStats_372_117_59 : statsWU 372 117 59 = (1113330, 238600130, 84565880, 60638863060) :=
  statsWU_of_cached (by decide) baseStats_117_59 plateStats_117_59 (by decide +kernel)
theorem groupStats_373_117_59 : statsWU 373 117 59 = (1116870, 239920550, 84841410, 61131379720) :=
  statsWU_of_cached (by decide) baseStats_117_59 plateStats_117_59 (by decide +kernel)

def baseRank_117_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData182
def tailRank_117_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData84
theorem rank_eq_117_60 : buildWUTables 117 60 = (baseRank_117_60, tailRank_117_60) := by decide +kernel
private theorem baseStats_117_60 : tailBase 117 60 = (207090, 17024450, 14030200, 1514406100) := by decide +kernel
private theorem plateStats_117_60 : tailPlate 117 60 = (3540, 275530) := by decide +kernel
theorem groupStats_348_117_60 : statsWU 348 117 60 = (1028370, 207972050, 77953160, 49593369220) :=
  statsWU_of_cached (by decide) baseStats_117_60 plateStats_117_60 (by decide +kernel)
theorem groupStats_349_117_60 : statsWU 349 117 60 = (1031910, 209207510, 78228690, 50024544760) :=
  statsWU_of_cached (by decide) baseStats_117_60 plateStats_117_60 (by decide +kernel)
theorem groupStats_350_117_60 : statsWU 350 117 60 = (1035450, 210446510, 78504220, 50458194760) :=
  statsWU_of_cached (by decide) baseStats_117_60 plateStats_117_60 (by decide +kernel)
theorem groupStats_351_117_60 : statsWU 351 117 60 = (1038990, 211689050, 78779750, 50894326300) :=
  statsWU_of_cached (by decide) baseStats_117_60 plateStats_117_60 (by decide +kernel)
theorem groupStats_352_117_60 : statsWU 352 117 60 = (1042530, 212935130, 79055280, 51332946460) :=
  statsWU_of_cached (by decide) baseStats_117_60 plateStats_117_60 (by decide +kernel)
theorem groupStats_353_117_60 : statsWU 353 117 60 = (1046070, 214184750, 79330810, 51774062320) :=
  statsWU_of_cached (by decide) baseStats_117_60 plateStats_117_60 (by decide +kernel)
theorem groupStats_371_117_60 : statsWU 371 117 60 = (1109790, 237283250, 84290350, 60148983700) :=
  statsWU_of_cached (by decide) baseStats_117_60 plateStats_117_60 (by decide +kernel)
theorem groupStats_372_117_60 : statsWU 372 117 60 = (1113330, 238600130, 84565880, 60638863060) :=
  statsWU_of_cached (by decide) baseStats_117_60 plateStats_117_60 (by decide +kernel)
theorem groupStats_373_117_60 : statsWU 373 117 60 = (1116870, 239920550, 84841410, 61131379720) :=
  statsWU_of_cached (by decide) baseStats_117_60 plateStats_117_60 (by decide +kernel)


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

def baseRank_117_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData182
def tailRank_117_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData84
theorem rank_eq_117_61 : buildWUTables 117 61 = (baseRank_117_61, tailRank_117_61) := by decide +kernel
private theorem baseStats_117_61 : tailBase 117 61 = (207090, 17024450, 14030200, 1514406100) := by decide +kernel
private theorem plateStats_117_61 : tailPlate 117 61 = (3540, 275530) := by decide +kernel
theorem groupStats_348_117_61 : statsWU 348 117 61 = (1028370, 207972050, 77953160, 49593369220) :=
  statsWU_of_cached (by decide) baseStats_117_61 plateStats_117_61 (by decide +kernel)
theorem groupStats_349_117_61 : statsWU 349 117 61 = (1031910, 209207510, 78228690, 50024544760) :=
  statsWU_of_cached (by decide) baseStats_117_61 plateStats_117_61 (by decide +kernel)
theorem groupStats_350_117_61 : statsWU 350 117 61 = (1035450, 210446510, 78504220, 50458194760) :=
  statsWU_of_cached (by decide) baseStats_117_61 plateStats_117_61 (by decide +kernel)
theorem groupStats_351_117_61 : statsWU 351 117 61 = (1038990, 211689050, 78779750, 50894326300) :=
  statsWU_of_cached (by decide) baseStats_117_61 plateStats_117_61 (by decide +kernel)
theorem groupStats_352_117_61 : statsWU 352 117 61 = (1042530, 212935130, 79055280, 51332946460) :=
  statsWU_of_cached (by decide) baseStats_117_61 plateStats_117_61 (by decide +kernel)
theorem groupStats_353_117_61 : statsWU 353 117 61 = (1046070, 214184750, 79330810, 51774062320) :=
  statsWU_of_cached (by decide) baseStats_117_61 plateStats_117_61 (by decide +kernel)
theorem groupStats_371_117_61 : statsWU 371 117 61 = (1109790, 237283250, 84290350, 60148983700) :=
  statsWU_of_cached (by decide) baseStats_117_61 plateStats_117_61 (by decide +kernel)
theorem groupStats_372_117_61 : statsWU 372 117 61 = (1113330, 238600130, 84565880, 60638863060) :=
  statsWU_of_cached (by decide) baseStats_117_61 plateStats_117_61 (by decide +kernel)
theorem groupStats_373_117_61 : statsWU 373 117 61 = (1116870, 239920550, 84841410, 61131379720) :=
  statsWU_of_cached (by decide) baseStats_117_61 plateStats_117_61 (by decide +kernel)

def baseRank_118_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData184
def tailRank_118_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData81
theorem rank_eq_118_57 : buildWUTables 118 57 = (baseRank_118_57, tailRank_118_57) := by decide +kernel
private theorem baseStats_118_57 : tailBase 118 57 = (212164, 17590733, 14486921, 1578200793) := by decide +kernel
private theorem plateStats_118_57 : tailPlate 118 57 = (3596, 282141) := by decide +kernel
theorem groupStats_346_118_57 : statsWU 346 118 57 = (1035648, 208639021, 79097210, 49500028689) :=
  statsWU_of_cached (by decide) baseStats_118_57 plateStats_118_57 (by decide +kernel)
theorem groupStats_347_118_57 : statsWU 347 118 57 = (1039244, 209886833, 79379351, 49933019453) :=
  statsWU_of_cached (by decide) baseStats_118_57 plateStats_118_57 (by decide +kernel)
theorem groupStats_348_118_57 : statsWU 348 118 57 = (1042840, 211138241, 79661492, 50368509437) :=
  statsWU_of_cached (by decide) baseStats_118_57 plateStats_118_57 (by decide +kernel)
theorem groupStats_349_118_57 : statsWU 349 118 57 = (1046436, 212393245, 79943633, 50806505833) :=
  statsWU_of_cached (by decide) baseStats_118_57 plateStats_118_57 (by decide +kernel)
theorem groupStats_366_118_57 : statsWU 366 118 57 = (1107568, 234278501, 84740030, 58642894649) :=
  statsWU_of_cached (by decide) baseStats_118_57 plateStats_118_57 (by decide +kernel)
theorem groupStats_367_118_57 : statsWU 367 118 57 = (1111164, 235598233, 85022171, 59127236293) :=
  statsWU_of_cached (by decide) baseStats_118_57 plateStats_118_57 (by decide +kernel)
theorem groupStats_368_118_57 : statsWU 368 118 57 = (1114760, 236921561, 85304312, 59614220997) :=
  statsWU_of_cached (by decide) baseStats_118_57 plateStats_118_57 (by decide +kernel)
theorem groupStats_376_118_57 : statsWU 376 118 57 = (1143528, 247637641, 87561440, 63606111829) :=
  statsWU_of_cached (by decide) baseStats_118_57 plateStats_118_57 (by decide +kernel)
theorem groupStats_377_118_57 : statsWU 377 118 57 = (1147124, 248993333, 87843581, 64117207713) :=
  statsWU_of_cached (by decide) baseStats_118_57 plateStats_118_57 (by decide +kernel)
theorem groupStats_378_118_57 : statsWU 378 118 57 = (1150720, 250352621, 88125722, 64631018577) :=
  statsWU_of_cached (by decide) baseStats_118_57 plateStats_118_57 (by decide +kernel)

def baseRank_118_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData185
def tailRank_118_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData85
theorem rank_eq_118_58 : buildWUTables 118 58 = (baseRank_118_58, tailRank_118_58) := by decide +kernel
private theorem baseStats_118_58 : tailBase 118 58 = (212341, 17606308, 14507628, 1579622694) := by decide +kernel
private theorem plateStats_118_58 : tailPlate 118 58 = (3599, 282492) := by decide +kernel
theorem groupStats_346_118_58 : statsWU 346 118 58 = (1036512, 208813980, 79198296, 49541429868) :=
  statsWU_of_cached (by decide) baseStats_118_58 plateStats_118_58 (by decide +kernel)
theorem groupStats_347_118_58 : statsWU 347 118 58 = (1040111, 210062833, 79480788, 49974781859) :=
  statsWU_of_cached (by decide) baseStats_118_58 plateStats_118_58 (by decide +kernel)
theorem groupStats_348_118_58 : statsWU 348 118 58 = (1043710, 211315285, 79763280, 50410635155) :=
  statsWU_of_cached (by decide) baseStats_118_58 plateStats_118_58 (by decide +kernel)
theorem groupStats_365_118_58 : statsWU 365 118 58 = (1104893, 233157616, 84565644, 58209815714) :=
  statsWU_of_cached (by decide) baseStats_118_58 plateStats_118_58 (by decide +kernel)
theorem groupStats_366_118_58 : statsWU 366 118 58 = (1108492, 234474850, 84848136, 58691923358) :=
  statsWU_of_cached (by decide) baseStats_118_58 plateStats_118_58 (by decide +kernel)
theorem groupStats_367_118_58 : statsWU 367 118 58 = (1112091, 235795683, 85130628, 59176669069) :=
  statsWU_of_cached (by decide) baseStats_118_58 plateStats_118_58 (by decide +kernel)
theorem groupStats_368_118_58 : statsWU 368 118 58 = (1115690, 237120115, 85413120, 59664060045) :=
  statsWU_of_cached (by decide) baseStats_118_58 plateStats_118_58 (by decide +kernel)
theorem groupStats_376_118_58 : statsWU 376 118 58 = (1144482, 247845135, 87673056, 63659281153) :=
  statsWU_of_cached (by decide) baseStats_118_58 plateStats_118_58 (by decide +kernel)
theorem groupStats_377_118_58 : statsWU 377 118 58 = (1148081, 249201958, 87955548, 64170803424) :=
  statsWU_of_cached (by decide) baseStats_118_58 plateStats_118_58 (by decide +kernel)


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

def baseRank_118_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData186
def tailRank_118_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData89
theorem rank_eq_118_59 : buildWUTables 118 59 = (baseRank_118_59, tailRank_118_59) := by decide +kernel
private theorem baseStats_118_59 : tailBase 118 59 = (212400, 17611500, 14514590, 1580096700) := by decide +kernel
private theorem plateStats_118_59 : tailPlate 118 59 = (3600, 282610) := by decide +kernel
theorem groupStats_346_118_59 : statsWU 346 118 59 = (1036800, 208872300, 79232280, 49555230300) :=
  statsWU_of_cached (by decide) baseStats_118_59 plateStats_118_59 (by decide +kernel)
theorem groupStats_347_118_59 : statsWU 347 118 59 = (1040400, 210121500, 79514890, 49988702700) :=
  statsWU_of_cached (by decide) baseStats_118_59 plateStats_118_59 (by decide +kernel)
theorem groupStats_348_118_59 : statsWU 348 118 59 = (1044000, 211374300, 79797500, 50424677100) :=
  statsWU_of_cached (by decide) baseStats_118_59 plateStats_118_59 (by decide +kernel)
theorem groupStats_364_118_59 : statsWU 364 118 59 = (1101600, 231908700, 84319260, 57746414700) :=
  statsWU_of_cached (by decide) baseStats_118_59 plateStats_118_59 (by decide +kernel)
theorem groupStats_365_118_59 : statsWU 365 118 59 = (1105200, 233222700, 84601870, 58226024700) :=
  statsWU_of_cached (by decide) baseStats_118_59 plateStats_118_59 (by decide +kernel)
theorem groupStats_366_118_59 : statsWU 366 118 59 = (1108800, 234540300, 84884480, 58708266300) :=
  statsWU_of_cached (by decide) baseStats_118_59 plateStats_118_59 (by decide +kernel)
theorem groupStats_367_118_59 : statsWU 367 118 59 = (1112400, 235861500, 85167090, 59193146700) :=
  statsWU_of_cached (by decide) baseStats_118_59 plateStats_118_59 (by decide +kernel)
theorem groupStats_368_118_59 : statsWU 368 118 59 = (1116000, 237186300, 85449700, 59680673100) :=
  statsWU_of_cached (by decide) baseStats_118_59 plateStats_118_59 (by decide +kernel)
theorem groupStats_376_118_59 : statsWU 376 118 59 = (1144800, 247914300, 87710580, 63677004300) :=
  statsWU_of_cached (by decide) baseStats_118_59 plateStats_118_59 (by decide +kernel)

def baseRank_118_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData186
def tailRank_118_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData89
theorem rank_eq_118_60 : buildWUTables 118 60 = (baseRank_118_60, tailRank_118_60) := by decide +kernel
private theorem baseStats_118_60 : tailBase 118 60 = (212400, 17611500, 14514590, 1580096700) := by decide +kernel
private theorem plateStats_118_60 : tailPlate 118 60 = (3600, 282610) := by decide +kernel
theorem groupStats_346_118_60 : statsWU 346 118 60 = (1036800, 208872300, 79232280, 49555230300) :=
  statsWU_of_cached (by decide) baseStats_118_60 plateStats_118_60 (by decide +kernel)
theorem groupStats_347_118_60 : statsWU 347 118 60 = (1040400, 210121500, 79514890, 49988702700) :=
  statsWU_of_cached (by decide) baseStats_118_60 plateStats_118_60 (by decide +kernel)
theorem groupStats_348_118_60 : statsWU 348 118 60 = (1044000, 211374300, 79797500, 50424677100) :=
  statsWU_of_cached (by decide) baseStats_118_60 plateStats_118_60 (by decide +kernel)
theorem groupStats_364_118_60 : statsWU 364 118 60 = (1101600, 231908700, 84319260, 57746414700) :=
  statsWU_of_cached (by decide) baseStats_118_60 plateStats_118_60 (by decide +kernel)
theorem groupStats_365_118_60 : statsWU 365 118 60 = (1105200, 233222700, 84601870, 58226024700) :=
  statsWU_of_cached (by decide) baseStats_118_60 plateStats_118_60 (by decide +kernel)
theorem groupStats_366_118_60 : statsWU 366 118 60 = (1108800, 234540300, 84884480, 58708266300) :=
  statsWU_of_cached (by decide) baseStats_118_60 plateStats_118_60 (by decide +kernel)
theorem groupStats_367_118_60 : statsWU 367 118 60 = (1112400, 235861500, 85167090, 59193146700) :=
  statsWU_of_cached (by decide) baseStats_118_60 plateStats_118_60 (by decide +kernel)
theorem groupStats_368_118_60 : statsWU 368 118 60 = (1116000, 237186300, 85449700, 59680673100) :=
  statsWU_of_cached (by decide) baseStats_118_60 plateStats_118_60 (by decide +kernel)

def baseRank_118_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData186
def tailRank_118_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData89
theorem rank_eq_118_61 : buildWUTables 118 61 = (baseRank_118_61, tailRank_118_61) := by decide +kernel
private theorem baseStats_118_61 : tailBase 118 61 = (212400, 17611500, 14514590, 1580096700) := by decide +kernel
private theorem plateStats_118_61 : tailPlate 118 61 = (3600, 282610) := by decide +kernel
theorem groupStats_346_118_61 : statsWU 346 118 61 = (1036800, 208872300, 79232280, 49555230300) :=
  statsWU_of_cached (by decide) baseStats_118_61 plateStats_118_61 (by decide +kernel)
theorem groupStats_347_118_61 : statsWU 347 118 61 = (1040400, 210121500, 79514890, 49988702700) :=
  statsWU_of_cached (by decide) baseStats_118_61 plateStats_118_61 (by decide +kernel)
theorem groupStats_348_118_61 : statsWU 348 118 61 = (1044000, 211374300, 79797500, 50424677100) :=
  statsWU_of_cached (by decide) baseStats_118_61 plateStats_118_61 (by decide +kernel)
theorem groupStats_364_118_61 : statsWU 364 118 61 = (1101600, 231908700, 84319260, 57746414700) :=
  statsWU_of_cached (by decide) baseStats_118_61 plateStats_118_61 (by decide +kernel)
theorem groupStats_365_118_61 : statsWU 365 118 61 = (1105200, 233222700, 84601870, 58226024700) :=
  statsWU_of_cached (by decide) baseStats_118_61 plateStats_118_61 (by decide +kernel)
theorem groupStats_366_118_61 : statsWU 366 118 61 = (1108800, 234540300, 84884480, 58708266300) :=
  statsWU_of_cached (by decide) baseStats_118_61 plateStats_118_61 (by decide +kernel)
theorem groupStats_367_118_61 : statsWU 367 118 61 = (1112400, 235861500, 85167090, 59193146700) :=
  statsWU_of_cached (by decide) baseStats_118_61 plateStats_118_61 (by decide +kernel)
theorem groupStats_368_118_61 : statsWU 368 118 61 = (1116000, 237186300, 85449700, 59680673100) :=
  statsWU_of_cached (by decide) baseStats_118_61 plateStats_118_61 (by decide +kernel)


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

def baseRank_119_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData187
def tailRank_119_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData82
theorem rank_eq_119_57 : buildWUTables 119 57 = (baseRank_119_57, tailRank_119_57) := by decide +kernel
private theorem baseStats_119_57 : tailBase 119 57 = (217413, 18179259, 14965769, 1644885249) := by decide +kernel
private theorem plateStats_119_57 : tailPlate 119 57 = (3654, 289043) := by decide +kernel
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
theorem groupStats_344_119_58 : statsWU 344 119 58 = (1044359, 209583281, 80423667, 49470647509) :=
  statsWU_of_cached (by decide) baseStats_119_58 plateStats_119_58 (by decide +kernel)
theorem groupStats_347_119_58 : statsWU 347 119 58 = (1055333, 213380285, 81292206, 50784418209) :=
  statsWU_of_cached (by decide) baseStats_119_58 plateStats_119_58 (by decide +kernel)
theorem groupStats_348_119_58 : statsWU 348 119 58 = (1058991, 214653269, 81581719, 51227416641) :=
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
theorem groupStats_374_119_58 : statsWU 374 119 58 = (1154099, 249034811, 89109057, 63661693899) :=
  statsWU_of_cached (by decide) baseStats_119_58 plateStats_119_58 (by decide +kernel)
theorem groupStats_376_119_58 : statsWU 376 119 58 = (1161415, 251781969, 89688083, 64693253557) :=
  statsWU_of_cached (by decide) baseStats_119_58 plateStats_119_58 (by decide +kernel)

def baseRank_119_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData189
def tailRank_119_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData90
theorem rank_eq_119_59 : buildWUTables 119 59 = (baseRank_119_59, tailRank_119_59) := by decide +kernel
private theorem baseStats_119_59 : tailBase 119 59 = (217770, 18210940, 15007830, 1647802150) := by decide +kernel
private theorem plateStats_119_59 : tailPlate 119 59 = (3660, 289750) := by decide +kernel
theorem groupStats_344_119_59 : statsWU 344 119 59 = (1044930, 209698480, 80491330, 49497767410) :=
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
theorem groupStats_373_119_59 : statsWU 373 119 59 = (1151070, 247802740, 88894080, 63184626550) :=
  statsWU_of_cached (by decide) baseStats_119_59 plateStats_119_59 (by decide +kernel)
theorem groupStats_374_119_59 : statsWU 374 119 59 = (1154730, 249171580, 89183830, 63696572710) :=
  statsWU_of_cached (by decide) baseStats_119_59 plateStats_119_59 (by decide +kernel)


end Koala7000.Anchor25QCert.LateHighRegular7040

end BundlePiece3

section BundlePiece4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateHighRegular7040

open BTree renaming node → n, leaf → l
private abbrev q4 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_119_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData189
def tailRank_119_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData90
theorem rank_eq_119_60 : buildWUTables 119 60 = (baseRank_119_60, tailRank_119_60) := by decide +kernel
private theorem baseStats_119_60 : tailBase 119 60 = (217770, 18210940, 15007830, 1647802150) := by decide +kernel
private theorem plateStats_119_60 : tailPlate 119 60 = (3660, 289750) := by decide +kernel
theorem groupStats_344_119_60 : statsWU 344 119 60 = (1044930, 209698480, 80491330, 49497767410) :=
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
theorem groupStats_373_119_60 : statsWU 373 119 60 = (1151070, 247802740, 88894080, 63184626550) :=
  statsWU_of_cached (by decide) baseStats_119_60 plateStats_119_60 (by decide +kernel)
theorem groupStats_374_119_60 : statsWU 374 119 60 = (1154730, 249171580, 89183830, 63696572710) :=
  statsWU_of_cached (by decide) baseStats_119_60 plateStats_119_60 (by decide +kernel)

def baseRank_119_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData189
def tailRank_119_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData90
theorem rank_eq_119_61 : buildWUTables 119 61 = (baseRank_119_61, tailRank_119_61) := by decide +kernel
private theorem baseStats_119_61 : tailBase 119 61 = (217770, 18210940, 15007830, 1647802150) := by decide +kernel
private theorem plateStats_119_61 : tailPlate 119 61 = (3660, 289750) := by decide +kernel
theorem groupStats_344_119_61 : statsWU 344 119 61 = (1044930, 209698480, 80491330, 49497767410) :=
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


end Koala7000.Anchor25QCert.LateHighRegular7040

end BundlePiece4

section BundlePiece5

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateHighRegular7040

open BTree renaming node → n, leaf → l
private abbrev q5 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_120_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData191
def tailRank_120_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData91
theorem rank_eq_120_59 : buildWUTables 120 59 = (baseRank_120_59, tailRank_120_59) := by decide +kernel
private theorem baseStats_120_59 : tailBase 120 59 = (223200, 18822890, 15509980, 1717561510) := by decide +kernel
private theorem plateStats_120_59 : tailPlate 120 59 = (3720, 296950) := by decide +kernel
theorem groupStats_341_120_59 : statsWU 341 120 59 = (1049040, 209179010, 81432880, 48986303230) :=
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
theorem groupStats_370_120_60 : statsWU 370 120 60 = (1157231, 247651155, 90081750, 62683017145) :=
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


end Koala7000.Anchor25QCert.LateHighRegular7040

end BundlePiece5

section BundlePiece6

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateHighRegular7040

open BTree renaming node → n, leaf → l
private abbrev q6 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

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
theorem groupStats_349_121_60 : statsWU 349 121 60 = (1094889, 222986720, 85754959, 53404355030) :=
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


end Koala7000.Anchor25QCert.LateHighRegular7040

end BundlePiece6

section BundlePiece7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateHighRegular7040

open BTree renaming node → n, leaf → l
private abbrev q7 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_121_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData195
def tailRank_121_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData96
theorem rank_eq_121_61 : buildWUTables 121 61 = (baseRank_121_61, tailRank_121_61) := by decide +kernel
private theorem baseStats_121_61 : tailBase 121 61 = (228811, 19458390, 16035680, 1790436620) := by decide +kernel
private theorem plateStats_121_61 : tailPlate 121 61 = (3782, 304451) := by decide +kernel
theorem groupStats_340_121_61 : statsWU 340 121 61 = (1060851, 211243610, 83014900, 49352755160) :=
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
theorem groupStats_359_122_59 : statsWU 359 122 59 = (1148160, 239882560, 90685390, 59038692160) :=
  statsWU_of_cached (by decide) baseStats_122_59 plateStats_122_59 (by decide +kernel)
theorem groupStats_360_122_59 : statsWU 360 122 59 = (1152000, 241264960, 90996920, 59536356160) :=
  statsWU_of_cached (by decide) baseStats_122_59 plateStats_122_59 (by decide +kernel)
theorem groupStats_361_122_59 : statsWU 361 122 59 = (1155840, 242651200, 91308450, 60036788800) :=
  statsWU_of_cached (by decide) baseStats_122_59 plateStats_122_59 (by decide +kernel)
theorem groupStats_362_122_59 : statsWU 362 122 59 = (1159680, 244041280, 91619980, 60539997760) :=
  statsWU_of_cached (by decide) baseStats_122_59 plateStats_122_59 (by decide +kernel)
theorem groupStats_363_122_59 : statsWU 363 122 59 = (1163520, 245435200, 91931510, 61045990720) :=
  statsWU_of_cached (by decide) baseStats_122_59 plateStats_122_59 (by decide +kernel)
theorem groupStats_372_122_59 : statsWU 372 122 59 = (1198080, 258153280, 94735280, 65726474560) :=
  statsWU_of_cached (by decide) baseStats_122_59 plateStats_122_59 (by decide +kernel)
theorem groupStats_373_122_59 : statsWU 373 122 59 = (1201920, 259585600, 95046810, 66260729920) :=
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
theorem groupStats_358_122_60 : statsWU 358 122 60 = (1145214, 238691292, 90482032, 58589642706) :=
  statsWU_of_cached (by decide) baseStats_122_60 plateStats_122_60 (by decide +kernel)
theorem groupStats_359_122_60 : statsWU 359 122 60 = (1149057, 240070929, 90793925, 59084932389) :=
  statsWU_of_cached (by decide) baseStats_122_60 plateStats_122_60 (by decide +kernel)
theorem groupStats_360_122_60 : statsWU 360 122 60 = (1152900, 241454409, 91105818, 59582985189) :=
  statsWU_of_cached (by decide) baseStats_122_60 plateStats_122_60 (by decide +kernel)
theorem groupStats_361_122_60 : statsWU 361 122 60 = (1156743, 242841732, 91417711, 60083808792) :=
  statsWU_of_cached (by decide) baseStats_122_60 plateStats_122_60 (by decide +kernel)
theorem groupStats_362_122_60 : statsWU 362 122 60 = (1160586, 244232898, 91729604, 60587410884) :=
  statsWU_of_cached (by decide) baseStats_122_60 plateStats_122_60 (by decide +kernel)
theorem groupStats_366_122_60 : statsWU 366 122 60 = (1175958, 249835992, 92977176, 62629757862) :=
  statsWU_of_cached (by decide) baseStats_122_60 plateStats_122_60 (by decide +kernel)


end Koala7000.Anchor25QCert.LateHighRegular7040

end BundlePiece7
