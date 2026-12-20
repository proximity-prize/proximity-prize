import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle004
import ProximityPrize.SubmissionLower.AnchorStatsTail7034
import ProximityPrize.SubmissionLower.PackedRankData7040Part002
import ProximityPrize.SubmissionLower.PackedRankData7040Part000

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularHigh7040

open BTree renaming node → n, leaf → l
private abbrev q0 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

private theorem baseStats_87_45 : tailBase 87 45 = (86130, 5250300, 4327950, 346590750) := by decide +kernel
private theorem plateStats_87_45 : tailPlate 87 45 = (1980, 114510) := by decide +kernel
theorem groupStats_264_87_45 : statsWU 264 87 45 = (438570, 67103520, 24710730, 12132360570) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_265_87_45 : statsWU 265 87 45 = (440550, 67628220, 24825240, 12271406070) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_266_87_45 : statsWU 266 87 45 = (442530, 68154900, 24939750, 12411502950) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_267_87_45 : statsWU 267 87 45 = (444510, 68683560, 25054260, 12552655170) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_268_87_45 : statsWU 268 87 45 = (446490, 69214200, 25168770, 12694866690) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_269_87_45 : statsWU 269 87 45 = (448470, 69746820, 25283280, 12838141470) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_294_87_45 : statsWU 294 87 45 = (497970, 83705820, 28146030, 16777153470) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_295_87_45 : statsWU 295 87 45 = (499950, 84289920, 28260540, 16949462970) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_296_87_45 : statsWU 296 87 45 = (501930, 84876000, 28375050, 17122942650) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)

private theorem baseStats_87_46 : tailBase 87 46 = (86130, 5250300, 4327950, 346590750) := by decide +kernel
private theorem plateStats_87_46 : tailPlate 87 46 = (1980, 114510) := by decide +kernel
theorem groupStats_264_87_46 : statsWU 264 87 46 = (438570, 67103520, 24710730, 12132360570) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_265_87_46 : statsWU 265 87 46 = (440550, 67628220, 24825240, 12271406070) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_266_87_46 : statsWU 266 87 46 = (442530, 68154900, 24939750, 12411502950) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_267_87_46 : statsWU 267 87 46 = (444510, 68683560, 25054260, 12552655170) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_268_87_46 : statsWU 268 87 46 = (446490, 69214200, 25168770, 12694866690) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_269_87_46 : statsWU 269 87 46 = (448470, 69746820, 25283280, 12838141470) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_294_87_46 : statsWU 294 87 46 = (497970, 83705820, 28146030, 16777153470) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_295_87_46 : statsWU 295 87 46 = (499950, 84289920, 28260540, 16949462970) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_296_87_46 : statsWU 296 87 46 = (501930, 84876000, 28375050, 17122942650) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)

private theorem baseStats_88_41 : tailBase 88 41 = (88704, 5468568, 4495316, 365151528) := by decide +kernel
private theorem plateStats_88_41 : tailPlate 88 41 = (2016, 117691) := by decide +kernel
theorem groupStats_261_88_41 : statsWU 261 88 41 = (439488, 66680376, 24973550, 11931610824) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_262_88_41 : statsWU 262 88 41 = (441504, 67208568, 25091241, 12069997128) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_263_88_41 : statsWU 263 88 41 = (443520, 67738776, 25208932, 12209441832) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_264_88_41 : statsWU 264 88 41 = (445536, 68271000, 25326623, 12349948968) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_265_88_41 : statsWU 265 88 41 = (447552, 68805240, 25444314, 12491522568) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_266_88_41 : statsWU 266 88 41 = (449568, 69341496, 25562005, 12634166664) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)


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

private theorem baseStats_88_42 : tailBase 88 42 = (88924, 5482973, 4514226, 366130423) := by decide +kernel
private theorem plateStats_88_42 : tailPlate 88 42 = (2021, 118121) := by decide +kernel
theorem groupStats_261_88_42 : statsWU 261 88 42 = (440578, 66846596, 25067280, 11961276374) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_262_88_42 : statsWU 262 88 42 = (442599, 67376098, 25185401, 12100005898) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_263_88_42 : statsWU 263 88 42 = (444620, 67907621, 25303522, 12239796447) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_264_88_42 : statsWU 264 88 42 = (446641, 68441165, 25421643, 12380652063) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_265_88_42 : statsWU 265 88 42 = (448662, 68976730, 25539764, 12522576788) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_290_88_42 : statsWU 290 88 42 = (499187, 83022680, 28492789, 16429978188) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)

private theorem baseStats_88_43 : tailBase 88 43 = (89056, 5491618, 4525708, 366717934) := by decide +kernel
private theorem plateStats_88_43 : tailPlate 88 43 = (2024, 118382) := by decide +kernel
theorem groupStats_261_88_43 : statsWU 261 88 43 = (441232, 66946330, 25124176, 11979075878) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_262_88_43 : statsWU 262 88 43 = (443256, 67476618, 25242558, 12118011334) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_263_88_43 : statsWU 263 88 43 = (445280, 68008930, 25360940, 12258009390) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_264_88_43 : statsWU 264 88 43 = (447304, 68543266, 25479322, 12399074094) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_265_88_43 : statsWU 265 88 43 = (449328, 69079626, 25597704, 12541209494) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_268_88_43 : statsWU 268 88 43 = (455400, 70700850, 25952850, 12974080350) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_290_88_43 : statsWU 290 88 43 = (499928, 83146426, 28557254, 16454411094) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)

def baseRank_88_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData137
def tailRank_88_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData35
theorem rank_eq_88_44 : buildWUTables 88 44 = (baseRank_88_44, tailRank_88_44) := by decide +kernel
private theorem baseStats_88_44 : tailBase 88 44 = (89100, 5494500, 4529580, 366913800) := by decide +kernel
private theorem plateStats_88_44 : tailPlate 88 44 = (2025, 118470) := by decide +kernel
theorem groupStats_261_88_44 : statsWU 261 88 44 = (441450, 66979575, 25143360, 11985009075) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_262_88_44 : statsWU 262 88 44 = (443475, 67510125, 25261830, 12124013175) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_263_88_44 : statsWU 263 88 44 = (445500, 68042700, 25380300, 12264080400) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_264_88_44 : statsWU 264 88 44 = (447525, 68577300, 25498770, 12405214800) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_268_88_44 : statsWU 268 88 44 = (455625, 70735950, 25972650, 12980505150) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_290_88_44 : statsWU 290 88 44 = (500175, 83187675, 28578990, 16462555425) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)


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

def baseRank_88_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData137
def tailRank_88_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData35
theorem rank_eq_88_45 : buildWUTables 88 45 = (baseRank_88_45, tailRank_88_45) := by decide +kernel
private theorem baseStats_88_45 : tailBase 88 45 = (89100, 5494500, 4529580, 366913800) := by decide +kernel
private theorem plateStats_88_45 : tailPlate 88 45 = (2025, 118470) := by decide +kernel
theorem groupStats_261_88_45 : statsWU 261 88 45 = (441450, 66979575, 25143360, 11985009075) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_262_88_45 : statsWU 262 88 45 = (443475, 67510125, 25261830, 12124013175) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_263_88_45 : statsWU 263 88 45 = (445500, 68042700, 25380300, 12264080400) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_264_88_45 : statsWU 264 88 45 = (447525, 68577300, 25498770, 12405214800) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_268_88_45 : statsWU 268 88 45 = (455625, 70735950, 25972650, 12980505150) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_290_88_45 : statsWU 290 88 45 = (500175, 83187675, 28578990, 16462555425) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)

def baseRank_88_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData137
def tailRank_88_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData35
theorem rank_eq_88_46 : buildWUTables 88 46 = (baseRank_88_46, tailRank_88_46) := by decide +kernel
private theorem baseStats_88_46 : tailBase 88 46 = (89100, 5494500, 4529580, 366913800) := by decide +kernel
private theorem plateStats_88_46 : tailPlate 88 46 = (2025, 118470) := by decide +kernel
theorem groupStats_261_88_46 : statsWU 261 88 46 = (441450, 66979575, 25143360, 11985009075) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_262_88_46 : statsWU 262 88 46 = (443475, 67510125, 25261830, 12124013175) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_263_88_46 : statsWU 263 88 46 = (445500, 68042700, 25380300, 12264080400) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_264_88_46 : statsWU 264 88 46 = (447525, 68577300, 25498770, 12405214800) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_268_88_46 : statsWU 268 88 46 = (455625, 70735950, 25972650, 12980505150) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_290_88_46 : statsWU 290 88 46 = (500175, 83187675, 28578990, 16462555425) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)

private theorem baseStats_89_42 : tailBase 89 42 = (91848, 5727944, 4712714, 386861024) := by decide +kernel
private theorem plateStats_89_42 : tailPlate 89 42 = (2064, 121948) := by decide +kernel
theorem groupStats_262_89_42 : statsWU 262 89 42 = (450984, 68756312, 25931666, 12354409808) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)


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

private theorem baseStats_89_43 : tailBase 89 43 = (92026, 5739734, 4728284, 387671416) := by decide +kernel
private theorem plateStats_89_43 : tailPlate 89 43 = (2068, 122298) := by decide +kernel
theorem groupStats_262_89_43 : statsWU 262 89 43 = (451858, 68890250, 26008136, 12378413124) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)

private theorem baseStats_90_44 : tailBase 90 44 = (95175, 6003780, 4947735, 410101320) := by decide +kernel
private theorem plateStats_90_44 : tailPlate 90 44 = (2115, 126525) := by decide +kernel
theorem groupStats_309_90_44 : statsWU 309 90 44 = (560475, 98831130, 32783235, 20805828870) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_310_90_44 : statsWU 310 90 44 = (562590, 99486780, 32909760, 21009080370) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)

private theorem baseStats_90_45 : tailBase 90 45 = (95220, 6006795, 4951785, 410310915) := by decide +kernel
private theorem plateStats_90_45 : tailPlate 90 45 = (2116, 126615) := by decide +kernel
theorem groupStats_309_90_45 : statsWU 309 90 45 = (560740, 98878035, 32807085, 20815681835) :=
  statsWU_of_cached (by decide) baseStats_90_45 plateStats_90_45 (by decide +kernel)
theorem groupStats_310_90_45 : statsWU 310 90 45 = (562856, 99533995, 32933700, 21019029435) :=
  statsWU_of_cached (by decide) baseStats_90_45 plateStats_90_45 (by decide +kernel)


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

private theorem baseStats_90_46 : tailBase 90 46 = (95220, 6006795, 4951785, 410310915) := by decide +kernel
private theorem plateStats_90_46 : tailPlate 90 46 = (2116, 126615) := by decide +kernel
theorem groupStats_309_90_46 : statsWU 309 90 46 = (560740, 98878035, 32807085, 20815681835) :=
  statsWU_of_cached (by decide) baseStats_90_46 plateStats_90_46 (by decide +kernel)
theorem groupStats_310_90_46 : statsWU 310 90 46 = (562856, 99533995, 32933700, 21019029435) :=
  statsWU_of_cached (by decide) baseStats_90_46 plateStats_90_46 (by decide +kernel)

def baseRank_90_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData139
def tailRank_90_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData37
theorem rank_eq_90_47 : buildWUTables 90 47 = (baseRank_90_47, tailRank_90_47) := by decide +kernel
private theorem baseStats_90_47 : tailBase 90 47 = (95220, 6006795, 4951785, 410310915) := by decide +kernel
private theorem plateStats_90_47 : tailPlate 90 47 = (2116, 126615) := by decide +kernel
theorem groupStats_309_90_47 : statsWU 309 90 47 = (560740, 98878035, 32807085, 20815681835) :=
  statsWU_of_cached (by decide) baseStats_90_47 plateStats_90_47 (by decide +kernel)
theorem groupStats_310_90_47 : statsWU 310 90 47 = (562856, 99533995, 32933700, 21019029435) :=
  statsWU_of_cached (by decide) baseStats_90_47 plateStats_90_47 (by decide +kernel)

def baseRank_90_48 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData139
def tailRank_90_48 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData37
theorem rank_eq_90_48 : buildWUTables 90 48 = (baseRank_90_48, tailRank_90_48) := by decide +kernel
private theorem baseStats_90_48 : tailBase 90 48 = (95220, 6006795, 4951785, 410310915) := by decide +kernel
private theorem plateStats_90_48 : tailPlate 90 48 = (2116, 126615) := by decide +kernel
theorem groupStats_309_90_48 : statsWU 309 90 48 = (560740, 98878035, 32807085, 20815681835) :=
  statsWU_of_cached (by decide) baseStats_90_48 plateStats_90_48 (by decide +kernel)
theorem groupStats_310_90_48 : statsWU 310 90 48 = (562856, 99533995, 32933700, 21019029435) :=
  statsWU_of_cached (by decide) baseStats_90_48 plateStats_90_48 (by decide +kernel)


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

def baseRank_90_49 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData139
def tailRank_90_49 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData37
theorem rank_eq_90_49 : buildWUTables 90 49 = (baseRank_90_49, tailRank_90_49) := by decide +kernel
private theorem baseStats_90_49 : tailBase 90 49 = (95220, 6006795, 4951785, 410310915) := by decide +kernel
private theorem plateStats_90_49 : tailPlate 90 49 = (2116, 126615) := by decide +kernel
theorem groupStats_309_90_49 : statsWU 309 90 49 = (560740, 98878035, 32807085, 20815681835) :=
  statsWU_of_cached (by decide) baseStats_90_49 plateStats_90_49 (by decide +kernel)
theorem groupStats_310_90_49 : statsWU 310 90 49 = (562856, 99533995, 32933700, 21019029435) :=
  statsWU_of_cached (by decide) baseStats_90_49 plateStats_90_49 (by decide +kernel)

private theorem baseStats_91_44 : tailBase 91 44 = (98280, 6269040, 5164350, 433009800) := by decide +kernel
private theorem plateStats_91_44 : tailPlate 91 44 = (2160, 130620) := by decide +kernel
theorem groupStats_304_91_44 : statsWU 304 91 44 = (560520, 97561440, 33117030, 20227282200) :=
  statsWU_of_cached (by decide) baseStats_91_44 plateStats_91_44 (by decide +kernel)
theorem groupStats_305_91_44 : statsWU 305 91 44 = (562680, 98220240, 33247650, 20428216200) :=
  statsWU_of_cached (by decide) baseStats_91_44 plateStats_91_44 (by decide +kernel)

private theorem baseStats_91_45 : tailBase 91 45 = (98371, 6275205, 5172585, 433443165) := by decide +kernel
private theorem plateStats_91_45 : tailPlate 91 45 = (2162, 130801) := by decide +kernel
theorem groupStats_274_91_45 : statsWU 274 91 45 = (496179, 78875165, 29239969, 14805251685) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_303_91_45 : statsWU 303 91 45 = (558877, 96994887, 33033198, 20046240203) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_304_91_45 : statsWU 304 91 45 = (561039, 97652135, 33163999, 20246043595) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_305_91_45 : statsWU 305 91 45 = (563201, 98311545, 33294800, 20447163645) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)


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

private theorem baseStats_91_46 : tailBase 91 46 = (98371, 6275205, 5172585, 433443165) := by decide +kernel
private theorem plateStats_91_46 : tailPlate 91 46 = (2162, 130801) := by decide +kernel
theorem groupStats_274_91_46 : statsWU 274 91 46 = (496179, 78875165, 29239969, 14805251685) :=
  statsWU_of_cached (by decide) baseStats_91_46 plateStats_91_46 (by decide +kernel)
theorem groupStats_303_91_46 : statsWU 303 91 46 = (558877, 96994887, 33033198, 20046240203) :=
  statsWU_of_cached (by decide) baseStats_91_46 plateStats_91_46 (by decide +kernel)
theorem groupStats_304_91_46 : statsWU 304 91 46 = (561039, 97652135, 33163999, 20246043595) :=
  statsWU_of_cached (by decide) baseStats_91_46 plateStats_91_46 (by decide +kernel)

def baseRank_91_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData140
def tailRank_91_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData38
theorem rank_eq_91_47 : buildWUTables 91 47 = (baseRank_91_47, tailRank_91_47) := by decide +kernel
private theorem baseStats_91_47 : tailBase 91 47 = (98371, 6275205, 5172585, 433443165) := by decide +kernel
private theorem plateStats_91_47 : tailPlate 91 47 = (2162, 130801) := by decide +kernel
theorem groupStats_303_91_47 : statsWU 303 91 47 = (558877, 96994887, 33033198, 20046240203) :=
  statsWU_of_cached (by decide) baseStats_91_47 plateStats_91_47 (by decide +kernel)
theorem groupStats_304_91_47 : statsWU 304 91 47 = (561039, 97652135, 33163999, 20246043595) :=
  statsWU_of_cached (by decide) baseStats_91_47 plateStats_91_47 (by decide +kernel)

def baseRank_91_48 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData140
def tailRank_91_48 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData38
theorem rank_eq_91_48 : buildWUTables 91 48 = (baseRank_91_48, tailRank_91_48) := by decide +kernel
private theorem baseStats_91_48 : tailBase 91 48 = (98371, 6275205, 5172585, 433443165) := by decide +kernel
private theorem plateStats_91_48 : tailPlate 91 48 = (2162, 130801) := by decide +kernel
theorem groupStats_303_91_48 : statsWU 303 91 48 = (558877, 96994887, 33033198, 20046240203) :=
  statsWU_of_cached (by decide) baseStats_91_48 plateStats_91_48 (by decide +kernel)
theorem groupStats_304_91_48 : statsWU 304 91 48 = (561039, 97652135, 33163999, 20246043595) :=
  statsWU_of_cached (by decide) baseStats_91_48 plateStats_91_48 (by decide +kernel)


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

def baseRank_91_49 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData140
def tailRank_91_49 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData38
theorem rank_eq_91_49 : buildWUTables 91 49 = (baseRank_91_49, tailRank_91_49) := by decide +kernel
private theorem baseStats_91_49 : tailBase 91 49 = (98371, 6275205, 5172585, 433443165) := by decide +kernel
private theorem plateStats_91_49 : tailPlate 91 49 = (2162, 130801) := by decide +kernel
theorem groupStats_303_91_49 : statsWU 303 91 49 = (558877, 96994887, 33033198, 20046240203) :=
  statsWU_of_cached (by decide) baseStats_91_49 plateStats_91_49 (by decide +kernel)
theorem groupStats_304_91_49 : statsWU 304 91 49 = (561039, 97652135, 33163999, 20246043595) :=
  statsWU_of_cached (by decide) baseStats_91_49 plateStats_91_49 (by decide +kernel)

private theorem baseStats_92_44 : tailBase 92 44 = (101430, 6541500, 5386050, 456824550) := by decide +kernel
private theorem plateStats_92_44 : tailPlate 92 44 = (2205, 134760) := by decide +kernel
theorem groupStats_296_92_44 : statsWU 296 92 44 = (553455, 94234350, 33011850, 19052229000) :=
  statsWU_of_cached (by decide) baseStats_92_44 plateStats_92_44 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularHigh7040

end BundlePiece7
