import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle000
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

private theorem baseStats_66_29 : tailBase 66 29 = (37620, 1732135, 1416125, 86505575) := by decide +kernel
private theorem plateStats_66_29 : tailPlate 66 29 = (1140, 49655) := by decide +kernel
theorem groupStats_176_66_29 : statsWU 176 66 29 = (164160, 17043475, 6927830, 2069092115) :=
  statsWU_of_cached (by decide) baseStats_66_29 plateStats_66_29 (by decide +kernel)
theorem groupStats_178_66_29 : statsWU 178 66 29 = (166440, 17448175, 7027140, 2140926935) :=
  statsWU_of_cached (by decide) baseStats_66_29 plateStats_66_29 (by decide +kernel)

private theorem baseStats_66_30 : tailBase 66 30 = (37851, 1743440, 1430650, 87080240) := by decide +kernel
private theorem plateStats_66_30 : tailPlate 66 30 = (1147, 50096) := by decide +kernel
theorem groupStats_176_66_30 : statsWU 176 66 30 = (165168, 17148797, 6991306, 2081840557) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_177_66_30 : statsWU 177 66 30 = (166315, 17351816, 7041402, 2117774920) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_203_66_30 : statsWU 203 66 30 = (196137, 23032907, 8343898, 3201700243) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_205_66_30 : statsWU 205 66 30 = (198431, 23502030, 8444090, 3297636470) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_211_66_30 : statsWU 211 66 30 = (205313, 24936927, 8744666, 3596832567) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)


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

private theorem baseStats_66_31 : tailBase 66 31 = (38016, 1751520, 1441200, 87491040) := by decide +kernel
private theorem plateStats_66_31 : tailPlate 66 31 = (1152, 50416) := by decide +kernel
theorem groupStats_204_66_31 : statsWU 204 66 31 = (198144, 23368800, 8449024, 3263629920) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_205_66_31 : statsWU 205 66 31 = (199296, 23604960, 8499440, 3312042720) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_210_66_31 : statsWU 210 66 31 = (205056, 24803040, 8751520, 3561254880) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)
theorem groupStats_211_66_31 : statsWU 211 66 31 = (206208, 25046112, 8801936, 3612543072) :=
  statsWU_of_cached (by decide) baseStats_66_31 plateStats_66_31 (by decide +kernel)

private theorem baseStats_66_32 : tailBase 66 32 = (38115, 1756370, 1447633, 87737650) := by decide +kernel
private theorem plateStats_66_32 : tailPlate 66 32 = (1155, 50611) := by decide +kernel
theorem groupStats_203_66_32 : statsWU 203 66 32 = (197505, 23194325, 8431951, 3224081245) :=
  statsWU_of_cached (by decide) baseStats_66_32 plateStats_66_32 (by decide +kernel)
theorem groupStats_204_66_32 : statsWU 204 66 32 = (198660, 23429945, 8482562, 3272147725) :=
  statsWU_of_cached (by decide) baseStats_66_32 plateStats_66_32 (by decide +kernel)
theorem groupStats_205_66_32 : statsWU 205 66 32 = (199815, 23666720, 8533173, 3320686600) :=
  statsWU_of_cached (by decide) baseStats_66_32 plateStats_66_32 (by decide +kernel)
theorem groupStats_209_66_32 : statsWU 209 66 32 = (204435, 24625370, 8735617, 3519612250) :=
  statsWU_of_cached (by decide) baseStats_66_32 plateStats_66_32 (by decide +kernel)
theorem groupStats_210_66_32 : statsWU 210 66 32 = (205590, 24867920, 8786228, 3570547750) :=
  statsWU_of_cached (by decide) baseStats_66_32 plateStats_66_32 (by decide +kernel)
theorem groupStats_211_66_32 : statsWU 211 66 32 = (206745, 25111625, 8836839, 3621969505) :=
  statsWU_of_cached (by decide) baseStats_66_32 plateStats_66_32 (by decide +kernel)

private theorem baseStats_66_33 : tailBase 66 33 = (38148, 1757987, 1449811, 87819875) := by decide +kernel
private theorem plateStats_66_33 : tailPlate 66 33 = (1156, 50677) := by decide +kernel
theorem groupStats_204_66_33 : statsWU 204 66 33 = (198832, 23450327, 8493914, 3274987015) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_205_66_33 : statsWU 205 66 33 = (199988, 23687307, 8544591, 3323567915) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_209_66_33 : statsWU 209 66 33 = (204612, 24646787, 8747299, 3522665795) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_210_66_33 : statsWU 210 66 33 = (205768, 24889547, 8797976, 3573645395) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)
theorem groupStats_211_66_33 : statsWU 211 66 33 = (206924, 25133463, 8848653, 3625111671) :=
  statsWU_of_cached (by decide) baseStats_66_33 plateStats_66_33 (by decide +kernel)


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

def baseRank_66_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData113
def tailRank_66_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData11
theorem rank_eq_66_34 : buildWUTables 66 34 = (baseRank_66_34, tailRank_66_34) := by decide +kernel
private theorem baseStats_66_34 : tailBase 66 34 = (38148, 1757987, 1449811, 87819875) := by decide +kernel
private theorem plateStats_66_34 : tailPlate 66 34 = (1156, 50677) := by decide +kernel
theorem groupStats_242_66_34 : statsWU 242 66 34 = (242760, 33268235, 10419640, 5474571795) :=
  statsWU_of_cached (by decide) baseStats_66_34 plateStats_66_34 (by decide +kernel)

def baseRank_66_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData113
def tailRank_66_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData11
theorem rank_eq_66_35 : buildWUTables 66 35 = (baseRank_66_35, tailRank_66_35) := by decide +kernel
private theorem baseStats_66_35 : tailBase 66 35 = (38148, 1757987, 1449811, 87819875) := by decide +kernel
private theorem plateStats_66_35 : tailPlate 66 35 = (1156, 50677) := by decide +kernel
theorem groupStats_242_66_35 : statsWU 242 66 35 = (242760, 33268235, 10419640, 5474571795) :=
  statsWU_of_cached (by decide) baseStats_66_35 plateStats_66_35 (by decide +kernel)

def baseRank_66_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData113
def tailRank_66_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData11
theorem rank_eq_66_36 : buildWUTables 66 36 = (baseRank_66_36, tailRank_66_36) := by decide +kernel
private theorem baseStats_66_36 : tailBase 66 36 = (38148, 1757987, 1449811, 87819875) := by decide +kernel
private theorem plateStats_66_36 : tailPlate 66 36 = (1156, 50677) := by decide +kernel
theorem groupStats_242_66_36 : statsWU 242 66 36 = (242760, 33268235, 10419640, 5474571795) :=
  statsWU_of_cached (by decide) baseStats_66_36 plateStats_66_36 (by decide +kernel)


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

def baseRank_66_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData113
def tailRank_66_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData11
theorem rank_eq_66_37 : buildWUTables 66 37 = (baseRank_66_37, tailRank_66_37) := by decide +kernel
private theorem baseStats_66_37 : tailBase 66 37 = (38148, 1757987, 1449811, 87819875) := by decide +kernel
private theorem plateStats_66_37 : tailPlate 66 37 = (1156, 50677) := by decide +kernel
theorem groupStats_242_66_37 : statsWU 242 66 37 = (242760, 33268235, 10419640, 5474571795) :=
  statsWU_of_cached (by decide) baseStats_66_37 plateStats_66_37 (by decide +kernel)

private theorem baseStats_67_30 : tailBase 67 30 = (39463, 1845337, 1511901, 93576197) := by decide +kernel
private theorem plateStats_67_30 : tailPlate 67 30 = (1178, 52173) := by decide +kernel
theorem groupStats_185_67_30 : statsWU 185 67 30 = (179645, 19508269, 7720488, 2484520389) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_189_67_30 : statsWU 189 67 30 = (184357, 20391769, 7929180, 2650182529) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_201_67_30 : statsWU 201 67 30 = (198493, 23155357, 8555256, 3190632437) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_202_67_30 : statsWU 202 67 30 = (199671, 23393313, 8607429, 3238699549) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_203_67_30 : statsWU 203 67 30 = (200849, 23632447, 8659602, 3287243751) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_204_67_30 : statsWU 204 67 30 = (202027, 23872759, 8711775, 3336267399) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_205_67_30 : statsWU 205 67 30 = (203205, 24114249, 8763948, 3385772849) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_206_67_30 : statsWU 206 67 30 = (204383, 24356917, 8816121, 3435762457) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_207_67_30 : statsWU 207 67 30 = (205561, 24600763, 8868294, 3486238579) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_208_67_30 : statsWU 208 67 30 = (206739, 24845787, 8920467, 3537203571) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_209_67_30 : statsWU 209 67 30 = (207917, 25091989, 8972640, 3588659789) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_210_67_30 : statsWU 210 67 30 = (209095, 25339369, 9024813, 3640609589) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)
theorem groupStats_251_67_30 : statsWU 251 67 30 = (257393, 36496207, 11163906, 6224600887) :=
  statsWU_of_cached (by decide) baseStats_67_30 plateStats_67_30 (by decide +kernel)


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

private theorem baseStats_67_31 : tailBase 67 31 = (39664, 1855328, 1524848, 94091888) := by decide +kernel
private theorem plateStats_67_31 : tailPlate 67 31 = (1184, 52560) := by decide +kernel
theorem groupStats_200_67_31 : statsWU 200 67 31 = (198320, 23035904, 8567888, 3159087824) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_201_67_31 : statsWU 201 67 31 = (199504, 23273888, 8620448, 3206922608) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_202_67_31 : statsWU 202 67 31 = (200688, 23513056, 8673008, 3255234544) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_203_67_31 : statsWU 203 67 31 = (201872, 23753408, 8725568, 3304026000) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_204_67_31 : statsWU 204 67 31 = (203056, 23994944, 8778128, 3353299344) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_205_67_31 : statsWU 205 67 31 = (204240, 24237664, 8830688, 3403056944) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_206_67_31 : statsWU 206 67 31 = (205424, 24481568, 8883248, 3453301168) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_207_67_31 : statsWU 207 67 31 = (206608, 24726656, 8935808, 3504034384) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_208_67_31 : statsWU 208 67 31 = (207792, 24972928, 8988368, 3555258960) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_209_67_31 : statsWU 209 67 31 = (208976, 25220384, 9040928, 3606977264) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_210_67_31 : statsWU 210 67 31 = (210160, 25469024, 9093488, 3659191664) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_250_67_31 : statsWU 250 67 31 = (257520, 36385504, 11195888, 6181751024) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_251_67_31 : statsWU 251 67 31 = (258704, 36682688, 11248448, 6256344208) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)

private theorem baseStats_67_32 : tailBase 67 32 = (39798, 1861992, 1533620, 94435902) := by decide +kernel
private theorem plateStats_67_32 : tailPlate 67 32 = (1188, 52822) := by decide +kernel
theorem groupStats_199_67_32 : statsWU 199 67 32 = (197802, 22876524, 8558946, 3122266554) :=
  statsWU_of_cached (by decide) baseStats_67_32 plateStats_67_32 (by decide +kernel)
theorem groupStats_200_67_32 : statsWU 200 67 32 = (198990, 23114124, 8611768, 3169786554) :=
  statsWU_of_cached (by decide) baseStats_67_32 plateStats_67_32 (by decide +kernel)
theorem groupStats_201_67_32 : statsWU 201 67 32 = (200178, 23352912, 8664590, 3217782942) :=
  statsWU_of_cached (by decide) baseStats_67_32 plateStats_67_32 (by decide +kernel)
theorem groupStats_202_67_32 : statsWU 202 67 32 = (201366, 23592888, 8717412, 3266258094) :=
  statsWU_of_cached (by decide) baseStats_67_32 plateStats_67_32 (by decide +kernel)
theorem groupStats_203_67_32 : statsWU 203 67 32 = (202554, 23834052, 8770234, 3315214386) :=
  statsWU_of_cached (by decide) baseStats_67_32 plateStats_67_32 (by decide +kernel)
theorem groupStats_204_67_32 : statsWU 204 67 32 = (203742, 24076404, 8823056, 3364654194) :=
  statsWU_of_cached (by decide) baseStats_67_32 plateStats_67_32 (by decide +kernel)
theorem groupStats_205_67_32 : statsWU 205 67 32 = (204930, 24319944, 8875878, 3414579894) :=
  statsWU_of_cached (by decide) baseStats_67_32 plateStats_67_32 (by decide +kernel)
theorem groupStats_206_67_32 : statsWU 206 67 32 = (206118, 24564672, 8928700, 3464993862) :=
  statsWU_of_cached (by decide) baseStats_67_32 plateStats_67_32 (by decide +kernel)
theorem groupStats_207_67_32 : statsWU 207 67 32 = (207306, 24810588, 8981522, 3515898474) :=
  statsWU_of_cached (by decide) baseStats_67_32 plateStats_67_32 (by decide +kernel)
theorem groupStats_208_67_32 : statsWU 208 67 32 = (208494, 25057692, 9034344, 3567296106) :=
  statsWU_of_cached (by decide) baseStats_67_32 plateStats_67_32 (by decide +kernel)
theorem groupStats_209_67_32 : statsWU 209 67 32 = (209682, 25305984, 9087166, 3619189134) :=
  statsWU_of_cached (by decide) baseStats_67_32 plateStats_67_32 (by decide +kernel)
theorem groupStats_210_67_32 : statsWU 210 67 32 = (210870, 25555464, 9139988, 3671579934) :=
  statsWU_of_cached (by decide) baseStats_67_32 plateStats_67_32 (by decide +kernel)
theorem groupStats_250_67_32 : statsWU 250 67 32 = (258390, 36508824, 11252868, 6202661454) :=
  statsWU_of_cached (by decide) baseStats_67_32 plateStats_67_32 (by decide +kernel)
theorem groupStats_251_67_32 : statsWU 251 67 32 = (259578, 36807012, 11305690, 6277506642) :=
  statsWU_of_cached (by decide) baseStats_67_32 plateStats_67_32 (by decide +kernel)

private theorem baseStats_67_33 : tailBase 67 33 = (39865, 1865325, 1538075, 94607975) := by decide +kernel
private theorem plateStats_67_33 : tailPlate 67 33 = (1190, 52955) := by decide +kernel
theorem groupStats_198_67_33 : statsWU 198 67 33 = (196945, 22678425, 8528135, 3080410795) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_199_67_33 : statsWU 199 67 33 = (198135, 22915235, 8581090, 3127535985) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_200_67_33 : statsWU 200 67 33 = (199325, 23153235, 8634045, 3175135985) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_201_67_33 : statsWU 201 67 33 = (200515, 23392425, 8687000, 3223213175) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_202_67_33 : statsWU 202 67 33 = (201705, 23632805, 8739955, 3271769935) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_203_67_33 : statsWU 203 67 33 = (202895, 23874375, 8792910, 3320808645) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_204_67_33 : statsWU 204 67 33 = (204085, 24117135, 8845865, 3370331685) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_205_67_33 : statsWU 205 67 33 = (205275, 24361085, 8898820, 3420341435) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_206_67_33 : statsWU 206 67 33 = (206465, 24606225, 8951775, 3470840275) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_207_67_33 : statsWU 207 67 33 = (207655, 24852555, 9004730, 3521830585) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_208_67_33 : statsWU 208 67 33 = (208845, 25100075, 9057685, 3573314745) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_209_67_33 : statsWU 209 67 33 = (210035, 25348785, 9110640, 3625295135) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_210_67_33 : statsWU 210 67 33 = (211225, 25598685, 9163595, 3677774135) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_250_67_33 : statsWU 250 67 33 = (258825, 36570485, 11281795, 6213116735) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_251_67_33 : statsWU 251 67 33 = (260015, 36869175, 11334750, 6288087925) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)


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

def baseRank_67_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData114
def tailRank_67_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData12
theorem rank_eq_67_34 : buildWUTables 67 34 = (baseRank_67_34, tailRank_67_34) := by decide +kernel
private theorem baseStats_67_34 : tailBase 67 34 = (39865, 1865325, 1538075, 94607975) := by decide +kernel
private theorem plateStats_67_34 : tailPlate 67 34 = (1190, 52955) := by decide +kernel
theorem groupStats_250_67_34 : statsWU 250 67 34 = (258825, 36570485, 11281795, 6213116735) :=
  statsWU_of_cached (by decide) baseStats_67_34 plateStats_67_34 (by decide +kernel)
theorem groupStats_251_67_34 : statsWU 251 67 34 = (260015, 36869175, 11334750, 6288087925) :=
  statsWU_of_cached (by decide) baseStats_67_34 plateStats_67_34 (by decide +kernel)

def baseRank_67_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData114
def tailRank_67_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData12
theorem rank_eq_67_35 : buildWUTables 67 35 = (baseRank_67_35, tailRank_67_35) := by decide +kernel
private theorem baseStats_67_35 : tailBase 67 35 = (39865, 1865325, 1538075, 94607975) := by decide +kernel
private theorem plateStats_67_35 : tailPlate 67 35 = (1190, 52955) := by decide +kernel
theorem groupStats_250_67_35 : statsWU 250 67 35 = (258825, 36570485, 11281795, 6213116735) :=
  statsWU_of_cached (by decide) baseStats_67_35 plateStats_67_35 (by decide +kernel)
theorem groupStats_251_67_35 : statsWU 251 67 35 = (260015, 36869175, 11334750, 6288087925) :=
  statsWU_of_cached (by decide) baseStats_67_35 plateStats_67_35 (by decide +kernel)

def baseRank_67_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData114
def tailRank_67_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData12
theorem rank_eq_67_37 : buildWUTables 67 37 = (baseRank_67_37, tailRank_67_37) := by decide +kernel
private theorem baseStats_67_37 : tailBase 67 37 = (39865, 1865325, 1538075, 94607975) := by decide +kernel
private theorem plateStats_67_37 : tailPlate 67 37 = (1190, 52955) := by decide +kernel
theorem groupStats_236_67_37 : statsWU 236 67 37 = (242165, 32513775, 10540425, 5225037125) :=
  statsWU_of_cached (by decide) baseStats_67_37 plateStats_67_37 (by decide +kernel)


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

private theorem baseStats_68_31 : tailBase 68 31 = (41344, 1962928, 1611136, 101045648) := by decide +kernel
private theorem plateStats_68_31 : tailPlate 68 31 = (1216, 54736) := by decide +kernel
theorem groupStats_198_68_31 : statsWU 198 68 31 = (200640, 23149296, 8781552, 3146625872) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_199_68_31 : statsWU 199 68 31 = (201856, 23391280, 8836288, 3194780688) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_204_68_31 : statsWU 204 68 31 = (207936, 24619440, 9109968, 3442881168) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_205_68_31 : statsWU 205 68 31 = (209152, 24868720, 9164704, 3493983568) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_206_68_31 : statsWU 206 68 31 = (210368, 25119216, 9219440, 3545585744) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_207_68_31 : statsWU 207 68 31 = (211584, 25370928, 9274176, 3597690128) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_208_68_31 : statsWU 208 68 31 = (212800, 25623856, 9328912, 3650299152) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_246_68_31 : statsWU 246 68 31 = (259008, 36136176, 11408880, 6047408464) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem groupStats_247_68_31 : statsWU 247 68 31 = (260224, 36436528, 11463616, 6121595408) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)

private theorem baseStats_68_32 : tailBase 68 32 = (41514, 1971508, 1622346, 101495218) := by decide +kernel
private theorem plateStats_68_32 : tailPlate 68 32 = (1221, 55066) := by decide +kernel
theorem groupStats_198_68_32 : statsWU 198 68 32 = (201465, 23244991, 8835992, 3159598387) :=
  statsWU_of_cached (by decide) baseStats_68_32 plateStats_68_32 (by decide +kernel)
theorem groupStats_207_68_32 : statsWU 207 68 32 = (212454, 25475758, 9331586, 3612517348) :=
  statsWU_of_cached (by decide) baseStats_68_32 plateStats_68_32 (by decide +kernel)
theorem groupStats_208_68_32 : statsWU 208 68 32 = (213675, 25729726, 9386652, 3665342692) :=
  statsWU_of_cached (by decide) baseStats_68_32 plateStats_68_32 (by decide +kernel)
theorem groupStats_246_68_32 : statsWU 246 68 32 = (260073, 36285271, 11479160, 6072308539) :=
  statsWU_of_cached (by decide) baseStats_68_32 plateStats_68_32 (by decide +kernel)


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

private theorem baseStats_68_33 : tailBase 68 33 = (41616, 1976658, 1629178, 101765094) := by decide +kernel
private theorem plateStats_68_33 : tailPlate 68 33 = (1224, 55267) := by decide +kernel
theorem groupStats_198_68_33 : statsWU 198 68 33 = (201960, 23302410, 8869155, 3167382030) :=
  statsWU_of_cached (by decide) baseStats_68_33 plateStats_68_33 (by decide +kernel)
theorem groupStats_207_68_33 : statsWU 207 68 33 = (212976, 25538658, 9366558, 3621413814) :=
  statsWU_of_cached (by decide) baseStats_68_33 plateStats_68_33 (by decide +kernel)
theorem groupStats_208_68_33 : statsWU 208 68 33 = (214200, 25793250, 9421825, 3674368950) :=
  statsWU_of_cached (by decide) baseStats_68_33 plateStats_68_33 (by decide +kernel)
theorem groupStats_209_68_33 : statsWU 209 68 33 = (215424, 26049066, 9477092, 3727834494) :=
  statsWU_of_cached (by decide) baseStats_68_33 plateStats_68_33 (by decide +kernel)
theorem groupStats_245_68_33 : statsWU 245 68 33 = (259488, 36073626, 11466704, 6013177134) :=
  statsWU_of_cached (by decide) baseStats_68_33 plateStats_68_33 (by decide +kernel)
theorem groupStats_246_68_33 : statsWU 246 68 33 = (260712, 36374730, 11521971, 6087248718) :=
  statsWU_of_cached (by decide) baseStats_68_33 plateStats_68_33 (by decide +kernel)

def baseRank_68_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData115
def tailRank_68_34 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData13
theorem rank_eq_68_34 : buildWUTables 68 34 = (baseRank_68_34, tailRank_68_34) := by decide +kernel
private theorem baseStats_68_34 : tailBase 68 34 = (41650, 1978375, 1631490, 101855075) := by decide +kernel
private theorem plateStats_68_34 : tailPlate 68 34 = (1225, 55335) := by decide +kernel
theorem groupStats_245_68_34 : statsWU 245 68 34 = (259700, 36103200, 11481120, 6018096700) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)
theorem groupStats_246_68_34 : statsWU 246 68 34 = (260925, 36404550, 11536455, 6092228800) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)

def baseRank_68_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData115
def tailRank_68_35 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData13
theorem rank_eq_68_35 : buildWUTables 68 35 = (baseRank_68_35, tailRank_68_35) := by decide +kernel
private theorem baseStats_68_35 : tailBase 68 35 = (41650, 1978375, 1631490, 101855075) := by decide +kernel
private theorem plateStats_68_35 : tailPlate 68 35 = (1225, 55335) := by decide +kernel
theorem groupStats_245_68_35 : statsWU 245 68 35 = (259700, 36103200, 11481120, 6018096700) :=
  statsWU_of_cached (by decide) baseStats_68_35 plateStats_68_35 (by decide +kernel)
theorem groupStats_246_68_35 : statsWU 246 68 35 = (260925, 36404550, 11536455, 6092228800) :=
  statsWU_of_cached (by decide) baseStats_68_35 plateStats_68_35 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularTail7040

end BundlePiece7
