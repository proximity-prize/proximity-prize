import ProximityPrize.SubmissionLower.MiddleClosingRegularCache7045Bundle003
import ProximityPrize.SubmissionLower.MiddleClosingRegularCache7045Bundle004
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

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q0 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_105_52 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData548
def tailRank_105_52 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData273
theorem rank_eq_105_52 : buildWUTables 105 52 = (baseRank_105_52, tailRank_105_52) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_105_52
theorem groupStats_276_105_52 : statsWU 276 105 52 = (642519, 104851278, 43504308, 19961480736) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_105_52
theorem groupStats_277_105_52 : statsWU 277 105 52 = (645381, 105644052, 43704171, 20181079134) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_105_52

def baseRank_105_53 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData548
def tailRank_105_53 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData273
theorem rank_eq_105_53 : buildWUTables 105 53 = (baseRank_105_53, tailRank_105_53) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_105_53
theorem groupStats_276_105_53 : statsWU 276 105 53 = (642519, 104851278, 43504308, 19961480736) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_105_53
theorem groupStats_277_105_53 : statsWU 277 105 53 = (645381, 105644052, 43704171, 20181079134) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_105_53

def baseRank_106_48 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData549
def tailRank_106_48 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData241
theorem rank_eq_106_48 : buildWUTables 106 48 = (baseRank_106_48, tailRank_106_48) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_106_48
private theorem baseStats_106_48 : tailBase 106 48 = (153223, 11396322, 9342781, 917747950) := by decide +kernel
private theorem plateStats_106_48 : tailPlate 106 48 = (2891, 203007) := by decide +kernel
theorem groupStats_339_106_48 : statsWU 339 106 48 = (829717, 161916237, 56846419, 37495214785) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_339_106_48
theorem groupStats_340_106_48 : statsWU 340 106 48 = (832608, 162899177, 57049426, 37829414385) :=
  statsWU_of_cached (by decide) baseStats_106_48 plateStats_106_48 (by decide +kernel)

def baseRank_106_49 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData550
def tailRank_106_49 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData249
theorem rank_eq_106_49 : buildWUTables 106 49 = (baseRank_106_49, tailRank_106_49) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_106_49
private theorem baseStats_106_49 : tailBase 106 49 = (153700, 11433975, 9391375, 920833375) := by decide +kernel
private theorem plateStats_106_49 : tailPlate 106 49 = (2900, 203925) := by decide +kernel
theorem groupStats_338_106_49 : statsWU 338 106 49 = (829400, 161439375, 56905900, 37278898975) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_338_106_49
theorem groupStats_339_106_49 : statsWU 339 106 49 = (832300, 162422475, 57109825, 37612169875) :=
  statsWU_of_cached (by decide) baseStats_106_49 plateStats_106_49 (by decide +kernel)
theorem groupStats_377_106_49 : statsWU 377 106 49 = (942500, 201929175, 64858975, 51788573375) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_377_106_49
theorem groupStats_378_106_49 : statsWU 378 106 49 = (945400, 203025375, 65062900, 52202936975) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_378_106_49

def baseRank_106_50 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData551
def tailRank_106_50 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData257
theorem rank_eq_106_50 : buildWUTables 106 50 = (baseRank_106_50, tailRank_106_50) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_106_50
private theorem baseStats_106_50 : tailBase 106 50 = (154071, 11463270, 9429560, 923234130) := by decide +kernel
private theorem plateStats_106_50 : tailPlate 106 50 = (2907, 204646) := by decide +kernel
theorem groupStats_292_106_50 : statsWU 292 106 50 = (697680, 119641461, 47698362, 24034770765) :=
  statsWU_of_cached (by decide) baseStats_106_50 plateStats_106_50 (by decide +kernel)
theorem groupStats_338_106_50 : statsWU 338 106 50 = (831402, 161830752, 57112078, 37369060578) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_338_106_50
theorem groupStats_376_106_50 : statsWU 376 106 50 = (941868, 201322347, 64888626, 51500589327) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_376_106_50
theorem groupStats_377_106_50 : statsWU 377 106 50 = (944775, 202418286, 65093272, 51913758330) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_377_106_50


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q1 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_106_51 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData552
def tailRank_106_51 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData266
theorem rank_eq_106_51 : buildWUTables 106 51 = (baseRank_106_51, tailRank_106_51) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_106_51
private theorem baseStats_106_51 : tailBase 106 51 = (154336, 11484200, 9457110, 924949480) := by decide +kernel
private theorem plateStats_106_51 : tailPlate 106 51 = (2912, 205166) := by decide +kernel
theorem groupStats_292_106_51 : statsWU 292 106 51 = (698880, 119848456, 47823152, 24076237640) :=
  statsWU_of_cached (by decide) baseStats_106_51 plateStats_106_51 (by decide +kernel)
theorem groupStats_376_106_51 : statsWU 376 106 51 = (943488, 201669832, 65057096, 51589297032) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_376_106_51

def baseRank_106_52 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData553
def tailRank_106_52 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData274
theorem rank_eq_106_52 : buildWUTables 106 52 = (baseRank_106_52, tailRank_106_52) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_106_52
private theorem baseStats_106_52 : tailBase 106 52 = (154495, 11496760, 9473803, 925978900) := by decide +kernel
private theorem plateStats_106_52 : tailPlate 106 52 = (2915, 205481) := by decide +kernel
theorem groupStats_291_106_52 : statsWU 291 106 52 = (696685, 119121475, 47693269, 23852573415) :=
  statsWU_of_cached (by decide) baseStats_106_52 plateStats_106_52 (by decide +kernel)
theorem groupStats_292_106_52 : statsWU 292 106 52 = (699600, 119972655, 47898750, 24101117975) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_106_52
theorem groupStats_376_106_52 : statsWU 376 106 52 = (944460, 201878325, 65159154, 51642521865) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_376_106_52

def baseRank_106_53 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData554
def tailRank_106_53 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData280
theorem rank_eq_106_53 : buildWUTables 106 53 = (baseRank_106_53, tailRank_106_53) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_106_53
private theorem baseStats_106_53 : tailBase 106 53 = (154548, 11500947, 9479421, 926322075) := by decide +kernel
private theorem plateStats_106_53 : tailPlate 106 53 = (2916, 205587) := by decide +kernel
theorem groupStats_291_106_53 : statsWU 291 106 53 = (696924, 119162583, 47718603, 23860781631) :=
  statsWU_of_cached (by decide) baseStats_106_53 plateStats_106_53 (by decide +kernel)
theorem groupStats_292_106_53 : statsWU 292 106 53 = (699840, 120014055, 47924190, 24109411455) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_106_53

def baseRank_106_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData554
def tailRank_106_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData280
theorem rank_eq_106_54 : buildWUTables 106 54 = (baseRank_106_54, tailRank_106_54) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_106_54
private theorem baseStats_106_54 : tailBase 106 54 = (154548, 11500947, 9479421, 926322075) := by decide +kernel
private theorem plateStats_106_54 : tailPlate 106 54 = (2916, 205587) := by decide +kernel
theorem groupStats_291_106_54 : statsWU 291 106 54 = (696924, 119162583, 47718603, 23860781631) :=
  statsWU_of_cached (by decide) baseStats_106_54 plateStats_106_54 (by decide +kernel)
theorem groupStats_292_106_54 : statsWU 292 106 54 = (699840, 120014055, 47924190, 24109411455) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_106_54

def baseRank_107_48 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData555
def tailRank_107_48 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData242
theorem rank_eq_107_48 : buildWUTables 107 48 = (baseRank_107_48, tailRank_107_48) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_107_48
private theorem baseStats_107_48 : tailBase 107 48 = (157290, 11809000, 9671620, 959981050) := by decide +kernel
private theorem plateStats_107_48 : tailPlate 107 48 = (2940, 208250) := by decide +kernel
theorem groupStats_289_107_48 : statsWU 289 107 48 = (695310, 118336960, 47781370, 23553951610) :=
  statsWU_of_cached (by decide) baseStats_107_48 plateStats_107_48 (by decide +kernel)
theorem groupStats_290_107_48 : statsWU 290 107 48 = (698250, 119189560, 47989620, 23801205610) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_107_48
theorem groupStats_291_107_48 : statsWU 291 107 48 = (701190, 120045100, 48197870, 24050167750) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_107_48
theorem groupStats_292_107_48 : statsWU 292 107 48 = (704130, 120903580, 48406120, 24300843910) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_107_48
theorem groupStats_293_107_48 : statsWU 293 107 48 = (707070, 121765000, 48614370, 24553239970) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_293_107_48
theorem groupStats_294_107_48 : statsWU 294 107 48 = (710010, 122629360, 48822620, 24807361810) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_294_107_48
theorem groupStats_295_107_48 : statsWU 295 107 48 = (712950, 123496660, 49030870, 25063215310) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_295_107_48


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q2 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_107_49 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData556
def tailRank_107_49 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData250
theorem rank_eq_107_49 : buildWUTables 107 49 = (baseRank_107_49, tailRank_107_49) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_107_49
private theorem baseStats_107_49 : tailBase 107 49 = (157825, 11851625, 9726375, 963506875) := by decide +kernel
private theorem plateStats_107_49 : tailPlate 107 49 = (2950, 209275) := by decide +kernel
theorem groupStats_288_107_49 : statsWU 288 107 49 = (694725, 117889375, 47814425, 23387940725) :=
  statsWU_of_cached (by decide) baseStats_107_49 plateStats_107_49 (by decide +kernel)
theorem groupStats_289_107_49 : statsWU 289 107 49 = (697675, 118741925, 48023700, 23634327675) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_107_49
theorem groupStats_290_107_49 : statsWU 290 107 49 = (700625, 119597425, 48232975, 23882422675) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_107_49
theorem groupStats_291_107_49 : statsWU 291 107 49 = (703575, 120455875, 48442250, 24132231625) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_107_49
theorem groupStats_292_107_49 : statsWU 292 107 49 = (706525, 121317275, 48651525, 24383760425) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_107_49
theorem groupStats_293_107_49 : statsWU 293 107 49 = (709475, 122181625, 48860800, 24637014975) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_293_107_49
theorem groupStats_294_107_49 : statsWU 294 107 49 = (712425, 123048925, 49070075, 24892001175) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_294_107_49

def baseRank_107_50 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData557
def tailRank_107_50 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData258
theorem rank_eq_107_50 : buildWUTables 107 50 = (baseRank_107_50, tailRank_107_50) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_107_50
theorem groupStats_288_107_50 : statsWU 288 107 50 = (696609, 118211047, 48009377, 23451574681) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_107_50
theorem groupStats_289_107_50 : statsWU 289 107 50 = (699567, 119065909, 48219480, 23698629799) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_107_50
theorem groupStats_290_107_50 : statsWU 290 107 50 = (702525, 119923729, 48429583, 23947397599) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_107_50
theorem groupStats_291_107_50 : statsWU 291 107 50 = (705483, 120784507, 48639686, 24197883997) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_107_50
theorem groupStats_292_107_50 : statsWU 292 107 50 = (708441, 121648243, 48849789, 24450094909) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_107_50
theorem groupStats_293_107_50 : statsWU 293 107 50 = (711399, 122514937, 49059892, 24704036251) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_293_107_50
theorem groupStats_294_107_50 : statsWU 294 107 50 = (714357, 123384589, 49269995, 24959713939) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_294_107_50

def baseRank_107_51 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData558
def tailRank_107_51 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData267
theorem rank_eq_107_51 : buildWUTables 107 51 = (baseRank_107_51, tailRank_107_51) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_107_51
theorem groupStats_288_107_51 : statsWU 288 107 51 = (698022, 118452308, 48157018, 23499300890) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_107_51
theorem groupStats_289_107_51 : statsWU 289 107 51 = (700986, 119308904, 48367748, 23746857134) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_107_51
theorem groupStats_290_107_51 : statsWU 290 107 51 = (703950, 120168464, 48578478, 23996129534) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_107_51
theorem groupStats_291_107_51 : statsWU 291 107 51 = (706914, 121030988, 48789208, 24247124018) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_107_51
theorem groupStats_292_107_51 : statsWU 292 107 51 = (709878, 121896476, 48999938, 24499846514) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_107_51
theorem groupStats_293_107_51 : statsWU 293 107 51 = (712842, 122764928, 49210668, 24754302950) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_293_107_51
theorem groupStats_294_107_51 : statsWU 294 107 51 = (715806, 123636344, 49421398, 25010499254) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_294_107_51

def baseRank_107_52 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData559
def tailRank_107_52 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData275
theorem rank_eq_107_52 : buildWUTables 107 52 = (baseRank_107_52, tailRank_107_52) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_107_52
private theorem baseStats_107_52 : tailBase 107 52 = (158788, 11928392, 9826730, 969857812) := by decide +kernel
private theorem plateStats_107_52 : tailPlate 107 52 = (2968, 211152) := by decide +kernel
theorem groupStats_288_107_52 : statsWU 288 107 52 = (698964, 118613152, 48256394, 23531118716) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_107_52
theorem groupStats_289_107_52 : statsWU 289 107 52 = (701932, 119470904, 48467546, 23779009044) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_107_52
theorem groupStats_290_107_52 : statsWU 290 107 52 = (704900, 120331624, 48678698, 24028617844) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_107_52
theorem groupStats_291_107_52 : statsWU 291 107 52 = (707868, 121195312, 48889850, 24279951052) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_107_52
theorem groupStats_292_107_52 : statsWU 292 107 52 = (710836, 122061968, 49101002, 24533014604) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_107_52
theorem groupStats_293_107_52 : statsWU 293 107 52 = (713804, 122931592, 49312154, 24787814436) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_293_107_52
theorem groupStats_294_107_52 : statsWU 294 107 52 = (716772, 123804184, 49523306, 25044356484) :=
  statsWU_of_cached (by decide) baseStats_107_52 plateStats_107_52 (by decide +kernel)

def baseRank_107_53 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData560
def tailRank_107_53 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData281
theorem rank_eq_107_53 : buildWUTables 107 53 = (baseRank_107_53, tailRank_107_53) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_107_53
theorem groupStats_288_107_53 : statsWU 288 107 53 = (699435, 118693575, 48306555, 23547027735) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_107_53
theorem groupStats_289_107_53 : statsWU 289 107 53 = (702405, 119551905, 48517920, 23795085105) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_107_53
theorem groupStats_290_107_53 : statsWU 290 107 53 = (705375, 120413205, 48729285, 24044862105) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_107_53
theorem groupStats_291_107_53 : statsWU 291 107 53 = (708345, 121277475, 48940650, 24296364675) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_107_53
theorem groupStats_292_107_53 : statsWU 292 107 53 = (711315, 122144715, 49152015, 24549598755) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_107_53
theorem groupStats_293_107_53 : statsWU 293 107 53 = (714285, 123014925, 49363380, 24804570285) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_293_107_53


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q3 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_107_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData560
def tailRank_107_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData281
theorem rank_eq_107_54 : buildWUTables 107 54 = (baseRank_107_54, tailRank_107_54) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_107_54
theorem groupStats_288_107_54 : statsWU 288 107 54 = (699435, 118693575, 48306555, 23547027735) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_107_54
theorem groupStats_289_107_54 : statsWU 289 107 54 = (702405, 119551905, 48517920, 23795085105) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_107_54
theorem groupStats_290_107_54 : statsWU 290 107 54 = (705375, 120413205, 48729285, 24044862105) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_107_54
theorem groupStats_291_107_54 : statsWU 291 107 54 = (708345, 121277475, 48940650, 24296364675) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_107_54
theorem groupStats_292_107_54 : statsWU 292 107 54 = (711315, 122144715, 49152015, 24549598755) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_107_54
theorem groupStats_293_107_54 : statsWU 293 107 54 = (714285, 123014925, 49363380, 24804570285) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_293_107_54

def baseRank_108_48 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData561
def tailRank_108_48 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData243
theorem rank_eq_108_48 : buildWUTables 108 48 = (baseRank_108_48, tailRank_108_48) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_108_48
theorem groupStats_290_108_48 : statsWU 290 108 48 = (708393, 121081401, 49085064, 24191295149) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_108_48
theorem groupStats_291_108_48 : statsWU 291 108 48 = (711382, 121951200, 49298606, 24444406658) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_108_48
theorem groupStats_292_108_48 : statsWU 292 108 48 = (714371, 122823988, 49512148, 24699260754) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_108_48
theorem groupStats_293_108_48 : statsWU 293 108 48 = (717360, 123699765, 49725690, 24955863415) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_293_108_48
theorem groupStats_294_108_48 : statsWU 294 108 48 = (720349, 124578531, 49939232, 25214220619) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_294_108_48

def baseRank_108_49 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData562
def tailRank_108_49 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData251
theorem rank_eq_108_49 : buildWUTables 108 49 = (baseRank_108_49, tailRank_108_49) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_108_49
theorem groupStats_289_108_49 : statsWU 289 108 49 = (708000, 120659750, 49138800, 24028317250) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_108_49
theorem groupStats_290_108_49 : statsWU 290 108 49 = (711000, 121529750, 49353475, 24280617250) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_108_49
theorem groupStats_291_108_49 : statsWU 291 108 49 = (714000, 122402750, 49568150, 24534660250) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_108_49
theorem groupStats_292_108_49 : statsWU 292 108 49 = (717000, 123278750, 49782825, 24790452250) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_108_49
theorem groupStats_293_108_49 : statsWU 293 108 49 = (720000, 124157750, 49997500, 25047999250) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_293_108_49

def baseRank_108_50 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData563
def tailRank_108_50 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData259
theorem rank_eq_108_50 : buildWUTables 108 50 = (baseRank_108_50, tailRank_108_50) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_108_50
theorem groupStats_288_108_50 : statsWU 288 108 50 = (707115, 120154385, 49144025, 23849328985) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_108_50
theorem groupStats_289_108_50 : statsWU 289 108 50 = (710124, 121023986, 49359636, 24100643674) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_108_50
theorem groupStats_290_108_50 : statsWU 290 108 50 = (713133, 121896596, 49575247, 24353700574) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_108_50
theorem groupStats_291_108_50 : statsWU 291 108 50 = (716142, 122772215, 49790858, 24608505703) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_108_50
theorem groupStats_292_108_50 : statsWU 292 108 50 = (719151, 123650843, 50006469, 24865065079) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_108_50
theorem groupStats_293_108_50 : statsWU 293 108 50 = (722160, 124532480, 50222080, 25123384720) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_293_108_50

def baseRank_108_51 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData564
def tailRank_108_51 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData268
theorem rank_eq_108_51 : buildWUTables 108 51 = (baseRank_108_51, tailRank_108_51) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_108_51
private theorem baseStats_108_51 : tailBase 108 51 = (162864, 12348258, 10158096, 1013396358) := by decide +kernel
private theorem plateStats_108_51 : tailPlate 108 51 = (3016, 216346) := by decide +kernel
theorem groupStats_288_108_51 : statsWU 288 108 51 = (708760, 120435666, 49316722, 23904999222) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_108_51
theorem groupStats_289_108_51 : statsWU 289 108 51 = (711776, 121307290, 49533068, 24156898558) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_108_51
theorem groupStats_290_108_51 : statsWU 290 108 51 = (714792, 122181930, 49749414, 24410544158) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_108_51
theorem groupStats_291_108_51 : statsWU 291 108 51 = (717808, 123059586, 49965760, 24665942054) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_108_51
theorem groupStats_292_108_51 : statsWU 292 108 51 = (720824, 123940258, 50182106, 24923098278) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_108_51
theorem groupStats_293_108_51 : statsWU 293 108 51 = (723840, 124823946, 50398452, 25182018862) :=
  statsWU_of_cached (by decide) baseStats_108_51 plateStats_108_51 (by decide +kernel)


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece3

section BundlePiece4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q4 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_108_52 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData565
def tailRank_108_52 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData276
theorem rank_eq_108_52 : buildWUTables 108 52 = (baseRank_108_52, tailRank_108_52) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_108_52
theorem groupStats_288_108_52 : statsWU 288 108 52 = (709935, 120636586, 49441262, 23944764212) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_108_52
theorem groupStats_289_108_52 : statsWU 289 108 52 = (712956, 121509655, 49658138, 24197081153) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_108_52
theorem groupStats_290_108_52 : statsWU 290 108 52 = (715977, 122385745, 49875014, 24451147253) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_108_52
theorem groupStats_291_108_52 : statsWU 291 108 52 = (718998, 123264856, 50091890, 24706968554) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_108_52
theorem groupStats_292_108_52 : statsWU 292 108 52 = (722019, 124146988, 50308766, 24964551098) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_108_52

def baseRank_108_53 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData566
def tailRank_108_53 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData282
theorem rank_eq_108_53 : buildWUTables 108 53 = (baseRank_108_53, tailRank_108_53) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_108_53
theorem groupStats_288_108_53 : statsWU 288 108 53 = (710640, 120757140, 49516695, 23968623420) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_108_53
theorem groupStats_289_108_53 : statsWU 289 108 53 = (713664, 121631076, 49733892, 24221190924) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_108_53
theorem groupStats_290_108_53 : statsWU 290 108 53 = (716688, 122508036, 49951089, 24475509324) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_108_53
theorem groupStats_291_108_53 : statsWU 291 108 53 = (719712, 123388020, 50168286, 24731584668) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_108_53
theorem groupStats_292_108_53 : statsWU 292 108 53 = (722736, 124271028, 50385483, 24989423004) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_108_53

def baseRank_108_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData567
def tailRank_108_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData287
theorem rank_eq_108_54 : buildWUTables 108 54 = (baseRank_108_54, tailRank_108_54) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_108_54
theorem groupStats_288_108_54 : statsWU 288 108 54 = (710875, 120797325, 49542075, 23976576525) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_108_54
theorem groupStats_289_108_54 : statsWU 289 108 54 = (713900, 121671550, 49759380, 24229227550) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_108_54
theorem groupStats_290_108_54 : statsWU 290 108 54 = (716925, 122548800, 49976685, 24483630050) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_108_54
theorem groupStats_291_108_54 : statsWU 291 108 54 = (719950, 123429075, 50193990, 24739790075) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_108_54
theorem groupStats_292_108_54 : statsWU 292 108 54 = (722975, 124312375, 50411295, 24997713675) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_108_54

def baseRank_109_49 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData568
def tailRank_109_49 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData252
theorem rank_eq_109_49 : buildWUTables 109 49 = (baseRank_109_49, tailRank_109_49) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_109_49
theorem groupStats_289_109_49 : statsWU 289 109 49 = (718275, 122573400, 50258775, 24421947800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_109_49
theorem groupStats_290_109_49 : statsWU 290 109 49 = (721325, 123457900, 50478900, 24678452800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_109_49
theorem groupStats_291_109_49 : statsWU 291 109 49 = (724375, 124345450, 50699025, 24936729850) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_109_49
theorem groupStats_292_109_49 : statsWU 292 109 49 = (727425, 125236050, 50919150, 25196785050) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_109_49

def baseRank_109_50 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData569
def tailRank_109_50 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData260
theorem rank_eq_109_50 : buildWUTables 109 50 = (baseRank_109_50, tailRank_109_50) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_109_50
theorem groupStats_288_109_50 : statsWU 288 109 50 = (717570, 122093490, 50283620, 24246720900) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_109_50
theorem groupStats_289_109_50 : statsWU 289 109 50 = (720630, 122977830, 50504790, 24502295160) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_109_50
theorem groupStats_290_109_50 : statsWU 290 109 50 = (723690, 123865230, 50725960, 24759641160) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_109_50
theorem groupStats_291_109_50 : statsWU 291 109 50 = (726750, 124755690, 50947130, 25018765020) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_109_50
theorem groupStats_292_109_50 : statsWU 292 109 50 = (729810, 125649210, 51168300, 25279672860) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_109_50


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece4

section BundlePiece5

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q5 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_109_51 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData570
def tailRank_109_51 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData269
theorem rank_eq_109_51 : buildWUTables 109 51 = (baseRank_109_51, tailRank_109_51) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_109_51
theorem groupStats_288_109_51 : statsWU 288 109 51 = (719446, 122414734, 50481496, 24310331916) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_109_51
theorem groupStats_289_109_51 : statsWU 289 109 51 = (722514, 123301386, 50703510, 24566574344) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_109_51
theorem groupStats_290_109_51 : statsWU 290 109 51 = (725582, 124191106, 50925524, 24824593144) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_109_51
theorem groupStats_291_109_51 : statsWU 291 109 51 = (728650, 125083894, 51147538, 25084394452) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_109_51

def baseRank_109_52 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData571
def tailRank_109_52 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData277
theorem rank_eq_109_52 : buildWUTables 109 52 = (baseRank_109_52, tailRank_109_52) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_109_52
theorem groupStats_288_109_52 : statsWU 288 109 52 = (720853, 122655674, 50631324, 24358040934) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_109_52
theorem groupStats_289_109_52 : statsWU 289 109 52 = (723927, 123544060, 50853977, 24614784488) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_109_52
theorem groupStats_290_109_52 : statsWU 290 109 52 = (727001, 124435520, 51076630, 24873307888) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_109_52
theorem groupStats_291_109_52 : statsWU 291 109 52 = (730075, 125330054, 51299283, 25133617282) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_109_52

def baseRank_109_53 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData572
def tailRank_109_53 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData283
theorem rank_eq_109_53 : buildWUTables 109 53 = (baseRank_109_53, tailRank_109_53) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_109_53
theorem groupStats_288_109_53 : statsWU 288 109 53 = (721791, 122816304, 50732154, 24389847306) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_109_53
theorem groupStats_289_109_53 : statsWU 289 109 53 = (724869, 123705846, 50955237, 24646924944) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_109_53
theorem groupStats_290_109_53 : statsWU 290 109 53 = (727947, 124598466, 51178320, 24905784744) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_109_53
theorem groupStats_291_109_53 : statsWU 291 109 53 = (731025, 125494164, 51401403, 25166432862) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_109_53

def baseRank_109_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData573
def tailRank_109_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData288
theorem rank_eq_109_54 : buildWUTables 109 54 = (baseRank_109_54, tailRank_109_54) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_109_54
theorem groupStats_288_109_54 : statsWU 288 109 54 = (722260, 122896620, 50783040, 24405750600) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_109_54
theorem groupStats_289_109_54 : statsWU 289 109 54 = (725340, 123786740, 51006340, 24662995280) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_109_54
theorem groupStats_290_109_54 : statsWU 290 109 54 = (728420, 124679940, 51229640, 24922023280) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_109_54
theorem groupStats_291_109_54 : statsWU 291 109 54 = (731500, 125576220, 51452940, 25182840760) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_109_54

def baseRank_111_51 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData574
def tailRank_111_51 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData270
theorem rank_eq_111_51 : buildWUTables 111 51 = (baseRank_111_51, tailRank_111_51) := by decide +kernel
private theorem baseStats_111_51 : tailBase 111 51 = (176046, 13718900, 11261770, 1157280410) := by decide +kernel
private theorem plateStats_111_51 : tailPlate 111 51 = (3172, 233506) := by decide +kernel
theorem groupStats_295_111_51 : statsWU 295 111 51 = (762866, 132843360, 54460380, 27013156430) :=
  statsWU_of_cached (by decide) baseStats_111_51 plateStats_111_51 (by decide +kernel)


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece5

section BundlePiece6

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q6 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_112_50 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData577
def tailRank_112_50 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData261
theorem rank_eq_112_50 : buildWUTables 112 50 = (baseRank_112_50, tailRank_112_50) := by decide +kernel
private theorem baseStats_112_50 : tailBase 112 50 = (179928, 14144697, 11577986, 1203907887) := by decide +kernel
private theorem plateStats_112_50 : tailPlate 112 50 = (3213, 238153) := by decide +kernel
theorem groupStats_305_112_50 : statsWU 305 112 50 = (803250, 144107334, 57779668, 30256011324) :=
  statsWU_of_cached (by decide) baseStats_112_50 plateStats_112_50 (by decide +kernel)

def baseRank_112_51 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData578
def tailRank_112_51 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData271
theorem rank_eq_112_51 : buildWUTables 112 51 = (baseRank_112_51, tailRank_112_51) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_112_51
theorem groupStats_355_112_51 : statsWU 355 112 51 = (967200, 197880254, 70040308, 48001409794) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_355_112_51

def baseRank_112_52 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData579
def tailRank_112_52 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData278
theorem rank_eq_112_52 : buildWUTables 112 52 = (baseRank_112_52, tailRank_112_52) := by decide +kernel
private theorem baseStats_112_52 : tailBase 112 52 = (181048, 14238132, 11698160, 1211999972) := by decide +kernel
private theorem plateStats_112_52 : tailPlate 112 52 = (3233, 240302) := by decide +kernel
theorem groupStats_304_112_52 : statsWU 304 112 52 = (805017, 144023684, 58076446, 30144194564) :=
  statsWU_of_cached (by decide) baseStats_112_52 plateStats_112_52 (by decide +kernel)

def baseRank_112_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData580
def tailRank_112_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData290
theorem rank_eq_112_54 : buildWUTables 112 54 = (baseRank_112_54, tailRank_112_54) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_112_54
theorem groupStats_343_112_54 : statsWU 343 112 54 = (934560, 185565325, 67826330, 43557709635) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_343_112_54

def baseRank_113_52 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData583
def tailRank_113_52 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData279
theorem rank_eq_113_52 : buildWUTables 113 52 = (baseRank_113_52, tailRank_113_52) := by decide +kernel
private theorem baseStats_113_52 : tailBase 113 52 = (185659, 14731138, 12094176, 1265202008) := by decide +kernel
private theorem plateStats_113_52 : tailPlate 113 52 = (3286, 246291) := by decide +kernel
theorem groupStats_302_113_52 : statsWU 302 113 52 = (809999, 144281688, 58889466, 30025111938) :=
  statsWU_of_cached (by decide) baseStats_113_52 plateStats_113_52 (by decide +kernel)


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece6

section BundlePiece7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q7 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_113_55 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData584
def tailRank_113_55 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData296
theorem rank_eq_113_55 : buildWUTables 113 55 = (baseRank_113_55, tailRank_113_55) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_113_55
private theorem baseStats_113_55 : tailBase 113 55 = (186676, 14816788, 12206264, 1272687584) := by decide +kernel
private theorem plateStats_113_55 : tailPlate 113 55 = (3304, 248276) := by decide +kernel
theorem groupStats_365_113_55 : statsWU 365 113 55 = (1022588, 214599756, 75020092, 53479571544) :=
  statsWU_of_cached (by decide) baseStats_113_55 plateStats_113_55 (by decide +kernel)

def baseRank_113_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData585
def tailRank_113_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData300
theorem rank_eq_113_56 : buildWUTables 113 56 = (baseRank_113_56, tailRank_113_56) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_113_56
private theorem baseStats_113_56 : tailBase 113 56 = (186789, 14826308, 12218976, 1273519688) := by decide +kernel
private theorem plateStats_113_56 : tailPlate 113 56 = (3306, 248501) := by decide +kernel
theorem groupStats_344_113_56 : statsWU 344 113 56 = (953781, 190083980, 69871208, 44760048608) :=
  statsWU_of_cached (by decide) baseStats_113_56 plateStats_113_56 (by decide +kernel)
theorem groupStats_364_113_56 : statsWU 364 113 56 = (1019901, 213523520, 74841228, 53071564028) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_364_113_56

def baseRank_116_53 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData586
def tailRank_116_53 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData284
theorem rank_eq_116_53 : buildWUTables 116 53 = (baseRank_116_53, tailRank_116_53) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_116_53
private theorem baseStats_116_53 : tailBase 116 53 = (200448, 16329312, 13397346, 1439892000) := by decide +kernel
private theorem plateStats_116_53 : tailPlate 116 53 = (3456, 265797) := by decide +kernel
theorem groupStats_336_116_53 : statsWU 336 116 53 = (964224, 188942688, 72138483, 43559083296) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_336_116_53
theorem groupStats_368_116_53 : statsWU 368 116 53 = (1074816, 227926368, 80643987, 57310258464) :=
  statsWU_of_cached (by decide) baseStats_116_53 plateStats_116_53 (by decide +kernel)

def baseRank_116_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData587
def tailRank_116_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData291
theorem rank_eq_116_54 : buildWUTables 116 54 = (baseRank_116_54, tailRank_116_54) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_116_54
private theorem baseStats_116_54 : tailBase 116 54 = (200970, 16374435, 13455750, 1443940575) := by decide +kernel
private theorem plateStats_116_54 : tailPlate 116 54 = (3465, 266805) := by decide +kernel
theorem groupStats_336_116_54 : statsWU 336 116 54 = (966735, 189437325, 72419655, 43672817265) :=
  statsWU_of_cached (by decide) baseStats_116_54 plateStats_116_54 (by decide +kernel)

def baseRank_116_55 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData588
def tailRank_116_55 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData297
theorem rank_eq_116_55 : buildWUTables 116 55 = (baseRank_116_55, tailRank_116_55) := by decide +kernel
private theorem baseStats_116_55 : tailBase 116 55 = (201376, 16409540, 13501600, 1447090540) := by decide +kernel
private theorem plateStats_116_55 : tailPlate 116 55 = (3472, 267596) := by decide +kernel
theorem groupStats_405_116_55 : statsWU 405 116 55 = (1208256, 278701780, 91104440, 76830685820) :=
  statsWU_of_cached (by decide) baseStats_116_55 plateStats_116_55 (by decide +kernel)


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece7

section BundlePiece8

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q8 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_117_53 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData591
def tailRank_117_53 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData285
theorem rank_eq_117_53 : buildWUTables 117 53 = (baseRank_117_53, tailRank_117_53) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_117_53
theorem groupStats_338_117_53 : statsWU 338 117 53 = (984555, 194143950, 74240100, 45030250980) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_338_117_53

def baseRank_117_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData592
def tailRank_117_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData292
theorem rank_eq_117_54 : buildWUTables 117 54 = (baseRank_117_54, tailRank_117_54) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_117_54
private theorem baseStats_117_54 : tailBase 117 54 = (205920, 16922400, 13896300, 1505169600) := by decide +kernel
private theorem plateStats_117_54 : tailPlate 117 54 = (3520, 273240) := by decide +kernel
theorem groupStats_338_117_54 : statsWU 338 117 54 = (987360, 194700000, 74555580, 45158882560) :=
  statsWU_of_cached (by decide) baseStats_117_54 plateStats_117_54 (by decide +kernel)
theorem groupStats_373_117_54 : statsWU 373 117 54 = (1110560, 238559200, 84118980, 60785324160) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_373_117_54
theorem groupStats_374_117_54 : statsWU 374 117 54 = (1114080, 239875680, 84392220, 61277687680) :=
  statsWU_of_cached (by decide) baseStats_117_54 plateStats_117_54 (by decide +kernel)

def baseRank_117_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData593
def tailRank_117_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData303
theorem rank_eq_117_57 : buildWUTables 117 57 = (baseRank_117_57, tailRank_117_57) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_117_57
private theorem baseStats_117_57 : tailBase 117 57 = (206973, 17014242, 14016570, 1513482102) := by decide +kernel
private theorem plateStats_117_57 : tailPlate 117 57 = (3538, 275297) := by decide +kernel
theorem groupStats_344_117_57 : statsWU 344 117 57 = (1013637, 202950294, 76784286, 47866143314) :=
  statsWU_of_cached (by decide) baseStats_117_57 plateStats_117_57 (by decide +kernel)

def baseRank_117_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData594
def tailRank_117_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData306
theorem rank_eq_117_58 : buildWUTables 117 58 = (baseRank_117_58, tailRank_117_58) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_117_58
theorem groupStats_415_117_58 : statsWU 415 117 58 = (1265550, 298574810, 96413670, 84292328860) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_415_117_58

def baseRank_118_53 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData595
def tailRank_118_53 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData286
theorem rank_eq_118_53 : buildWUTables 118 53 = (baseRank_118_53, tailRank_118_53) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_118_53
theorem groupStats_321_118_53 : statsWU 321 118 53 = (937332, 177013485, 71082891, 39114154233) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_321_118_53


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece8

section BundlePiece9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q9 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_118_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData596
def tailRank_118_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData293
theorem rank_eq_118_54 : buildWUTables 118 54 = (baseRank_118_54, tailRank_118_54) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_118_54
theorem groupStats_320_118_54 : statsWU 320 118 54 = (936650, 176415525, 71129960, 38866888775) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_320_118_54
theorem groupStats_413_118_54 : statsWU 413 118 54 = (1269125, 298433850, 97144850, 83887217700) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_413_118_54

def baseRank_118_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData597
def tailRank_118_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData304
theorem rank_eq_118_57 : buildWUTables 118 57 = (baseRank_118_57, tailRank_118_57) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_118_57
theorem groupStats_360_118_57 : statsWU 360 118 57 = (1085992, 226435625, 83047184, 55791946293) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_360_118_57
theorem groupStats_377_118_57 : statsWU 377 118 57 = (1147124, 248993333, 87843581, 64117207713) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_377_118_57

def baseRank_118_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData598
def tailRank_118_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData309
theorem rank_eq_118_59 : buildWUTables 118 59 = (baseRank_118_59, tailRank_118_59) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_118_59
theorem groupStats_419_118_59 : statsWU 419 118 59 = (1299600, 309524700, 99862810, 88221782700) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_419_118_59

def baseRank_119_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData599
def tailRank_119_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData307
theorem rank_eq_119_58 : buildWUTables 119 58 = (baseRank_119_58, tailRank_119_58) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_119_58
private theorem baseStats_119_58 : tailBase 119 58 = (217651, 18200379, 14993729, 1646829771) := by decide +kernel
private theorem plateStats_119_58 : tailPlate 119 58 = (3658, 289513) := by decide +kernel
theorem groupStats_421_119_58 : statsWU 421 119 58 = (1326025, 317461359, 102716168, 90927094387) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_421_119_58
theorem groupStats_422_119_58 : statsWU 422 119 58 = (1329683, 319005035, 103005681, 91578525659) :=
  statsWU_of_cached (by decide) baseStats_119_58 plateStats_119_58 (by decide +kernel)

def baseRank_119_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData600
def tailRank_119_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData310
theorem rank_eq_119_59 : buildWUTables 119 59 = (baseRank_119_59, tailRank_119_59) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_119_59
private theorem baseStats_119_59 : tailBase 119 59 = (217770, 18210940, 15007830, 1647802150) := by decide +kernel
private theorem plateStats_119_59 : tailPlate 119 59 = (3660, 289750) := by decide +kernel
theorem groupStats_422_119_59 : statsWU 422 119 59 = (1330410, 319180060, 103091830, 91628667910) :=
  statsWU_of_cached (by decide) baseStats_119_59 plateStats_119_59 (by decide +kernel)
theorem groupStats_423_119_59 : statsWU 423 119 59 = (1334070, 320728240, 103381580, 92283548050) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_423_119_59


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece9

section BundlePiece10

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q10 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_122_55 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData601
def tailRank_122_55 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData298
theorem rank_eq_122_55 : buildWUTables 122 55 = (baseRank_122_55, tailRank_122_55) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_122_55
theorem groupStats_336_122_55 : statsWU 336 122 55 = (1051008, 207394152, 82476576, 47934847912) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_336_122_55
theorem groupStats_355_122_55 : statsWU 355 122 55 = (1123360, 232427944, 88323788, 56598710504) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_355_122_55

def baseRank_122_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData602
def tailRank_122_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData302
theorem rank_eq_122_56 : buildWUTables 122 56 = (baseRank_122_56, tailRank_122_56) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_122_56
theorem groupStats_387_122_56 : statsWU 387 122 56 = (1248813, 278503121, 98592463, 73639247549) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_387_122_56
theorem groupStats_421_122_56 : statsWU 421 122 56 = (1378659, 331025828, 109099653, 94897180208) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_421_122_56

def baseRank_122_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData604
def tailRank_122_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData311
theorem rank_eq_122_59 : buildWUTables 122 59 = (baseRank_122_59, tailRank_122_59) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_122_59
theorem groupStats_360_122_59 : statsWU 360 122 59 = (1152000, 241264960, 90996920, 59536356160) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_360_122_59

def baseRank_123_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData605
def tailRank_123_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData313
theorem rank_eq_123_60 : buildWUTables 123 60 = (baseRank_123_60, tailRank_123_60) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_123_60
theorem groupStats_430_123_60 : statsWU 430 123 60 = (1442528, 353230016, 115474342, 103375864544) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_430_123_60

def baseRank_124_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData606
def tailRank_124_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData314
theorem rank_eq_124_60 : buildWUTables 124 60 = (baseRank_124_60, tailRank_124_60) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_124_60
theorem groupStats_346_124_60 : statsWU 346 124 60 = (1130025, 229212685, 90558770, 54514455905) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_346_124_60


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece10

section BundlePiece11

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q11 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_124_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData607
def tailRank_124_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData316
theorem rank_eq_124_61 : buildWUTables 124 61 = (baseRank_124_61, tailRank_124_61) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_124_61
theorem groupStats_346_124_61 : statsWU 346 124 61 = (1130880, 229387104, 90663933, 54555824672) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_346_124_61

def baseRank_128_62 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData610
def tailRank_128_62 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData320
theorem rank_eq_128_62 : buildWUTables 128 62 = (baseRank_128_62, tailRank_128_62) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_128_62
theorem groupStats_360_128_62 : statsWU 360 128 62 = (1253637, 264283845, 103746909, 65369654763) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_360_128_62

def baseRank_129_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData611
def tailRank_129_59 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData312
theorem rank_eq_129_59 : buildWUTables 129 59 = (baseRank_129_59, tailRank_129_59) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_129_59
theorem groupStats_346_129_59 : statsWU 346 129 59 = (1203450, 245474690, 99890280, 58505606020) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_346_129_59

def baseRank_129_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData612
def tailRank_129_60 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData315
theorem rank_eq_129_60 : buildWUTables 129 60 = (baseRank_129_60, tailRank_129_60) := by decide +kernel
private theorem baseStats_129_60 : tailBase 129 60 = (275415, 24975230, 20520400, 2450638400) := by decide +kernel
private theorem plateStats_129_60 : tailPlate 129 60 = (4270, 365695) := by decide +kernel
theorem groupStats_346_129_60 : statsWU 346 129 60 = (1206275, 246054480, 100241910, 58643398590) :=
  statsWU_of_cached (by decide) baseStats_129_60 plateStats_129_60 (by decide +kernel)

def baseRank_130_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData613
def tailRank_130_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData317
theorem rank_eq_130_61 : buildWUTables 130 61 = (baseRank_130_61, tailRank_130_61) := by decide +kernel
private theorem baseStats_130_61 : tailBase 130 61 = (282100, 25782855, 21197645, 2549649095) := by decide +kernel
private theorem plateStats_130_61 : tailPlate 130 61 = (4340, 374759) := by decide +kernel
theorem groupStats_348_130_61 : statsWU 348 130 61 = (1232560, 252942795, 103269866, 60639546555) :=
  statsWU_of_cached (by decide) baseStats_130_61 plateStats_130_61 (by decide +kernel)


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece11

section BundlePiece12

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q12 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_131_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData615
def tailRank_131_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData318
theorem rank_eq_131_61 : buildWUTables 131 61 = (baseRank_131_61, tailRank_131_61) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_131_61
theorem groupStats_351_131_61 : statsWU 351 131 61 = (1261173, 261009987, 106436826, 63109376447) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_351_131_61

def baseRank_132_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData616
def tailRank_132_61 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData319
theorem rank_eq_132_61 : buildWUTables 132 61 = (baseRank_132_61, tailRank_132_61) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_132_61
theorem groupStats_354_132_61 : statsWU 354 132 61 = (1290096, 269241324, 109660113, 65652374244) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_354_132_61

def baseRank_135_62 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData621
def tailRank_135_62 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData321
theorem rank_eq_135_62 : buildWUTables 135 62 = (baseRank_135_62, tailRank_135_62) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_135_62
theorem groupStats_366_135_62 : statsWU 366 135 62 = (1396269, 300807003, 121385523, 75788729961) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_366_135_62

def baseRank_137_69 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData627
def tailRank_137_69 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData330
theorem rank_eq_137_69 : buildWUTables 137 69 = (baseRank_137_69, tailRank_137_69) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_137_69
theorem groupStats_420_137_69 : statsWU 420 137 69 = (1702575, 413910070, 151330340, 118937449120) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_420_137_69

def baseRank_138_68 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData629
def tailRank_138_68 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData331
theorem rank_eq_138_68 : buildWUTables 138 68 = (baseRank_138_68, tailRank_138_68) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_138_68
theorem groupStats_425_138_68 : statsWU 425 138 68 = (1748943, 429988496, 156598099, 125002145884) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_425_138_68
theorem groupStats_457_138_68 : statsWU 457 138 68 = (1905711, 499201568, 170993523, 155573081644) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_457_138_68


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece12

section BundlePiece13

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q13 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_138_69 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData630
def tailRank_138_69 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData333
theorem rank_eq_138_69 : buildWUTables 138 69 = (baseRank_138_69, tailRank_138_69) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_138_69
private theorem baseStats_138_69 : tailBase 138 69 = (338100, 32823875, 27048805, 3446957675) := by decide +kernel
private theorem plateStats_138_69 : tailPlate 138 69 = (4900, 449995) := by decide +kernel
theorem groupStats_425_138_69 : statsWU 425 138 69 = (1749300, 430076675, 156647365, 125027717675) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_425_138_69
theorem groupStats_426_138_69 : statsWU 426 138 69 = (1754200, 432164075, 157097360, 125916950075) :=
  statsWU_of_cached (by decide) baseStats_138_69 plateStats_138_69 (by decide +kernel)
theorem groupStats_457_138_69 : statsWU 457 138 69 = (1906100, 499303875, 171047205, 155604893675) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_457_138_69

def baseRank_139_68 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData631
def tailRank_139_68 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData332
theorem rank_eq_139_68 : buildWUTables 139 68 = (baseRank_139_68, tailRank_139_68) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_139_68
theorem groupStats_427_139_68 : statsWU 427 139 68 = (1781028, 440082000, 160595706, 128552268564) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_427_139_68

def baseRank_139_69 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData632
def tailRank_139_69 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData334
theorem rank_eq_139_69 : buildWUTables 139 69 = (baseRank_139_69, tailRank_139_69) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_139_69
theorem groupStats_427_139_69 : statsWU 427 139 69 = (1781745, 440259995, 160695010, 128604134995) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_427_139_69
theorem groupStats_454_139_69 : statsWU 454 139 69 = (1915935, 499437785, 173107585, 154709681245) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_454_139_69

def baseRank_142_69 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData636
def tailRank_142_69 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData335
theorem rank_eq_142_69 : buildWUTables 142 69 = (baseRank_142_69, tailRank_142_69) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_142_69
theorem groupStats_466_142_69 : statsWU 466 142 69 = (2051280, 548529625, 189298550, 174371639925) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_466_142_69

def baseRank_142_71 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData637
def tailRank_142_71 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData342
theorem rank_eq_142_71 : buildWUTables 142 71 = (baseRank_142_71, tailRank_142_71) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_142_71
theorem groupStats_466_142_71 : statsWU 466 142 71 = (2052864, 548954928, 189522288, 174506533488) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_466_142_71


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece13

section BundlePiece14

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q14 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_143_70 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData638
def tailRank_143_70 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData339
theorem rank_eq_143_70 : buildWUTables 143 70 = (baseRank_143_70, tailRank_143_70) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_143_70
theorem groupStats_440_143_70 : statsWU 440 143 70 = (1941353, 494199121, 180113297, 148740889739) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_440_143_70

def baseRank_144_69 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData640
def tailRank_144_69 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData336
theorem rank_eq_144_69 : buildWUTables 144 69 = (baseRank_144_69, tailRank_144_69) := by decide +kernel
private theorem baseStats_144_69 : tailBase 144 69 = (383040, 38810730, 31946460, 4253599350) := by decide +kernel
private theorem plateStats_144_69 : tailPlate 144 69 = (5320, 509425) := by decide +kernel
theorem groupStats_456_144_69 : statsWU 456 144 69 = (2048200, 538358730, 191396485, 167712365590) :=
  statsWU_of_cached (by decide) baseStats_144_69 plateStats_144_69 (by decide +kernel)

def baseRank_144_70 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData641
def tailRank_144_70 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData340
theorem rank_eq_144_70 : buildWUTables 144 70 = (baseRank_144_70, tailRank_144_70) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_144_70
private theorem baseStats_144_70 : tailBase 144 70 = (383400, 38849425, 31997570, 4257914375) := by decide +kernel
private theorem plateStats_144_70 : tailPlate 144 70 = (5325, 510135) := by decide +kernel
theorem groupStats_466_144_70 : statsWU 466 144 70 = (2103375, 563441800, 196771175, 179212051400) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_466_144_70
theorem groupStats_480_144_70 : statsWU 480 144 70 = (2177925, 598741225, 203913065, 195927540575) :=
  statsWU_of_cached (by decide) baseStats_144_70 plateStats_144_70 (by decide +kernel)

def baseRank_148_70 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData643
def tailRank_148_70 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData341
theorem rank_eq_148_70 : buildWUTables 148 70 = (baseRank_148_70, tailRank_148_70) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_148_70
theorem groupStats_466_148_70 : statsWU 466 148 70 = (2204337, 592534760, 211561753, 188679928238) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_466_148_70

def baseRank_148_72 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData644
def tailRank_148_72 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData345
theorem rank_eq_148_72 : buildWUTables 148 72 = (baseRank_148_72, tailRank_148_72) := by decide +kernel
private theorem baseStats_148_72 : tailBase 148 72 = (415954, 43326668, 35685466, 4881152738) := by decide +kernel
private theorem plateStats_148_72 : tailPlate 148 72 = (5621, 553486) := by decide +kernel
theorem groupStats_490_148_72 : statsWU 490 148 72 = (2343957, 658359625, 225531164, 219978807433) :=
  statsWU_of_cached (by decide) baseStats_148_72 plateStats_148_72 (by decide +kernel)


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece14

section BundlePiece15

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q15 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_162_77 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData660
def tailRank_162_77 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData348
theorem rank_eq_162_77 : buildWUTables 162 77 = (baseRank_162_77, tailRank_162_77) := by decide +kernel
private theorem baseStats_162_77 : tailBase 162 77 = (543348, 61978007, 50990485, 7645685047) := by decide +kernel
private theorem plateStats_162_77 : tailPlate 162 77 = (6708, 722527) := by decide +kernel
theorem groupStats_508_162_77 : statsWU 508 162 77 = (2871024, 841749467, 301707354, 292225025131) :=
  statsWU_of_cached (by decide) baseStats_162_77 plateStats_162_77 (by decide +kernel)

def baseRank_162_80 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData662
def tailRank_162_80 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData352
theorem rank_eq_162_80 : buildWUTables 162 80 = (baseRank_162_80, tailRank_162_80) := by decide +kernel
private theorem baseStats_162_80 : tailBase 162 80 = (544563, 62125002, 51184521, 7664134842) := by decide +kernel
private theorem plateStats_162_80 : tailPlate 162 80 = (6723, 724923) := by decide +kernel
theorem groupStats_503_162_80 : statsWU 503 162 80 = (2843829, 826630947, 299108187, 284273115651) :=
  statsWU_of_cached (by decide) baseStats_162_80 plateStats_162_80 (by decide +kernel)
theorem groupStats_519_162_80 : statsWU 519 162 80 = (2951397, 881651979, 310706955, 312418659339) :=
  statsWU_of_cached (by decide) baseStats_162_80 plateStats_162_80 (by decide +kernel)

def baseRank_162_81 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData663
def tailRank_162_81 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData353
theorem rank_eq_162_81 : buildWUTables 162 81 = (baseRank_162_81, tailRank_162_81) := by decide +kernel
private theorem baseStats_162_81 : tailBase 162 81 = (544644, 62134803, 51197643, 7665365043) := by decide +kernel
private theorem plateStats_162_81 : tailPlate 162 81 = (6724, 725085) := by decide +kernel
theorem groupStats_519_162_81 : statsWU 519 162 81 = (2951836, 881783679, 310778073, 312465219679) :=
  statsWU_of_cached (by decide) baseStats_162_81 plateStats_162_81 (by decide +kernel)

def baseRank_166_79 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData667
def tailRank_166_79 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData351
theorem rank_eq_166_79 : buildWUTables 166 79 = (baseRank_166_79, tailRank_166_79) := by decide +kernel
private theorem baseStats_166_79 : tailBase 166 79 = (584320, 68307360, 56201000, 8635431200) := by decide +kernel
private theorem plateStats_166_79 : tailPlate 166 79 = (7040, 777080) := by decide +kernel
theorem groupStats_520_166_79 : statsWU 520 166 79 = (3083520, 925532960, 332064400, 328910410400) :=
  statsWU_of_cached (by decide) baseStats_166_79 plateStats_166_79 (by decide +kernel)

def baseRank_166_81 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData668
def tailRank_166_81 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData354
theorem rank_eq_166_81 : buildWUTables 166 81 = (baseRank_166_81, tailRank_166_81) := by decide +kernel
private theorem baseStats_166_81 : tailBase 166 81 = (585316, 68430845, 56363725, 8651314265) := by decide +kernel
private theorem plateStats_166_81 : tailPlate 166 81 = (7052, 779041) := by decide +kernel
theorem groupStats_515_166_81 : statsWU 515 166 81 = (3053516, 908852945, 329028075, 320011041965) :=
  statsWU_of_cached (by decide) baseStats_166_81 plateStats_166_81 (by decide +kernel)
theorem groupStats_530_166_81 : statsWU 530 166 81 = (3159296, 964175885, 340713690, 348946914145) :=
  statsWU_of_cached (by decide) baseStats_166_81 plateStats_166_81 (by decide +kernel)


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece15

section BundlePiece16

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q16 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_166_83 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData669
def tailRank_166_83 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData355
theorem rank_eq_166_83 : buildWUTables 166 83 = (baseRank_166_83, tailRank_166_83) := by decide +kernel
private theorem baseStats_166_83 : tailBase 166 83 = (585648, 68472012, 56418586, 8656609500) := by decide +kernel
private theorem plateStats_166_83 : tailPlate 166 83 = (7056, 779702) := by decide +kernel
theorem groupStats_530_166_83 : statsWU 530 166 83 = (3161088, 964725132, 341009816, 349145230140) :=
  statsWU_of_cached (by decide) baseStats_166_83 plateStats_166_83 (by decide +kernel)


end Koala7000.Anchor25QCert.HighRegularCache7045

end BundlePiece16
