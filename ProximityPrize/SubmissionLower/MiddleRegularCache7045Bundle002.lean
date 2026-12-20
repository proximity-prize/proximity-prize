import ProximityPrize.SubmissionLower.MiddleClosingRegularCache7045Bundle002
import ProximityPrize.SubmissionLower.MiddleClosingRegularCache7045Bundle003
import ProximityPrize.SubmissionLower.MiddleHighRegularCache7045Bundle002
import ProximityPrize.SubmissionLower.MiddleHighRegularCache7045Bundle003
import ProximityPrize.SubmissionLower.AnchorStatsTail7034
import ProximityPrize.SubmissionLower.PackedRankData7040Part003
import ProximityPrize.SubmissionLower.PackedRankData7040Part001
import ProximityPrize.SubmissionLower.PackedRankData7040Part002

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q0 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_86_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData466
def tailRank_86_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData174
theorem rank_eq_86_41 : buildWUTables 86 41 = (baseRank_86_41, tailRank_86_41) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_86_41
private theorem baseStats_86_41 : tailBase 86 41 = (83076, 5004685, 4120305, 326537785) := by decide +kernel
private theorem plateStats_86_41 : tailPlate 86 41 = (1932, 110341) := by decide +kernel
theorem groupStats_255_86_41 : statsWU 255 86 41 = (411516, 61003705, 22878275, 10665336325) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_256_86_41 : statsWU 256 86 41 = (413448, 61498297, 22988616, 10791951877) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_258_86_41 : statsWU 258 86 41 = (417312, 62493277, 23209298, 11048160193) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_259_86_41 : statsWU 259 86 41 = (419244, 62993665, 23319639, 11177760685) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_280_86_41 : statsWU 280 86 41 = (459816, 73948105, 25636800, 14136947125) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_86_41
theorem groupStats_281_86_41 : statsWU 281 86 41 = (461748, 74490997, 25747141, 14289499777) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_282_86_41 : statsWU 282 86 41 = (463680, 75035821, 25857482, 14443140145) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_283_86_41 : statsWU 283 86 41 = (465612, 75582577, 25967823, 14597872093) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_284_86_41 : statsWU 284 86 41 = (467544, 76131265, 26078164, 14753699485) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_285_86_41 : statsWU 285 86 41 = (469476, 76681885, 26188505, 14910626185) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_286_86_41 : statsWU 286 86 41 = (471408, 77234437, 26298846, 15068656057) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_292_86_41 : statsWU 292 86 41 = (483000, 80590321, 26960892, 16040218285) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_293_86_41 : statsWU 293 86 41 = (484932, 81156397, 27071233, 16206078553) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)

def baseRank_86_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData467
def tailRank_86_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData182
theorem rank_eq_86_42 : buildWUTables 86 42 = (baseRank_86_42, tailRank_86_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_86_42
private theorem baseStats_86_42 : tailBase 86 42 = (83205, 5012940, 4131268, 327085950) := by decide +kernel
private theorem plateStats_86_42 : tailPlate 86 42 = (1935, 110596) := by decide +kernel
theorem groupStats_256_86_42 : statsWU 256 86 42 = (414090, 61594275, 23043184, 10808750685) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_257_86_42 : statsWU 257 86 42 = (416025, 62091570, 23153780, 10936555500) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_258_86_42 : statsWU 258 86 42 = (417960, 62590800, 23264376, 11065356840) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_260_86_42 : statsWU 260 86 42 = (421830, 63595065, 23485568, 11325964575) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_279_86_42 : statsWU 279 86 42 = (458595, 73521615, 25586892, 14007236025) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_86_42
theorem groupStats_280_86_42 : statsWU 280 86 42 = (460530, 74063415, 25697488, 14158940025) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_280_86_42
theorem groupStats_281_86_42 : statsWU 281 86 42 = (462465, 74607150, 25808084, 14311729560) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_282_86_42 : statsWU 282 86 42 = (464400, 75152820, 25918680, 14465608500) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_283_86_42 : statsWU 283 86 42 = (466335, 75700425, 26029276, 14620580715) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_284_86_42 : statsWU 284 86 42 = (468270, 76249965, 26139872, 14776650075) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_285_86_42 : statsWU 285 86 42 = (470205, 76801440, 26250468, 14933820450) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_286_86_42 : statsWU 286 86 42 = (472140, 77354850, 26361064, 15092095710) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_292_86_42 : statsWU 292 86 42 = (483750, 80715945, 27024640, 16065166575) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)

def baseRank_86_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData468
def tailRank_86_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData190
theorem rank_eq_86_43 : buildWUTables 86 43 = (baseRank_86_43, tailRank_86_43) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_86_43
theorem groupStats_274_86_43 : statsWU 274 86 43 = (449152, 70878412, 25053864, 13271732540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_86_43

def baseRank_86_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData468
def tailRank_86_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData190
theorem rank_eq_86_44 : buildWUTables 86 44 = (baseRank_86_44, tailRank_86_44) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_86_44
theorem groupStats_274_86_44 : statsWU 274 86 44 = (449152, 70878412, 25053864, 13271732540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_86_44

def baseRank_86_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData468
def tailRank_86_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData190
theorem rank_eq_86_45 : buildWUTables 86 45 = (baseRank_86_45, tailRank_86_45) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_86_45
theorem groupStats_274_86_45 : statsWU 274 86 45 = (449152, 70878412, 25053864, 13271732540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_86_45


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q1 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_86_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData468
def tailRank_86_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData190
theorem rank_eq_86_46 : buildWUTables 86 46 = (baseRank_86_46, tailRank_86_46) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_86_46
theorem groupStats_274_86_46 : statsWU 274 86 46 = (449152, 70878412, 25053864, 13271732540) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_86_46

def baseRank_87_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData469
def tailRank_87_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData167
theorem rank_eq_87_40 : buildWUTables 87 40 = (baseRank_87_40, tailRank_87_40) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_87_40
private theorem baseStats_87_40 : tailBase 87 40 = (85608, 5216512, 4283516, 344320952) := by decide +kernel
private theorem plateStats_87_40 : tailPlate 87 40 = (1968, 113488) := by decide +kernel
theorem groupStats_284_87_40 : statsWU 284 87 40 = (475272, 77499184, 26754140, 15025756424) :=
  statsWU_of_cached (by decide) baseStats_87_40 plateStats_87_40 (by decide +kernel)
theorem groupStats_285_87_40 : statsWU 285 87 40 = (477240, 78060064, 26867628, 15185607224) :=
  statsWU_of_cached (by decide) baseStats_87_40 plateStats_87_40 (by decide +kernel)
theorem groupStats_286_87_40 : statsWU 286 87 40 = (479208, 78622912, 26981116, 15346581752) :=
  statsWU_of_cached (by decide) baseStats_87_40 plateStats_87_40 (by decide +kernel)
theorem groupStats_287_87_40 : statsWU 287 87 40 = (481176, 79187728, 27094604, 15508683944) :=
  statsWU_of_cached (by decide) baseStats_87_40 plateStats_87_40 (by decide +kernel)
theorem groupStats_288_87_40 : statsWU 288 87 40 = (483144, 79754512, 27208092, 15671917736) :=
  statsWU_of_cached (by decide) baseStats_87_40 plateStats_87_40 (by decide +kernel)

def baseRank_87_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData470
def tailRank_87_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData175
theorem rank_eq_87_41 : buildWUTables 87 41 = (baseRank_87_41, tailRank_87_41) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_87_41
private theorem baseStats_87_41 : tailBase 87 41 = (85869, 5233403, 4305553, 345455593) := by decide +kernel
private theorem plateStats_87_41 : tailPlate 87 41 = (1974, 113995) := by decide +kernel
theorem groupStats_265_87_41 : statsWU 265 87 41 = (439215, 67422299, 24710658, 12234135109) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_265_87_41
theorem groupStats_266_87_41 : statsWU 266 87 41 = (441189, 67947383, 24824653, 12373807453) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_87_41
theorem groupStats_267_87_41 : statsWU 267 87 41 = (443163, 68474441, 24938648, 12514531939) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_87_41
theorem groupStats_268_87_41 : statsWU 268 87 41 = (445137, 69003473, 25052643, 12656312515) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_87_41
theorem groupStats_269_87_41 : statsWU 269 87 41 = (447111, 69534479, 25166638, 12799153129) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_87_41
theorem groupStats_270_87_41 : statsWU 270 87 41 = (449085, 70067459, 25280633, 12943057729) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_87_41
theorem groupStats_271_87_41 : statsWU 271 87 41 = (451059, 70602413, 25394628, 13088030263) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_87_41
theorem groupStats_272_87_41 : statsWU 272 87 41 = (453033, 71139341, 25508623, 13234074679) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_273_87_41 : statsWU 273 87 41 = (455007, 71678243, 25622618, 13381194925) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_87_41
theorem groupStats_274_87_41 : statsWU 274 87 41 = (456981, 72219119, 25736613, 13529394949) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_87_41
theorem groupStats_275_87_41 : statsWU 275 87 41 = (458955, 72761969, 25850608, 13678678699) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_276_87_41 : statsWU 276 87 41 = (460929, 73306793, 25964603, 13829050123) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_277_87_41 : statsWU 277 87 41 = (462903, 73853591, 26078598, 13980513169) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_278_87_41 : statsWU 278 87 41 = (464877, 74402363, 26192593, 14133071785) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_279_87_41 : statsWU 279 87 41 = (466851, 74953109, 26306588, 14286729919) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_280_87_41 : statsWU 280 87 41 = (468825, 75505829, 26420583, 14441491519) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_281_87_41 : statsWU 281 87 41 = (470799, 76060523, 26534578, 14597360533) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_282_87_41 : statsWU 282 87 41 = (472773, 76617191, 26648573, 14754340909) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_283_87_41 : statsWU 283 87 41 = (474747, 77175833, 26762568, 14912436595) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_284_87_41 : statsWU 284 87 41 = (476721, 77736449, 26876563, 15071651539) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_285_87_41 : statsWU 285 87 41 = (478695, 78299039, 26990558, 15231989689) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_286_87_41 : statsWU 286 87 41 = (480669, 78863603, 27104553, 15393454993) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_287_87_41 : statsWU 287 87 41 = (482643, 79430141, 27218548, 15556051399) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_289_87_41 : statsWU 289 87 41 = (486591, 80569139, 27446538, 15884653309) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)

def baseRank_87_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData471
def tailRank_87_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData183
theorem rank_eq_87_42 : buildWUTables 87 42 = (baseRank_87_42, tailRank_87_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_87_42
private theorem baseStats_87_42 : tailBase 87 42 = (86043, 5244667, 4320425, 346212307) := by decide +kernel
private theorem plateStats_87_42 : tailPlate 87 42 = (1978, 114337) := by decide +kernel
theorem groupStats_265_87_42 : statsWU 265 87 42 = (440105, 67559579, 24786748, 12258982359) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_265_87_42
theorem groupStats_266_87_42 : statsWU 266 87 42 = (442083, 68085727, 24901085, 12398937727) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_87_42
theorem groupStats_267_87_42 : statsWU 267 87 42 = (444061, 68613853, 25015422, 12539947369) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_87_42
theorem groupStats_268_87_42 : statsWU 268 87 42 = (446039, 69143957, 25129759, 12682015241) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_87_42
theorem groupStats_269_87_42 : statsWU 269 87 42 = (448017, 69676039, 25244096, 12825145299) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_87_42
theorem groupStats_270_87_42 : statsWU 270 87 42 = (449995, 70210099, 25358433, 12969341499) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_87_42
theorem groupStats_271_87_42 : statsWU 271 87 42 = (451973, 70746137, 25472770, 13114607797) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_271_87_42
theorem groupStats_272_87_42 : statsWU 272 87 42 = (453951, 71284153, 25587107, 13260948149) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_273_87_42 : statsWU 273 87 42 = (455929, 71824147, 25701444, 13408366511) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_87_42
theorem groupStats_274_87_42 : statsWU 274 87 42 = (457907, 72366119, 25815781, 13556866839) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_87_42
theorem groupStats_275_87_42 : statsWU 275 87 42 = (459885, 72910069, 25930118, 13706453089) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_276_87_42 : statsWU 276 87 42 = (461863, 73455997, 26044455, 13857129217) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_277_87_42 : statsWU 277 87 42 = (463841, 74003903, 26158792, 14008899179) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_278_87_42 : statsWU 278 87 42 = (465819, 74553787, 26273129, 14161766931) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_279_87_42 : statsWU 279 87 42 = (467797, 75105649, 26387466, 14315736429) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_280_87_42 : statsWU 280 87 42 = (469775, 75659489, 26501803, 14470811629) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_281_87_42 : statsWU 281 87 42 = (471753, 76215307, 26616140, 14626996487) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_282_87_42 : statsWU 282 87 42 = (473731, 76773103, 26730477, 14784294959) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_283_87_42 : statsWU 283 87 42 = (475709, 77332877, 26844814, 14942711001) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_284_87_42 : statsWU 284 87 42 = (477687, 77894629, 26959151, 15102248569) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_285_87_42 : statsWU 285 87 42 = (479665, 78458359, 27073488, 15262911619) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_286_87_42 : statsWU 286 87 42 = (481643, 79024067, 27187825, 15424704107) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_287_87_42 : statsWU 287 87 42 = (483621, 79591753, 27302162, 15587629989) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_288_87_42 : statsWU 288 87 42 = (485599, 80161417, 27416499, 15751693221) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_295_87_42 : statsWU 295 87 42 = (499445, 84204449, 28216858, 16932313949) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)

def baseRank_87_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData472
def tailRank_87_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData191
theorem rank_eq_87_43 : buildWUTables 87 43 = (baseRank_87_43, tailRank_87_43) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_87_43
private theorem baseStats_87_43 : tailBase 87 43 = (86130, 5250300, 4327950, 346590750) := by decide +kernel
private theorem plateStats_87_43 : tailPlate 87 43 = (1980, 114510) := by decide +kernel
theorem groupStats_264_87_43 : statsWU 264 87 43 = (438570, 67103520, 24710730, 12132360570) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_264_87_43
theorem groupStats_265_87_43 : statsWU 265 87 43 = (440550, 67628220, 24825240, 12271406070) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_265_87_43
theorem groupStats_266_87_43 : statsWU 266 87 43 = (442530, 68154900, 24939750, 12411502950) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_87_43
theorem groupStats_267_87_43 : statsWU 267 87 43 = (444510, 68683560, 25054260, 12552655170) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_87_43
theorem groupStats_268_87_43 : statsWU 268 87 43 = (446490, 69214200, 25168770, 12694866690) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_87_43
theorem groupStats_269_87_43 : statsWU 269 87 43 = (448470, 69746820, 25283280, 12838141470) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_87_43
theorem groupStats_270_87_43 : statsWU 270 87 43 = (450450, 70281420, 25397790, 12982483470) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_87_43
theorem groupStats_271_87_43 : statsWU 271 87 43 = (452430, 70818000, 25512300, 13127896650) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_272_87_43 : statsWU 272 87 43 = (454410, 71356560, 25626810, 13274384970) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_273_87_43 : statsWU 273 87 43 = (456390, 71897100, 25741320, 13421952390) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_87_43
theorem groupStats_274_87_43 : statsWU 274 87 43 = (458370, 72439620, 25855830, 13570602870) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_275_87_43 : statsWU 275 87 43 = (460350, 72984120, 25970340, 13720340370) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_276_87_43 : statsWU 276 87 43 = (462330, 73530600, 26084850, 13871168850) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_277_87_43 : statsWU 277 87 43 = (464310, 74079060, 26199360, 14023092270) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_278_87_43 : statsWU 278 87 43 = (466290, 74629500, 26313870, 14176114590) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_279_87_43 : statsWU 279 87 43 = (468270, 75181920, 26428380, 14330239770) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_280_87_43 : statsWU 280 87 43 = (470250, 75736320, 26542890, 14485471770) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_281_87_43 : statsWU 281 87 43 = (472230, 76292700, 26657400, 14641814550) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_282_87_43 : statsWU 282 87 43 = (474210, 76851060, 26771910, 14799272070) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_283_87_43 : statsWU 283 87 43 = (476190, 77411400, 26886420, 14957848290) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_284_87_43 : statsWU 284 87 43 = (478170, 77973720, 27000930, 15117547170) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_285_87_43 : statsWU 285 87 43 = (480150, 78538020, 27115440, 15278372670) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_286_87_43 : statsWU 286 87 43 = (482130, 79104300, 27229950, 15440328750) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_287_87_43 : statsWU 287 87 43 = (484110, 79672560, 27344460, 15603419370) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_294_87_43 : statsWU 294 87 43 = (497970, 83705820, 28146030, 16777153470) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q2 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_87_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData472
def tailRank_87_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData191
theorem rank_eq_87_44 : buildWUTables 87 44 = (baseRank_87_44, tailRank_87_44) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_87_44
private theorem baseStats_87_44 : tailBase 87 44 = (86130, 5250300, 4327950, 346590750) := by decide +kernel
private theorem plateStats_87_44 : tailPlate 87 44 = (1980, 114510) := by decide +kernel
theorem groupStats_264_87_44 : statsWU 264 87 44 = (438570, 67103520, 24710730, 12132360570) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_264_87_44
theorem groupStats_265_87_44 : statsWU 265 87 44 = (440550, 67628220, 24825240, 12271406070) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_265_87_44
theorem groupStats_266_87_44 : statsWU 266 87 44 = (442530, 68154900, 24939750, 12411502950) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_87_44
theorem groupStats_267_87_44 : statsWU 267 87 44 = (444510, 68683560, 25054260, 12552655170) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_87_44
theorem groupStats_268_87_44 : statsWU 268 87 44 = (446490, 69214200, 25168770, 12694866690) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_87_44
theorem groupStats_269_87_44 : statsWU 269 87 44 = (448470, 69746820, 25283280, 12838141470) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_87_44
theorem groupStats_270_87_44 : statsWU 270 87 44 = (450450, 70281420, 25397790, 12982483470) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_87_44
theorem groupStats_271_87_44 : statsWU 271 87 44 = (452430, 70818000, 25512300, 13127896650) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_272_87_44 : statsWU 272 87 44 = (454410, 71356560, 25626810, 13274384970) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_273_87_44 : statsWU 273 87 44 = (456390, 71897100, 25741320, 13421952390) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_87_44
theorem groupStats_274_87_44 : statsWU 274 87 44 = (458370, 72439620, 25855830, 13570602870) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_275_87_44 : statsWU 275 87 44 = (460350, 72984120, 25970340, 13720340370) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_276_87_44 : statsWU 276 87 44 = (462330, 73530600, 26084850, 13871168850) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_277_87_44 : statsWU 277 87 44 = (464310, 74079060, 26199360, 14023092270) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_278_87_44 : statsWU 278 87 44 = (466290, 74629500, 26313870, 14176114590) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_279_87_44 : statsWU 279 87 44 = (468270, 75181920, 26428380, 14330239770) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_280_87_44 : statsWU 280 87 44 = (470250, 75736320, 26542890, 14485471770) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_281_87_44 : statsWU 281 87 44 = (472230, 76292700, 26657400, 14641814550) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_282_87_44 : statsWU 282 87 44 = (474210, 76851060, 26771910, 14799272070) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_283_87_44 : statsWU 283 87 44 = (476190, 77411400, 26886420, 14957848290) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_284_87_44 : statsWU 284 87 44 = (478170, 77973720, 27000930, 15117547170) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_285_87_44 : statsWU 285 87 44 = (480150, 78538020, 27115440, 15278372670) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_286_87_44 : statsWU 286 87 44 = (482130, 79104300, 27229950, 15440328750) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_287_87_44 : statsWU 287 87 44 = (484110, 79672560, 27344460, 15603419370) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_294_87_44 : statsWU 294 87 44 = (497970, 83705820, 28146030, 16777153470) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)

def baseRank_87_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData472
def tailRank_87_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData191
theorem rank_eq_87_45 : buildWUTables 87 45 = (baseRank_87_45, tailRank_87_45) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_87_45
private theorem baseStats_87_45 : tailBase 87 45 = (86130, 5250300, 4327950, 346590750) := by decide +kernel
private theorem plateStats_87_45 : tailPlate 87 45 = (1980, 114510) := by decide +kernel
theorem groupStats_264_87_45 : statsWU 264 87 45 = (438570, 67103520, 24710730, 12132360570) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_264_87_45
theorem groupStats_265_87_45 : statsWU 265 87 45 = (440550, 67628220, 24825240, 12271406070) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_265_87_45
theorem groupStats_266_87_45 : statsWU 266 87 45 = (442530, 68154900, 24939750, 12411502950) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_87_45
theorem groupStats_267_87_45 : statsWU 267 87 45 = (444510, 68683560, 25054260, 12552655170) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_87_45
theorem groupStats_268_87_45 : statsWU 268 87 45 = (446490, 69214200, 25168770, 12694866690) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_87_45
theorem groupStats_269_87_45 : statsWU 269 87 45 = (448470, 69746820, 25283280, 12838141470) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_87_45
theorem groupStats_270_87_45 : statsWU 270 87 45 = (450450, 70281420, 25397790, 12982483470) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_87_45
theorem groupStats_271_87_45 : statsWU 271 87 45 = (452430, 70818000, 25512300, 13127896650) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_272_87_45 : statsWU 272 87 45 = (454410, 71356560, 25626810, 13274384970) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_273_87_45 : statsWU 273 87 45 = (456390, 71897100, 25741320, 13421952390) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_87_45
theorem groupStats_274_87_45 : statsWU 274 87 45 = (458370, 72439620, 25855830, 13570602870) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_275_87_45 : statsWU 275 87 45 = (460350, 72984120, 25970340, 13720340370) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_276_87_45 : statsWU 276 87 45 = (462330, 73530600, 26084850, 13871168850) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_277_87_45 : statsWU 277 87 45 = (464310, 74079060, 26199360, 14023092270) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_278_87_45 : statsWU 278 87 45 = (466290, 74629500, 26313870, 14176114590) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_279_87_45 : statsWU 279 87 45 = (468270, 75181920, 26428380, 14330239770) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_280_87_45 : statsWU 280 87 45 = (470250, 75736320, 26542890, 14485471770) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_281_87_45 : statsWU 281 87 45 = (472230, 76292700, 26657400, 14641814550) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_282_87_45 : statsWU 282 87 45 = (474210, 76851060, 26771910, 14799272070) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_283_87_45 : statsWU 283 87 45 = (476190, 77411400, 26886420, 14957848290) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_284_87_45 : statsWU 284 87 45 = (478170, 77973720, 27000930, 15117547170) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_285_87_45 : statsWU 285 87 45 = (480150, 78538020, 27115440, 15278372670) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_286_87_45 : statsWU 286 87 45 = (482130, 79104300, 27229950, 15440328750) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_287_87_45 : statsWU 287 87 45 = (484110, 79672560, 27344460, 15603419370) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_294_87_45 : statsWU 294 87 45 = (497970, 83705820, 28146030, 16777153470) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)

def baseRank_87_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData472
def tailRank_87_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData191
theorem rank_eq_87_46 : buildWUTables 87 46 = (baseRank_87_46, tailRank_87_46) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_87_46
private theorem baseStats_87_46 : tailBase 87 46 = (86130, 5250300, 4327950, 346590750) := by decide +kernel
private theorem plateStats_87_46 : tailPlate 87 46 = (1980, 114510) := by decide +kernel
theorem groupStats_264_87_46 : statsWU 264 87 46 = (438570, 67103520, 24710730, 12132360570) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_264_87_46
theorem groupStats_265_87_46 : statsWU 265 87 46 = (440550, 67628220, 24825240, 12271406070) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_265_87_46
theorem groupStats_266_87_46 : statsWU 266 87 46 = (442530, 68154900, 24939750, 12411502950) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_87_46
theorem groupStats_267_87_46 : statsWU 267 87 46 = (444510, 68683560, 25054260, 12552655170) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_87_46
theorem groupStats_268_87_46 : statsWU 268 87 46 = (446490, 69214200, 25168770, 12694866690) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_87_46
theorem groupStats_269_87_46 : statsWU 269 87 46 = (448470, 69746820, 25283280, 12838141470) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_87_46
theorem groupStats_270_87_46 : statsWU 270 87 46 = (450450, 70281420, 25397790, 12982483470) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_270_87_46
theorem groupStats_271_87_46 : statsWU 271 87 46 = (452430, 70818000, 25512300, 13127896650) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_272_87_46 : statsWU 272 87 46 = (454410, 71356560, 25626810, 13274384970) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_273_87_46 : statsWU 273 87 46 = (456390, 71897100, 25741320, 13421952390) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_273_87_46
theorem groupStats_274_87_46 : statsWU 274 87 46 = (458370, 72439620, 25855830, 13570602870) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_275_87_46 : statsWU 275 87 46 = (460350, 72984120, 25970340, 13720340370) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_276_87_46 : statsWU 276 87 46 = (462330, 73530600, 26084850, 13871168850) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_277_87_46 : statsWU 277 87 46 = (464310, 74079060, 26199360, 14023092270) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_278_87_46 : statsWU 278 87 46 = (466290, 74629500, 26313870, 14176114590) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_279_87_46 : statsWU 279 87 46 = (468270, 75181920, 26428380, 14330239770) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_280_87_46 : statsWU 280 87 46 = (470250, 75736320, 26542890, 14485471770) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_281_87_46 : statsWU 281 87 46 = (472230, 76292700, 26657400, 14641814550) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_282_87_46 : statsWU 282 87 46 = (474210, 76851060, 26771910, 14799272070) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_283_87_46 : statsWU 283 87 46 = (476190, 77411400, 26886420, 14957848290) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_284_87_46 : statsWU 284 87 46 = (478170, 77973720, 27000930, 15117547170) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_285_87_46 : statsWU 285 87 46 = (480150, 78538020, 27115440, 15278372670) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_286_87_46 : statsWU 286 87 46 = (482130, 79104300, 27229950, 15440328750) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_287_87_46 : statsWU 287 87 46 = (484110, 79672560, 27344460, 15603419370) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)

def baseRank_88_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData473
def tailRank_88_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData168
theorem rank_eq_88_40 : buildWUTables 88 40 = (baseRank_88_40, tailRank_88_40) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_88_40
theorem groupStats_239_88_40 : statsWU 239 88 40 = (393764, 55376076, 22267756, 9114865144) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_239_88_40

def baseRank_88_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData474
def tailRank_88_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData176
theorem rank_eq_88_41 : buildWUTables 88 41 = (baseRank_88_41, tailRank_88_41) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_88_41
private theorem baseStats_88_41 : tailBase 88 41 = (88704, 5468568, 4495316, 365151528) := by decide +kernel
private theorem plateStats_88_41 : tailPlate 88 41 = (2016, 117691) := by decide +kernel
theorem groupStats_264_88_41 : statsWU 264 88 41 = (445536, 68271000, 25326623, 12349948968) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_88_41
theorem groupStats_265_88_41 : statsWU 265 88 41 = (447552, 68805240, 25444314, 12491522568) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_88_41
theorem groupStats_266_88_41 : statsWU 266 88 41 = (449568, 69341496, 25562005, 12634166664) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_88_41
theorem groupStats_267_88_41 : statsWU 267 88 41 = (451584, 69879768, 25679696, 12777885288) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_88_41
theorem groupStats_268_88_41 : statsWU 268 88 41 = (453600, 70420056, 25797387, 12922682472) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_269_88_41 : statsWU 269 88 41 = (455616, 70962360, 25915078, 13068562248) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_270_88_41 : statsWU 270 88 41 = (457632, 71506680, 26032769, 13215528648) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_271_88_41 : statsWU 271 88 41 = (459648, 72053016, 26150460, 13363585704) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_272_88_41 : statsWU 272 88 41 = (461664, 72601368, 26268151, 13512737448) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_273_88_41 : statsWU 273 88 41 = (463680, 73151736, 26385842, 13662987912) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_274_88_41 : statsWU 274 88 41 = (465696, 73704120, 26503533, 13814341128) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_275_88_41 : statsWU 275 88 41 = (467712, 74258520, 26621224, 13966801128) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_276_88_41 : statsWU 276 88 41 = (469728, 74814936, 26738915, 14120371944) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_277_88_41 : statsWU 277 88 41 = (471744, 75373368, 26856606, 14275057608) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_278_88_41 : statsWU 278 88 41 = (473760, 75933816, 26974297, 14430862152) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_279_88_41 : statsWU 279 88 41 = (475776, 76496280, 27091988, 14587789608) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_280_88_41 : statsWU 280 88 41 = (477792, 77060760, 27209679, 14745844008) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_281_88_41 : statsWU 281 88 41 = (479808, 77627256, 27327370, 14905029384) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_282_88_41 : statsWU 282 88 41 = (481824, 78195768, 27445061, 15065349768) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_283_88_41 : statsWU 283 88 41 = (483840, 78766296, 27562752, 15226809192) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_284_88_41 : statsWU 284 88 41 = (485856, 79338840, 27680443, 15389411688) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_285_88_41 : statsWU 285 88 41 = (487872, 79913400, 27798134, 15553161288) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_286_88_41 : statsWU 286 88 41 = (489888, 80489976, 27915825, 15718062024) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_287_88_41 : statsWU 287 88 41 = (491904, 81068568, 28033516, 15884117928) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_288_88_41 : statsWU 288 88 41 = (493920, 81649176, 28151207, 16051333032) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_291_88_41 : statsWU 291 88 41 = (499968, 83403096, 28504280, 16559973864) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_88_41
theorem groupStats_292_88_41 : statsWU 292 88 41 = (501984, 83991768, 28621971, 16731866088) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_88_41
theorem groupStats_297_88_41 : statsWU 297 88 41 = (512064, 86965368, 29210426, 17609098248) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_298_88_41 : statsWU 298 88 41 = (514080, 87566136, 29328117, 17788127112) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_299_88_41 : statsWU 299 88 41 = (516096, 88168920, 29445808, 17968359528) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q3 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_88_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData475
def tailRank_88_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData184
theorem rank_eq_88_42 : buildWUTables 88 42 = (baseRank_88_42, tailRank_88_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_88_42
private theorem baseStats_88_42 : tailBase 88 42 = (88924, 5482973, 4514226, 366130423) := by decide +kernel
private theorem plateStats_88_42 : tailPlate 88 42 = (2021, 118121) := by decide +kernel
theorem groupStats_264_88_42 : statsWU 264 88 42 = (446641, 68441165, 25421643, 12380652063) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_88_42
theorem groupStats_265_88_42 : statsWU 265 88 42 = (448662, 68976730, 25539764, 12522576788) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_88_42
theorem groupStats_266_88_42 : statsWU 266 88 42 = (450683, 69514316, 25657885, 12665574664) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_88_42
theorem groupStats_267_88_42 : statsWU 267 88 42 = (452704, 70053923, 25776006, 12809649733) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_268_88_42 : statsWU 268 88 42 = (454725, 70595551, 25894127, 12954806037) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_269_88_42 : statsWU 269 88 42 = (456746, 71139200, 26012248, 13101047618) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_88_42
theorem groupStats_270_88_42 : statsWU 270 88 42 = (458767, 71684870, 26130369, 13248378518) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_271_88_42 : statsWU 271 88 42 = (460788, 72232561, 26248490, 13396802779) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_272_88_42 : statsWU 272 88 42 = (462809, 72782273, 26366611, 13546324443) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_273_88_42 : statsWU 273 88 42 = (464830, 73334006, 26484732, 13696947552) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_274_88_42 : statsWU 274 88 42 = (466851, 73887760, 26602853, 13848676148) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_275_88_42 : statsWU 275 88 42 = (468872, 74443535, 26720974, 14001514273) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_276_88_42 : statsWU 276 88 42 = (470893, 75001331, 26839095, 14155465969) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_277_88_42 : statsWU 277 88 42 = (472914, 75561148, 26957216, 14310535278) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_278_88_42 : statsWU 278 88 42 = (474935, 76122986, 27075337, 14466726242) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_279_88_42 : statsWU 279 88 42 = (476956, 76686845, 27193458, 14624042903) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_280_88_42 : statsWU 280 88 42 = (478977, 77252725, 27311579, 14782489303) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_281_88_42 : statsWU 281 88 42 = (480998, 77820626, 27429700, 14942069484) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_282_88_42 : statsWU 282 88 42 = (483019, 78390548, 27547821, 15102787488) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_283_88_42 : statsWU 283 88 42 = (485040, 78962491, 27665942, 15264647357) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_284_88_42 : statsWU 284 88 42 = (487061, 79536455, 27784063, 15427653133) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_285_88_42 : statsWU 285 88 42 = (489082, 80112440, 27902184, 15591808858) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_286_88_42 : statsWU 286 88 42 = (491103, 80690446, 28020305, 15757118574) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_287_88_42 : statsWU 287 88 42 = (493124, 81270473, 28138426, 15923586323) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_288_88_42 : statsWU 288 88 42 = (495145, 81852521, 28256547, 16091216147) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_289_88_42 : statsWU 289 88 42 = (497166, 82436590, 28374668, 16260012088) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_291_88_42 : statsWU 291 88 42 = (501208, 83610791, 28610910, 16601118489) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_291_88_42
theorem groupStats_292_88_42 : statsWU 292 88 42 = (503229, 84200923, 28729031, 16773437033) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_292_88_42
theorem groupStats_297_88_42 : statsWU 297 88 42 = (513334, 87181898, 29319636, 17652844868) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_298_88_42 : statsWU 298 88 42 = (515355, 87784156, 29437757, 17832317752) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)

def baseRank_88_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData476
def tailRank_88_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData192
theorem rank_eq_88_43 : buildWUTables 88 43 = (baseRank_88_43, tailRank_88_43) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_88_43
private theorem baseStats_88_43 : tailBase 88 43 = (89056, 5491618, 4525708, 366717934) := by decide +kernel
private theorem plateStats_88_43 : tailPlate 88 43 = (2024, 118382) := by decide +kernel
theorem groupStats_264_88_43 : statsWU 264 88 43 = (447304, 68543266, 25479322, 12399074094) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_88_43
theorem groupStats_265_88_43 : statsWU 265 88 43 = (449328, 69079626, 25597704, 12541209494) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_88_43
theorem groupStats_266_88_43 : statsWU 266 88 43 = (451352, 69618010, 25716086, 12684419638) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_88_43
theorem groupStats_267_88_43 : statsWU 267 88 43 = (453376, 70158418, 25834468, 12828708574) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_268_88_43 : statsWU 268 88 43 = (455400, 70700850, 25952850, 12974080350) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_88_43
theorem groupStats_269_88_43 : statsWU 269 88 43 = (457424, 71245306, 26071232, 13120539014) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_88_43
theorem groupStats_270_88_43 : statsWU 270 88 43 = (459448, 71791786, 26189614, 13268088614) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_271_88_43 : statsWU 271 88 43 = (461472, 72340290, 26307996, 13416733198) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_272_88_43 : statsWU 272 88 43 = (463496, 72890818, 26426378, 13566476814) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_273_88_43 : statsWU 273 88 43 = (465520, 73443370, 26544760, 13717323510) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_274_88_43 : statsWU 274 88 43 = (467544, 73997946, 26663142, 13869277334) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_275_88_43 : statsWU 275 88 43 = (469568, 74554546, 26781524, 14022342334) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_276_88_43 : statsWU 276 88 43 = (471592, 75113170, 26899906, 14176522558) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_277_88_43 : statsWU 277 88 43 = (473616, 75673818, 27018288, 14331822054) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_278_88_43 : statsWU 278 88 43 = (475640, 76236490, 27136670, 14488244870) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_279_88_43 : statsWU 279 88 43 = (477664, 76801186, 27255052, 14645795054) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_280_88_43 : statsWU 280 88 43 = (479688, 77367906, 27373434, 14804476654) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_281_88_43 : statsWU 281 88 43 = (481712, 77936650, 27491816, 14964293718) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_282_88_43 : statsWU 282 88 43 = (483736, 78507418, 27610198, 15125250294) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_283_88_43 : statsWU 283 88 43 = (485760, 79080210, 27728580, 15287350430) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_284_88_43 : statsWU 284 88 43 = (487784, 79655026, 27846962, 15450598174) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_88_43
theorem groupStats_285_88_43 : statsWU 285 88 43 = (489808, 80231866, 27965344, 15614997574) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_286_88_43 : statsWU 286 88 43 = (491832, 80810730, 28083726, 15780552678) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_287_88_43 : statsWU 287 88 43 = (493856, 81391618, 28202108, 15947267534) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_288_88_43 : statsWU 288 88 43 = (495880, 81974530, 28320490, 16115146190) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_296_88_43 : statsWU 296 88 43 = (512072, 86710690, 29267546, 17500557998) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_297_88_43 : statsWU 297 88 43 = (514096, 87311818, 29385928, 17679093014) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)

def baseRank_88_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData477
def tailRank_88_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData198
theorem rank_eq_88_44 : buildWUTables 88 44 = (baseRank_88_44, tailRank_88_44) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_88_44
private theorem baseStats_88_44 : tailBase 88 44 = (89100, 5494500, 4529580, 366913800) := by decide +kernel
private theorem plateStats_88_44 : tailPlate 88 44 = (2025, 118470) := by decide +kernel
theorem groupStats_264_88_44 : statsWU 264 88 44 = (447525, 68577300, 25498770, 12405214800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_88_44
theorem groupStats_265_88_44 : statsWU 265 88 44 = (449550, 69113925, 25617240, 12547420425) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_88_44
theorem groupStats_266_88_44 : statsWU 266 88 44 = (451575, 69652575, 25735710, 12690701325) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_267_88_44 : statsWU 267 88 44 = (453600, 70193250, 25854180, 12835061550) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_268_88_44 : statsWU 268 88 44 = (455625, 70735950, 25972650, 12980505150) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_88_44
theorem groupStats_269_88_44 : statsWU 269 88 44 = (457650, 71280675, 26091120, 13127036175) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_88_44
theorem groupStats_270_88_44 : statsWU 270 88 44 = (459675, 71827425, 26209590, 13274658675) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_271_88_44 : statsWU 271 88 44 = (461700, 72376200, 26328060, 13423376700) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_272_88_44 : statsWU 272 88 44 = (463725, 72927000, 26446530, 13573194300) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_273_88_44 : statsWU 273 88 44 = (465750, 73479825, 26565000, 13724115525) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_274_88_44 : statsWU 274 88 44 = (467775, 74034675, 26683470, 13876144425) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_275_88_44 : statsWU 275 88 44 = (469800, 74591550, 26801940, 14029285050) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_276_88_44 : statsWU 276 88 44 = (471825, 75150450, 26920410, 14183541450) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_277_88_44 : statsWU 277 88 44 = (473850, 75711375, 27038880, 14338917675) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_278_88_44 : statsWU 278 88 44 = (475875, 76274325, 27157350, 14495417775) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_279_88_44 : statsWU 279 88 44 = (477900, 76839300, 27275820, 14653045800) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_280_88_44 : statsWU 280 88 44 = (479925, 77406300, 27394290, 14811805800) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_281_88_44 : statsWU 281 88 44 = (481950, 77975325, 27512760, 14971701825) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_282_88_44 : statsWU 282 88 44 = (483975, 78546375, 27631230, 15132737925) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_283_88_44 : statsWU 283 88 44 = (486000, 79119450, 27749700, 15294918150) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_284_88_44 : statsWU 284 88 44 = (488025, 79694550, 27868170, 15458246550) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_285_88_44 : statsWU 285 88 44 = (490050, 80271675, 27986640, 15622727175) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_286_88_44 : statsWU 286 88 44 = (492075, 80850825, 28105110, 15788364075) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_287_88_44 : statsWU 287 88 44 = (494100, 81432000, 28223580, 15955161300) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_288_88_44 : statsWU 288 88 44 = (496125, 82015200, 28342050, 16123122900) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_288_88_44
theorem groupStats_296_88_44 : statsWU 296 88 44 = (512325, 86753700, 29289810, 17509219200) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)

def baseRank_88_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData477
def tailRank_88_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData198
theorem rank_eq_88_45 : buildWUTables 88 45 = (baseRank_88_45, tailRank_88_45) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_88_45
private theorem baseStats_88_45 : tailBase 88 45 = (89100, 5494500, 4529580, 366913800) := by decide +kernel
private theorem plateStats_88_45 : tailPlate 88 45 = (2025, 118470) := by decide +kernel
theorem groupStats_264_88_45 : statsWU 264 88 45 = (447525, 68577300, 25498770, 12405214800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_88_45
theorem groupStats_265_88_45 : statsWU 265 88 45 = (449550, 69113925, 25617240, 12547420425) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_88_45
theorem groupStats_266_88_45 : statsWU 266 88 45 = (451575, 69652575, 25735710, 12690701325) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_267_88_45 : statsWU 267 88 45 = (453600, 70193250, 25854180, 12835061550) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_268_88_45 : statsWU 268 88 45 = (455625, 70735950, 25972650, 12980505150) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_88_45
theorem groupStats_269_88_45 : statsWU 269 88 45 = (457650, 71280675, 26091120, 13127036175) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_88_45
theorem groupStats_270_88_45 : statsWU 270 88 45 = (459675, 71827425, 26209590, 13274658675) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_271_88_45 : statsWU 271 88 45 = (461700, 72376200, 26328060, 13423376700) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_272_88_45 : statsWU 272 88 45 = (463725, 72927000, 26446530, 13573194300) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_273_88_45 : statsWU 273 88 45 = (465750, 73479825, 26565000, 13724115525) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_274_88_45 : statsWU 274 88 45 = (467775, 74034675, 26683470, 13876144425) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_275_88_45 : statsWU 275 88 45 = (469800, 74591550, 26801940, 14029285050) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_276_88_45 : statsWU 276 88 45 = (471825, 75150450, 26920410, 14183541450) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_277_88_45 : statsWU 277 88 45 = (473850, 75711375, 27038880, 14338917675) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_278_88_45 : statsWU 278 88 45 = (475875, 76274325, 27157350, 14495417775) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_279_88_45 : statsWU 279 88 45 = (477900, 76839300, 27275820, 14653045800) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_280_88_45 : statsWU 280 88 45 = (479925, 77406300, 27394290, 14811805800) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_281_88_45 : statsWU 281 88 45 = (481950, 77975325, 27512760, 14971701825) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_282_88_45 : statsWU 282 88 45 = (483975, 78546375, 27631230, 15132737925) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_283_88_45 : statsWU 283 88 45 = (486000, 79119450, 27749700, 15294918150) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_284_88_45 : statsWU 284 88 45 = (488025, 79694550, 27868170, 15458246550) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_285_88_45 : statsWU 285 88 45 = (490050, 80271675, 27986640, 15622727175) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_286_88_45 : statsWU 286 88 45 = (492075, 80850825, 28105110, 15788364075) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_287_88_45 : statsWU 287 88 45 = (494100, 81432000, 28223580, 15955161300) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_288_88_45 : statsWU 288 88 45 = (496125, 82015200, 28342050, 16123122900) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_288_88_45

def baseRank_88_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData477
def tailRank_88_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData198
theorem rank_eq_88_46 : buildWUTables 88 46 = (baseRank_88_46, tailRank_88_46) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_88_46
private theorem baseStats_88_46 : tailBase 88 46 = (89100, 5494500, 4529580, 366913800) := by decide +kernel
private theorem plateStats_88_46 : tailPlate 88 46 = (2025, 118470) := by decide +kernel
theorem groupStats_264_88_46 : statsWU 264 88 46 = (447525, 68577300, 25498770, 12405214800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_88_46
theorem groupStats_265_88_46 : statsWU 265 88 46 = (449550, 69113925, 25617240, 12547420425) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_88_46
theorem groupStats_266_88_46 : statsWU 266 88 46 = (451575, 69652575, 25735710, 12690701325) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_267_88_46 : statsWU 267 88 46 = (453600, 70193250, 25854180, 12835061550) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_268_88_46 : statsWU 268 88 46 = (455625, 70735950, 25972650, 12980505150) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_88_46
theorem groupStats_269_88_46 : statsWU 269 88 46 = (457650, 71280675, 26091120, 13127036175) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_88_46
theorem groupStats_270_88_46 : statsWU 270 88 46 = (459675, 71827425, 26209590, 13274658675) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_271_88_46 : statsWU 271 88 46 = (461700, 72376200, 26328060, 13423376700) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_272_88_46 : statsWU 272 88 46 = (463725, 72927000, 26446530, 13573194300) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_273_88_46 : statsWU 273 88 46 = (465750, 73479825, 26565000, 13724115525) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_274_88_46 : statsWU 274 88 46 = (467775, 74034675, 26683470, 13876144425) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_275_88_46 : statsWU 275 88 46 = (469800, 74591550, 26801940, 14029285050) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_276_88_46 : statsWU 276 88 46 = (471825, 75150450, 26920410, 14183541450) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_277_88_46 : statsWU 277 88 46 = (473850, 75711375, 27038880, 14338917675) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_278_88_46 : statsWU 278 88 46 = (475875, 76274325, 27157350, 14495417775) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_279_88_46 : statsWU 279 88 46 = (477900, 76839300, 27275820, 14653045800) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_280_88_46 : statsWU 280 88 46 = (479925, 77406300, 27394290, 14811805800) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_281_88_46 : statsWU 281 88 46 = (481950, 77975325, 27512760, 14971701825) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_282_88_46 : statsWU 282 88 46 = (483975, 78546375, 27631230, 15132737925) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_283_88_46 : statsWU 283 88 46 = (486000, 79119450, 27749700, 15294918150) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_284_88_46 : statsWU 284 88 46 = (488025, 79694550, 27868170, 15458246550) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_285_88_46 : statsWU 285 88 46 = (490050, 80271675, 27986640, 15622727175) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_286_88_46 : statsWU 286 88 46 = (492075, 80850825, 28105110, 15788364075) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_287_88_46 : statsWU 287 88 46 = (494100, 81432000, 28223580, 15955161300) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_288_88_46 : statsWU 288 88 46 = (496125, 82015200, 28342050, 16123122900) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_288_88_46


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece3

section BundlePiece4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q4 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_89_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData480
def tailRank_89_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData185
theorem rank_eq_89_42 : buildWUTables 89 42 = (baseRank_89_42, tailRank_89_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_89_42
private theorem baseStats_89_42 : tailBase 89 42 = (91848, 5727944, 4712714, 386861024) := by decide +kernel
private theorem plateStats_89_42 : tailPlate 89 42 = (2064, 121948) := by decide +kernel
theorem groupStats_270_89_42 : statsWU 270 89 42 = (467496, 73156760, 26907250, 13527215888) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)
theorem groupStats_271_89_42 : statsWU 271 89 42 = (469560, 73716104, 27029198, 13678798112) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)
theorem groupStats_272_89_42 : statsWU 272 89 42 = (471624, 74277512, 27151146, 13831501088) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)
theorem groupStats_273_89_42 : statsWU 273 89 42 = (473688, 74840984, 27273094, 13985328944) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)
theorem groupStats_274_89_42 : statsWU 274 89 42 = (475752, 75406520, 27395042, 14140285808) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)
theorem groupStats_275_89_42 : statsWU 275 89 42 = (477816, 75974120, 27516990, 14296375808) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)
theorem groupStats_276_89_42 : statsWU 276 89 42 = (479880, 76543784, 27638938, 14453603072) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)
theorem groupStats_277_89_42 : statsWU 277 89 42 = (481944, 77115512, 27760886, 14611971728) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)
theorem groupStats_278_89_42 : statsWU 278 89 42 = (484008, 77689304, 27882834, 14771485904) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)
theorem groupStats_279_89_42 : statsWU 279 89 42 = (486072, 78265160, 28004782, 14932149728) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)
theorem groupStats_280_89_42 : statsWU 280 89 42 = (488136, 78843080, 28126730, 15093967328) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)
theorem groupStats_281_89_42 : statsWU 281 89 42 = (490200, 79423064, 28248678, 15256942832) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)
theorem groupStats_282_89_42 : statsWU 282 89 42 = (492264, 80005112, 28370626, 15421080368) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)
theorem groupStats_283_89_42 : statsWU 283 89 42 = (494328, 80589224, 28492574, 15586384064) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)
theorem groupStats_286_89_42 : statsWU 286 89 42 = (500520, 82353944, 28858418, 16089333392) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_89_42
theorem groupStats_287_89_42 : statsWU 287 89 42 = (502584, 82946312, 28980366, 16259343008) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_89_42
theorem groupStats_288_89_42 : statsWU 288 89 42 = (504648, 83540744, 29102314, 16430539424) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_89_42
theorem groupStats_289_89_42 : statsWU 289 89 42 = (506712, 84137240, 29224262, 16602926768) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)
theorem groupStats_290_89_42 : statsWU 290 89 42 = (508776, 84735800, 29346210, 16776509168) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)
theorem groupStats_294_89_42 : statsWU 294 89 42 = (517032, 87150680, 29834002, 17482871888) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)
theorem groupStats_295_89_42 : statsWU 295 89 42 = (519096, 87759560, 29955950, 17662491488) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)
theorem groupStats_296_89_42 : statsWU 296 89 42 = (521160, 88370504, 30077898, 17843330912) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)
theorem groupStats_297_89_42 : statsWU 297 89 42 = (523224, 88983512, 30199846, 18025394288) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)
theorem groupStats_298_89_42 : statsWU 298 89 42 = (525288, 89598584, 30321794, 18208685744) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)
theorem groupStats_299_89_42 : statsWU 299 89 42 = (527352, 90215720, 30443742, 18393209408) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)

def baseRank_89_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData481
def tailRank_89_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData193
theorem rank_eq_89_43 : buildWUTables 89 43 = (baseRank_89_43, tailRank_89_43) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_89_43
private theorem baseStats_89_43 : tailBase 89 43 = (92026, 5739734, 4728284, 387671416) := by decide +kernel
private theorem plateStats_89_43 : tailPlate 89 43 = (2068, 122298) := by decide +kernel
theorem groupStats_269_89_43 : statsWU 269 89 43 = (466334, 72740866, 26864222, 13402734884) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)
theorem groupStats_270_89_43 : statsWU 270 89 43 = (468402, 73299226, 26986520, 13553492084) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)
theorem groupStats_271_89_43 : statsWU 271 89 43 = (470470, 73859654, 27108818, 13705368072) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)
theorem groupStats_272_89_43 : statsWU 272 89 43 = (472538, 74422150, 27231116, 13858366984) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)
theorem groupStats_273_89_43 : statsWU 273 89 43 = (474606, 74986714, 27353414, 14012492956) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)
theorem groupStats_274_89_43 : statsWU 274 89 43 = (476674, 75553346, 27475712, 14167750124) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)
theorem groupStats_275_89_43 : statsWU 275 89 43 = (478742, 76122046, 27598010, 14324142624) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)
theorem groupStats_276_89_43 : statsWU 276 89 43 = (480810, 76692814, 27720308, 14481674592) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)
theorem groupStats_277_89_43 : statsWU 277 89 43 = (482878, 77265650, 27842606, 14640350164) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)
theorem groupStats_278_89_43 : statsWU 278 89 43 = (484946, 77840554, 27964904, 14800173476) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)
theorem groupStats_279_89_43 : statsWU 279 89 43 = (487014, 78417526, 28087202, 14961148664) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)
theorem groupStats_280_89_43 : statsWU 280 89 43 = (489082, 78996566, 28209500, 15123279864) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)
theorem groupStats_281_89_43 : statsWU 281 89 43 = (491150, 79577674, 28331798, 15286571212) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)
theorem groupStats_282_89_43 : statsWU 282 89 43 = (493218, 80160850, 28454096, 15451026844) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)
theorem groupStats_283_89_43 : statsWU 283 89 43 = (495286, 80746094, 28576394, 15616650896) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)
theorem groupStats_286_89_43 : statsWU 286 89 43 = (501490, 82514234, 28943288, 16120574932) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_89_43
theorem groupStats_287_89_43 : statsWU 287 89 43 = (503558, 83107750, 29065586, 16290914024) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_89_43
theorem groupStats_288_89_43 : statsWU 288 89 43 = (505626, 83703334, 29187884, 16462442216) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)
theorem groupStats_289_89_43 : statsWU 289 89 43 = (507694, 84300986, 29310182, 16635163644) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)
theorem groupStats_290_89_43 : statsWU 290 89 43 = (509762, 84900706, 29432480, 16809082444) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_290_89_43
theorem groupStats_291_89_43 : statsWU 291 89 43 = (511830, 85502494, 29554778, 16984202752) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)
theorem groupStats_294_89_43 : statsWU 294 89 43 = (518034, 87320266, 29921672, 17516814084) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)
theorem groupStats_295_89_43 : statsWU 295 89 43 = (520102, 87930326, 30043970, 17696781784) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)
theorem groupStats_296_89_43 : statsWU 296 89 43 = (522170, 88542454, 30166268, 17877971672) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)
theorem groupStats_297_89_43 : statsWU 297 89 43 = (524238, 89156650, 30288566, 18060387884) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)
theorem groupStats_298_89_43 : statsWU 298 89 43 = (526306, 89772914, 30410864, 18244034556) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)

def baseRank_89_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData482
def tailRank_89_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData199
theorem rank_eq_89_44 : buildWUTables 89 44 = (baseRank_89_44, tailRank_89_44) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_89_44
private theorem baseStats_89_44 : tailBase 89 44 = (92115, 5745630, 4736160, 388076700) := by decide +kernel
private theorem plateStats_89_44 : tailPlate 89 44 = (2070, 122475) := by decide +kernel
theorem groupStats_268_89_44 : statsWU 268 89 44 = (464715, 72254730, 26781660, 13265940000) :=
  statsWU_of_cached (by decide) baseStats_89_44 plateStats_89_44 (by decide +kernel)
theorem groupStats_269_89_44 : statsWU 269 89 44 = (466785, 72811560, 26904135, 13415727270) :=
  statsWU_of_cached (by decide) baseStats_89_44 plateStats_89_44 (by decide +kernel)
theorem groupStats_270_89_44 : statsWU 270 89 44 = (468855, 73370460, 27026610, 13566630270) :=
  statsWU_of_cached (by decide) baseStats_89_44 plateStats_89_44 (by decide +kernel)
theorem groupStats_271_89_44 : statsWU 271 89 44 = (470925, 73931430, 27149085, 13718653140) :=
  statsWU_of_cached (by decide) baseStats_89_44 plateStats_89_44 (by decide +kernel)
theorem groupStats_272_89_44 : statsWU 272 89 44 = (472995, 74494470, 27271560, 13871800020) :=
  statsWU_of_cached (by decide) baseStats_89_44 plateStats_89_44 (by decide +kernel)
theorem groupStats_273_89_44 : statsWU 273 89 44 = (475065, 75059580, 27394035, 14026075050) :=
  statsWU_of_cached (by decide) baseStats_89_44 plateStats_89_44 (by decide +kernel)
theorem groupStats_274_89_44 : statsWU 274 89 44 = (477135, 75626760, 27516510, 14181482370) :=
  statsWU_of_cached (by decide) baseStats_89_44 plateStats_89_44 (by decide +kernel)
theorem groupStats_275_89_44 : statsWU 275 89 44 = (479205, 76196010, 27638985, 14338026120) :=
  statsWU_of_cached (by decide) baseStats_89_44 plateStats_89_44 (by decide +kernel)
theorem groupStats_276_89_44 : statsWU 276 89 44 = (481275, 76767330, 27761460, 14495710440) :=
  statsWU_of_cached (by decide) baseStats_89_44 plateStats_89_44 (by decide +kernel)
theorem groupStats_277_89_44 : statsWU 277 89 44 = (483345, 77340720, 27883935, 14654539470) :=
  statsWU_of_cached (by decide) baseStats_89_44 plateStats_89_44 (by decide +kernel)
theorem groupStats_278_89_44 : statsWU 278 89 44 = (485415, 77916180, 28006410, 14814517350) :=
  statsWU_of_cached (by decide) baseStats_89_44 plateStats_89_44 (by decide +kernel)
theorem groupStats_279_89_44 : statsWU 279 89 44 = (487485, 78493710, 28128885, 14975648220) :=
  statsWU_of_cached (by decide) baseStats_89_44 plateStats_89_44 (by decide +kernel)
theorem groupStats_280_89_44 : statsWU 280 89 44 = (489555, 79073310, 28251360, 15137936220) :=
  statsWU_of_cached (by decide) baseStats_89_44 plateStats_89_44 (by decide +kernel)
theorem groupStats_281_89_44 : statsWU 281 89 44 = (491625, 79654980, 28373835, 15301385490) :=
  statsWU_of_cached (by decide) baseStats_89_44 plateStats_89_44 (by decide +kernel)
theorem groupStats_282_89_44 : statsWU 282 89 44 = (493695, 80238720, 28496310, 15466000170) :=
  statsWU_of_cached (by decide) baseStats_89_44 plateStats_89_44 (by decide +kernel)
theorem groupStats_283_89_44 : statsWU 283 89 44 = (495765, 80824530, 28618785, 15631784400) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_283_89_44
theorem groupStats_286_89_44 : statsWU 286 89 44 = (501975, 82594380, 28986210, 16136195790) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_89_44
theorem groupStats_287_89_44 : statsWU 287 89 44 = (504045, 83188470, 29108685, 16306699620) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_89_44
theorem groupStats_288_89_44 : statsWU 288 89 44 = (506115, 83784630, 29231160, 16478393700) :=
  statsWU_of_cached (by decide) baseStats_89_44 plateStats_89_44 (by decide +kernel)
theorem groupStats_289_89_44 : statsWU 289 89 44 = (508185, 84382860, 29353635, 16651282170) :=
  statsWU_of_cached (by decide) baseStats_89_44 plateStats_89_44 (by decide +kernel)
theorem groupStats_290_89_44 : statsWU 290 89 44 = (510255, 84983160, 29476110, 16825369170) :=
  statsWU_of_cached (by decide) baseStats_89_44 plateStats_89_44 (by decide +kernel)
theorem groupStats_291_89_44 : statsWU 291 89 44 = (512325, 85585530, 29598585, 17000658840) :=
  statsWU_of_cached (by decide) baseStats_89_44 plateStats_89_44 (by decide +kernel)
theorem groupStats_294_89_44 : statsWU 294 89 44 = (518535, 87405060, 29966010, 17533785270) :=
  statsWU_of_cached (by decide) baseStats_89_44 plateStats_89_44 (by decide +kernel)
theorem groupStats_295_89_44 : statsWU 295 89 44 = (520605, 88015710, 30088485, 17713927020) :=
  statsWU_of_cached (by decide) baseStats_89_44 plateStats_89_44 (by decide +kernel)
theorem groupStats_296_89_44 : statsWU 296 89 44 = (522675, 88628430, 30210960, 17895292140) :=
  statsWU_of_cached (by decide) baseStats_89_44 plateStats_89_44 (by decide +kernel)
theorem groupStats_297_89_44 : statsWU 297 89 44 = (524745, 89243220, 30333435, 18077884770) :=
  statsWU_of_cached (by decide) baseStats_89_44 plateStats_89_44 (by decide +kernel)

def baseRank_89_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData482
def tailRank_89_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData199
theorem rank_eq_89_45 : buildWUTables 89 45 = (baseRank_89_45, tailRank_89_45) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_89_45
private theorem baseStats_89_45 : tailBase 89 45 = (92115, 5745630, 4736160, 388076700) := by decide +kernel
private theorem plateStats_89_45 : tailPlate 89 45 = (2070, 122475) := by decide +kernel
theorem groupStats_268_89_45 : statsWU 268 89 45 = (464715, 72254730, 26781660, 13265940000) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_269_89_45 : statsWU 269 89 45 = (466785, 72811560, 26904135, 13415727270) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_270_89_45 : statsWU 270 89 45 = (468855, 73370460, 27026610, 13566630270) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_271_89_45 : statsWU 271 89 45 = (470925, 73931430, 27149085, 13718653140) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_272_89_45 : statsWU 272 89 45 = (472995, 74494470, 27271560, 13871800020) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_273_89_45 : statsWU 273 89 45 = (475065, 75059580, 27394035, 14026075050) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_274_89_45 : statsWU 274 89 45 = (477135, 75626760, 27516510, 14181482370) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_275_89_45 : statsWU 275 89 45 = (479205, 76196010, 27638985, 14338026120) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_276_89_45 : statsWU 276 89 45 = (481275, 76767330, 27761460, 14495710440) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_277_89_45 : statsWU 277 89 45 = (483345, 77340720, 27883935, 14654539470) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_278_89_45 : statsWU 278 89 45 = (485415, 77916180, 28006410, 14814517350) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_279_89_45 : statsWU 279 89 45 = (487485, 78493710, 28128885, 14975648220) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_280_89_45 : statsWU 280 89 45 = (489555, 79073310, 28251360, 15137936220) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_281_89_45 : statsWU 281 89 45 = (491625, 79654980, 28373835, 15301385490) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_282_89_45 : statsWU 282 89 45 = (493695, 80238720, 28496310, 15466000170) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_283_89_45 : statsWU 283 89 45 = (495765, 80824530, 28618785, 15631784400) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_283_89_45
theorem groupStats_286_89_45 : statsWU 286 89 45 = (501975, 82594380, 28986210, 16136195790) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_89_45
theorem groupStats_287_89_45 : statsWU 287 89 45 = (504045, 83188470, 29108685, 16306699620) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_288_89_45 : statsWU 288 89 45 = (506115, 83784630, 29231160, 16478393700) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_289_89_45 : statsWU 289 89 45 = (508185, 84382860, 29353635, 16651282170) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_89_45
theorem groupStats_290_89_45 : statsWU 290 89 45 = (510255, 84983160, 29476110, 16825369170) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_291_89_45 : statsWU 291 89 45 = (512325, 85585530, 29598585, 17000658840) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_294_89_45 : statsWU 294 89 45 = (518535, 87405060, 29966010, 17533785270) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_295_89_45 : statsWU 295 89 45 = (520605, 88015710, 30088485, 17713927020) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_296_89_45 : statsWU 296 89 45 = (522675, 88628430, 30210960, 17895292140) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)

def baseRank_89_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData482
def tailRank_89_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData199
theorem rank_eq_89_46 : buildWUTables 89 46 = (baseRank_89_46, tailRank_89_46) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_89_46
private theorem baseStats_89_46 : tailBase 89 46 = (92115, 5745630, 4736160, 388076700) := by decide +kernel
private theorem plateStats_89_46 : tailPlate 89 46 = (2070, 122475) := by decide +kernel
theorem groupStats_268_89_46 : statsWU 268 89 46 = (464715, 72254730, 26781660, 13265940000) :=
  statsWU_of_cached (by decide) baseStats_89_46 plateStats_89_46 (by decide +kernel)
theorem groupStats_269_89_46 : statsWU 269 89 46 = (466785, 72811560, 26904135, 13415727270) :=
  statsWU_of_cached (by decide) baseStats_89_46 plateStats_89_46 (by decide +kernel)
theorem groupStats_270_89_46 : statsWU 270 89 46 = (468855, 73370460, 27026610, 13566630270) :=
  statsWU_of_cached (by decide) baseStats_89_46 plateStats_89_46 (by decide +kernel)
theorem groupStats_271_89_46 : statsWU 271 89 46 = (470925, 73931430, 27149085, 13718653140) :=
  statsWU_of_cached (by decide) baseStats_89_46 plateStats_89_46 (by decide +kernel)
theorem groupStats_272_89_46 : statsWU 272 89 46 = (472995, 74494470, 27271560, 13871800020) :=
  statsWU_of_cached (by decide) baseStats_89_46 plateStats_89_46 (by decide +kernel)
theorem groupStats_273_89_46 : statsWU 273 89 46 = (475065, 75059580, 27394035, 14026075050) :=
  statsWU_of_cached (by decide) baseStats_89_46 plateStats_89_46 (by decide +kernel)
theorem groupStats_274_89_46 : statsWU 274 89 46 = (477135, 75626760, 27516510, 14181482370) :=
  statsWU_of_cached (by decide) baseStats_89_46 plateStats_89_46 (by decide +kernel)
theorem groupStats_275_89_46 : statsWU 275 89 46 = (479205, 76196010, 27638985, 14338026120) :=
  statsWU_of_cached (by decide) baseStats_89_46 plateStats_89_46 (by decide +kernel)
theorem groupStats_276_89_46 : statsWU 276 89 46 = (481275, 76767330, 27761460, 14495710440) :=
  statsWU_of_cached (by decide) baseStats_89_46 plateStats_89_46 (by decide +kernel)
theorem groupStats_277_89_46 : statsWU 277 89 46 = (483345, 77340720, 27883935, 14654539470) :=
  statsWU_of_cached (by decide) baseStats_89_46 plateStats_89_46 (by decide +kernel)
theorem groupStats_278_89_46 : statsWU 278 89 46 = (485415, 77916180, 28006410, 14814517350) :=
  statsWU_of_cached (by decide) baseStats_89_46 plateStats_89_46 (by decide +kernel)
theorem groupStats_279_89_46 : statsWU 279 89 46 = (487485, 78493710, 28128885, 14975648220) :=
  statsWU_of_cached (by decide) baseStats_89_46 plateStats_89_46 (by decide +kernel)
theorem groupStats_280_89_46 : statsWU 280 89 46 = (489555, 79073310, 28251360, 15137936220) :=
  statsWU_of_cached (by decide) baseStats_89_46 plateStats_89_46 (by decide +kernel)
theorem groupStats_281_89_46 : statsWU 281 89 46 = (491625, 79654980, 28373835, 15301385490) :=
  statsWU_of_cached (by decide) baseStats_89_46 plateStats_89_46 (by decide +kernel)
theorem groupStats_282_89_46 : statsWU 282 89 46 = (493695, 80238720, 28496310, 15466000170) :=
  statsWU_of_cached (by decide) baseStats_89_46 plateStats_89_46 (by decide +kernel)
theorem groupStats_283_89_46 : statsWU 283 89 46 = (495765, 80824530, 28618785, 15631784400) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_283_89_46
theorem groupStats_286_89_46 : statsWU 286 89 46 = (501975, 82594380, 28986210, 16136195790) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_89_46
theorem groupStats_287_89_46 : statsWU 287 89 46 = (504045, 83188470, 29108685, 16306699620) :=
  statsWU_of_cached (by decide) baseStats_89_46 plateStats_89_46 (by decide +kernel)
theorem groupStats_288_89_46 : statsWU 288 89 46 = (506115, 83784630, 29231160, 16478393700) :=
  statsWU_of_cached (by decide) baseStats_89_46 plateStats_89_46 (by decide +kernel)
theorem groupStats_289_89_46 : statsWU 289 89 46 = (508185, 84382860, 29353635, 16651282170) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_89_46
theorem groupStats_290_89_46 : statsWU 290 89 46 = (510255, 84983160, 29476110, 16825369170) :=
  statsWU_of_cached (by decide) baseStats_89_46 plateStats_89_46 (by decide +kernel)
theorem groupStats_291_89_46 : statsWU 291 89 46 = (512325, 85585530, 29598585, 17000658840) :=
  statsWU_of_cached (by decide) baseStats_89_46 plateStats_89_46 (by decide +kernel)
theorem groupStats_294_89_46 : statsWU 294 89 46 = (518535, 87405060, 29966010, 17533785270) :=
  statsWU_of_cached (by decide) baseStats_89_46 plateStats_89_46 (by decide +kernel)
theorem groupStats_295_89_46 : statsWU 295 89 46 = (520605, 88015710, 30088485, 17713927020) :=
  statsWU_of_cached (by decide) baseStats_89_46 plateStats_89_46 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece4

section BundlePiece5

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q5 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_90_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData484
def tailRank_90_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData186
theorem rank_eq_90_42 : buildWUTables 90 42 = (baseRank_90_42, tailRank_90_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_90_42
private theorem baseStats_90_42 : tailBase 90 42 = (94815, 5979666, 4915932, 408425094) := by decide +kernel
private theorem plateStats_90_42 : tailPlate 90 42 = (2107, 125818) := by decide +kernel
theorem groupStats_269_90_42 : statsWU 269 90 42 = (474075, 74056836, 27563172, 13652247504) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_272_90_42 : statsWU 272 90 42 = (480396, 75769827, 27940626, 14116472279) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_279_90_42 : statsWU 279 90 42 = (495145, 79840551, 28821352, 15240051099) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_279_90_42
theorem groupStats_280_90_42 : statsWU 280 90 42 = (497252, 80430511, 28947170, 15405239899) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_90_42
theorem groupStats_281_90_42 : statsWU 281 90 42 = (499359, 81022578, 29072988, 15571610726) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_90_42
theorem groupStats_282_90_42 : statsWU 282 90 42 = (501466, 81616752, 29198806, 15739167794) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_90_42
theorem groupStats_283_90_42 : statsWU 283 90 42 = (503573, 82213033, 29324624, 15907915317) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_90_42
theorem groupStats_284_90_42 : statsWU 284 90 42 = (505680, 82811421, 29450442, 16077857509) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_285_90_42 : statsWU 285 90 42 = (507787, 83411916, 29576260, 16248998584) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_291_90_42 : statsWU 291 90 42 = (520429, 87059133, 30331168, 17301257561) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_292_90_42 : statsWU 292 90 42 = (522536, 87674377, 30456986, 17480908809) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_293_90_42 : statsWU 293 90 42 = (524643, 88291728, 30582804, 17661792652) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_294_90_42 : statsWU 294 90 42 = (526750, 88911186, 30708622, 17843913304) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_295_90_42 : statsWU 295 90 42 = (528857, 89532751, 30834440, 18027274979) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_296_90_42 : statsWU 296 90 42 = (530964, 90156423, 30960258, 18211881891) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_297_90_42 : statsWU 297 90 42 = (533071, 90782202, 31086076, 18397738254) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_298_90_42 : statsWU 298 90 42 = (535178, 91410088, 31211894, 18584848282) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)

def baseRank_90_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData485
def tailRank_90_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData194
theorem rank_eq_90_43 : buildWUTables 90 43 = (baseRank_90_43, tailRank_90_43) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_90_43
private theorem baseStats_90_43 : tailBase 90 43 = (95040, 5994736, 4935722, 409472624) := by decide +kernel
private theorem plateStats_90_43 : tailPlate 90 43 = (2112, 126258) := by decide +kernel
theorem groupStats_279_90_43 : statsWU 279 90 43 = (496320, 80030896, 28924742, 15276294704) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_279_90_43
theorem groupStats_280_90_43 : statsWU 280 90 43 = (498432, 80622256, 29051000, 15441875504) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_90_43
theorem groupStats_281_90_43 : statsWU 281 90 43 = (500544, 81215728, 29177258, 15608641136) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_90_43
theorem groupStats_282_90_43 : statsWU 282 90 43 = (502656, 81811312, 29303516, 15776595824) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_90_43
theorem groupStats_283_90_43 : statsWU 283 90 43 = (504768, 82409008, 29429774, 15945743792) :=
  statsWU_of_cached (by decide) baseStats_90_43 plateStats_90_43 (by decide +kernel)
theorem groupStats_284_90_43 : statsWU 284 90 43 = (506880, 83008816, 29556032, 16116089264) :=
  statsWU_of_cached (by decide) baseStats_90_43 plateStats_90_43 (by decide +kernel)
theorem groupStats_285_90_43 : statsWU 285 90 43 = (508992, 83610736, 29682290, 16287636464) :=
  statsWU_of_cached (by decide) baseStats_90_43 plateStats_90_43 (by decide +kernel)
theorem groupStats_290_90_43 : statsWU 290 90 43 = (519552, 86652016, 30313580, 17163546224) :=
  statsWU_of_cached (by decide) baseStats_90_43 plateStats_90_43 (by decide +kernel)
theorem groupStats_291_90_43 : statsWU 291 90 43 = (521664, 87266608, 30439838, 17342392496) :=
  statsWU_of_cached (by decide) baseStats_90_43 plateStats_90_43 (by decide +kernel)
theorem groupStats_292_90_43 : statsWU 292 90 43 = (523776, 87883312, 30566096, 17522470064) :=
  statsWU_of_cached (by decide) baseStats_90_43 plateStats_90_43 (by decide +kernel)
theorem groupStats_293_90_43 : statsWU 293 90 43 = (525888, 88502128, 30692354, 17703783152) :=
  statsWU_of_cached (by decide) baseStats_90_43 plateStats_90_43 (by decide +kernel)
theorem groupStats_294_90_43 : statsWU 294 90 43 = (528000, 89123056, 30818612, 17886335984) :=
  statsWU_of_cached (by decide) baseStats_90_43 plateStats_90_43 (by decide +kernel)
theorem groupStats_295_90_43 : statsWU 295 90 43 = (530112, 89746096, 30944870, 18070132784) :=
  statsWU_of_cached (by decide) baseStats_90_43 plateStats_90_43 (by decide +kernel)
theorem groupStats_296_90_43 : statsWU 296 90 43 = (532224, 90371248, 31071128, 18255177776) :=
  statsWU_of_cached (by decide) baseStats_90_43 plateStats_90_43 (by decide +kernel)
theorem groupStats_297_90_43 : statsWU 297 90 43 = (534336, 90998512, 31197386, 18441475184) :=
  statsWU_of_cached (by decide) baseStats_90_43 plateStats_90_43 (by decide +kernel)
theorem groupStats_298_90_43 : statsWU 298 90 43 = (536448, 91627888, 31323644, 18629029232) :=
  statsWU_of_cached (by decide) baseStats_90_43 plateStats_90_43 (by decide +kernel)

def baseRank_90_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData486
def tailRank_90_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData200
theorem rank_eq_90_44 : buildWUTables 90 44 = (baseRank_90_44, tailRank_90_44) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_90_44
private theorem baseStats_90_44 : tailBase 90 44 = (95175, 6003780, 4947735, 410101320) := by decide +kernel
private theorem plateStats_90_44 : tailPlate 90 44 = (2115, 126525) := by decide +kernel
theorem groupStats_259_90_44 : statsWU 259 90 44 = (454725, 68745255, 26456985, 12224374995) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_90_44
theorem groupStats_271_90_44 : statsWU 271 90 44 = (480105, 75483645, 27975285, 14013719985) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_279_90_44 : statsWU 279 90 44 = (497025, 80145105, 28987485, 15298041045) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_90_44
theorem groupStats_280_90_44 : statsWU 280 90 44 = (499140, 80737305, 29114010, 15463857045) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_90_44
theorem groupStats_281_90_44 : statsWU 281 90 44 = (501255, 81331620, 29240535, 15630859560) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_90_44
theorem groupStats_282_90_44 : statsWU 282 90 44 = (503370, 81928050, 29367060, 15799052820) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_90_44
theorem groupStats_283_90_44 : statsWU 283 90 44 = (505485, 82526595, 29493585, 15968441055) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_284_90_44 : statsWU 284 90 44 = (507600, 83127255, 29620110, 16139028495) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_285_90_44 : statsWU 285 90 44 = (509715, 83730030, 29746635, 16310819370) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_287_90_44 : statsWU 287 90 44 = (513945, 84941925, 29999685, 16658028345) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_290_90_44 : statsWU 290 90 44 = (520290, 86775630, 30379260, 17187973320) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_291_90_44 : statsWU 291 90 44 = (522405, 87391095, 30505785, 17367073635) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_292_90_44 : statsWU 292 90 44 = (524520, 88008675, 30632310, 17547406995) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_293_90_44 : statsWU 293 90 44 = (526635, 88628370, 30758835, 17728977630) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_294_90_44 : statsWU 294 90 44 = (528750, 89250180, 30885360, 17911789770) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_295_90_44 : statsWU 295 90 44 = (530865, 89874105, 31011885, 18095847645) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_296_90_44 : statsWU 296 90 44 = (532980, 90500145, 31138410, 18281155485) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_297_90_44 : statsWU 297 90 44 = (535095, 91128300, 31264935, 18467717520) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)

def baseRank_90_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData487
def tailRank_90_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData208
theorem rank_eq_90_45 : buildWUTables 90 45 = (baseRank_90_45, tailRank_90_45) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_90_45
private theorem baseStats_90_45 : tailBase 90 45 = (95220, 6006795, 4951785, 410310915) := by decide +kernel
private theorem plateStats_90_45 : tailPlate 90 45 = (2116, 126615) := by decide +kernel
theorem groupStats_278_90_45 : statsWU 278 90 45 = (495144, 79592811, 28882020, 15140578299) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_278_90_45
theorem groupStats_279_90_45 : statsWU 279 90 45 = (497260, 80183175, 29008635, 15305289855) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_90_45
theorem groupStats_280_90_45 : statsWU 280 90 45 = (499376, 80775655, 29135250, 15471184255) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_90_45
theorem groupStats_281_90_45 : statsWU 281 90 45 = (501492, 81370251, 29261865, 15638265731) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_90_45
theorem groupStats_282_90_45 : statsWU 282 90 45 = (503608, 81966963, 29388480, 15806538515) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_90_45
theorem groupStats_284_90_45 : statsWU 284 90 45 = (507840, 83166735, 29641710, 16146674935) :=
  statsWU_of_cached (by decide) baseStats_90_45 plateStats_90_45 (by decide +kernel)
theorem groupStats_285_90_45 : statsWU 285 90 45 = (509956, 83769795, 29768325, 16318547035) :=
  statsWU_of_cached (by decide) baseStats_90_45 plateStats_90_45 (by decide +kernel)
theorem groupStats_286_90_45 : statsWU 286 90 45 = (512072, 84374971, 29894940, 16491627371) :=
  statsWU_of_cached (by decide) baseStats_90_45 plateStats_90_45 (by decide +kernel)
theorem groupStats_287_90_45 : statsWU 287 90 45 = (514188, 84982263, 30021555, 16665920175) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_90_45
theorem groupStats_290_90_45 : statsWU 290 90 45 = (520536, 86816835, 30401400, 17196115715) :=
  statsWU_of_cached (by decide) baseStats_90_45 plateStats_90_45 (by decide +kernel)
theorem groupStats_291_90_45 : statsWU 291 90 45 = (522652, 87432591, 30528015, 17375300711) :=
  statsWU_of_cached (by decide) baseStats_90_45 plateStats_90_45 (by decide +kernel)
theorem groupStats_292_90_45 : statsWU 292 90 45 = (524768, 88050463, 30654630, 17555719335) :=
  statsWU_of_cached (by decide) baseStats_90_45 plateStats_90_45 (by decide +kernel)
theorem groupStats_293_90_45 : statsWU 293 90 45 = (526884, 88670451, 30781245, 17737375819) :=
  statsWU_of_cached (by decide) baseStats_90_45 plateStats_90_45 (by decide +kernel)
theorem groupStats_294_90_45 : statsWU 294 90 45 = (529000, 89292555, 30907860, 17920274395) :=
  statsWU_of_cached (by decide) baseStats_90_45 plateStats_90_45 (by decide +kernel)
theorem groupStats_295_90_45 : statsWU 295 90 45 = (531116, 89916775, 31034475, 18104419295) :=
  statsWU_of_cached (by decide) baseStats_90_45 plateStats_90_45 (by decide +kernel)
theorem groupStats_296_90_45 : statsWU 296 90 45 = (533232, 90543111, 31161090, 18289814751) :=
  statsWU_of_cached (by decide) baseStats_90_45 plateStats_90_45 (by decide +kernel)
theorem groupStats_297_90_45 : statsWU 297 90 45 = (535348, 91171563, 31287705, 18476464995) :=
  statsWU_of_cached (by decide) baseStats_90_45 plateStats_90_45 (by decide +kernel)

def baseRank_90_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData487
def tailRank_90_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData208
theorem rank_eq_90_46 : buildWUTables 90 46 = (baseRank_90_46, tailRank_90_46) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_90_46
private theorem baseStats_90_46 : tailBase 90 46 = (95220, 6006795, 4951785, 410310915) := by decide +kernel
private theorem plateStats_90_46 : tailPlate 90 46 = (2116, 126615) := by decide +kernel
theorem groupStats_278_90_46 : statsWU 278 90 46 = (495144, 79592811, 28882020, 15140578299) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_278_90_46
theorem groupStats_279_90_46 : statsWU 279 90 46 = (497260, 80183175, 29008635, 15305289855) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_90_46
theorem groupStats_280_90_46 : statsWU 280 90 46 = (499376, 80775655, 29135250, 15471184255) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_90_46
theorem groupStats_281_90_46 : statsWU 281 90 46 = (501492, 81370251, 29261865, 15638265731) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_90_46
theorem groupStats_282_90_46 : statsWU 282 90 46 = (503608, 81966963, 29388480, 15806538515) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_90_46
theorem groupStats_284_90_46 : statsWU 284 90 46 = (507840, 83166735, 29641710, 16146674935) :=
  statsWU_of_cached (by decide) baseStats_90_46 plateStats_90_46 (by decide +kernel)
theorem groupStats_285_90_46 : statsWU 285 90 46 = (509956, 83769795, 29768325, 16318547035) :=
  statsWU_of_cached (by decide) baseStats_90_46 plateStats_90_46 (by decide +kernel)
theorem groupStats_286_90_46 : statsWU 286 90 46 = (512072, 84374971, 29894940, 16491627371) :=
  statsWU_of_cached (by decide) baseStats_90_46 plateStats_90_46 (by decide +kernel)
theorem groupStats_287_90_46 : statsWU 287 90 46 = (514188, 84982263, 30021555, 16665920175) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_90_46
theorem groupStats_290_90_46 : statsWU 290 90 46 = (520536, 86816835, 30401400, 17196115715) :=
  statsWU_of_cached (by decide) baseStats_90_46 plateStats_90_46 (by decide +kernel)
theorem groupStats_291_90_46 : statsWU 291 90 46 = (522652, 87432591, 30528015, 17375300711) :=
  statsWU_of_cached (by decide) baseStats_90_46 plateStats_90_46 (by decide +kernel)
theorem groupStats_292_90_46 : statsWU 292 90 46 = (524768, 88050463, 30654630, 17555719335) :=
  statsWU_of_cached (by decide) baseStats_90_46 plateStats_90_46 (by decide +kernel)
theorem groupStats_293_90_46 : statsWU 293 90 46 = (526884, 88670451, 30781245, 17737375819) :=
  statsWU_of_cached (by decide) baseStats_90_46 plateStats_90_46 (by decide +kernel)
theorem groupStats_294_90_46 : statsWU 294 90 46 = (529000, 89292555, 30907860, 17920274395) :=
  statsWU_of_cached (by decide) baseStats_90_46 plateStats_90_46 (by decide +kernel)
theorem groupStats_295_90_46 : statsWU 295 90 46 = (531116, 89916775, 31034475, 18104419295) :=
  statsWU_of_cached (by decide) baseStats_90_46 plateStats_90_46 (by decide +kernel)
theorem groupStats_296_90_46 : statsWU 296 90 46 = (533232, 90543111, 31161090, 18289814751) :=
  statsWU_of_cached (by decide) baseStats_90_46 plateStats_90_46 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece5

section BundlePiece6

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q6 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_91_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData489
def tailRank_91_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData187
theorem rank_eq_91_42 : buildWUTables 91 42 = (baseRank_91_42, tailRank_91_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_91_42
theorem groupStats_274_91_42 : statsWU 274 91 42 = (493425, 78435225, 28994427, 14722882875) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_91_42

def baseRank_91_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData490
def tailRank_91_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData195
theorem rank_eq_91_43 : buildWUTables 91 43 = (baseRank_91_43, tailRank_91_43) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_91_43
private theorem baseStats_91_43 : tailBase 91 43 = (98098, 6256712, 5148066, 432143250) := by decide +kernel
private theorem plateStats_91_43 : tailPlate 91 43 = (2156, 130262) := by decide +kernel
theorem groupStats_274_91_43 : statsWU 274 91 43 = (494802, 78655192, 29116274, 14764067010) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_91_43
theorem groupStats_275_91_43 : statsWU 275 91 43 = (496958, 79248092, 29246536, 14927114510) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_275_91_43
theorem groupStats_276_91_43 : statsWU 276 91 43 = (499114, 79843148, 29376798, 15091349966) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_91_43
theorem groupStats_277_91_43 : statsWU 277 91 43 = (501270, 80440360, 29507060, 15256777690) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_91_43
theorem groupStats_278_91_43 : statsWU 278 91 43 = (503426, 81039728, 29637322, 15423401994) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_91_43
theorem groupStats_279_91_43 : statsWU 279 91 43 = (505582, 81641252, 29767584, 15591227190) :=
  statsWU_of_cached (by decide) baseStats_91_43 plateStats_91_43 (by decide +kernel)
theorem groupStats_280_91_43 : statsWU 280 91 43 = (507738, 82244932, 29897846, 15760257590) :=
  statsWU_of_cached (by decide) baseStats_91_43 plateStats_91_43 (by decide +kernel)
theorem groupStats_281_91_43 : statsWU 281 91 43 = (509894, 82850768, 30028108, 15930497506) :=
  statsWU_of_cached (by decide) baseStats_91_43 plateStats_91_43 (by decide +kernel)
theorem groupStats_282_91_43 : statsWU 282 91 43 = (512050, 83458760, 30158370, 16101951250) :=
  statsWU_of_cached (by decide) baseStats_91_43 plateStats_91_43 (by decide +kernel)
theorem groupStats_283_91_43 : statsWU 283 91 43 = (514206, 84068908, 30288632, 16274623134) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_91_43
theorem groupStats_284_91_43 : statsWU 284 91 43 = (516362, 84681212, 30418894, 16448517470) :=
  statsWU_of_cached (by decide) baseStats_91_43 plateStats_91_43 (by decide +kernel)
theorem groupStats_285_91_43 : statsWU 285 91 43 = (518518, 85295672, 30549156, 16623638570) :=
  statsWU_of_cached (by decide) baseStats_91_43 plateStats_91_43 (by decide +kernel)
theorem groupStats_287_91_43 : statsWU 287 91 43 = (522830, 86531060, 30809680, 16977578310) :=
  statsWU_of_cached (by decide) baseStats_91_43 plateStats_91_43 (by decide +kernel)
theorem groupStats_288_91_43 : statsWU 288 91 43 = (524986, 87151988, 30939942, 17156405574) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_91_43
theorem groupStats_291_91_43 : statsWU 291 91 43 = (531454, 89027708, 31330728, 17700368686) :=
  statsWU_of_cached (by decide) baseStats_91_43 plateStats_91_43 (by decide +kernel)
theorem groupStats_292_91_43 : statsWU 292 91 43 = (533610, 89657260, 31460990, 17884197870) :=
  statsWU_of_cached (by decide) baseStats_91_43 plateStats_91_43 (by decide +kernel)
theorem groupStats_293_91_43 : statsWU 293 91 43 = (535766, 90288968, 31591252, 18069288314) :=
  statsWU_of_cached (by decide) baseStats_91_43 plateStats_91_43 (by decide +kernel)
theorem groupStats_294_91_43 : statsWU 294 91 43 = (537922, 90922832, 31721514, 18255644330) :=
  statsWU_of_cached (by decide) baseStats_91_43 plateStats_91_43 (by decide +kernel)
theorem groupStats_295_91_43 : statsWU 295 91 43 = (540078, 91558852, 31851776, 18443270230) :=
  statsWU_of_cached (by decide) baseStats_91_43 plateStats_91_43 (by decide +kernel)
theorem groupStats_296_91_43 : statsWU 296 91 43 = (542234, 92197028, 31982038, 18632170326) :=
  statsWU_of_cached (by decide) baseStats_91_43 plateStats_91_43 (by decide +kernel)
theorem groupStats_297_91_43 : statsWU 297 91 43 = (544390, 92837360, 32112300, 18822348930) :=
  statsWU_of_cached (by decide) baseStats_91_43 plateStats_91_43 (by decide +kernel)
theorem groupStats_298_91_43 : statsWU 298 91 43 = (546546, 93479848, 32242562, 19013810354) :=
  statsWU_of_cached (by decide) baseStats_91_43 plateStats_91_43 (by decide +kernel)
theorem groupStats_299_91_43 : statsWU 299 91 43 = (548702, 94124492, 32372824, 19206558910) :=
  statsWU_of_cached (by decide) baseStats_91_43 plateStats_91_43 (by decide +kernel)
theorem groupStats_300_91_43 : statsWU 300 91 43 = (550858, 94771292, 32503086, 19400598910) :=
  statsWU_of_cached (by decide) baseStats_91_43 plateStats_91_43 (by decide +kernel)

def baseRank_91_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData491
def tailRank_91_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData201
theorem rank_eq_91_44 : buildWUTables 91 44 = (baseRank_91_44, tailRank_91_44) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_91_44
private theorem baseStats_91_44 : tailBase 91 44 = (98280, 6269040, 5164350, 433009800) := by decide +kernel
private theorem plateStats_91_44 : tailPlate 91 44 = (2160, 130620) := by decide +kernel
theorem groupStats_274_91_44 : statsWU 274 91 44 = (495720, 78801840, 29198430, 14791523400) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_274_91_44
theorem groupStats_275_91_44 : statsWU 275 91 44 = (497880, 79395840, 29329050, 14954873400) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_91_44
theorem groupStats_276_91_44 : statsWU 276 91 44 = (500040, 79992000, 29459670, 15119413560) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_91_44
theorem groupStats_277_91_44 : statsWU 277 91 44 = (502200, 80590320, 29590290, 15285148200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_91_44
theorem groupStats_278_91_44 : statsWU 278 91 44 = (504360, 81190800, 29720910, 15452081640) :=
  statsWU_of_cached (by decide) baseStats_91_44 plateStats_91_44 (by decide +kernel)
theorem groupStats_279_91_44 : statsWU 279 91 44 = (506520, 81793440, 29851530, 15620218200) :=
  statsWU_of_cached (by decide) baseStats_91_44 plateStats_91_44 (by decide +kernel)
theorem groupStats_280_91_44 : statsWU 280 91 44 = (508680, 82398240, 29982150, 15789562200) :=
  statsWU_of_cached (by decide) baseStats_91_44 plateStats_91_44 (by decide +kernel)
theorem groupStats_281_91_44 : statsWU 281 91 44 = (510840, 83005200, 30112770, 15960117960) :=
  statsWU_of_cached (by decide) baseStats_91_44 plateStats_91_44 (by decide +kernel)
theorem groupStats_282_91_44 : statsWU 282 91 44 = (513000, 83614320, 30243390, 16131889800) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_91_44
theorem groupStats_283_91_44 : statsWU 283 91 44 = (515160, 84225600, 30374010, 16304882040) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_91_44
theorem groupStats_284_91_44 : statsWU 284 91 44 = (517320, 84839040, 30504630, 16479099000) :=
  statsWU_of_cached (by decide) baseStats_91_44 plateStats_91_44 (by decide +kernel)
theorem groupStats_285_91_44 : statsWU 285 91 44 = (519480, 85454640, 30635250, 16654545000) :=
  statsWU_of_cached (by decide) baseStats_91_44 plateStats_91_44 (by decide +kernel)
theorem groupStats_288_91_44 : statsWU 288 91 44 = (525960, 87314400, 31027110, 17188300440) :=
  statsWU_of_cached (by decide) baseStats_91_44 plateStats_91_44 (by decide +kernel)
theorem groupStats_290_91_44 : statsWU 290 91 44 = (530280, 88565040, 31288350, 17550361800) :=
  statsWU_of_cached (by decide) baseStats_91_44 plateStats_91_44 (by decide +kernel)
theorem groupStats_291_91_44 : statsWU 291 91 44 = (532440, 89193600, 31418970, 17733272760) :=
  statsWU_of_cached (by decide) baseStats_91_44 plateStats_91_44 (by decide +kernel)
theorem groupStats_293_91_44 : statsWU 293 91 44 = (536760, 90457200, 31680210, 18102876840) :=
  statsWU_of_cached (by decide) baseStats_91_44 plateStats_91_44 (by decide +kernel)
theorem groupStats_294_91_44 : statsWU 294 91 44 = (538920, 91092240, 31810830, 18289578600) :=
  statsWU_of_cached (by decide) baseStats_91_44 plateStats_91_44 (by decide +kernel)
theorem groupStats_295_91_44 : statsWU 295 91 44 = (541080, 91729440, 31941450, 18477552600) :=
  statsWU_of_cached (by decide) baseStats_91_44 plateStats_91_44 (by decide +kernel)
theorem groupStats_296_91_44 : statsWU 296 91 44 = (543240, 92368800, 32072070, 18666803160) :=
  statsWU_of_cached (by decide) baseStats_91_44 plateStats_91_44 (by decide +kernel)
theorem groupStats_297_91_44 : statsWU 297 91 44 = (545400, 93010320, 32202690, 18857334600) :=
  statsWU_of_cached (by decide) baseStats_91_44 plateStats_91_44 (by decide +kernel)
theorem groupStats_298_91_44 : statsWU 298 91 44 = (547560, 93654000, 32333310, 19049151240) :=
  statsWU_of_cached (by decide) baseStats_91_44 plateStats_91_44 (by decide +kernel)
theorem groupStats_299_91_44 : statsWU 299 91 44 = (549720, 94299840, 32463930, 19242257400) :=
  statsWU_of_cached (by decide) baseStats_91_44 plateStats_91_44 (by decide +kernel)

def baseRank_91_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData492
def tailRank_91_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData209
theorem rank_eq_91_45 : buildWUTables 91 45 = (baseRank_91_45, tailRank_91_45) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_91_45
private theorem baseStats_91_45 : tailBase 91 45 = (98371, 6275205, 5172585, 433443165) := by decide +kernel
private theorem plateStats_91_45 : tailPlate 91 45 = (2162, 130801) := by decide +kernel
theorem groupStats_274_91_45 : statsWU 274 91 45 = (496179, 78875165, 29239969, 14805251685) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_274_91_45
theorem groupStats_275_91_45 : statsWU 275 91 45 = (498341, 79469715, 29370770, 14968752935) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_91_45
theorem groupStats_276_91_45 : statsWU 276 91 45 = (500503, 80066427, 29501571, 15133445447) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_91_45
theorem groupStats_277_91_45 : statsWU 277 91 45 = (502665, 80665301, 29632372, 15299333545) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_91_45
theorem groupStats_278_91_45 : statsWU 278 91 45 = (504827, 81266337, 29763173, 15466421553) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_279_91_45 : statsWU 279 91 45 = (506989, 81869535, 29893974, 15634713795) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_280_91_45 : statsWU 280 91 45 = (509151, 82474895, 30024775, 15804214595) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_281_91_45 : statsWU 281 91 45 = (511313, 83082417, 30155576, 15974928277) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_282_91_45 : statsWU 282 91 45 = (513475, 83692101, 30286377, 16146859165) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_91_45
theorem groupStats_283_91_45 : statsWU 283 91 45 = (515637, 84303947, 30417178, 16320011583) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_91_45
theorem groupStats_284_91_45 : statsWU 284 91 45 = (517799, 84917955, 30547979, 16494389855) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_285_91_45 : statsWU 285 91 45 = (519961, 85534125, 30678780, 16669998305) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_288_91_45 : statsWU 288 91 45 = (526447, 87395607, 31071183, 17204247963) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_290_91_45 : statsWU 290 91 45 = (530771, 88647405, 31332785, 17566644565) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_291_91_45 : statsWU 291 91 45 = (532933, 89276547, 31463586, 17749724887) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_293_91_45 : statsWU 293 91 45 = (537257, 90541317, 31725188, 18119671193) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_294_91_45 : statsWU 294 91 45 = (539419, 91176945, 31855989, 18306545825) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_295_91_45 : statsWU 295 91 45 = (541581, 91814735, 31986790, 18494693875) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_296_91_45 : statsWU 296 91 45 = (543743, 92454687, 32117591, 18684119667) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_297_91_45 : statsWU 297 91 45 = (545905, 93096801, 32248392, 18874827525) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_298_91_45 : statsWU 298 91 45 = (548067, 93741077, 32379193, 19066821773) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)

def baseRank_91_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData492
def tailRank_91_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData209
theorem rank_eq_91_46 : buildWUTables 91 46 = (baseRank_91_46, tailRank_91_46) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_91_46
private theorem baseStats_91_46 : tailBase 91 46 = (98371, 6275205, 5172585, 433443165) := by decide +kernel
private theorem plateStats_91_46 : tailPlate 91 46 = (2162, 130801) := by decide +kernel
theorem groupStats_247_91_46 : statsWU 247 91 46 = (437805, 63639551, 25708342, 10825215075) :=
  statsWU_of_cached (by decide) baseStats_91_46 plateStats_91_46 (by decide +kernel)
theorem groupStats_274_91_46 : statsWU 274 91 46 = (496179, 78875165, 29239969, 14805251685) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_274_91_46
theorem groupStats_275_91_46 : statsWU 275 91 46 = (498341, 79469715, 29370770, 14968752935) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_275_91_46
theorem groupStats_276_91_46 : statsWU 276 91 46 = (500503, 80066427, 29501571, 15133445447) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_91_46
theorem groupStats_277_91_46 : statsWU 277 91 46 = (502665, 80665301, 29632372, 15299333545) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_91_46
theorem groupStats_278_91_46 : statsWU 278 91 46 = (504827, 81266337, 29763173, 15466421553) :=
  statsWU_of_cached (by decide) baseStats_91_46 plateStats_91_46 (by decide +kernel)
theorem groupStats_279_91_46 : statsWU 279 91 46 = (506989, 81869535, 29893974, 15634713795) :=
  statsWU_of_cached (by decide) baseStats_91_46 plateStats_91_46 (by decide +kernel)
theorem groupStats_280_91_46 : statsWU 280 91 46 = (509151, 82474895, 30024775, 15804214595) :=
  statsWU_of_cached (by decide) baseStats_91_46 plateStats_91_46 (by decide +kernel)
theorem groupStats_281_91_46 : statsWU 281 91 46 = (511313, 83082417, 30155576, 15974928277) :=
  statsWU_of_cached (by decide) baseStats_91_46 plateStats_91_46 (by decide +kernel)
theorem groupStats_282_91_46 : statsWU 282 91 46 = (513475, 83692101, 30286377, 16146859165) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_91_46
theorem groupStats_283_91_46 : statsWU 283 91 46 = (515637, 84303947, 30417178, 16320011583) :=
  statsWU_of_cached (by decide) baseStats_91_46 plateStats_91_46 (by decide +kernel)
theorem groupStats_284_91_46 : statsWU 284 91 46 = (517799, 84917955, 30547979, 16494389855) :=
  statsWU_of_cached (by decide) baseStats_91_46 plateStats_91_46 (by decide +kernel)
theorem groupStats_285_91_46 : statsWU 285 91 46 = (519961, 85534125, 30678780, 16669998305) :=
  statsWU_of_cached (by decide) baseStats_91_46 plateStats_91_46 (by decide +kernel)
theorem groupStats_288_91_46 : statsWU 288 91 46 = (526447, 87395607, 31071183, 17204247963) :=
  statsWU_of_cached (by decide) baseStats_91_46 plateStats_91_46 (by decide +kernel)
theorem groupStats_290_91_46 : statsWU 290 91 46 = (530771, 88647405, 31332785, 17566644565) :=
  statsWU_of_cached (by decide) baseStats_91_46 plateStats_91_46 (by decide +kernel)
theorem groupStats_291_91_46 : statsWU 291 91 46 = (532933, 89276547, 31463586, 17749724887) :=
  statsWU_of_cached (by decide) baseStats_91_46 plateStats_91_46 (by decide +kernel)
theorem groupStats_293_91_46 : statsWU 293 91 46 = (537257, 90541317, 31725188, 18119671193) :=
  statsWU_of_cached (by decide) baseStats_91_46 plateStats_91_46 (by decide +kernel)
theorem groupStats_294_91_46 : statsWU 294 91 46 = (539419, 91176945, 31855989, 18306545825) :=
  statsWU_of_cached (by decide) baseStats_91_46 plateStats_91_46 (by decide +kernel)
theorem groupStats_295_91_46 : statsWU 295 91 46 = (541581, 91814735, 31986790, 18494693875) :=
  statsWU_of_cached (by decide) baseStats_91_46 plateStats_91_46 (by decide +kernel)
theorem groupStats_296_91_46 : statsWU 296 91 46 = (543743, 92454687, 32117591, 18684119667) :=
  statsWU_of_cached (by decide) baseStats_91_46 plateStats_91_46 (by decide +kernel)
theorem groupStats_297_91_46 : statsWU 297 91 46 = (545905, 93096801, 32248392, 18874827525) :=
  statsWU_of_cached (by decide) baseStats_91_46 plateStats_91_46 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece6

section BundlePiece7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q7 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_91_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData492
def tailRank_91_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData209
theorem rank_eq_91_47 : buildWUTables 91 47 = (baseRank_91_47, tailRank_91_47) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_91_47
private theorem baseStats_91_47 : tailBase 91 47 = (98371, 6275205, 5172585, 433443165) := by decide +kernel
private theorem plateStats_91_47 : tailPlate 91 47 = (2162, 130801) := by decide +kernel
theorem groupStats_281_91_47 : statsWU 281 91 47 = (511313, 83082417, 30155576, 15974928277) :=
  statsWU_of_cached (by decide) baseStats_91_47 plateStats_91_47 (by decide +kernel)

def baseRank_92_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData494
def tailRank_92_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData196
theorem rank_eq_92_43 : buildWUTables 92 43 = (baseRank_92_43, tailRank_92_43) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_92_43
private theorem baseStats_92_43 : tailBase 92 43 = (101200, 6525750, 5365360, 455705250) := by decide +kernel
private theorem plateStats_92_43 : tailPlate 92 43 = (2200, 134310) := by decide +kernel
theorem groupStats_274_92_43 : statsWU 274 92 43 = (503800, 80201550, 29944090, 15061899050) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_92_43
theorem groupStats_275_92_43 : statsWU 275 92 43 = (506000, 80806550, 30078400, 15228274050) :=
  statsWU_of_cached (by decide) baseStats_92_43 plateStats_92_43 (by decide +kernel)
theorem groupStats_276_92_43 : statsWU 276 92 43 = (508200, 81413750, 30212710, 15395861250) :=
  statsWU_of_cached (by decide) baseStats_92_43 plateStats_92_43 (by decide +kernel)
theorem groupStats_280_92_43 : statsWU 280 92 43 = (517000, 83864550, 30749950, 16078420050) :=
  statsWU_of_cached (by decide) baseStats_92_43 plateStats_92_43 (by decide +kernel)
theorem groupStats_283_92_43 : statsWU 283 92 43 = (523600, 85725750, 31152880, 16603282850) :=
  statsWU_of_cached (by decide) baseStats_92_43 plateStats_92_43 (by decide +kernel)
theorem groupStats_287_92_43 : statsWU 287 92 43 = (532400, 88238150, 31690120, 17320584050) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_92_43
theorem groupStats_291_92_43 : statsWU 291 92 43 = (541200, 90785750, 32227360, 18058125250) :=
  statsWU_of_cached (by decide) baseStats_92_43 plateStats_92_43 (by decide +kernel)
theorem groupStats_294_92_43 : statsWU 294 92 43 = (547800, 92719550, 32630290, 18624733050) :=
  statsWU_of_cached (by decide) baseStats_92_43 plateStats_92_43 (by decide +kernel)
theorem groupStats_295_92_43 : statsWU 295 92 43 = (550000, 93368550, 32764600, 18816188050) :=
  statsWU_of_cached (by decide) baseStats_92_43 plateStats_92_43 (by decide +kernel)
theorem groupStats_296_92_43 : statsWU 296 92 43 = (552200, 94019750, 32898910, 19008943250) :=
  statsWU_of_cached (by decide) baseStats_92_43 plateStats_92_43 (by decide +kernel)
theorem groupStats_297_92_43 : statsWU 297 92 43 = (554400, 94673150, 33033220, 19203003050) :=
  statsWU_of_cached (by decide) baseStats_92_43 plateStats_92_43 (by decide +kernel)
theorem groupStats_298_92_43 : statsWU 298 92 43 = (556600, 95328750, 33167530, 19398371850) :=
  statsWU_of_cached (by decide) baseStats_92_43 plateStats_92_43 (by decide +kernel)
theorem groupStats_300_92_43 : statsWU 300 92 43 = (561000, 96646550, 33436150, 19793054050) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_300_92_43

def baseRank_92_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData495
def tailRank_92_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData202
theorem rank_eq_92_44 : buildWUTables 92 44 = (baseRank_92_44, tailRank_92_44) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_92_44
private theorem baseStats_92_44 : tailBase 92 44 = (101430, 6541500, 5386050, 456824550) := by decide +kernel
private theorem plateStats_92_44 : tailPlate 92 44 = (2205, 134760) := by decide +kernel
theorem groupStats_274_92_44 : statsWU 274 92 44 = (504945, 80384745, 30047130, 15096214245) :=
  statsWU_of_cached (by decide) baseStats_92_44 plateStats_92_44 (by decide +kernel)
theorem groupStats_275_92_44 : statsWU 275 92 44 = (507150, 80991120, 30181890, 15262967370) :=
  statsWU_of_cached (by decide) baseStats_92_44 plateStats_92_44 (by decide +kernel)
theorem groupStats_276_92_44 : statsWU 276 92 44 = (509355, 81599700, 30316650, 15430935450) :=
  statsWU_of_cached (by decide) baseStats_92_44 plateStats_92_44 (by decide +kernel)
theorem groupStats_282_92_44 : statsWU 282 92 44 = (522585, 85297485, 31125210, 16464504945) :=
  statsWU_of_cached (by decide) baseStats_92_44 plateStats_92_44 (by decide +kernel)
theorem groupStats_286_92_44 : statsWU 286 92 44 = (531405, 87806775, 31664250, 17178408975) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_92_44
theorem groupStats_287_92_44 : statsWU 287 92 44 = (533610, 88439610, 31799010, 17360032620) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_92_44
theorem groupStats_294_92_44 : statsWU 294 92 44 = (549045, 92931195, 32742330, 18667145595) :=
  statsWU_of_cached (by decide) baseStats_92_44 plateStats_92_44 (by decide +kernel)
theorem groupStats_295_92_44 : statsWU 295 92 44 = (551250, 93581670, 32877090, 18859035720) :=
  statsWU_of_cached (by decide) baseStats_92_44 plateStats_92_44 (by decide +kernel)
theorem groupStats_296_92_44 : statsWU 296 92 44 = (553455, 94234350, 33011850, 19052229000) :=
  statsWU_of_cached (by decide) baseStats_92_44 plateStats_92_44 (by decide +kernel)
theorem groupStats_297_92_44 : statsWU 297 92 44 = (555660, 94889235, 33146610, 19246729845) :=
  statsWU_of_cached (by decide) baseStats_92_44 plateStats_92_44 (by decide +kernel)

def baseRank_92_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData496
def tailRank_92_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData210
theorem rank_eq_92_45 : buildWUTables 92 45 = (baseRank_92_45, tailRank_92_45) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_92_45
private theorem baseStats_92_45 : tailBase 92 45 = (101568, 6550952, 5398606, 457496312) := by decide +kernel
private theorem plateStats_92_45 : tailPlate 92 45 = (2208, 135033) := by decide +kernel
theorem groupStats_274_92_45 : statsWU 274 92 45 = (505632, 80494664, 30109645, 15116803544) :=
  statsWU_of_cached (by decide) baseStats_92_45 plateStats_92_45 (by decide +kernel)
theorem groupStats_275_92_45 : statsWU 275 92 45 = (507840, 81101864, 30244678, 15283783544) :=
  statsWU_of_cached (by decide) baseStats_92_45 plateStats_92_45 (by decide +kernel)
theorem groupStats_276_92_45 : statsWU 276 92 45 = (510048, 81711272, 30379711, 15451980152) :=
  statsWU_of_cached (by decide) baseStats_92_45 plateStats_92_45 (by decide +kernel)
theorem groupStats_279_92_45 : statsWU 279 92 45 = (516672, 83552744, 30784810, 15963913784) :=
  statsWU_of_cached (by decide) baseStats_92_45 plateStats_92_45 (by decide +kernel)
theorem groupStats_284_92_45 : statsWU 284 92 45 = (527712, 86666024, 31459975, 16841880824) :=
  statsWU_of_cached (by decide) baseStats_92_45 plateStats_92_45 (by decide +kernel)
theorem groupStats_286_92_45 : statsWU 286 92 45 = (532128, 87926792, 31730041, 17201831192) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_92_45
theorem groupStats_287_92_45 : statsWU 287 92 45 = (534336, 88560488, 31865074, 17383701944) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_92_45
theorem groupStats_292_92_45 : statsWU 292 92 45 = (545376, 91762088, 32540239, 18312188024) :=
  statsWU_of_cached (by decide) baseStats_92_45 plateStats_92_45 (by decide +kernel)
theorem groupStats_294_92_45 : statsWU 294 92 45 = (549792, 93058184, 32810305, 18692593304) :=
  statsWU_of_cached (by decide) baseStats_92_45 plateStats_92_45 (by decide +kernel)
theorem groupStats_295_92_45 : statsWU 295 92 45 = (552000, 93709544, 32945338, 18884744504) :=
  statsWU_of_cached (by decide) baseStats_92_45 plateStats_92_45 (by decide +kernel)
theorem groupStats_296_92_45 : statsWU 296 92 45 = (554208, 94363112, 33080371, 19078200632) :=
  statsWU_of_cached (by decide) baseStats_92_45 plateStats_92_45 (by decide +kernel)
theorem groupStats_297_92_45 : statsWU 297 92 45 = (556416, 95018888, 33215404, 19272966104) :=
  statsWU_of_cached (by decide) baseStats_92_45 plateStats_92_45 (by decide +kernel)

def baseRank_92_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData497
def tailRank_92_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData217
theorem rank_eq_92_46 : buildWUTables 92 46 = (baseRank_92_46, tailRank_92_46) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_92_46
private theorem baseStats_92_46 : tailBase 92 46 = (101614, 6554103, 5402838, 457720263) := by decide +kernel
private theorem plateStats_92_46 : tailPlate 92 46 = (2209, 135125) := by decide +kernel
theorem groupStats_247_92_46 : statsWU 247 92 46 = (446218, 64964481, 26482338, 11057107529) :=
  statsWU_of_cached (by decide) baseStats_92_46 plateStats_92_46 (by decide +kernel)
theorem groupStats_251_92_46 : statsWU 251 92 46 = (455054, 67169063, 27022838, 11607161783) :=
  statsWU_of_cached (by decide) baseStats_92_46 plateStats_92_46 (by decide +kernel)
theorem groupStats_274_92_46 : statsWU 274 92 46 = (505861, 80531304, 30130713, 15123666674) :=
  statsWU_of_cached (by decide) baseStats_92_46 plateStats_92_46 (by decide +kernel)
theorem groupStats_275_92_46 : statsWU 275 92 46 = (508070, 81138779, 30265838, 15290722299) :=
  statsWU_of_cached (by decide) baseStats_92_46 plateStats_92_46 (by decide +kernel)
theorem groupStats_276_92_46 : statsWU 276 92 46 = (510279, 81748463, 30400963, 15458995083) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_276_92_46
theorem groupStats_285_92_46 : statsWU 285 92 46 = (530160, 87335024, 31617088, 17028951264) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_285_92_46
theorem groupStats_286_92_46 : statsWU 286 92 46 = (532369, 87966798, 31752213, 17209638628) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_286_92_46
theorem groupStats_287_92_46 : statsWU 287 92 46 = (534578, 88600781, 31887338, 17391591749) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_92_46
theorem groupStats_292_92_46 : statsWU 292 92 46 = (545623, 91803831, 32562963, 18320498339) :=
  statsWU_of_cached (by decide) baseStats_92_46 plateStats_92_46 (by decide +kernel)
theorem groupStats_294_92_46 : statsWU 294 92 46 = (550041, 93100514, 32833213, 18701075904) :=
  statsWU_of_cached (by decide) baseStats_92_46 plateStats_92_46 (by decide +kernel)
theorem groupStats_295_92_46 : statsWU 295 92 46 = (552250, 93752169, 32968338, 18893314129) :=
  statsWU_of_cached (by decide) baseStats_92_46 plateStats_92_46 (by decide +kernel)
theorem groupStats_296_92_46 : statsWU 296 92 46 = (554459, 94406033, 33103463, 19086857873) :=
  statsWU_of_cached (by decide) baseStats_92_46 plateStats_92_46 (by decide +kernel)
theorem groupStats_297_92_46 : statsWU 297 92 46 = (556668, 95062106, 33238588, 19281711554) :=
  statsWU_of_cached (by decide) baseStats_92_46 plateStats_92_46 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece7

section BundlePiece8

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q8 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_93_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData498
def tailRank_93_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData189
theorem rank_eq_93_42 : buildWUTables 93 42 = (baseRank_93_42, tailRank_93_42) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_93_42
theorem groupStats_328_93_42 : statsWU 328 93 42 = (631670, 117856206, 38048292, 26309842572) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_328_93_42

def baseRank_93_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData499
def tailRank_93_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData197
theorem rank_eq_93_43 : buildWUTables 93 43 = (baseRank_93_43, tailRank_93_43) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_93_43
theorem groupStats_300_93_43 : statsWU 300 93 43 = (571098, 98518706, 34375264, 20185283404) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_300_93_43

def baseRank_93_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData500
def tailRank_93_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData203
theorem rank_eq_93_44 : buildWUTables 93 44 = (baseRank_93_44, tailRank_93_44) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_93_44
private theorem baseStats_93_44 : tailBase 93 44 = (104625, 6821250, 5612880, 481568250) := by decide +kernel
private theorem plateStats_93_44 : tailPlate 93 44 = (2250, 138945) := by decide +kernel
theorem groupStats_267_93_44 : statsWU 267 93 44 = (498375, 77696250, 29928255, 14243918250) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_93_44
theorem groupStats_268_93_44 : statsWU 268 93 44 = (500625, 78299250, 30067200, 14405522250) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_268_93_44
theorem groupStats_269_93_44 : statsWU 269 93 44 = (502875, 78904500, 30206145, 14568334500) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_272_93_44 : statsWU 272 93 44 = (509625, 80733750, 30622980, 15064065750) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_273_93_44 : statsWU 273 93 44 = (511875, 81348000, 30761925, 15231756000) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_274_93_44 : statsWU 274 93 44 = (514125, 81964500, 30900870, 15400677000) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_93_44
theorem groupStats_275_93_44 : statsWU 275 93 44 = (516375, 82583250, 31039815, 15570833250) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_276_93_44 : statsWU 276 93 44 = (518625, 83204250, 31178760, 15742229250) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_277_93_44 : statsWU 277 93 44 = (520875, 83827500, 31317705, 15914869500) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_279_93_44 : statsWU 279 93 44 = (525375, 85080750, 31595595, 16263900750) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_280_93_44 : statsWU 280 93 44 = (527625, 85710750, 31734540, 16440300750) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_281_93_44 : statsWU 281 93 44 = (529875, 86343000, 31873485, 16617963000) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_281_93_44
theorem groupStats_282_93_44 : statsWU 282 93 44 = (532125, 86977500, 32012430, 16796892000) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_93_44
theorem groupStats_283_93_44 : statsWU 283 93 44 = (534375, 87614250, 32151375, 16977092250) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_93_44
theorem groupStats_284_93_44 : statsWU 284 93 44 = (536625, 88253250, 32290320, 17158568250) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_284_93_44
theorem groupStats_285_93_44 : statsWU 285 93 44 = (538875, 88894500, 32429265, 17341324500) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_286_93_44 : statsWU 286 93 44 = (541125, 89538000, 32568210, 17525365500) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_287_93_44 : statsWU 287 93 44 = (543375, 90183750, 32707155, 17710695750) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_93_44
theorem groupStats_288_93_44 : statsWU 288 93 44 = (545625, 90831750, 32846100, 17897319750) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_297_93_44 : statsWU 297 93 44 = (565875, 96765000, 34096605, 19635897000) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_298_93_44 : statsWU 298 93 44 = (568125, 97435500, 34235550, 19835706000) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)

def baseRank_93_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData501
def tailRank_93_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData211
theorem rank_eq_93_45 : buildWUTables 93 45 = (baseRank_93_45, tailRank_93_45) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_93_45
private theorem baseStats_93_45 : tailBase 93 45 = (104811, 6834128, 5629894, 482493494) := by decide +kernel
private theorem plateStats_93_45 : tailPlate 93 45 = (2254, 139311) := by decide +kernel
theorem groupStats_266_93_45 : statsWU 266 93 45 = (497007, 77233310, 29870008, 14108624488) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_93_45
theorem groupStats_267_93_45 : statsWU 267 93 45 = (499261, 77835128, 30009319, 14269309894) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_93_45
theorem groupStats_268_93_45 : statsWU 268 93 45 = (501515, 78439200, 30148630, 14431201190) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_269_93_45 : statsWU 269 93 45 = (503769, 79045526, 30287941, 14594302884) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_271_93_45 : statsWU 271 93 45 = (508277, 80264940, 30566563, 14924155498) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_272_93_45 : statsWU 272 93 45 = (510531, 80878028, 30705874, 15090915434) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_273_93_45 : statsWU 273 93 45 = (512785, 81493370, 30845185, 15258903800) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_274_93_45 : statsWU 274 93 45 = (515039, 82110966, 30984496, 15428125104) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_274_93_45
theorem groupStats_275_93_45 : statsWU 275 93 45 = (517293, 82730816, 31123807, 15598583854) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_276_93_45 : statsWU 276 93 45 = (519547, 83352920, 31263118, 15770284558) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_277_93_45 : statsWU 277 93 45 = (521801, 83977278, 31402429, 15943231724) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_278_93_45 : statsWU 278 93 45 = (524055, 84603890, 31541740, 16117429860) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_279_93_45 : statsWU 279 93 45 = (526309, 85232756, 31681051, 16292883474) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_280_93_45 : statsWU 280 93 45 = (528563, 85863876, 31820362, 16469597074) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_281_93_45 : statsWU 281 93 45 = (530817, 86497250, 31959673, 16647575168) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_93_45
theorem groupStats_282_93_45 : statsWU 282 93 45 = (533071, 87132878, 32098984, 16826822264) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_93_45
theorem groupStats_283_93_45 : statsWU 283 93 45 = (535325, 87770760, 32238295, 17007342870) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_93_45
theorem groupStats_284_93_45 : statsWU 284 93 45 = (537579, 88410896, 32377606, 17189141494) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_285_93_45 : statsWU 285 93 45 = (539833, 89053286, 32516917, 17372222644) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_286_93_45 : statsWU 286 93 45 = (542087, 89697930, 32656228, 17556590828) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_287_93_45 : statsWU 287 93 45 = (544341, 90344828, 32795539, 17742250554) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_93_45
theorem groupStats_288_93_45 : statsWU 288 93 45 = (546595, 90993980, 32934850, 17929206330) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_93_45
theorem groupStats_297_93_45 : statsWU 297 93 45 = (566881, 96937778, 34188649, 19670874384) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)

def baseRank_93_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData502
def tailRank_93_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData218
theorem rank_eq_93_46 : buildWUTables 93 46 = (baseRank_93_46, tailRank_93_46) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_93_46
private theorem baseStats_93_46 : tailBase 93 46 = (104904, 6840568, 5638496, 482956208) := by decide +kernel
private theorem plateStats_93_46 : tailPlate 93 46 = (2256, 139496) := by decide +kernel
theorem groupStats_266_93_46 : statsWU 266 93 46 = (497448, 77302216, 29910800, 14121177824) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_266_93_46
theorem groupStats_267_93_46 : statsWU 267 93 46 = (499704, 77904568, 30050296, 14282005808) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_267_93_46
theorem groupStats_268_93_46 : statsWU 268 93 46 = (501960, 78509176, 30189792, 14444040752) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_269_93_46 : statsWU 269 93 46 = (504216, 79116040, 30329288, 14607287168) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_270_93_46 : statsWU 270 93 46 = (506472, 79725160, 30468784, 14771749568) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_271_93_46 : statsWU 271 93 46 = (508728, 80336536, 30608280, 14937432464) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_272_93_46 : statsWU 272 93 46 = (510984, 80950168, 30747776, 15104340368) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_273_93_46 : statsWU 273 93 46 = (513240, 81566056, 30887272, 15272477792) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_274_93_46 : statsWU 274 93 46 = (515496, 82184200, 31026768, 15441849248) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_275_93_46 : statsWU 275 93 46 = (517752, 82804600, 31166264, 15612459248) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_276_93_46 : statsWU 276 93 46 = (520008, 83427256, 31305760, 15784312304) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_277_93_46 : statsWU 277 93 46 = (522264, 84052168, 31445256, 15957412928) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_278_93_46 : statsWU 278 93 46 = (524520, 84679336, 31584752, 16131765632) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_279_93_46 : statsWU 279 93 46 = (526776, 85308760, 31724248, 16307374928) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_280_93_46 : statsWU 280 93 46 = (529032, 85940440, 31863744, 16484245328) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_280_93_46
theorem groupStats_281_93_46 : statsWU 281 93 46 = (531288, 86574376, 32003240, 16662381344) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_93_46
theorem groupStats_282_93_46 : statsWU 282 93 46 = (533544, 87210568, 32142736, 16841787488) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_282_93_46
theorem groupStats_283_93_46 : statsWU 283 93 46 = (535800, 87849016, 32282232, 17022468272) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_283_93_46
theorem groupStats_284_93_46 : statsWU 284 93 46 = (538056, 88489720, 32421728, 17204428208) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_285_93_46 : statsWU 285 93 46 = (540312, 89132680, 32561224, 17387671808) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_286_93_46 : statsWU 286 93 46 = (542568, 89777896, 32700720, 17572203584) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_287_93_46 : statsWU 287 93 46 = (544824, 90425368, 32840216, 17758028048) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_93_46
theorem groupStats_288_93_46 : statsWU 288 93 46 = (547080, 91075096, 32979712, 17945149712) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_288_93_46
theorem groupStats_292_93_46 : statsWU 292 93 46 = (556104, 93696568, 33537696, 18706698608) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_297_93_46 : statsWU 297 93 46 = (567384, 97024168, 34235176, 19688363168) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece8

section BundlePiece9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q9 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_94_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData503
def tailRank_94_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData204
theorem rank_eq_94_44 : buildWUTables 94 44 = (baseRank_94_44, tailRank_94_44) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_94_44
private theorem baseStats_94_44 : tailBase 94 44 = (107865, 7108380, 5844885, 507263850) := by decide +kernel
private theorem plateStats_94_44 : tailPlate 94 44 = (2295, 143175) := by decide +kernel
theorem groupStats_264_94_44 : statsWU 264 94 44 = (500310, 77356035, 30327810, 14037851745) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_94_44
theorem groupStats_265_94_44 : statsWU 265 94 44 = (502605, 77964210, 30470985, 14199018120) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_94_44
theorem groupStats_266_94_44 : statsWU 266 94 44 = (504900, 78574680, 30614160, 14361403140) :=
  statsWU_of_cached (by decide) baseStats_94_44 plateStats_94_44 (by decide +kernel)
theorem groupStats_267_94_44 : statsWU 267 94 44 = (507195, 79187445, 30757335, 14525011395) :=
  statsWU_of_cached (by decide) baseStats_94_44 plateStats_94_44 (by decide +kernel)
theorem groupStats_268_94_44 : statsWU 268 94 44 = (509490, 79802505, 30900510, 14689847475) :=
  statsWU_of_cached (by decide) baseStats_94_44 plateStats_94_44 (by decide +kernel)
theorem groupStats_269_94_44 : statsWU 269 94 44 = (511785, 80419860, 31043685, 14855915970) :=
  statsWU_of_cached (by decide) baseStats_94_44 plateStats_94_44 (by decide +kernel)
theorem groupStats_270_94_44 : statsWU 270 94 44 = (514080, 81039510, 31186860, 15023221470) :=
  statsWU_of_cached (by decide) baseStats_94_44 plateStats_94_44 (by decide +kernel)
theorem groupStats_278_94_44 : statsWU 278 94 44 = (532440, 86079330, 32332260, 16406748450) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_94_44
theorem groupStats_279_94_44 : statsWU 279 94 44 = (534735, 86719635, 32475435, 16585393545) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_94_44
theorem groupStats_280_94_44 : statsWU 280 94 44 = (537030, 87362235, 32618610, 16765321545) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_94_44
theorem groupStats_281_94_44 : statsWU 281 94 44 = (539325, 88007130, 32761785, 16946537040) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_94_44
theorem groupStats_282_94_44 : statsWU 282 94 44 = (541620, 88654320, 32904960, 17129044620) :=
  statsWU_of_cached (by decide) baseStats_94_44 plateStats_94_44 (by decide +kernel)
theorem groupStats_287_94_44 : statsWU 287 94 44 = (553095, 91924695, 33620835, 18061124445) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_94_44
theorem groupStats_288_94_44 : statsWU 288 94 44 = (555390, 92585655, 33764010, 18251480925) :=
  statsWU_of_cached (by decide) baseStats_94_44 plateStats_94_44 (by decide +kernel)
theorem groupStats_289_94_44 : statsWU 289 94 44 = (557685, 93248910, 33907185, 18443161620) :=
  statsWU_of_cached (by decide) baseStats_94_44 plateStats_94_44 (by decide +kernel)
theorem groupStats_290_94_44 : statsWU 290 94 44 = (559980, 93914460, 34050360, 18636171120) :=
  statsWU_of_cached (by decide) baseStats_94_44 plateStats_94_44 (by decide +kernel)
theorem groupStats_291_94_44 : statsWU 291 94 44 = (562275, 94582305, 34193535, 18830514015) :=
  statsWU_of_cached (by decide) baseStats_94_44 plateStats_94_44 (by decide +kernel)

def baseRank_94_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData504
def tailRank_94_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData212
theorem rank_eq_94_45 : buildWUTables 94 45 = (baseRank_94_45, tailRank_94_45) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_94_45
private theorem baseStats_94_45 : tailBase 94 45 = (108100, 7124825, 5866495, 508458125) := by decide +kernel
private theorem plateStats_94_45 : tailPlate 94 45 = (2300, 143635) := by decide +kernel
theorem groupStats_264_94_45 : statsWU 264 94 45 = (501400, 77525525, 30428080, 14068524425) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_265_94_45 : statsWU 265 94 45 = (503700, 78135025, 30571715, 14230041925) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_94_45
theorem groupStats_266_94_45 : statsWU 266 94 45 = (506000, 78746825, 30715350, 14392780725) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_267_94_45 : statsWU 267 94 45 = (508300, 79360925, 30858985, 14556745425) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_268_94_45 : statsWU 268 94 45 = (510600, 79977325, 31002620, 14721940625) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_269_94_45 : statsWU 269 94 45 = (512900, 80596025, 31146255, 14888370925) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_269_94_45
theorem groupStats_278_94_45 : statsWU 278 94 45 = (533600, 86267825, 32438970, 16442582125) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_94_45
theorem groupStats_279_94_45 : statsWU 279 94 45 = (535900, 86909525, 32582605, 16621616425) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_94_45
theorem groupStats_280_94_45 : statsWU 280 94 45 = (538200, 87553525, 32726240, 16801936425) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_94_45
theorem groupStats_281_94_45 : statsWU 281 94 45 = (540500, 88199825, 32869875, 16983546725) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_281_94_45
theorem groupStats_284_94_45 : statsWU 284 94 45 = (547400, 90152525, 33300780, 17536165425) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_286_94_45 : statsWU 286 94 45 = (552000, 91465825, 33588050, 17911113725) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_287_94_45 : statsWU 287 94 45 = (554300, 92125925, 33731685, 18100562425) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_287_94_45
theorem groupStats_288_94_45 : statsWU 288 94 45 = (556600, 92788325, 33875320, 18291333625) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_289_94_45 : statsWU 289 94 45 = (558900, 93453025, 34018955, 18483431925) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_290_94_45 : statsWU 290 94 45 = (561200, 94120025, 34162590, 18676861925) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_291_94_45 : statsWU 291 94 45 = (563500, 94789325, 34306225, 18871628225) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)

def baseRank_94_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData505
def tailRank_94_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData219
theorem rank_eq_94_46 : buildWUTables 94 46 = (baseRank_94_46, tailRank_94_46) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_94_46
private theorem baseStats_94_46 : tailBase 94 46 = (108241, 7134694, 5879606, 509174876) := by decide +kernel
private theorem plateStats_94_46 : tailPlate 94 46 = (2303, 143914) := by decide +kernel
theorem groupStats_264_94_46 : statsWU 264 94 46 = (502054, 77627221, 30488900, 14086928219) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_264_94_46
theorem groupStats_265_94_46 : statsWU 265 94 46 = (504357, 78237516, 30632814, 14248656394) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_265_94_46
theorem groupStats_277_94_46 : statsWU 277 94 46 = (531993, 85740690, 32359782, 16286097464) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_277_94_46
theorem groupStats_278_94_46 : statsWU 278 94 46 = (534296, 86380924, 32503696, 16464082516) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_94_46
theorem groupStats_279_94_46 : statsWU 279 94 46 = (536599, 87023461, 32647610, 16643350339) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_279_94_46
theorem groupStats_280_94_46 : statsWU 280 94 46 = (538902, 87668301, 32791524, 16823905539) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_280_94_46
theorem groupStats_284_94_46 : statsWU 284 94 46 = (548114, 90270691, 33367180, 17559092229) :=
  statsWU_of_cached (by decide) baseStats_94_46 plateStats_94_46 (by decide +kernel)
theorem groupStats_286_94_46 : statsWU 286 94 46 = (552720, 91585704, 33655008, 17934529592) :=
  statsWU_of_cached (by decide) baseStats_94_46 plateStats_94_46 (by decide +kernel)
theorem groupStats_287_94_46 : statsWU 287 94 46 = (555023, 92246665, 33798922, 18124225399) :=
  statsWU_of_cached (by decide) baseStats_94_46 plateStats_94_46 (by decide +kernel)
theorem groupStats_288_94_46 : statsWU 288 94 46 = (557326, 92909929, 33942836, 18315245431) :=
  statsWU_of_cached (by decide) baseStats_94_46 plateStats_94_46 (by decide +kernel)
theorem groupStats_289_94_46 : statsWU 289 94 46 = (559629, 93575496, 34086750, 18507594294) :=
  statsWU_of_cached (by decide) baseStats_94_46 plateStats_94_46 (by decide +kernel)
theorem groupStats_290_94_46 : statsWU 290 94 46 = (561932, 94243366, 34230664, 18701276594) :=
  statsWU_of_cached (by decide) baseStats_94_46 plateStats_94_46 (by decide +kernel)
theorem groupStats_291_94_46 : statsWU 291 94 46 = (564235, 94913539, 34374578, 18896296937) :=
  statsWU_of_cached (by decide) baseStats_94_46 plateStats_94_46 (by decide +kernel)
theorem groupStats_292_94_46 : statsWU 292 94 46 = (566538, 95586015, 34518492, 19092659929) :=
  statsWU_of_cached (by decide) baseStats_94_46 plateStats_94_46 (by decide +kernel)
theorem groupStats_295_94_46 : statsWU 295 94 46 = (573447, 97617261, 34950234, 19689850859) :=
  statsWU_of_cached (by decide) baseStats_94_46 plateStats_94_46 (by decide +kernel)

def baseRank_95_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData508
def tailRank_95_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData213
theorem rank_eq_95_45 : buildWUTables 95 45 = (baseRank_95_45, tailRank_95_45) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_95_45
private theorem baseStats_95_45 : tailBase 95 45 = (111435, 7423135, 6108455, 535413895) := by decide +kernel
private theorem plateStats_95_45 : tailPlate 95 45 = (2346, 148005) := by decide +kernel
theorem groupStats_278_95_45 : statsWU 278 95 45 = (543099, 87928471, 33341375, 16767491119) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_278_95_45
theorem groupStats_279_95_45 : statsWU 279 95 45 = (545445, 88583005, 33489380, 16950106105) :=
  statsWU_of_cached (by decide) baseStats_95_45 plateStats_95_45 (by decide +kernel)
theorem groupStats_280_95_45 : statsWU 280 95 45 = (547791, 89239885, 33637385, 17134032505) :=
  statsWU_of_cached (by decide) baseStats_95_45 plateStats_95_45 (by decide +kernel)
theorem groupStats_289_95_45 : statsWU 289 95 45 = (568905, 95257375, 34969430, 18849157915) :=
  statsWU_of_cached (by decide) baseStats_95_45 plateStats_95_45 (by decide +kernel)
theorem groupStats_290_95_45 : statsWU 290 95 45 = (571251, 95937715, 35117435, 19046456515) :=
  statsWU_of_cached (by decide) baseStats_95_45 plateStats_95_45 (by decide +kernel)
theorem groupStats_291_95_45 : statsWU 291 95 45 = (573597, 96620401, 35265440, 19245118141) :=
  statsWU_of_cached (by decide) baseStats_95_45 plateStats_95_45 (by decide +kernel)
theorem groupStats_292_95_45 : statsWU 292 95 45 = (575943, 97305433, 35413445, 19445147485) :=
  statsWU_of_cached (by decide) baseStats_95_45 plateStats_95_45 (by decide +kernel)
theorem groupStats_293_95_45 : statsWU 293 95 45 = (578289, 97992811, 35561450, 19646549239) :=
  statsWU_of_cached (by decide) baseStats_95_45 plateStats_95_45 (by decide +kernel)

def baseRank_95_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData509
def tailRank_95_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData220
theorem rank_eq_95_46 : buildWUTables 95 46 = (baseRank_95_46, tailRank_95_46) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_95_46
private theorem baseStats_95_46 : tailBase 95 46 = (111625, 7436575, 6126215, 536400425) := by decide +kernel
private theorem plateStats_95_46 : tailPlate 95 46 = (2350, 148379) := by decide +kernel
theorem groupStats_277_95_46 : statsWU 277 95 46 = (541675, 87425875, 33279572, 16614536425) :=
  statsWU_of_cached (by decide) baseStats_95_46 plateStats_95_46 (by decide +kernel)
theorem groupStats_278_95_46 : statsWU 278 95 46 = (544025, 88079175, 33427951, 16796153825) :=
  statsWU_of_cached (by decide) baseStats_95_46 plateStats_95_46 (by decide +kernel)
theorem groupStats_279_95_46 : statsWU 279 95 46 = (546375, 88734825, 33576330, 16979080175) :=
  statsWU_of_cached (by decide) baseStats_95_46 plateStats_95_46 (by decide +kernel)
theorem groupStats_289_95_46 : statsWU 289 95 46 = (569875, 95420575, 35060120, 18881369925) :=
  statsWU_of_cached (by decide) baseStats_95_46 plateStats_95_46 (by decide +kernel)
theorem groupStats_291_95_46 : statsWU 291 95 46 = (574575, 96785925, 35356878, 19278005275) :=
  statsWU_of_cached (by decide) baseStats_95_46 plateStats_95_46 (by decide +kernel)
theorem groupStats_297_95_46 : statsWU 297 95 46 = (588675, 100938375, 36247152, 20500942925) :=
  statsWU_of_cached (by decide) baseStats_95_46 plateStats_95_46 (by decide +kernel)
theorem groupStats_298_95_46 : statsWU 298 95 46 = (591025, 101638675, 36395531, 20709632325) :=
  statsWU_of_cached (by decide) baseStats_95_46 plateStats_95_46 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece9

section BundlePiece10

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q10 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_95_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData510
def tailRank_95_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData225
theorem rank_eq_95_47 : buildWUTables 95 47 = (baseRank_95_47, tailRank_95_47) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_95_47
private theorem baseStats_95_47 : tailBase 95 47 = (111720, 7443296, 6135192, 536893784) := by decide +kernel
private theorem plateStats_95_47 : tailPlate 95 47 = (2352, 148568) := by decide +kernel
theorem groupStats_289_95_47 : statsWU 289 95 47 = (570360, 95502176, 35105952, 18897476024) :=
  statsWU_of_cached (by decide) baseStats_95_47 plateStats_95_47 (by decide +kernel)

def baseRank_96_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData513
def tailRank_96_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData221
theorem rank_eq_96_46 : buildWUTables 96 46 = (baseRank_96_46, tailRank_96_46) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_96_46
private theorem baseStats_96_46 : tailBase 96 46 = (115056, 7746305, 6378370, 564657295) := by decide +kernel
private theorem plateStats_96_46 : tailPlate 96 46 = (2397, 152891) := by decide +kernel
theorem groupStats_293_96_46 : statsWU 293 96 46 = (589662, 100057172, 36650788, 20069619178) :=
  statsWU_of_cached (by decide) baseStats_96_46 plateStats_96_46 (by decide +kernel)
theorem groupStats_356_96_46 : statsWU 356 96 46 = (740673, 149135747, 46282921, 36070090357) :=
  statsWU_of_cached (by decide) baseStats_96_46 plateStats_96_46 (by decide +kernel)

def baseRank_96_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData514
def tailRank_96_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData226
theorem rank_eq_96_47 : buildWUTables 96 47 = (baseRank_96_47, tailRank_96_47) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_96_47
private theorem baseStats_96_47 : tailBase 96 47 = (115200, 7756600, 6392048, 565421000) := by decide +kernel
private theorem plateStats_96_47 : tailPlate 96 47 = (2400, 153176) := by decide +kernel
theorem groupStats_244_96_47 : statsWU 244 96 47 = (472800, 68548600, 29215272, 11561621000) :=
  statsWU_of_cached (by decide) baseStats_96_47 plateStats_96_47 (by decide +kernel)
theorem groupStats_259_96_47 : statsWU 259 96 47 = (508800, 77620600, 31512912, 13848437000) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_96_47
theorem groupStats_277_96_47 : statsWU 277 96 47 = (552000, 89219800, 34270080, 16963985000) :=
  statsWU_of_cached (by decide) baseStats_96_47 plateStats_96_47 (by decide +kernel)
theorem groupStats_278_96_47 : statsWU 278 96 47 = (554400, 89887000, 34423256, 17149466600) :=
  statsWU_of_cached (by decide) baseStats_96_47 plateStats_96_47 (by decide +kernel)
theorem groupStats_279_96_47 : statsWU 279 96 47 = (556800, 90556600, 34576432, 17336285000) :=
  statsWU_of_cached (by decide) baseStats_96_47 plateStats_96_47 (by decide +kernel)
theorem groupStats_280_96_47 : statsWU 280 96 47 = (559200, 91228600, 34729608, 17524445000) :=
  statsWU_of_cached (by decide) baseStats_96_47 plateStats_96_47 (by decide +kernel)

def baseRank_97_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData516
def tailRank_97_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData207
theorem rank_eq_97_44 : buildWUTables 97 44 = (baseRank_97_44, tailRank_97_44) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_97_44
theorem groupStats_336_97_44 : statsWU 336 97 44 = (701055, 134277750, 44044800, 30725503200) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_336_97_44

def baseRank_97_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData518
def tailRank_97_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData222
theorem rank_eq_97_46 : buildWUTables 97 46 = (baseRank_97_46, tailRank_97_46) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_97_46
private theorem baseStats_97_46 : tailBase 97 46 = (118534, 8063978, 6636118, 593970208) := by decide +kernel
private theorem plateStats_97_46 : tailPlate 97 46 = (2444, 157450) := by decide +kernel
theorem groupStats_246_97_46 : statsWU 246 97 46 = (485134, 70935878, 30253618, 12063845508) :=
  statsWU_of_cached (by decide) baseStats_97_46 plateStats_97_46 (by decide +kernel)
theorem groupStats_247_97_46 : statsWU 247 97 46 = (487578, 71539546, 30411068, 12212951504) :=
  statsWU_of_cached (by decide) baseStats_97_46 plateStats_97_46 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece10

section BundlePiece11

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q11 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_97_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData519
def tailRank_97_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData227
theorem rank_eq_97_47 : buildWUTables 97 47 = (baseRank_97_47, tailRank_97_47) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_97_47
private theorem baseStats_97_47 : tailBase 97 47 = (118728, 8077992, 6654640, 595020672) := by decide +kernel
private theorem plateStats_97_47 : tailPlate 97 47 = (2448, 157832) := by decide +kernel
theorem groupStats_248_97_47 : statsWU 248 97 47 = (490824, 72264552, 30645104, 12383580096) :=
  statsWU_of_cached (by decide) baseStats_97_47 plateStats_97_47 (by decide +kernel)
theorem groupStats_301_97_47 : statsWU 301 97 47 = (620568, 107944152, 39010200, 22225830192) :=
  statsWU_of_cached (by decide) baseStats_97_47 plateStats_97_47 (by decide +kernel)

def baseRank_99_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData522
def tailRank_99_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData216
theorem rank_eq_99_45 : buildWUTables 99 45 = (baseRank_99_45, tailRank_99_45) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_99_45
private theorem baseStats_99_45 : tailBase 99 45 = (125235, 8694345, 7130805, 653631825) := by decide +kernel
private theorem plateStats_99_45 : tailPlate 99 45 = (2530, 165945) := by decide +kernel
theorem groupStats_347_99_45 : statsWU 347 99 45 = (755205, 149177655, 48451110, 35236254955) :=
  statsWU_of_cached (by decide) baseStats_99_45 plateStats_99_45 (by decide +kernel)

def baseRank_99_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData523
def tailRank_99_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData229
theorem rank_eq_99_47 : buildWUTables 99 47 = (baseRank_99_47, tailRank_99_47) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_99_47
private theorem baseStats_99_47 : tailBase 99 47 = (125928, 8745424, 7197224, 657539624) := by decide +kernel
private theorem plateStats_99_47 : tailPlate 99 47 = (2544, 167288) := by decide +kernel
theorem groupStats_306_99_47 : statsWU 306 99 47 = (655080, 115898704, 41993128, 24263804072) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_306_99_47
theorem groupStats_360_99_47 : statsWU 360 99 47 = (792456, 161713600, 51026680, 39576442808) :=
  statsWU_of_cached (by decide) baseStats_99_47 plateStats_99_47 (by decide +kernel)

def baseRank_100_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData524
def tailRank_100_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData230
theorem rank_eq_100_47 : buildWUTables 100 47 = (baseRank_100_47, tailRank_100_47) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_100_47
theorem groupStats_305_100_47 : statsWU 305 100 47 = (663552, 117216936, 42927440, 24474067704) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_305_100_47

def baseRank_100_48 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData525
def tailRank_100_48 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData236
theorem rank_eq_100_48 : buildWUTables 100 48 = (baseRank_100_48, tailRank_100_48) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_100_48
private theorem baseStats_100_48 : tailBase 100 48 = (129850, 9110276, 7501802, 691949874) := by decide +kernel
private theorem plateStats_100_48 : tailPlate 100 48 = (2597, 172578) := by decide +kernel
theorem groupStats_289_100_48 : statsWU 289 100 48 = (623280, 105082411, 40291622, 20842890929) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_289_100_48
theorem groupStats_338_100_48 : statsWU 338 100 48 = (750533, 145039853, 48747944, 33414978317) :=
  statsWU_of_cached (by decide) baseStats_100_48 plateStats_100_48 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece11

section BundlePiece12

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q12 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_101_48 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData530
def tailRank_101_48 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData237
theorem rank_eq_101_48 : buildWUTables 101 48 = (baseRank_101_48, tailRank_101_48) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_101_48
theorem groupStats_259_101_48 : statsWU 259 101 48 = (554337, 85197672, 36019949, 15243875010) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_259_101_48
theorem groupStats_309_101_48 : statsWU 309 101 48 = (686637, 122837022, 44896299, 25979821560) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_309_101_48

def baseRank_102_49 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData531
def tailRank_102_49 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData245
theorem rank_eq_102_49 : buildWUTables 102 49 = (baseRank_102_49, tailRank_102_49) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_102_49
private theorem baseStats_102_49 : tailBase 102 49 = (137700, 9856125, 8116125, 763673625) := by decide +kernel
private theorem plateStats_102_49 : tailPlate 102 49 = (2700, 183025) := by decide +kernel
theorem groupStats_303_102_49 : statsWU 303 102 49 = (683100, 120299625, 45087175, 24982978725) :=
  statsWU_of_cached (by decide) baseStats_102_49 plateStats_102_49 (by decide +kernel)
theorem groupStats_304_102_49 : statsWU 304 102 49 = (685800, 121120425, 45270200, 25232501925) :=
  statsWU_of_cached (by decide) baseStats_102_49 plateStats_102_49 (by decide +kernel)

def baseRank_102_50 : BTree Nat := (n (n (n (n (n (n (n (n (q12 0 2702 5453 8254) (q12 13752 19346 25037 33417)) (n (q12 41937 50598 61937 73457) (q12 85159 99525 114110 128915))) (n (n (q12 146367 164073 182034 202622) (q12 223496 244657 268422 292502)) (n (q12 316898 343872 371187 398844) (q12 429050 459620 490555 524007)))) (n (n (n (q12 557843 592064 628767 665871) (q12 703377 743327 783692 824473)) (n (q12 867657 911267 955304 1001700) (q12 1048530 1095795 1145372 1195388))) (n (n (q12 1245844 1298562 1351721 1405322) (q12 1461133 1517385 1574081 1632933)) (n (q12 1692227 1751965 1813807 1876090) (q12 1938819 2003598 2068819 2134486))))) (n (n (n (n (q12 2202151 2270257 2338811 2409309) (q12 2480249 2551637 2624917 2698638)) (n (q12 2772809 2848818 2925269 3002170) (q12 3080857 3159985 3239565 3320877))) (n (n (q12 3402631 3484837 3568723 3653050) (q12 3737831 3824238 3911087 3998390)) (n (q12 4087267 4176585 4266359 4357653) (q12 4449389 4541581 4635241 4729342)))) (n (n (n (q12 4823901 4919874 5016289 5113162) (q12 5211397 5310073 5409209 5509653)) (n (q12 5610539 5711885 5814487 5917530) (q12 6021035 6125742 6230891 6336502))) (n (n (q12 6443263 6550465 6658131 6766893) (q12 6876097 6985765 7096477 7207630)) (n (q12 7319249 7431858 7544909 7658426) (q12 7772881 7887777 8003141 8119389)))))) (n (n (n (n (n (q12 8236079 8353237 8471227 8589658) (q12 8708559 8828238 8948359 9068950)) (n (q12 9190267 9312025 9434255 9557157) (q12 9680501 9804317 9928753 10053630))) (n (n (q12 10178981 10304898 10431257 10558090) (q12 10685437 10813225 10941489 11070213)) (n (q12 11199379 11329021 11459071 11589563) (q12 11720480 11851805 11983522 12115615)))) (n (n (n (q12 12248068 12380866 12513994 12647437) (q12 12781181 12915212 13049516 13184080)) (n (q12 13318891 13453936 13589203 13724680) (q12 13860355 13996217 14132255 14268458))) (n (n (q12 14404816 14541319 14677957 14814721) (q12 14951602 15088591 15225680 15362861)) (n (q12 15500126 15637468 15774880 15912355) (q12 16049887 16187470 16325098 16462766))))) (n (n (n (n (q12 16600469 16738202 16875961 17013742) (q12 17151541 17289355 17427181 17565016)) (n (q12 17702858 17840705 17978555 18116407) (q12 18254260 18392113 18529966 18667819))) (n (n (q12 18805672 18943525 19081378 19219231) (q12 19357084 19494937 19632790 19770643)) (n (q12 19908496 20046349 20184202 20322055) (q12 20459908 20597761 20735614 20873467)))) (n (n (n (q12 21011320 21149173 21287026 21424879) (q12 21562732 21700585 21838438 21976291)) (n (q12 22114144 22251997 22389850 22527703) (q12 22665556 22803409 22941262 23079115))) (n (n (q12 23216968 23354821 23492674 23630527) (q12 23768380 23906233 24044086 24181939)) (n (q12 24319792 24457645 24595498 24733351) (q12 24871204 25009057 25146910 25284763))))))) (n (n (n (n (n (n (q12 25422616 25560469 25698322 25836175) (q12 25974028 26111881 26249734 26387587)) (n (q12 26525440 26663293 26801146 26938999) (q12 27076852 27214705 27352558 27490411))) (n (n (q12 27628264 27766117 27903970 28041823) (q12 28179676 28317529 28455382 28593235)) (n (q12 28731088 28868941 29006794 29144647) (q12 29282500 29420353 29558206 29696059)))) (n (n (n (q12 29833912 29971765 30109618 30247471) (q12 30385324 30523177 30661030 30798883)) (n (q12 30936736 31074589 31212442 31350295) (q12 31488148 31626001 31763854 31901707))) (n (n (q12 32039560 32177413 32315266 32453119) (q12 32590972 32728825 32866678 33004531)) (n (q12 33142384 33280237 33418090 33555943) (q12 33693796 33831649 33969502 34107355))))) (n (n (n (n (q12 34245208 34383061 34520914 34658767) (q12 34796620 34934473 35072326 35210179)) (n (q12 35348032 35485885 35623738 35761591) (q12 35899444 36037297 36175150 36313003))) (n (n (q12 36450856 36588709 36726562 36864415) (q12 37002268 37140121 37277974 37415827)) (n (q12 37553680 37691533 37829386 37967239) (q12 38105092 38242945 38380798 38518651)))) (n (n (n (q12 38656504 38794357 38932210 39070063) (q12 39207916 39345769 39483622 39621475)) (n (q12 39759328 39897181 40035034 40172887) (q12 40310740 40448593 40586446 40724299))) (n (n (q12 40862152 41000005 41137858 41275711) (q12 41413564 41551417 41689270 41827123)) (n (q12 41964976 42102829 42240682 42378535) (q12 42516388 42654241 42792094 42929947)))))) (n (n (n (n (n (q12 43067800 43205653 43343506 43481359) (q12 43619212 43757065 43894918 44032771)) (n (q12 44170624 44308477 44446330 44584183) (q12 44722036 44859889 44997742 45135595))) (n (n (q12 45273448 45411301 45549154 45687007) (q12 45824860 45962713 46100566 46238419)) (n (q12 46376272 46514125 46651978 46789831) (q12 46927684 47065537 47203390 47341243)))) (n (n (n (q12 47479096 47616949 47754802 47892655) (q12 48030508 48168361 48306214 48444067)) (n (q12 48581920 48719773 48857626 48995479) (q12 49133332 49271185 49409038 49546891))) (n (n (q12 49684744 49822597 49960450 50098303) (q12 50236156 50374009 50511862 50649715)) (n (q12 50787568 50925421 51063274 51201127) (q12 51338980 51476833 51614686 51752539))))) (n (n (n (n (q12 51890392 52028245 52166098 52303951) (q12 52441804 52579657 52717510 52855363)) (n (q12 52993216 53131069 53268922 53406775) (q12 53544628 53682481 53820334 53958187))) (n (n (q12 54096040 54233893 54371746 54509599) (q12 54647452 54785305 54923158 55061011)) (n (q12 55198864 55336717 55474570 55612423) (q12 55750276 55888129 56025982 56163835)))) (n (n (n (q12 56301688 56439541 56577394 56715247) (q12 56853100 56990953 57128806 57266659)) (n (q12 57404512 57542365 57680218 57818071) (q12 57955924 58093777 58231630 58369483))) (n (n (q12 58507336 58645189 58783042 58920895) (q12 59058748 59196601 59334454 59472307)) (n (q12 59610160 59748013 59885866 60023719) (q12 60161572 60299425 60437278 60575131)))))))) (n (n (n (n (n (n (n (q12 60712984 60850837 60988690 61126543) (q12 61264396 61402249 61540102 61677955)) (n (q12 61815808 61953661 62091514 62229367) (q12 62367220 62505073 62642926 62780779))) (n (n (q12 62918632 63056485 63194338 63332191) (q12 63470044 63607897 63745750 63883603)) (n (q12 64021456 64159309 64297162 64435015) (q12 64572868 64710721 64848574 64986427)))) (n (n (n (q12 65124280 65262133 65399986 65537839) (q12 65675692 65813545 65951398 66089251)) (n (q12 66227104 66364957 66502810 66640663) (q12 66778516 66916369 67054222 67192075))) (n (n (q12 67329928 67467781 67605634 67743487) (q12 67881340 68019193 68157046 68294899)) (n (q12 68432752 68570605 68708458 68846311) (q12 68984164 69122017 69259870 69397723))))) (n (n (n (n (q12 69535576 69673429 69811282 69949135) (q12 70086988 70224841 70362694 70500547)) (n (q12 70638400 70776253 70914106 71051959) (q12 71189812 71327665 71465518 71603371))) (n (n (q12 71741224 71879077 72016930 72154783) (q12 72292636 72430489 72568342 72706195)) (n (q12 72844048 72981901 73119754 73257607) (q12 73395460 73533313 73671166 73809019)))) (n (n (n (q12 73946872 74084725 74222578 74360431) (q12 74498284 74636137 74773990 74911843)) (n (q12 75049696 75187549 75325402 75463255) (q12 75601108 75738961 75876814 76014667))) (n (n (q12 76152520 76290373 76428226 76566079) (q12 76703932 76841785 76979638 77117491)) (n (q12 77255344 77393197 77531050 77668903) (q12 77806756 77944609 78082462 78220315)))))) (n (n (n (n (n (q12 78358168 78496021 78633874 78771727) (q12 78909580 79047433 79185286 79323139)) (n (q12 79460992 79598845 79736698 79874551) (q12 80012404 80150257 80288110 80425963))) (n (n (q12 80563816 80701669 80839522 80977375) (q12 81115228 81253081 81390934 81528787)) (n (q12 81666640 81804493 81942346 82080199) (q12 82218052 82355905 82493758 82631611)))) (n (n (n (q12 82769464 82907317 83045170 83183023) (q12 83320876 83458729 83596582 83734435)) (n (q12 83872288 84010141 84147994 84285847) (q12 84423700 84561553 84699406 84837259))) (n (n (q12 84975112 85112965 85250818 85388671) (q12 85526524 85664377 85802230 85940083)) (n (q12 86077936 86215789 86353642 86491495) (q12 86629348 86767201 86905054 87042907))))) (n (n (n (n (q12 87180760 87318613 87456466 87594319) (q12 87732172 87870025 88007878 88145731)) (n (q12 88283584 88421437 88559290 88697143) (q12 88834996 88972849 89110702 89248555))) (n (n (q12 89386408 89524261 89662114 89799967) (q12 89937820 90075673 90213526 90351379)) (n (q12 90489232 90627085 90764938 90902791) (q12 91040644 91178497 91316350 91454203)))) (n (n (n (q12 91592056 91729909 91867762 92005615) (q12 92143468 92281321 92419174 92557027)) (n (q12 92694880 92832733 92970586 93108439) (q12 93246292 93384145 93521998 93659851))) (n (n (q12 93797704 93935557 94073410 94211263) (q12 94349116 94486969 94624822 94762675)) (n (q12 94900528 95038381 95176234 95314087) (q12 95451940 95589793 95727646 95865499))))))) (n (n (n (n (n (n (q12 96003352 96141205 96279058 96416911) (q12 96554764 96692617 96830470 96968323)) (n (q12 97106176 97244029 97381882 97519735) (q12 97657588 97795441 97933294 98071147))) (n (n (q12 98209000 98346853 98484706 98622559) (q12 98760412 98898265 99036118 99173971)) (n (q12 99311824 99449677 99587530 99725383) (q12 99863236 100001089 100138942 100276795)))) (n (n (n (q12 100414648 100552501 100690354 100828207) (q12 100966060 101103913 101241766 101379619)) (n (q12 101517472 101655325 101793178 101931031) (q12 102068884 102206737 102344590 102482443))) (n (n (q12 102620296 102758149 102896002 103033855) (q12 103171708 103309561 103447414 103585267)) (n (q12 103723120 103860973 103998826 104136679) (q12 104274532 104412385 104550238 104688091))))) (n (n (n (n (q12 104825944 104963797 105101650 105239503) (q12 105377356 105515209 105653062 105790915)) (n (q12 105928768 106066621 106204474 106342327) (q12 106480180 106618033 106755886 106893739))) (n (n (q12 107031592 107169445 107307298 107445151) (q12 107583004 107720857 107858710 107996563)) (n (q12 108134416 108272269 108410122 108547975) (q12 108685828 108823681 108961534 109099387)))) (n (n (n (q12 109237240 109375093 109512946 109650799) (q12 109788652 109926505 110064358 110202211)) (n (q12 110340064 110477917 110615770 110753623) (q12 110891476 111029329 111167182 111305035))) (n (n (q12 111442888 111580741 111718594 111856447) (q12 111994300 112132153 112270006 112407859)) (n (q12 112545712 112683565 112821418 112959271) (q12 113097124 113234977 113372830 113510683)))))) (n (n (n (n (n (q12 113648536 113786389 113924242 114062095) (q12 114199948 114337801 114475654 114613507)) (n (q12 114751360 114889213 115027066 115164919) (q12 115302772 115440625 115578478 115716331))) (n (n (q12 115854184 115992037 116129890 116267743) (q12 116405596 116543449 116681302 116819155)) (n (q12 116957008 117094861 117232714 117370567) (q12 117508420 117646273 117784126 117921979)))) (n (n (n (q12 118059832 118197685 118335538 118473391) (q12 118611244 118749097 118886950 119024803)) (n (q12 119162656 119300509 119438362 119576215) (q12 119714068 119851921 119989774 120127627))) (n (n (q12 120265480 120403333 120541186 120679039) (q12 120816892 120954745 121092598 121230451)) (n (q12 121368304 121506157 121644010 121781863) (q12 121919716 122057569 122195422 122333275))))) (n (n (n (n (q12 122471128 122608981 122746834 122884687) (q12 123022540 123160393 123298246 123436099)) (n (q12 123573952 123711805 123849658 123987511) (q12 124125364 124263217 124401070 124538923))) (n (n (q12 124676776 124814629 124952482 125090335) (q12 125228188 125366041 125503894 125641747)) (n (q12 125779600 125917453 126055306 126193159) (q12 126331012 126468865 126606718 126744571)))) (n (n (n (q12 126882424 127020277 127158130 127295983) (q12 127433836 127571689 127709542 127847395)) (n (q12 127985248 128123101 128260954 128398807) (q12 128536660 128674513 128812366 128950219))) (n (n (q12 129088072 129225925 129363778 129501631) (q12 129639484 129777337 129915190 130053043)) (n (q12 130190896 130328749 130466602 130604455) (q12 130742308 130880161 131018014 131155867)))))))))
def tailRank_102_50 : BTree Nat := (n (n (n (n (n (n (n (n (q12 0 1 4 10) (q12 21 39 66 105)) (n (q12 159 231 325 445) (q12 595 780 1005 1275))) (n (n (q12 1596 1974 2415 2926) (q12 3514 4186 4950 5814)) (n (q12 6786 7875 9090 10440) (q12 11935 13585 15400 17391)))) (n (n (n (q12 19569 21945 24531 27339) (q12 30381 33670 37219 41041)) (n (q12 45150 49560 54285 59340) (q12 64740 70500 76636 83164))) (n (n (q12 90100 97461 105264 113526) (q12 122264 131496 141238 151509)) (n (q12 162325 173704 185663 198220) (q12 211391 225195 239648 254768))))) (n (n (n (n (q12 270572 287078 304302 322263) (q12 340977 360462 380735 401814)) (n (q12 423715 446457 470056 494530) (q12 519896 546172 573374 601521))) (n (n (q12 630629 660716 691799 723896) (q12 757023 791199 826440 862764)) (n (q12 900188 938730 978406 1019235) (q12 1061233 1104418 1148807 1194418)))) (n (n (n (q12 1241267 1289373 1338752 1389422) (q12 1441400 1494704 1549350 1605357)) (n (q12 1662741 1721520 1781711 1843332) (q12 1906399 1970931 2036944 2104456))) (n (n (q12 2173484 2244046 2316158 2389839) (q12 2465105 2541974 2620463 2700590)) (n (q12 2782371 2865825 2950968 3037818) (q12 3126392 3216708 3308782 3402633)))))) (n (n (n (n (n (q12 3498277 3595732 3695015 3796144) (q12 3899135 4004007 4110776 4219460)) (n (q12 4330076 4442642 4557174 4673691) (q12 4792209 4912746 5035319 5159946))) (n (n (q12 5286643 5415429 5546320 5679334) (q12 5814488 5951800 6091286 6232965)) (n (q12 6376853 6522968 6671327 6821947) (q12 6974845 7130038 7287542 7447373)))) (n (n (n (q12 7609547 7774079 7940984 8110277) (q12 8281972 8456083 8632624 8811608)) (n (q12 8993048 9176957 9363347 9552230) (q12 9743618 9937522 10133953 10332922))) (n (n (q12 10534439 10738514 10945157 11154377) (q12 11366183 11580584 11797588 12017203)) (n (q12 12239437 12464297 12691790 12921923) (q12 13154702 13390133 13628222 13868974))))) (n (n (n (n (q12 14112394 14358487 14607257 14858708) (q12 15112844 15369668 15629183 15891392)) (n (q12 16156297 16423900 16694203 16967207) (q12 17242913 17521322 17802434 18086249))) (n (n (q12 18372767 18661988 18953912 19248539) (q12 19545869 19845902 20148638 20454077)) (n (q12 20762219 21073064 21386612 21702863) (q12 22021817 22343474 22667834 22994897)))) (n (n (n (q12 23324663 23657132 23992304 24330179) (q12 24670757 25014038 25360022 25708709)) (n (q12 26060099 26414192 26770988 27130487) (q12 27492689 27857594 28225202 28595513))) (n (n (q12 28968527 29344244 29722664 30103787) (q12 30487613 30874142 31263374 31655309)) (n (q12 32049947 32447288 32847332 33250079) (q12 33655529 34063682 34474538 34888097))))))) (n (n (n (n (n (n (q12 35304359 35723324 36144992 36569363) (q12 36996437 37426214 37858694 38293877)) (n (q12 38731763 39172352 39615644 40061639) (q12 40510337 40961738 41415842 41872649))) (n (n (q12 42332159 42794372 43259288 43726907) (q12 44197229 44670254 45145982 45624413)) (n (q12 46105547 46589384 47075924 47565167) (q12 48057113 48551762 49049114 49549169)))) (n (n (n (q12 50051927 50557388 51065552 51576419) (q12 52089989 52606262 53125238 53646917)) (n (q12 54171299 54698384 55228172 55760663) (q12 56295857 56833754 57374354 57917657))) (n (n (q12 58463663 59012372 59563784 60117899) (q12 60674717 61234238 61796462 62361389)) (n (q12 62929019 63499352 64072388 64648127) (q12 65226569 65807714 66391562 66978113))))) (n (n (n (n (q12 67567367 68159324 68753984 69351347) (q12 69951413 70554182 71159654 71767829)) (n (q12 72378707 72992288 73608572 74227559) (q12 74849249 75473642 76100738 76730537))) (n (n (q12 77363039 77998244 78636152 79276763) (q12 79920077 80566094 81214814 81866237)) (n (q12 82520363 83177192 83836724 84498959) (q12 85163897 85831538 86501882 87174929)))) (n (n (n (q12 87850679 88529132 89210288 89894147) (q12 90580709 91269974 91961942 92656613)) (n (q12 93353987 94054064 94756844 95462327) (q12 96170513 96881402 97594994 98311289))) (n (n (q12 99030287 99751988 100476392 101203499) (q12 101933309 102665822 103401038 104138957)) (n (q12 104879579 105622904 106368932 107117663) (q12 107869097 108623234 109380074 110139617)))))) (n (n (n (n (n (q12 110901863 111666812 112434464 113204819) (q12 113977877 114753638 115532102 116313269)) (n (q12 117097139 117883712 118672988 119464967) (q12 120259649 121057034 121857122 122659913))) (n (n (q12 123465407 124273604 125084504 125898107) (q12 126714413 127533422 128355134 129179549)) (n (q12 130006667 130836488 131669012 132504239) (q12 133342169 134182802 135026138 135872177)))) (n (n (n (q12 136720919 137572364 138426512 139283363) (q12 140142917 141005174 141870134 142737797)) (n (q12 143608163 144481232 145357004 146235479) (q12 147116657 148000538 148887122 149776409))) (n (n (q12 150668399 151563092 152460488 153360587) (q12 154263389 155168894 156077102 156988013)) (n (q12 157901627 158817944 159736964 160658687) (q12 161583113 162510242 163440074 164372609))))) (n (n (n (n (q12 165307847 166245788 167186432 168129779) (q12 169075829 170024582 170976038 171930197)) (n (q12 172887059 173846624 174808892 175773863) (q12 176741537 177711914 178684994 179660777))) (n (n (q12 180639263 181620452 182604344 183590939) (q12 184580237 185572238 186566942 187564349)) (n (q12 188564459 189567272 190572788 191581007) (q12 192591929 193605554 194621882 195640913)))) (n (n (n (q12 196662647 197687084 198714224 199744067) (q12 200776613 201811862 202849814 203890469)) (n (q12 204933827 205979888 207028652 208080119) (q12 209134289 210191162 211250738 212313017))) (n (n (q12 213377999 214445684 215516072 216589163) (q12 217664957 218743454 219824654 220908557)) (n (q12 221995163 223084472 224176484 225271199) (q12 226368617 227468738 228571562 229677089)))))))) (n (n (n (n (n (n (n (q12 230785319 231896252 233009888 234126227) (q12 235245269 236367014 237491462 238618613)) (n (q12 239748467 240881024 242016284 243154247) (q12 244294913 245438282 246584354 247733129))) (n (n (q12 248884607 250038788 251195672 252355259) (q12 253517549 254682542 255850238 257020637)) (n (q12 258193739 259369544 260548052 261729263) (q12 262913177 264099794 265289114 266481137)))) (n (n (n (q12 267675863 268873292 270073424 271276259) (q12 272481797 273690038 274900982 276114629)) (n (q12 277330979 278550032 279771788 280996247) (q12 282223409 283453274 284685842 285921113))) (n (n (q12 287159087 288399764 289643144 290889227) (q12 292138013 293389502 294643694 295900589)) (n (q12 297160187 298422488 299687492 300955199) (q12 302225609 303498722 304774538 306053057))))) (n (n (n (n (q12 307334279 308618204 309904832 311194163) (q12 312486197 313780934 315078374 316378517)) (n (q12 317681363 318986912 320295164 321606119) (q12 322919777 324236138 325555202 326876969))) (n (n (q12 328201439 329528612 330858488 332191067) (q12 333526349 334864334 336205022 337548413)) (n (q12 338894507 340243304 341594804 342949007) (q12 344305913 345665522 347027834 348392849)))) (n (n (n (q12 349760567 351130988 352504112 353879939) (q12 355258469 356639702 358023638 359410277)) (n (q12 360799619 362191664 363586412 364983863) (q12 366384017 367786874 369192434 370600697))) (n (n (q12 372011663 373425332 374841704 376260779) (q12 377682557 379107038 380534222 381964109)) (n (q12 383396699 384831992 386269988 387710687) (q12 389154089 390600194 392049002 393500513)))))) (n (n (n (n (n (q12 394954727 396411644 397871264 399333587) (q12 400798613 402266342 403736774 405209909)) (n (q12 406685747 408164288 409645532 411129479) (q12 412616129 414105482 415597538 417092297))) (n (n (q12 418589759 420089924 421592792 423098363) (q12 424606637 426117614 427631294 429147677)) (n (q12 430666763 432188552 433713044 435240239) (q12 436770137 438302738 439838042 441376049)))) (n (n (n (q12 442916759 444460172 446006288 447555107) (q12 449106629 450660854 452217782 453777413)) (n (q12 455339747 456904784 458472524 460042967) (q12 461616113 463191962 464770514 466351769))) (n (n (q12 467935727 469522388 471111752 472703819) (q12 474298589 475896062 477496238 479099117)) (n (q12 480704699 482312984 483923972 485537663) (q12 487154057 488773154 490394954 492019457))))) (n (n (n (n (q12 493646663 495276572 496909184 498544499) (q12 500182517 501823238 503466662 505112789)) (n (q12 506761619 508413152 510067388 511724327) (q12 513383969 515046314 516711362 518379113))) (n (n (q12 520049567 521722724 523398584 525077147) (q12 526758413 528442382 530129054 531818429)) (n (q12 533510507 535205288 536902772 538602959) (q12 540305849 542011442 543719738 545430737)))) (n (n (n (q12 547144439 548860844 550579952 552301763) (q12 554026277 555753494 557483414 559216037)) (n (q12 560951363 562689392 564430124 566173559) (q12 567919697 569668538 571420082 573174329))) (n (n (q12 574931279 576690932 578453288 580218347) (q12 581986109 583756574 585529742 587305613)) (n (q12 589084187 590865464 592649444 594436127) (q12 596225513 598017602 599812394 601609889))))))) (n (n (n (n (n (n (q12 603410087 605212988 607018592 608826899) (q12 610637909 612451622 614268038 616087157)) (n (q12 617908979 619733504 621560732 623390663) (q12 625223297 627058634 628896674 630737417))) (n (n (q12 632580863 634427012 636275864 638127419) (q12 639981677 641838638 643698302 645560669)) (n (q12 647425739 649293512 651163988 653037167) (q12 654913049 656791634 658672922 660556913)))) (n (n (n (q12 662443607 664333004 666225104 668119907) (q12 670017413 671917622 673820534 675726149)) (n (q12 677634467 679545488 681459212 683375639) (q12 685294769 687216602 689141138 691068377))) (n (n (q12 692998319 694930964 696866312 698804363) (q12 700745117 702688574 704634734 706583597)) (n (q12 708535163 710489432 712446404 714406079) (q12 716368457 718333538 720301322 722271809))))) (n (n (n (n (q12 724244999 726220892 728199488 730180787) (q12 732164789 734151494 736140902 738133013)) (n (q12 740127827 742125344 744125564 746128487) (q12 748134113 750142442 752153474 754167209))) (n (n (q12 756183647 758202788 760224632 762249179) (q12 764276429 766306382 768339038 770374397)) (n (q12 772412459 774453224 776496692 778542863) (q12 780591737 782643314 784697594 786754577)))) (n (n (n (q12 788814263 790876652 792941744 795009539) (q12 797080037 799153238 801229142 803307749)) (n (q12 805389059 807473072 809559788 811649207) (q12 813741329 815836154 817933682 820033913))) (n (n (q12 822136847 824242484 826350824 828461867) (q12 830575613 832692062 834811214 836933069)) (n (q12 839057627 841184888 843314852 845447519) (q12 847582889 849720962 851861738 854005217)))))) (n (n (n (n (n (q12 856151399 858300284 860451872 862606163) (q12 864763157 866922854 869085254 871250357)) (n (q12 873418163 875588672 877761884 879937799) (q12 882116417 884297738 886481762 888668489))) (n (n (q12 890857919 893050052 895244888 897442427) (q12 899642669 901845614 904051262 906259613)) (n (q12 908470667 910684424 912900884 915120047) (q12 917341913 919566482 921793754 924023729)))) (n (n (n (q12 926256407 928491788 930729872 932970659) (q12 935214149 937460342 939709238 941960837)) (n (q12 944215139 946472144 948731852 950994263) (q12 953259377 955527194 957797714 960070937))) (n (n (q12 962346863 964625492 966906824 969190859) (q12 971477597 973767038 976059182 978354029)) (n (q12 980651579 982951832 985254788 987560447) (q12 989868809 992179874 994493642 996810113))))) (n (n (n (n (q12 999129287 1001451164 1003775744 1006103027) (q12 1008433013 1010765702 1013101094 1015439189)) (n (q12 1017779987 1020123488 1022469692 1024818599) (q12 1027170209 1029524522 1031881538 1034241257))) (n (n (q12 1036603679 1038968804 1041336632 1043707163) (q12 1046080397 1048456334 1050834974 1053216317)) (n (q12 1055600363 1057987112 1060376564 1062768719) (q12 1065163577 1067561138 1069961402 1072364369)))) (n (n (n (q12 1074770039 1077178412 1079589488 1082003267) (q12 1084419749 1086838934 1089260822 1091685413)) (n (q12 1094112707 1096542704 1098975404 1101410807) (q12 1103848913 1106289722 1108733234 1111179449))) (n (n (q12 1113628367 1116079988 1118534312 1120991339) (q12 1123451069 1125913502 1128378638 1130846477)) (n (q12 1133317019 1135790264 1138266212 1140744863) (q12 1143226217 1145710274 1148197034 1150686497)))))))))
theorem rank_eq_102_50 : buildWUTables 102 50 = (baseRank_102_50, tailRank_102_50) := by decide +kernel
private theorem baseStats_102_50 : tailBase 102 50 = (137853, 9867752, 8131576, 764590402) := by decide +kernel
private theorem plateStats_102_50 : tailPlate 102 50 = (2703, 183328) := by decide +kernel
theorem groupStats_295_102_50 : statsWU 295 102 50 = (662235, 113957579, 43697208, 23071014109) :=
  statsWU_of_cached (by decide) baseStats_102_50 plateStats_102_50 (by decide +kernel)
theorem groupStats_303_102_50 : statsWU 303 102 50 = (683859, 120433967, 45163832, 25010805841) :=
  statsWU_of_cached (by decide) baseStats_102_50 plateStats_102_50 (by decide +kernel)
theorem groupStats_304_102_50 : statsWU 304 102 50 = (686562, 121255679, 45347160, 25260606289) :=
  statsWU_of_cached (by decide) baseStats_102_50 plateStats_102_50 (by decide +kernel)

def baseRank_102_51 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData532
def tailRank_102_51 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData262
theorem rank_eq_102_51 : buildWUTables 102 51 = (baseRank_102_51, tailRank_102_51) := by decide +kernel
private theorem baseStats_102_51 : tailBase 102 51 = (137904, 9871628, 8136778, 764896028) := by decide +kernel
private theorem plateStats_102_51 : tailPlate 102 51 = (2704, 183430) := by decide +kernel
theorem groupStats_295_102_51 : statsWU 295 102 51 = (662480, 113999964, 43722198, 23079572204) :=
  statsWU_of_cached (by decide) baseStats_102_51 plateStats_102_51 (by decide +kernel)
theorem groupStats_303_102_51 : statsWU 303 102 51 = (684112, 120478748, 45189638, 25020081580) :=
  statsWU_of_cached (by decide) baseStats_102_51 plateStats_102_51 (by decide +kernel)
theorem groupStats_304_102_51 : statsWU 304 102 51 = (686816, 121300764, 45373068, 25269974444) :=
  statsWU_of_cached (by decide) baseStats_102_51 plateStats_102_51 (by decide +kernel)

def baseRank_102_52 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData532
def tailRank_102_52 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData262
theorem rank_eq_102_52 : buildWUTables 102 52 = (baseRank_102_52, tailRank_102_52) := by decide +kernel
private theorem baseStats_102_52 : tailBase 102 52 = (137904, 9871628, 8136778, 764896028) := by decide +kernel
private theorem plateStats_102_52 : tailPlate 102 52 = (2704, 183430) := by decide +kernel
theorem groupStats_295_102_52 : statsWU 295 102 52 = (662480, 113999964, 43722198, 23079572204) :=
  statsWU_of_cached (by decide) baseStats_102_52 plateStats_102_52 (by decide +kernel)
theorem groupStats_303_102_52 : statsWU 303 102 52 = (684112, 120478748, 45189638, 25020081580) :=
  statsWU_of_cached (by decide) baseStats_102_52 plateStats_102_52 (by decide +kernel)
theorem groupStats_304_102_52 : statsWU 304 102 52 = (686816, 121300764, 45373068, 25269974444) :=
  statsWU_of_cached (by decide) baseStats_102_52 plateStats_102_52 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece12

section BundlePiece13

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q13 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_102_53 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData532
def tailRank_102_53 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData262
theorem rank_eq_102_53 : buildWUTables 102 53 = (baseRank_102_53, tailRank_102_53) := by decide +kernel
private theorem baseStats_102_53 : tailBase 102 53 = (137904, 9871628, 8136778, 764896028) := by decide +kernel
private theorem plateStats_102_53 : tailPlate 102 53 = (2704, 183430) := by decide +kernel
theorem groupStats_295_102_53 : statsWU 295 102 53 = (662480, 113999964, 43722198, 23079572204) :=
  statsWU_of_cached (by decide) baseStats_102_53 plateStats_102_53 (by decide +kernel)
theorem groupStats_303_102_53 : statsWU 303 102 53 = (684112, 120478748, 45189638, 25020081580) :=
  statsWU_of_cached (by decide) baseStats_102_53 plateStats_102_53 (by decide +kernel)
theorem groupStats_304_102_53 : statsWU 304 102 53 = (686816, 121300764, 45373068, 25269974444) :=
  statsWU_of_cached (by decide) baseStats_102_53 plateStats_102_53 (by decide +kernel)

def baseRank_103_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData533
def tailRank_103_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData232
theorem rank_eq_103_47 : buildWUTables 103 47 = (baseRank_103_47, tailRank_103_47) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_103_47
theorem groupStats_355_103_47 : statsWU 355 103 47 = (833112, 168697200, 55607664, 40788904968) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_355_103_47

def baseRank_104_50 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData541
def tailRank_104_50 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData255
theorem rank_eq_104_50 : buildWUTables 104 50 = (baseRank_104_50, tailRank_104_50) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_104_50
theorem groupStats_346_104_50 : statsWU 346 104 50 = (827475, 164010220, 55881465, 38701983760) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_346_104_50

def baseRank_107_49 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData556
def tailRank_107_49 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData250
theorem rank_eq_107_49 : buildWUTables 107 49 = (baseRank_107_49, tailRank_107_49) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_107_49
private theorem baseStats_107_49 : tailBase 107 49 = (157825, 11851625, 9726375, 963506875) := by decide +kernel
private theorem plateStats_107_49 : tailPlate 107 49 = (2950, 209275) := by decide +kernel
theorem groupStats_344_107_49 : statsWU 344 107 49 = (859925, 170175175, 59533825, 39979554925) :=
  statsWU_of_cached (by decide) baseStats_107_49 plateStats_107_49 (by decide +kernel)

def baseRank_107_52 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData559
def tailRank_107_52 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData275
theorem rank_eq_107_52 : buildWUTables 107 52 = (baseRank_107_52, tailRank_107_52) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_107_52
theorem groupStats_366_107_52 : statsWU 366 107 52 = (930468, 194430712, 64726250, 48478722852) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_366_107_52


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece13

section BundlePiece14

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q14 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_107_53 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData560
def tailRank_107_53 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData281
theorem rank_eq_107_53 : buildWUTables 107 53 = (baseRank_107_53, tailRank_107_53) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_107_53
private theorem baseStats_107_53 : tailBase 107 53 = (158895, 11936925, 9838125, 970563825) := by decide +kernel
private theorem plateStats_107_53 : tailPlate 107 53 = (2970, 211365) := by decide +kernel
theorem groupStats_331_107_53 : statsWU 331 107 53 = (827145, 158283675, 57395250, 35839626075) :=
  statsWU_of_cached (by decide) baseStats_107_53 plateStats_107_53 (by decide +kernel)
theorem groupStats_333_107_53 : statsWU 333 107 53 = (833085, 160258725, 57817980, 36496331685) :=
  statsWU_of_cached (by decide) baseStats_107_53 plateStats_107_53 (by decide +kernel)

def baseRank_108_49 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData562
def tailRank_108_49 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData251
theorem rank_eq_108_49 : buildWUTables 108 49 = (baseRank_108_49, tailRank_108_49) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_108_49
private theorem baseStats_108_49 : tailBase 108 49 = (162000, 12278750, 10067950, 1007592250) := by decide +kernel
private theorem plateStats_108_49 : tailPlate 108 49 = (3000, 214675) := by decide +kernel
theorem groupStats_346_108_49 : statsWU 346 108 49 = (879000, 175037750, 61375275, 41366805250) :=
  statsWU_of_cached (by decide) baseStats_108_49 plateStats_108_49 (by decide +kernel)
theorem groupStats_347_108_49 : statsWU 347 108 49 = (882000, 176078750, 61589950, 41728032250) :=
  statsWU_of_cached (by decide) baseStats_108_49 plateStats_108_49 (by decide +kernel)

def baseRank_108_52 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData565
def tailRank_108_52 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData276
theorem rank_eq_108_52 : buildWUTables 108 52 = (baseRank_108_52, tailRank_108_52) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_108_52
private theorem baseStats_108_52 : tailBase 108 52 = (163134, 12369988, 10186706, 1015211078) := by decide +kernel
private theorem plateStats_108_52 : tailPlate 108 52 = (3021, 216876) := by decide +kernel
theorem groupStats_287_108_52 : statsWU 287 108 52 = (706914, 119766538, 49224386, 23694190388) :=
  statsWU_of_cached (by decide) baseStats_108_52 plateStats_108_52 (by decide +kernel)
theorem groupStats_302_108_52 : statsWU 302 108 52 = (752229, 133134463, 52477526, 27638574143) :=
  statsWU_of_cached (by decide) baseStats_108_52 plateStats_108_52 (by decide +kernel)
theorem groupStats_336_108_52 : statsWU 336 108 52 = (854943, 165951586, 59851310, 38133531164) :=
  statsWU_of_cached (by decide) baseStats_108_52 plateStats_108_52 (by decide +kernel)
theorem groupStats_368_108_52 : statsWU 368 108 52 = (951615, 200028466, 66791342, 50153872652) :=
  statsWU_of_cached (by decide) baseStats_108_52 plateStats_108_52 (by decide +kernel)

def baseRank_108_53 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData566
def tailRank_108_53 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData282
theorem rank_eq_108_53 : buildWUTables 108 53 = (baseRank_108_53, tailRank_108_53) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_108_53
private theorem baseStats_108_53 : tailBase 108 53 = (163296, 12383028, 10204038, 1016300124) := by decide +kernel
private theorem plateStats_108_53 : tailPlate 108 53 = (3024, 217197) := by decide +kernel
theorem groupStats_302_108_53 : statsWU 302 108 53 = (752976, 133267428, 52557453, 27666101484) :=
  statsWU_of_cached (by decide) baseStats_108_53 plateStats_108_53 (by decide +kernel)
theorem groupStats_310_108_53 : statsWU 310 108 53 = (777168, 140682276, 54295029, 29938879404) :=
  statsWU_of_cached (by decide) baseStats_108_53 plateStats_108_53 (by decide +kernel)
theorem groupStats_368_108_53 : statsWU 368 108 53 = (952560, 200227860, 66892455, 50203758780) :=
  statsWU_of_cached (by decide) baseStats_108_53 plateStats_108_53 (by decide +kernel)
theorem groupStats_369_108_53 : statsWU 369 108 53 = (955584, 201343716, 67109652, 50615509644) :=
  statsWU_of_cached (by decide) baseStats_108_53 plateStats_108_53 (by decide +kernel)

def baseRank_108_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData567
def tailRank_108_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData287
theorem rank_eq_108_54 : buildWUTables 108 54 = (baseRank_108_54, tailRank_108_54) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_108_54
private theorem baseStats_108_54 : tailBase 108 54 = (163350, 12387375, 10209870, 1016663175) := by decide +kernel
private theorem plateStats_108_54 : tailPlate 108 54 = (3025, 217305) := by decide +kernel
theorem groupStats_301_108_54 : statsWU 301 108 54 = (750200, 132398200, 52367040, 27399385200) :=
  statsWU_of_cached (by decide) baseStats_108_54 plateStats_108_54 (by decide +kernel)
theorem groupStats_302_108_54 : statsWU 302 108 54 = (753225, 133311750, 52584345, 27675277300) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_302_108_54


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece14

section BundlePiece15

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q15 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_108_55 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData567
def tailRank_108_55 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData287
theorem rank_eq_108_55 : buildWUTables 108 55 = (baseRank_108_55, tailRank_108_55) := by decide +kernel
private theorem baseStats_108_55 : tailBase 108 55 = (163350, 12387375, 10209870, 1016663175) := by decide +kernel
private theorem plateStats_108_55 : tailPlate 108 55 = (3025, 217305) := by decide +kernel
theorem groupStats_302_108_55 : statsWU 302 108 55 = (753225, 133311750, 52584345, 27675277300) :=
  statsWU_of_cached (by decide) baseStats_108_55 plateStats_108_55 (by decide +kernel)

def baseRank_108_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData567
def tailRank_108_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData287
theorem rank_eq_108_56 : buildWUTables 108 56 = (baseRank_108_56, tailRank_108_56) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_108_56
private theorem baseStats_108_56 : tailBase 108 56 = (163350, 12387375, 10209870, 1016663175) := by decide +kernel
private theorem plateStats_108_56 : tailPlate 108 56 = (3025, 217305) := by decide +kernel
theorem groupStats_301_108_56 : statsWU 301 108 56 = (750200, 132398200, 52367040, 27399385200) :=
  statsWU_of_cached (by decide) baseStats_108_56 plateStats_108_56 (by decide +kernel)
theorem groupStats_302_108_56 : statsWU 302 108 56 = (753225, 133311750, 52584345, 27675277300) :=
  statsWU_of_cached (by decide) baseStats_108_56 plateStats_108_56 (by decide +kernel)

def baseRank_111_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData575
def tailRank_111_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData289
theorem rank_eq_111_54 : buildWUTables 111 54 = (baseRank_111_54, tailRank_111_54) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_111_54
private theorem baseStats_111_54 : tailBase 111 54 = (177045, 13801535, 11369875, 1164373925) := by decide +kernel
private theorem plateStats_111_54 : tailPlate 111 54 = (3190, 235455) := by decide +kernel
theorem groupStats_249_111_54 : statsWU 249 111 54 = (620455, 93615335, 44098120, 16244748025) :=
  statsWU_of_cached (by decide) baseStats_111_54 plateStats_111_54 (by decide +kernel)
theorem groupStats_277_111_54 : statsWU 277 111 54 = (709775, 117151155, 50690860, 22452264725) :=
  statsWU_of_cached (by decide) baseStats_111_54 plateStats_111_54 (by decide +kernel)

def baseRank_111_55 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData576
def tailRank_111_55 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData294
theorem rank_eq_111_55 : buildWUTables 111 55 = (baseRank_111_55, tailRank_111_55) := by decide +kernel
private theorem baseStats_111_55 : tailBase 111 55 = (177156, 13810720, 11382140, 1165162460) := by decide +kernel
private theorem plateStats_111_55 : tailPlate 111 55 = (3192, 235676) := by decide +kernel
theorem groupStats_249_111_55 : statsWU 249 111 55 = (620844, 93674560, 44141104, 16254991340) :=
  statsWU_of_cached (by decide) baseStats_111_55 plateStats_111_55 (by decide +kernel)
theorem groupStats_277_111_55 : statsWU 277 111 55 = (710220, 117225136, 50740032, 22466399900) :=
  statsWU_of_cached (by decide) baseStats_111_55 plateStats_111_55 (by decide +kernel)

def baseRank_111_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData576
def tailRank_111_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData294
theorem rank_eq_111_56 : buildWUTables 111 56 = (baseRank_111_56, tailRank_111_56) := by decide +kernel
private theorem baseStats_111_56 : tailBase 111 56 = (177156, 13810720, 11382140, 1165162460) := by decide +kernel
private theorem plateStats_111_56 : tailPlate 111 56 = (3192, 235676) := by decide +kernel
theorem groupStats_249_111_56 : statsWU 249 111 56 = (620844, 93674560, 44141104, 16254991340) :=
  statsWU_of_cached (by decide) baseStats_111_56 plateStats_111_56 (by decide +kernel)
theorem groupStats_277_111_56 : statsWU 277 111 56 = (710220, 117225136, 50740032, 22466399900) :=
  statsWU_of_cached (by decide) baseStats_111_56 plateStats_111_56 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece15

section BundlePiece16

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q16 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_111_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData576
def tailRank_111_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData294
theorem rank_eq_111_57 : buildWUTables 111 57 = (baseRank_111_57, tailRank_111_57) := by decide +kernel
private theorem baseStats_111_57 : tailBase 111 57 = (177156, 13810720, 11382140, 1165162460) := by decide +kernel
private theorem plateStats_111_57 : tailPlate 111 57 = (3192, 235676) := by decide +kernel
theorem groupStats_371_111_57 : statsWU 371 111 57 = (1010268, 214590712, 72893576, 54282439652) :=
  statsWU_of_cached (by decide) baseStats_111_57 plateStats_111_57 (by decide +kernel)

def baseRank_112_51 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData578
def tailRank_112_51 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData271
theorem rank_eq_112_51 : buildWUTables 112 51 = (baseRank_112_51, tailRank_112_51) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_112_51
private theorem baseStats_112_51 : tailBase 112 51 = (180544, 14196078, 11643788, 1208357618) := by decide +kernel
private theorem plateStats_112_51 : tailPlate 112 51 = (3224, 239330) := by decide +kernel
theorem groupStats_303_112_51 : statsWU 303 112 51 = (799552, 142640238, 57595148, 29762061810) :=
  statsWU_of_cached (by decide) baseStats_112_51 plateStats_112_51 (by decide +kernel)
theorem groupStats_307_112_51 : statsWU 307 112 51 = (812448, 146579966, 58552468, 30965664834) :=
  statsWU_of_cached (by decide) baseStats_112_51 plateStats_112_51 (by decide +kernel)
theorem groupStats_355_112_51 : statsWU 355 112 51 = (967200, 197880254, 70040308, 48001409794) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_355_112_51

def baseRank_112_52 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData579
def tailRank_112_52 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData278
theorem rank_eq_112_52 : buildWUTables 112 52 = (baseRank_112_52, tailRank_112_52) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_112_52
private theorem baseStats_112_52 : tailBase 112 52 = (181048, 14238132, 11698160, 1211999972) := by decide +kernel
private theorem plateStats_112_52 : tailPlate 112 52 = (3233, 240302) := by decide +kernel
theorem groupStats_302_112_52 : statsWU 302 112 52 = (798551, 142061253, 57595842, 29548595139) :=
  statsWU_of_cached (by decide) baseStats_112_52 plateStats_112_52 (by decide +kernel)
theorem groupStats_364_112_52 : statsWU 364 112 52 = (998997, 208909994, 72494566, 51906843094) :=
  statsWU_of_cached (by decide) baseStats_112_52 plateStats_112_52 (by decide +kernel)

def baseRank_112_53 : BTree Nat := (n (n (n (n (n (n (n (n (q16 0 3239 6530 9878) (q16 16456 23140 29931 39944)) (n (q16 50111 60435 73968 87702) (q16 101639 118770 136146 153768))) (n (n (q16 174566 195650 217020 241545) (q16 266394 291566 319869 348531)) (n (q16 377550 409673 442187 475089) (q16 511065 547461 584273 624126)))) (n (n (n (q16 664425 705165 748910 793124) (q16 837801 885444 933576 982190)) (n (q16 1033728 1085772 1138314 1193735) (q16 1249676 1306128 1365411 1425225))) (n (n (q16 1485560 1548675 1612329 1676511) (q16 1743419 1810871 1878855 1949509)) (n (q16 2020710 2092447 2166796 2241696) (q16 2317133 2395126 2473670 2552755))))) (n (n (n (n (q16 2634335 2716470 2799144 2884257) (q16 2969923 3056132 3144718 3233861)) (n (q16 3323545 3415550 3508110 3601215) (q16 3696579 3792502 3888968 3987637))) (n (n (q16 4086863 4186636 4288550 4391025) (q16 4494045 4599150 4704814 4811027)) (n (q16 4919263 5028062 5137408 5248721) (q16 5360595 5473020 5587350 5702245)))) (n (n (n (q16 5817689 5934982 6052838 6171247) (q16 6291443 6412206 6533520 6656565)) (n (q16 6780175 6904340 7030174 7156577) (q16 7283533 7412102 7541238 7670931))) (n (n (q16 7802175 7933990 8066360 8200225) (q16 8334659 8469652 8606078 8743077)) (n (q16 8880633 9019566 9159070 9299135) (q16 9440515 9582470 9724984 9868757)))))) (n (n (n (n (n (q16 10013103 10158012 10304118 10450801) (q16 10598045 10746430 10895390 11044915)) (n (q16 11195519 11346702 11498448 11651217) (q16 11804563 11958476 12113350 12268805))) (n (n (q16 12424825 12581750 12739254 12897327) (q16 13056243 13215742 13375808 13536661)) (n (q16 13698095 13860100 14022830 14186145) (q16 14350029 14514582 14679718 14845427)))) (n (n (n (q16 15011743 15178646 15346120 15514145) (q16 15682756 15851882 16021558 16191765)) (n (q16 16362486 16533702 16705449 16877655) (q16 17050356 17223534 17397171 17571250))) (n (n (q16 17745754 17920666 18095970 18271650) (q16 18447690 18624075 18800790 18977820)) (n (q16 19155151 19332769 19510660 19688811) (q16 19867209 20045841 20224695 20403759))))) (n (n (n (n (q16 20583021 20762470 20942095 21121885) (q16 21301830 21481920 21662145 21842496)) (n (q16 22022964 22203540 22384216 22564984) (q16 22745836 22926765 23107764 23288826))) (n (n (q16 23469945 23651115 23832330 24013585) (q16 24194875 24376195 24557541 24738909)) (n (q16 24920295 25101696 25283109 25464531) (q16 25645960 25827394 26008831 26190270)))) (n (n (n (q16 26371710 26553150 26734590 26916030) (q16 27097470 27278910 27460350 27641790)) (n (q16 27823230 28004670 28186110 28367550) (q16 28548990 28730430 28911870 29093310))) (n (n (q16 29274750 29456190 29637630 29819070) (q16 30000510 30181950 30363390 30544830)) (n (q16 30726270 30907710 31089150 31270590) (q16 31452030 31633470 31814910 31996350))))))) (n (n (n (n (n (n (q16 32177790 32359230 32540670 32722110) (q16 32903550 33084990 33266430 33447870)) (n (q16 33629310 33810750 33992190 34173630) (q16 34355070 34536510 34717950 34899390))) (n (n (q16 35080830 35262270 35443710 35625150) (q16 35806590 35988030 36169470 36350910)) (n (q16 36532350 36713790 36895230 37076670) (q16 37258110 37439550 37620990 37802430)))) (n (n (n (q16 37983870 38165310 38346750 38528190) (q16 38709630 38891070 39072510 39253950)) (n (q16 39435390 39616830 39798270 39979710) (q16 40161150 40342590 40524030 40705470))) (n (n (q16 40886910 41068350 41249790 41431230) (q16 41612670 41794110 41975550 42156990)) (n (q16 42338430 42519870 42701310 42882750) (q16 43064190 43245630 43427070 43608510))))) (n (n (n (n (q16 43789950 43971390 44152830 44334270) (q16 44515710 44697150 44878590 45060030)) (n (q16 45241470 45422910 45604350 45785790) (q16 45967230 46148670 46330110 46511550))) (n (n (q16 46692990 46874430 47055870 47237310) (q16 47418750 47600190 47781630 47963070)) (n (q16 48144510 48325950 48507390 48688830) (q16 48870270 49051710 49233150 49414590)))) (n (n (n (q16 49596030 49777470 49958910 50140350) (q16 50321790 50503230 50684670 50866110)) (n (q16 51047550 51228990 51410430 51591870) (q16 51773310 51954750 52136190 52317630))) (n (n (q16 52499070 52680510 52861950 53043390) (q16 53224830 53406270 53587710 53769150)) (n (q16 53950590 54132030 54313470 54494910) (q16 54676350 54857790 55039230 55220670)))))) (n (n (n (n (n (q16 55402110 55583550 55764990 55946430) (q16 56127870 56309310 56490750 56672190)) (n (q16 56853630 57035070 57216510 57397950) (q16 57579390 57760830 57942270 58123710))) (n (n (q16 58305150 58486590 58668030 58849470) (q16 59030910 59212350 59393790 59575230)) (n (q16 59756670 59938110 60119550 60300990) (q16 60482430 60663870 60845310 61026750)))) (n (n (n (q16 61208190 61389630 61571070 61752510) (q16 61933950 62115390 62296830 62478270)) (n (q16 62659710 62841150 63022590 63204030) (q16 63385470 63566910 63748350 63929790))) (n (n (q16 64111230 64292670 64474110 64655550) (q16 64836990 65018430 65199870 65381310)) (n (q16 65562750 65744190 65925630 66107070) (q16 66288510 66469950 66651390 66832830))))) (n (n (n (n (q16 67014270 67195710 67377150 67558590) (q16 67740030 67921470 68102910 68284350)) (n (q16 68465790 68647230 68828670 69010110) (q16 69191550 69372990 69554430 69735870))) (n (n (q16 69917310 70098750 70280190 70461630) (q16 70643070 70824510 71005950 71187390)) (n (q16 71368830 71550270 71731710 71913150) (q16 72094590 72276030 72457470 72638910)))) (n (n (n (q16 72820350 73001790 73183230 73364670) (q16 73546110 73727550 73908990 74090430)) (n (q16 74271870 74453310 74634750 74816190) (q16 74997630 75179070 75360510 75541950))) (n (n (q16 75723390 75904830 76086270 76267710) (q16 76449150 76630590 76812030 76993470)) (n (q16 77174910 77356350 77537790 77719230) (q16 77900670 78082110 78263550 78444990)))))))) (n (n (n (n (n (n (n (q16 78626430 78807870 78989310 79170750) (q16 79352190 79533630 79715070 79896510)) (n (q16 80077950 80259390 80440830 80622270) (q16 80803710 80985150 81166590 81348030))) (n (n (q16 81529470 81710910 81892350 82073790) (q16 82255230 82436670 82618110 82799550)) (n (q16 82980990 83162430 83343870 83525310) (q16 83706750 83888190 84069630 84251070)))) (n (n (n (q16 84432510 84613950 84795390 84976830) (q16 85158270 85339710 85521150 85702590)) (n (q16 85884030 86065470 86246910 86428350) (q16 86609790 86791230 86972670 87154110))) (n (n (q16 87335550 87516990 87698430 87879870) (q16 88061310 88242750 88424190 88605630)) (n (q16 88787070 88968510 89149950 89331390) (q16 89512830 89694270 89875710 90057150))))) (n (n (n (n (q16 90238590 90420030 90601470 90782910) (q16 90964350 91145790 91327230 91508670)) (n (q16 91690110 91871550 92052990 92234430) (q16 92415870 92597310 92778750 92960190))) (n (n (q16 93141630 93323070 93504510 93685950) (q16 93867390 94048830 94230270 94411710)) (n (q16 94593150 94774590 94956030 95137470) (q16 95318910 95500350 95681790 95863230)))) (n (n (n (q16 96044670 96226110 96407550 96588990) (q16 96770430 96951870 97133310 97314750)) (n (q16 97496190 97677630 97859070 98040510) (q16 98221950 98403390 98584830 98766270))) (n (n (q16 98947710 99129150 99310590 99492030) (q16 99673470 99854910 100036350 100217790)) (n (q16 100399230 100580670 100762110 100943550) (q16 101124990 101306430 101487870 101669310)))))) (n (n (n (n (n (q16 101850750 102032190 102213630 102395070) (q16 102576510 102757950 102939390 103120830)) (n (q16 103302270 103483710 103665150 103846590) (q16 104028030 104209470 104390910 104572350))) (n (n (q16 104753790 104935230 105116670 105298110) (q16 105479550 105660990 105842430 106023870)) (n (q16 106205310 106386750 106568190 106749630) (q16 106931070 107112510 107293950 107475390)))) (n (n (n (q16 107656830 107838270 108019710 108201150) (q16 108382590 108564030 108745470 108926910)) (n (q16 109108350 109289790 109471230 109652670) (q16 109834110 110015550 110196990 110378430))) (n (n (q16 110559870 110741310 110922750 111104190) (q16 111285630 111467070 111648510 111829950)) (n (q16 112011390 112192830 112374270 112555710) (q16 112737150 112918590 113100030 113281470))))) (n (n (n (n (q16 113462910 113644350 113825790 114007230) (q16 114188670 114370110 114551550 114732990)) (n (q16 114914430 115095870 115277310 115458750) (q16 115640190 115821630 116003070 116184510))) (n (n (q16 116365950 116547390 116728830 116910270) (q16 117091710 117273150 117454590 117636030)) (n (q16 117817470 117998910 118180350 118361790) (q16 118543230 118724670 118906110 119087550)))) (n (n (n (q16 119268990 119450430 119631870 119813310) (q16 119994750 120176190 120357630 120539070)) (n (q16 120720510 120901950 121083390 121264830) (q16 121446270 121627710 121809150 121990590))) (n (n (q16 122172030 122353470 122534910 122716350) (q16 122897790 123079230 123260670 123442110)) (n (q16 123623550 123804990 123986430 124167870) (q16 124349310 124530750 124712190 124893630))))))) (n (n (n (n (n (n (q16 125075070 125256510 125437950 125619390) (q16 125800830 125982270 126163710 126345150)) (n (q16 126526590 126708030 126889470 127070910) (q16 127252350 127433790 127615230 127796670))) (n (n (q16 127978110 128159550 128340990 128522430) (q16 128703870 128885310 129066750 129248190)) (n (q16 129429630 129611070 129792510 129973950) (q16 130155390 130336830 130518270 130699710)))) (n (n (n (q16 130881150 131062590 131244030 131425470) (q16 131606910 131788350 131969790 132151230)) (n (q16 132332670 132514110 132695550 132876990) (q16 133058430 133239870 133421310 133602750))) (n (n (q16 133784190 133965630 134147070 134328510) (q16 134509950 134691390 134872830 135054270)) (n (q16 135235710 135417150 135598590 135780030) (q16 135961470 136142910 136324350 136505790))))) (n (n (n (n (q16 136687230 136868670 137050110 137231550) (q16 137412990 137594430 137775870 137957310)) (n (q16 138138750 138320190 138501630 138683070) (q16 138864510 139045950 139227390 139408830))) (n (n (q16 139590270 139771710 139953150 140134590) (q16 140316030 140497470 140678910 140860350)) (n (q16 141041790 141223230 141404670 141586110) (q16 141767550 141948990 142130430 142311870)))) (n (n (n (q16 142493310 142674750 142856190 143037630) (q16 143219070 143400510 143581950 143763390)) (n (q16 143944830 144126270 144307710 144489150) (q16 144670590 144852030 145033470 145214910))) (n (n (q16 145396350 145577790 145759230 145940670) (q16 146122110 146303550 146484990 146666430)) (n (q16 146847870 147029310 147210750 147392190) (q16 147573630 147755070 147936510 148117950)))))) (n (n (n (n (n (q16 148299390 148480830 148662270 148843710) (q16 149025150 149206590 149388030 149569470)) (n (q16 149750910 149932350 150113790 150295230) (q16 150476670 150658110 150839550 151020990))) (n (n (q16 151202430 151383870 151565310 151746750) (q16 151928190 152109630 152291070 152472510)) (n (q16 152653950 152835390 153016830 153198270) (q16 153379710 153561150 153742590 153924030)))) (n (n (n (q16 154105470 154286910 154468350 154649790) (q16 154831230 155012670 155194110 155375550)) (n (q16 155556990 155738430 155919870 156101310) (q16 156282750 156464190 156645630 156827070))) (n (n (q16 157008510 157189950 157371390 157552830) (q16 157734270 157915710 158097150 158278590)) (n (q16 158460030 158641470 158822910 159004350) (q16 159185790 159367230 159548670 159730110))))) (n (n (n (n (q16 159911550 160092990 160274430 160455870) (q16 160637310 160818750 161000190 161181630)) (n (q16 161363070 161544510 161725950 161907390) (q16 162088830 162270270 162451710 162633150))) (n (n (q16 162814590 162996030 163177470 163358910) (q16 163540350 163721790 163903230 164084670)) (n (q16 164266110 164447550 164628990 164810430) (q16 164991870 165173310 165354750 165536190)))) (n (n (n (q16 165717630 165899070 166080510 166261950) (q16 166443390 166624830 166806270 166987710)) (n (q16 167169150 167350590 167532030 167713470) (q16 167894910 168076350 168257790 168439230))) (n (n (q16 168620670 168802110 168983550 169164990) (q16 169346430 169527870 169709310 169890750)) (n (q16 170072190 170253630 170435070 170616510) (q16 170797950 170979390 171160830 171342270)))))))))
def tailRank_112_53 : BTree Nat := (n (n (n (n (n (n (n (n (q16 0 1 4 10) (q16 21 39 66 105)) (n (q16 159 231 325 445) (q16 595 780 1005 1275))) (n (n (q16 1596 1974 2415 2926) (q16 3514 4186 4950 5814)) (n (q16 6786 7875 9090 10440) (q16 11935 13585 15400 17391)))) (n (n (n (q16 19569 21945 24531 27339) (q16 30381 33670 37219 41041)) (n (q16 45150 49560 54285 59340) (q16 64740 70500 76636 83164))) (n (n (q16 90100 97461 105264 113526) (q16 122265 131499 141246 151524)) (n (q16 162352 173747 185729 198315) (q16 211525 225376 239889 255080))))) (n (n (n (n (q16 270971 287578 304923 323022) (q16 341897 361564 382045 403356)) (n (q16 425519 448550 472471 497298) (q16 523053 549752 577417 606064))) (n (n (q16 635715 666386 698099 730870) (q16 764721 799668 835733 872932)) (n (q16 911287 950814 991535 1033466) (q16 1076629 1121040 1166721 1213688)))) (n (n (n (q16 1261963 1311562 1362507 1414814) (q16 1468505 1523596 1580109 1638060)) (n (q16 1697471 1758358 1820743 1884642) (q16 1950077 2017064 2085625 2155776))) (n (n (q16 2227539 2300930 2375971 2452678) (q16 2531073 2611172 2692997 2776564)) (n (q16 2861895 2949006 3037919 3128650) (q16 3221221 3315648 3411953 3510152)))))) (n (n (n (n (n (q16 3610267 3712314 3816315 3922286) (q16 4030249 4140220 4252221 4366268)) (n (q16 4482383 4600582 4720887 4843314) (q16 4967885 5094616 5223529 5354640))) (n (n (q16 5487971 5623538 5761363 5901462) (q16 6043857 6188564 6335605 6484996)) (n (q16 6636759 6790910 6947471 7106458) (q16 7267893 7431792 7598177 7767064)))) (n (n (n (q16 7938475 8112426 8288939 8468030) (q16 8649720 8834026 9020968 9210563)) (n (q16 9402831 9597789 9795456 9995850) (q16 10198989 10404891 10613574 10825055))) (n (n (q16 11039351 11256479 11476455 11699295) (q16 11925015 12153630 12385155 12619605)) (n (q16 12856994 13097336 13340645 13586934) (q16 13836216 14088504 14343810 14602146))))) (n (n (n (n (q16 14863524 15127955 15395450 15666020) (q16 15939675 16216425 16496280 16779249)) (n (q16 17065341 17354565 17646929 17942441) (q16 18241109 18542940 18847941 19156119))) (n (n (q16 19467480 19782030 20099775 20420720) (q16 20744870 21072230 21402804 21736596)) (n (q16 22073610 22413849 22757316 23104014) (q16 23453945 23807111 24163514 24523155)))) (n (n (n (q16 24886035 25252155 25621515 25994115) (q16 26369955 26749035 27131355 27516915)) (n (q16 27905715 28297755 28693035 29091555) (q16 29493315 29898315 30306555 30718035))) (n (n (q16 31132755 31550715 31971915 32396355) (q16 32824035 33254955 33689115 34126515)) (n (q16 34567155 35011035 35458155 35908515) (q16 36362115 36818955 37279035 37742355))))))) (n (n (n (n (n (n (q16 38208915 38678715 39151755 39628035) (q16 40107555 40590315 41076315 41565555)) (n (q16 42058035 42553755 43052715 43554915) (q16 44060355 44569035 45080955 45596115))) (n (n (q16 46114515 46636155 47161035 47689155) (q16 48220515 48755115 49292955 49834035)) (n (q16 50378355 50925915 51476715 52030755) (q16 52588035 53148555 53712315 54279315)))) (n (n (n (q16 54849555 55423035 55999755 56579715) (q16 57162915 57749355 58339035 58931955)) (n (q16 59528115 60127515 60730155 61336035) (q16 61945155 62557515 63173115 63791955))) (n (n (q16 64414035 65039355 65667915 66299715) (q16 66934755 67573035 68214555 68859315)) (n (q16 69507315 70158555 70813035 71470755) (q16 72131715 72795915 73463355 74134035))))) (n (n (n (n (q16 74807955 75485115 76165515 76849155) (q16 77536035 78226155 78919515 79616115)) (n (q16 80315955 81019035 81725355 82434915) (q16 83147715 83863755 84583035 85305555))) (n (n (q16 86031315 86760315 87492555 88228035) (q16 88966755 89708715 90453915 91202355)) (n (q16 91954035 92708955 93467115 94228515) (q16 94993155 95761035 96532155 97306515)))) (n (n (n (q16 98084115 98864955 99649035 100436355) (q16 101226915 102020715 102817755 103618035)) (n (q16 104421555 105228315 106038315 106851555) (q16 107668035 108487755 109310715 110136915))) (n (n (q16 110966355 111799035 112634955 113474115) (q16 114316515 115162155 116011035 116863155)) (n (q16 117718515 118577115 119438955 120304035) (q16 121172355 122043915 122918715 123796755)))))) (n (n (n (n (n (q16 124678035 125562555 126450315 127341315) (q16 128235555 129133035 130033755 130937715)) (n (q16 131844915 132755355 133669035 134585955) (q16 135506115 136429515 137356155 138286035))) (n (n (q16 139219155 140155515 141095115 142037955) (q16 142984035 143933355 144885915 145841715)) (n (q16 146800755 147763035 148728555 149697315) (q16 150669315 151644555 152623035 153604755)))) (n (n (n (q16 154589715 155577915 156569355 157564035) (q16 158561955 159563115 160567515 161575155)) (n (q16 162586035 163600155 164617515 165638115) (q16 166661955 167689035 168719355 169752915))) (n (n (q16 170789715 171829755 172873035 173919555) (q16 174969315 176022315 177078555 178138035)) (n (q16 179200755 180266715 181335915 182408355) (q16 183484035 184562955 185645115 186730515))))) (n (n (n (n (q16 187819155 188911035 190006155 191104515) (q16 192206115 193310955 194419035 195530355)) (n (q16 196644915 197762715 198883755 200008035) (q16 201135555 202266315 203400315 204537555))) (n (n (q16 205678035 206821755 207968715 209118915) (q16 210272355 211429035 212588955 213752115)) (n (q16 214918515 216088155 217261035 218437155) (q16 219616515 220799115 221984955 223174035)))) (n (n (n (q16 224366355 225561915 226760715 227962755) (q16 229168035 230376555 231588315 232803315)) (n (q16 234021555 235243035 236467755 237695715) (q16 238926915 240161355 241399035 242639955))) (n (n (q16 243884115 245131515 246382155 247636035) (q16 248893155 250153515 251417115 252683955)) (n (q16 253954035 255227355 256503915 257783715) (q16 259066755 260353035 261642555 262935315)))))))) (n (n (n (n (n (n (n (q16 264231315 265530555 266833035 268138755) (q16 269447715 270759915 272075355 273394035)) (n (q16 274715955 276041115 277369515 278701155) (q16 280036035 281374155 282715515 284060115))) (n (n (q16 285407955 286759035 288113355 289470915) (q16 290831715 292195755 293563035 294933555)) (n (q16 296307315 297684315 299064555 300448035) (q16 301834755 303224715 304617915 306014355)))) (n (n (n (q16 307414035 308816955 310223115 311632515) (q16 313045155 314461035 315880155 317302515)) (n (q16 318728115 320156955 321589035 323024355) (q16 324462915 325904715 327349755 328798035))) (n (n (q16 330249555 331704315 333162315 334623555) (q16 336088035 337555755 339026715 340500915)) (n (q16 341978355 343459035 344942955 346430115) (q16 347920515 349414155 350911035 352411155))))) (n (n (n (n (q16 353914515 355421115 356930955 358444035) (q16 359960355 361479915 363002715 364528755)) (n (q16 366058035 367590555 369126315 370665315) (q16 372207555 373753035 375301755 376853715))) (n (n (q16 378408915 379967355 381529035 383093955) (q16 384662115 386233515 387808155 389386035)) (n (q16 390967155 392551515 394139115 395729955) (q16 397324035 398921355 400521915 402125715)))) (n (n (n (q16 403732755 405343035 406956555 408573315) (q16 410193315 411816555 413443035 415072755)) (n (q16 416705715 418341915 419981355 421624035) (q16 423269955 424919115 426571515 428227155))) (n (n (q16 429886035 431548155 433213515 434882115) (q16 436553955 438229035 439907355 441588915)) (n (q16 443273715 444961755 446653035 448347555) (q16 450045315 451746315 453450555 455158035)))))) (n (n (n (n (n (q16 456868755 458582715 460299915 462020355) (q16 463744035 465470955 467201115 468934515)) (n (q16 470671155 472411035 474154155 475900515) (q16 477650115 479402955 481159035 482918355))) (n (n (q16 484680915 486446715 488215755 489988035) (q16 491763555 493542315 495324315 497109555)) (n (q16 498898035 500689755 502484715 504282915) (q16 506084355 507889035 509696955 511508115)))) (n (n (n (q16 513322515 515140155 516961035 518785155) (q16 520612515 522443115 524276955 526114035)) (n (q16 527954355 529797915 531644715 533494755) (q16 535348035 537204555 539064315 540927315))) (n (n (q16 542793555 544663035 546535755 548411715) (q16 550290915 552173355 554059035 555947955)) (n (q16 557840115 559735515 561634155 563536035) (q16 565441155 567349515 569261115 571175955))))) (n (n (n (n (q16 573094035 575015355 576939915 578867715) (q16 580798755 582733035 584670555 586611315)) (n (q16 588555315 590502555 592453035 594406755) (q16 596363715 598323915 600287355 602254035))) (n (n (q16 604223955 606197115 608173515 610153155) (q16 612136035 614122155 616111515 618104115)) (n (q16 620099955 622099035 624101355 626106915) (q16 628115715 630127755 632143035 634161555)))) (n (n (n (q16 636183315 638208315 640236555 642268035) (q16 644302755 646340715 648381915 650426355)) (n (q16 652474035 654524955 656579115 658636515) (q16 660697155 662761035 664828155 666898515))) (n (n (q16 668972115 671048955 673129035 675212355) (q16 677298915 679388715 681481755 683578035)) (n (q16 685677555 687780315 689886315 691995555) (q16 694108035 696223755 698342715 700464915))))))) (n (n (n (n (n (n (q16 702590355 704719035 706850955 708986115) (q16 711124515 713266155 715411035 717559155)) (n (q16 719710515 721865115 724022955 726184035) (q16 728348355 730515915 732686715 734860755))) (n (n (q16 737038035 739218555 741402315 743589315) (q16 745779555 747973035 750169755 752369715)) (n (q16 754572915 756779355 758989035 761201955) (q16 763418115 765637515 767860155 770086035)))) (n (n (n (q16 772315155 774547515 776783115 779021955) (q16 781264035 783509355 785757915 788009715)) (n (q16 790264755 792523035 794784555 797049315) (q16 799317315 801588555 803863035 806140755))) (n (n (q16 808421715 810705915 812993355 815284035) (q16 817577955 819875115 822175515 824479155)) (n (q16 826786035 829096155 831409515 833726115) (q16 836045955 838369035 840695355 843024915))))) (n (n (n (n (q16 845357715 847693755 850033035 852375555) (q16 854721315 857070315 859422555 861778035)) (n (q16 864136755 866498715 868863915 871232355) (q16 873604035 875978955 878357115 880738515))) (n (n (q16 883123155 885511035 887902155 890296515) (q16 892694115 895094955 897499035 899906355)) (n (q16 902316915 904730715 907147755 909568035) (q16 911991555 914418315 916848315 919281555)))) (n (n (n (q16 921718035 924157755 926600715 929046915) (q16 931496355 933949035 936404955 938864115)) (n (q16 941326515 943792155 946261035 948733155) (q16 951208515 953687115 956168955 958654035))) (n (n (q16 961142355 963633915 966128715 968626755) (q16 971128035 973632555 976140315 978651315)) (n (q16 981165555 983683035 986203755 988727715) (q16 991254915 993785355 996319035 998855955)))))) (n (n (n (n (n (q16 1001396115 1003939515 1006486155 1009036035) (q16 1011589155 1014145515 1016705115 1019267955)) (n (q16 1021834035 1024403355 1026975915 1029551715) (q16 1032130755 1034713035 1037298555 1039887315))) (n (n (q16 1042479315 1045074555 1047673035 1050274755) (q16 1052879715 1055487915 1058099355 1060714035)) (n (q16 1063331955 1065953115 1068577515 1071205155) (q16 1073836035 1076470155 1079107515 1081748115)))) (n (n (n (q16 1084391955 1087039035 1089689355 1092342915) (q16 1094999715 1097659755 1100323035 1102989555)) (n (q16 1105659315 1108332315 1111008555 1113688035) (q16 1116370755 1119056715 1121745915 1124438355))) (n (n (q16 1127134035 1129832955 1132535115 1135240515) (q16 1137949155 1140661035 1143376155 1146094515)) (n (q16 1148816115 1151540955 1154269035 1157000355) (q16 1159734915 1162472715 1165213755 1167958035))))) (n (n (n (n (q16 1170705555 1173456315 1176210315 1178967555) (q16 1181728035 1184491755 1187258715 1190028915)) (n (q16 1192802355 1195579035 1198358955 1201142115) (q16 1203928515 1206718155 1209511035 1212307155))) (n (n (q16 1215106515 1217909115 1220714955 1223524035) (q16 1226336355 1229151915 1231970715 1234792755)) (n (q16 1237618035 1240446555 1243278315 1246113315) (q16 1248951555 1251793035 1254637755 1257485715)))) (n (n (n (q16 1260336915 1263191355 1266049035 1268909955) (q16 1271774115 1274641515 1277512155 1280386035)) (n (q16 1283263155 1286143515 1289027115 1291913955) (q16 1294804035 1297697355 1300593915 1303493715))) (n (n (q16 1306396755 1309303035 1312212555 1315125315) (q16 1318041315 1320960555 1323883035 1326808755)) (n (q16 1329737715 1332669915 1335605355 1338544035) (q16 1341485955 1344431115 1347379515 1350331155)))))))))
theorem rank_eq_112_53 : buildWUTables 112 53 = (baseRank_112_53, tailRank_112_53) := by decide +kernel
private theorem baseStats_112_53 : tailBase 112 53 = (181440, 14270850, 11740860, 1214833950) := by decide +kernel
private theorem plateStats_112_53 : tailPlate 112 53 = (3240, 241065) := by decide +kernel
theorem groupStats_302_112_53 : statsWU 302 112 53 = (800280, 142370730, 57784275, 29612782710) :=
  statsWU_of_cached (by decide) baseStats_112_53 plateStats_112_53 (by decide +kernel)
theorem groupStats_375_112_53 : statsWU 375 112 53 = (1036800, 222551010, 75382020, 56898912510) :=
  statsWU_of_cached (by decide) baseStats_112_53 plateStats_112_53 (by decide +kernel)

def baseRank_112_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData580
def tailRank_112_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData290
theorem rank_eq_112_54 : buildWUTables 112 54 = (baseRank_112_54, tailRank_112_54) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_112_54
private theorem baseStats_112_54 : tailBase 112 54 = (181720, 14294225, 11771650, 1216858775) := by decide +kernel
private theorem plateStats_112_54 : tailPlate 112 54 = (3245, 241615) := by decide +kernel
theorem groupStats_302_112_54 : statsWU 302 112 54 = (801515, 142591790, 57920115, 29658631530) :=
  statsWU_of_cached (by decide) baseStats_112_54 plateStats_112_54 (by decide +kernel)
theorem groupStats_324_112_54 : statsWU 324 112 54 = (872905, 164972555, 63235645, 36677874805) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_324_112_54
theorem groupStats_334_112_54 : statsWU 334 112 54 = (905355, 175664830, 65651795, 40201247130) :=
  statsWU_of_cached (by decide) baseStats_112_54 plateStats_112_54 (by decide +kernel)
theorem groupStats_346_112_54 : statsWU 346 112 54 = (944295, 188923900, 68551175, 44716424500) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_346_112_54
theorem groupStats_377_112_54 : statsWU 377 112 54 = (1044890, 225339290, 76041240, 57906843280) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_377_112_54


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece16

section BundlePiece17

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q17 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_112_55 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData581
def tailRank_112_55 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData295
theorem rank_eq_112_55 : buildWUTables 112 55 = (baseRank_112_55, tailRank_112_55) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_112_55
private theorem baseStats_112_55 : tailBase 112 55 = (181888, 14308252, 11790296, 1218073892) := by decide +kernel
private theorem plateStats_112_55 : tailPlate 112 55 = (3248, 241948) := by decide +kernel
theorem groupStats_368_112_55 : statsWU 368 112 55 = (1016624, 214644892, 73970932, 53893254436) :=
  statsWU_of_cached (by decide) baseStats_112_55 plateStats_112_55 (by decide +kernel)

def baseRank_112_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData582
def tailRank_112_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData299
theorem rank_eq_112_57 : buildWUTables 112 57 = (baseRank_112_57, tailRank_112_57) := by decide +kernel
private theorem baseStats_112_57 : tailBase 112 57 = (181944, 14312928, 11796568, 1218478968) := by decide +kernel
private theorem plateStats_112_57 : tailPlate 112 57 = (3249, 242060) := by decide +kernel
theorem groupStats_364_112_57 : statsWU 364 112 57 = (1003941, 209948214, 73037748, 52164209034) :=
  statsWU_of_cached (by decide) baseStats_112_57 plateStats_112_57 (by decide +kernel)

def baseRank_113_55 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData584
def tailRank_113_55 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData296
theorem rank_eq_113_55 : buildWUTables 113 55 = (baseRank_113_55, tailRank_113_55) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_113_55
private theorem baseStats_113_55 : tailBase 113 55 = (186676, 14816788, 12206264, 1272687584) := by decide +kernel
private theorem plateStats_113_55 : tailPlate 113 55 = (3304, 248276) := by decide +kernel
theorem groupStats_264_113_55 : statsWU 264 113 55 = (688884, 109482996, 49944216, 20084143744) :=
  statsWU_of_cached (by decide) baseStats_113_55 plateStats_113_55 (by decide +kernel)
theorem groupStats_319_113_55 : statsWU 319 113 55 = (870604, 162545236, 63599396, 35624111264) :=
  statsWU_of_cached (by decide) baseStats_113_55 plateStats_113_55 (by decide +kernel)

def baseRank_113_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData585
def tailRank_113_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData300
theorem rank_eq_113_56 : buildWUTables 113 56 = (baseRank_113_56, tailRank_113_56) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_113_56
private theorem baseStats_113_56 : tailBase 113 56 = (186789, 14826308, 12218976, 1273519688) := by decide +kernel
private theorem plateStats_113_56 : tailPlate 113 56 = (3306, 248501) := by decide +kernel
theorem groupStats_260_113_56 : statsWU 260 113 56 = (676077, 106078520, 48997124, 19185130148) :=
  statsWU_of_cached (by decide) baseStats_113_56 plateStats_113_56 (by decide +kernel)
theorem groupStats_262_113_56 : statsWU 262 113 56 = (682689, 107807558, 49494126, 19637275238) :=
  statsWU_of_cached (by decide) baseStats_113_56 plateStats_113_56 (by decide +kernel)
theorem groupStats_263_113_56 : statsWU 263 113 56 = (685995, 108677036, 49742627, 19865947952) :=
  statsWU_of_cached (by decide) baseStats_113_56 plateStats_113_56 (by decide +kernel)
theorem groupStats_322_113_56 : statsWU 322 113 56 = (881049, 165827858, 64404186, 36667704458) :=
  statsWU_of_cached (by decide) baseStats_113_56 plateStats_113_56 (by decide +kernel)
theorem groupStats_347_113_56 : statsWU 347 113 56 = (963699, 193515608, 70616711, 45947398508) :=
  statsWU_of_cached (by decide) baseStats_113_56 plateStats_113_56 (by decide +kernel)

def baseRank_114_52 : BTree Nat := (n (n (n (n (n (n (n (n (q17 0 3338 6727 10176) (q17 16950 23832 30823 41131)) (n (q17 51594 62219 76144 90274) (q17 104611 122233 140103 158226))) (n (n (q17 179613 201291 223263 248477) (q17 274021 299898 328992 358452)) (n (q17 388281 421299 454716 488535) (q17 525512 562918 600756 641718)))) (n (n (n (q17 683136 725013 769977 815421) (q17 861348 910322 959797 1009776)) (n (q17 1062759 1116261 1170285 1227267) (q17 1284783 1342836 1403798 1465306))) (n (n (q17 1527363 1592277 1657746 1723773) (q17 1792602 1861992 1931947 2004647)) (n (q17 2077914 2151751 2228277 2305373) (q17 2383046 2463348 2544226 2625683))))) (n (n (n (n (q17 2709713 2794319 2879511 2967213) (q17 3055497 3144366 3235689 3327591)) (n (q17 3420085 3514967 3610434 3706490) (q17 3804878 3903847 4003412 4105243))) (n (n (q17 4207661 4310672 4415893 4521697) (q17 4628101 4736649 4845786 4955520)) (n (q17 5067342 5179749 5292760 5407793) (q17 5523417 5639642 5757833 5876611)))) (n (n (n (q17 5995997 6117283 6239162 6361646) (q17 6485974 6610891 6736420 6863727)) (n (q17 6991629 7120140 7250373 7381197) (q17 7512637 7645733 7779426 7913732))) (n (n (q17 8049638 8186137 8323256 8461909) (q17 8601161 8741030 8882377 9024319)) (n (q17 9166885 9310863 9455442 9600642) (q17 9747198 9894351 10042132 10191203)))))) (n (n (n (n (n (q17 10340877 10491176 10642709 10794841) (q17 10947605 11101537 11256074 11411240)) (n (q17 11567518 11724397 11881912 12040473) (q17 12199641 12359442 12520233 12681627))) (n (n (q17 12843661 13006619 13170186 13334390) (q17 13499462 13665139 13831460 13998583)) (n (q17 14166317 14334692 14503813 14673541) (q17 14843917 15014973 15186642 15358956)))) (n (n (n (q17 15531894 15705442 15879579 16054338) (q17 16229651 16405551 16582018 16759037)) (n (q17 16936588 17114705 17293319 17472464) (q17 17652121 17832274 18012904 18194046))) (n (n (q17 18375630 18557691 18740211 18923173) (q17 19106560 19290355 19474542 19659105)) (n (q17 19844028 20029296 20214894 20400807) (q17 20587021 20773522 20960296 21147330))))) (n (n (n (n (q17 21334611 21522126 21709863 21897810) (q17 22085955 22274287 22462795 22651468)) (n (q17 22840296 23029269 23218377 23407611) (q17 23596962 23786421 23975980 24165631))) (n (n (q17 24355366 24545178 24735060 24925005) (q17 25115007 25305060 25495158 25685296)) (n (q17 25875469 26065672 26255901 26446152) (q17 26636421 26826705 27017001 27207306)))) (n (n (n (q17 27397618 27587935 27778255 27968577) (q17 28158900 28349223 28539546 28729869)) (n (q17 28920192 29110515 29300838 29491161) (q17 29681484 29871807 30062130 30252453))) (n (n (q17 30442776 30633099 30823422 31013745) (q17 31204068 31394391 31584714 31775037)) (n (q17 31965360 32155683 32346006 32536329) (q17 32726652 32916975 33107298 33297621))))))) (n (n (n (n (n (n (q17 33487944 33678267 33868590 34058913) (q17 34249236 34439559 34629882 34820205)) (n (q17 35010528 35200851 35391174 35581497) (q17 35771820 35962143 36152466 36342789))) (n (n (q17 36533112 36723435 36913758 37104081) (q17 37294404 37484727 37675050 37865373)) (n (q17 38055696 38246019 38436342 38626665) (q17 38816988 39007311 39197634 39387957)))) (n (n (n (q17 39578280 39768603 39958926 40149249) (q17 40339572 40529895 40720218 40910541)) (n (q17 41100864 41291187 41481510 41671833) (q17 41862156 42052479 42242802 42433125))) (n (n (q17 42623448 42813771 43004094 43194417) (q17 43384740 43575063 43765386 43955709)) (n (q17 44146032 44336355 44526678 44717001) (q17 44907324 45097647 45287970 45478293))))) (n (n (n (n (q17 45668616 45858939 46049262 46239585) (q17 46429908 46620231 46810554 47000877)) (n (q17 47191200 47381523 47571846 47762169) (q17 47952492 48142815 48333138 48523461))) (n (n (q17 48713784 48904107 49094430 49284753) (q17 49475076 49665399 49855722 50046045)) (n (q17 50236368 50426691 50617014 50807337) (q17 50997660 51187983 51378306 51568629)))) (n (n (n (q17 51758952 51949275 52139598 52329921) (q17 52520244 52710567 52900890 53091213)) (n (q17 53281536 53471859 53662182 53852505) (q17 54042828 54233151 54423474 54613797))) (n (n (q17 54804120 54994443 55184766 55375089) (q17 55565412 55755735 55946058 56136381)) (n (q17 56326704 56517027 56707350 56897673) (q17 57087996 57278319 57468642 57658965)))))) (n (n (n (n (n (q17 57849288 58039611 58229934 58420257) (q17 58610580 58800903 58991226 59181549)) (n (q17 59371872 59562195 59752518 59942841) (q17 60133164 60323487 60513810 60704133))) (n (n (q17 60894456 61084779 61275102 61465425) (q17 61655748 61846071 62036394 62226717)) (n (q17 62417040 62607363 62797686 62988009) (q17 63178332 63368655 63558978 63749301)))) (n (n (n (q17 63939624 64129947 64320270 64510593) (q17 64700916 64891239 65081562 65271885)) (n (q17 65462208 65652531 65842854 66033177) (q17 66223500 66413823 66604146 66794469))) (n (n (q17 66984792 67175115 67365438 67555761) (q17 67746084 67936407 68126730 68317053)) (n (q17 68507376 68697699 68888022 69078345) (q17 69268668 69458991 69649314 69839637))))) (n (n (n (n (q17 70029960 70220283 70410606 70600929) (q17 70791252 70981575 71171898 71362221)) (n (q17 71552544 71742867 71933190 72123513) (q17 72313836 72504159 72694482 72884805))) (n (n (q17 73075128 73265451 73455774 73646097) (q17 73836420 74026743 74217066 74407389)) (n (q17 74597712 74788035 74978358 75168681) (q17 75359004 75549327 75739650 75929973)))) (n (n (n (q17 76120296 76310619 76500942 76691265) (q17 76881588 77071911 77262234 77452557)) (n (q17 77642880 77833203 78023526 78213849) (q17 78404172 78594495 78784818 78975141))) (n (n (q17 79165464 79355787 79546110 79736433) (q17 79926756 80117079 80307402 80497725)) (n (q17 80688048 80878371 81068694 81259017) (q17 81449340 81639663 81829986 82020309)))))))) (n (n (n (n (n (n (n (q17 82210632 82400955 82591278 82781601) (q17 82971924 83162247 83352570 83542893)) (n (q17 83733216 83923539 84113862 84304185) (q17 84494508 84684831 84875154 85065477))) (n (n (q17 85255800 85446123 85636446 85826769) (q17 86017092 86207415 86397738 86588061)) (n (q17 86778384 86968707 87159030 87349353) (q17 87539676 87729999 87920322 88110645)))) (n (n (n (q17 88300968 88491291 88681614 88871937) (q17 89062260 89252583 89442906 89633229)) (n (q17 89823552 90013875 90204198 90394521) (q17 90584844 90775167 90965490 91155813))) (n (n (q17 91346136 91536459 91726782 91917105) (q17 92107428 92297751 92488074 92678397)) (n (q17 92868720 93059043 93249366 93439689) (q17 93630012 93820335 94010658 94200981))))) (n (n (n (n (q17 94391304 94581627 94771950 94962273) (q17 95152596 95342919 95533242 95723565)) (n (q17 95913888 96104211 96294534 96484857) (q17 96675180 96865503 97055826 97246149))) (n (n (q17 97436472 97626795 97817118 98007441) (q17 98197764 98388087 98578410 98768733)) (n (q17 98959056 99149379 99339702 99530025) (q17 99720348 99910671 100100994 100291317)))) (n (n (n (q17 100481640 100671963 100862286 101052609) (q17 101242932 101433255 101623578 101813901)) (n (q17 102004224 102194547 102384870 102575193) (q17 102765516 102955839 103146162 103336485))) (n (n (q17 103526808 103717131 103907454 104097777) (q17 104288100 104478423 104668746 104859069)) (n (q17 105049392 105239715 105430038 105620361) (q17 105810684 106001007 106191330 106381653)))))) (n (n (n (n (n (q17 106571976 106762299 106952622 107142945) (q17 107333268 107523591 107713914 107904237)) (n (q17 108094560 108284883 108475206 108665529) (q17 108855852 109046175 109236498 109426821))) (n (n (q17 109617144 109807467 109997790 110188113) (q17 110378436 110568759 110759082 110949405)) (n (q17 111139728 111330051 111520374 111710697) (q17 111901020 112091343 112281666 112471989)))) (n (n (n (q17 112662312 112852635 113042958 113233281) (q17 113423604 113613927 113804250 113994573)) (n (q17 114184896 114375219 114565542 114755865) (q17 114946188 115136511 115326834 115517157))) (n (n (q17 115707480 115897803 116088126 116278449) (q17 116468772 116659095 116849418 117039741)) (n (q17 117230064 117420387 117610710 117801033) (q17 117991356 118181679 118372002 118562325))))) (n (n (n (n (q17 118752648 118942971 119133294 119323617) (q17 119513940 119704263 119894586 120084909)) (n (q17 120275232 120465555 120655878 120846201) (q17 121036524 121226847 121417170 121607493))) (n (n (q17 121797816 121988139 122178462 122368785) (q17 122559108 122749431 122939754 123130077)) (n (q17 123320400 123510723 123701046 123891369) (q17 124081692 124272015 124462338 124652661)))) (n (n (n (q17 124842984 125033307 125223630 125413953) (q17 125604276 125794599 125984922 126175245)) (n (q17 126365568 126555891 126746214 126936537) (q17 127126860 127317183 127507506 127697829))) (n (n (q17 127888152 128078475 128268798 128459121) (q17 128649444 128839767 129030090 129220413)) (n (q17 129410736 129601059 129791382 129981705) (q17 130172028 130362351 130552674 130742997))))))) (n (n (n (n (n (n (q17 130933320 131123643 131313966 131504289) (q17 131694612 131884935 132075258 132265581)) (n (q17 132455904 132646227 132836550 133026873) (q17 133217196 133407519 133597842 133788165))) (n (n (q17 133978488 134168811 134359134 134549457) (q17 134739780 134930103 135120426 135310749)) (n (q17 135501072 135691395 135881718 136072041) (q17 136262364 136452687 136643010 136833333)))) (n (n (n (q17 137023656 137213979 137404302 137594625) (q17 137784948 137975271 138165594 138355917)) (n (q17 138546240 138736563 138926886 139117209) (q17 139307532 139497855 139688178 139878501))) (n (n (q17 140068824 140259147 140449470 140639793) (q17 140830116 141020439 141210762 141401085)) (n (q17 141591408 141781731 141972054 142162377) (q17 142352700 142543023 142733346 142923669))))) (n (n (n (n (q17 143113992 143304315 143494638 143684961) (q17 143875284 144065607 144255930 144446253)) (n (q17 144636576 144826899 145017222 145207545) (q17 145397868 145588191 145778514 145968837))) (n (n (q17 146159160 146349483 146539806 146730129) (q17 146920452 147110775 147301098 147491421)) (n (q17 147681744 147872067 148062390 148252713) (q17 148443036 148633359 148823682 149014005)))) (n (n (n (q17 149204328 149394651 149584974 149775297) (q17 149965620 150155943 150346266 150536589)) (n (q17 150726912 150917235 151107558 151297881) (q17 151488204 151678527 151868850 152059173))) (n (n (q17 152249496 152439819 152630142 152820465) (q17 153010788 153201111 153391434 153581757)) (n (q17 153772080 153962403 154152726 154343049) (q17 154533372 154723695 154914018 155104341)))))) (n (n (n (n (n (q17 155294664 155484987 155675310 155865633) (q17 156055956 156246279 156436602 156626925)) (n (q17 156817248 157007571 157197894 157388217) (q17 157578540 157768863 157959186 158149509))) (n (n (q17 158339832 158530155 158720478 158910801) (q17 159101124 159291447 159481770 159672093)) (n (q17 159862416 160052739 160243062 160433385) (q17 160623708 160814031 161004354 161194677)))) (n (n (n (q17 161385000 161575323 161765646 161955969) (q17 162146292 162336615 162526938 162717261)) (n (q17 162907584 163097907 163288230 163478553) (q17 163668876 163859199 164049522 164239845))) (n (n (q17 164430168 164620491 164810814 165001137) (q17 165191460 165381783 165572106 165762429)) (n (q17 165952752 166143075 166333398 166523721) (q17 166714044 166904367 167094690 167285013))))) (n (n (n (n (q17 167475336 167665659 167855982 168046305) (q17 168236628 168426951 168617274 168807597)) (n (q17 168997920 169188243 169378566 169568889) (q17 169759212 169949535 170139858 170330181))) (n (n (q17 170520504 170710827 170901150 171091473) (q17 171281796 171472119 171662442 171852765)) (n (q17 172043088 172233411 172423734 172614057) (q17 172804380 172994703 173185026 173375349)))) (n (n (n (q17 173565672 173755995 173946318 174136641) (q17 174326964 174517287 174707610 174897933)) (n (q17 175088256 175278579 175468902 175659225) (q17 175849548 176039871 176230194 176420517))) (n (n (q17 176610840 176801163 176991486 177181809) (q17 177372132 177562455 177752778 177943101)) (n (q17 178133424 178323747 178514070 178704393) (q17 178894716 179085039 179275362 179465685)))))))))
def tailRank_114_52 : BTree Nat := (n (n (n (n (n (n (n (n (q17 0 1 4 10) (q17 21 39 66 105)) (n (q17 159 231 325 445) (q17 595 780 1005 1275))) (n (n (q17 1596 1974 2415 2926) (q17 3514 4186 4950 5814)) (n (q17 6786 7875 9090 10440) (q17 11935 13585 15400 17391)))) (n (n (n (q17 19569 21945 24531 27339) (q17 30381 33670 37219 41041)) (n (q17 45150 49560 54285 59340) (q17 64740 70500 76636 83164))) (n (n (q17 90100 97461 105264 113526) (q17 122265 131499 141245 151522)) (n (q17 162347 173739 185715 198295) (q17 211495 225336 239834 255010))))) (n (n (n (n (q17 270880 287466 304783 322854) (q17 341694 361326 381765 403035)) (n (q17 425150 448135 472004 496781) (q17 522481 549128 576736 605330))) (n (n (q17 634924 665542 697199 729919) (q17 763716 798615 834630 871785)) (n (q17 910095 949584 990266 1032166) (q17 1075298 1119686 1165345 1212299)))) (n (n (n (q17 1260562 1310159 1361104 1413421) (q17 1467125 1522240 1578780 1636770)) (n (q17 1696224 1757166 1819611 1883583) (q17 1949096 2016175 2084834 2155097))) (n (n (q17 2226979 2300504 2375686 2452550) (q17 2531110 2611390 2693405 2777179)) (n (q17 2862726 2950071 3039228 3130221) (q17 3223065 3317784 3414392 3512914)))))) (n (n (n (n (n (q17 3613364 3715766 3820135 3926495) (q17 4034860 4145255 4257694 4372201)) (n (q17 4488791 4607488 4728306 4851270) (q17 4976394 5103702 5233209 5364939))) (n (n (q17 5498906 5635135 5773640 5914445) (q17 6057565 6203024 6350836 6501026)) (n (q17 6653608 6808606 6966035 7125919) (q17 7288272 7453119 7620474 7790361)))) (n (n (n (q17 7962795 8137799 8315388 8495585) (q17 8678405 8863870 9051996 9242804)) (n (q17 9436310 9632535 9831495 10033210) (q17 10237697 10444975 10655061 10867974))) (n (n (q17 11083731 11302350 11523849 11748245) (q17 11975555 12205796 12438984 12675135)) (n (q17 12914265 13156389 13401522 13649679) (q17 13900874 14155121 14412434 14672826))))) (n (n (n (n (q17 14936310 15202899 15472605 15745440) (q17 16021416 16300544 16582835 16868300)) (n (q17 17156949 17448792 17743839 18042099) (q17 18343581 18648294 18956246 19267445))) (n (n (q17 19581899 19899615 20220600 20544861) (q17 20872404 21203235 21537360 21874784)) (n (q17 22215512 22559549 22906899 23257566) (q17 23611554 23968866 24329505 24693474)))) (n (n (n (q17 25060775 25431410 25805381 26182689) (q17 26563335 26947320 27334644 27725307)) (n (q17 28119309 28516650 28917330 29321349) (q17 29728707 30139404 30553440 30970815))) (n (n (q17 31391529 31815582 32242974 32673705) (q17 33107775 33545184 33985932 34430019)) (n (q17 34877445 35328210 35782314 36239757) (q17 36700539 37164660 37632120 38102919))))))) (n (n (n (n (n (n (q17 38577057 39054534 39535350 40019505) (q17 40506999 40997832 41492004 41989515)) (n (q17 42490365 42994554 43502082 44012949) (q17 44527155 45044700 45565584 46089807))) (n (n (q17 46617369 47148270 47682510 48220089) (q17 48761007 49305264 49852860 50403795)) (n (q17 50958069 51515682 52076634 52640925) (q17 53208555 53779524 54353832 54931479)))) (n (n (n (q17 55512465 56096790 56684454 57275457) (q17 57869799 58467480 59068500 59672859)) (n (q17 60280557 60891594 61505970 62123685) (q17 62744739 63369132 63996864 64627935))) (n (n (q17 65262345 65900094 66541182 67185609) (q17 67833375 68484480 69138924 69796707)) (n (q17 70457829 71122290 71790090 72461229) (q17 73135707 73813524 74494680 75179175))))) (n (n (n (n (q17 75867009 76558182 77252694 77950545) (q17 78651735 79356264 80064132 80775339)) (n (q17 81489885 82207770 82928994 83653557) (q17 84381459 85112700 85847280 86585199))) (n (n (q17 87326457 88071054 88818990 89570265) (q17 90324879 91082832 91844124 92608755)) (n (q17 93376725 94148034 94922682 95700669) (q17 96481995 97266660 98054664 98846007)))) (n (n (n (q17 99640689 100438710 101240070 102044769) (q17 102852807 103664184 104478900 105296955)) (n (q17 106118349 106943082 107771154 108602565) (q17 109437315 110275404 111116832 111961599))) (n (n (q17 112809705 113661150 114515934 115374057) (q17 116235519 117100320 117968460 118839939)) (n (q17 119714757 120592914 121474410 122359245) (q17 123247419 124138932 125033784 125931975)))))) (n (n (n (n (n (q17 126833505 127738374 128646582 129558129) (q17 130473015 131391240 132312804 133237707)) (n (q17 134165949 135097530 136032450 136970709) (q17 137912307 138857244 139805520 140757135))) (n (n (q17 141712089 142670382 143632014 144596985) (q17 145565295 146536944 147511932 148490259)) (n (q17 149471925 150456930 151445274 152436957) (q17 153431979 154430340 155432040 156437079)))) (n (n (n (q17 157445457 158457174 159472230 160490625) (q17 161512359 162537432 163565844 164597595)) (n (q17 165632685 166671114 167712882 168757989) (q17 169806435 170858220 171913344 172971807))) (n (n (q17 174033609 175098750 176167230 177239049) (q17 178314207 179392704 180474540 181559715)) (n (q17 182648229 183740082 184835274 185933805) (q17 187035675 188140884 189249432 190361319))))) (n (n (n (n (q17 191476545 192595110 193717014 194842257) (q17 195970839 197102760 198238020 199376619)) (n (q17 200518557 201663834 202812450 203964405) (q17 205119699 206278332 207440304 208605615))) (n (n (q17 209774265 210946254 212121582 213300249) (q17 214482255 215667600 216856284 218048307)) (n (q17 219243669 220442370 221644410 222849789) (q17 224058507 225270564 226485960 227704695)))) (n (n (n (q17 228926769 230152182 231380934 232613025) (q17 233848455 235087224 236329332 237574779)) (n (q17 238823565 240075690 241331154 242589957) (q17 243852099 245117580 246386400 247658559))) (n (n (q17 248934057 250212894 251495070 252780585) (q17 254069439 255361632 256657164 257956035)) (n (q17 259258245 260563794 261872682 263184909) (q17 264500475 265819380 267141624 268467207)))))))) (n (n (n (n (n (n (n (q17 269796129 271128390 272463990 273802929) (q17 275145207 276490824 277839780 279192075)) (n (q17 280547709 281906682 283268994 284634645) (q17 286003635 287375964 288751632 290130639))) (n (n (q17 291512985 292898670 294287694 295680057) (q17 297075759 298474800 299877180 301282899)) (n (q17 302691957 304104354 305520090 306939165) (q17 308361579 309787332 311216424 312648855)))) (n (n (n (q17 314084625 315523734 316966182 318411969) (q17 319861095 321313560 322769364 324228507)) (n (q17 325690989 327156810 328625970 330098469) (q17 331574307 333053484 334536000 336021855))) (n (n (q17 337511049 339003582 340499454 341998665) (q17 343501215 345007104 346516332 348028899)) (n (q17 349544805 351064050 352586634 354112557) (q17 355641819 357174420 358710360 360249639))))) (n (n (n (n (q17 361792257 363338214 364887510 366440145) (q17 367996119 369555432 371118084 372684075)) (n (q17 374253405 375826074 377402082 378981429) (q17 380564115 382150140 383739504 385332207))) (n (n (q17 386928249 388527630 390130350 391736409) (q17 393345807 394958544 396574620 398194035)) (n (q17 399816789 401442882 403072314 404705085) (q17 406341195 407980644 409623432 411269559)))) (n (n (n (q17 412919025 414571830 416227974 417887457) (q17 419550279 421216440 422885940 424558779)) (n (q17 426234957 427914474 429597330 431283525) (q17 432973059 434665932 436362144 438061695))) (n (n (q17 439764585 441470814 443180382 444893289) (q17 446609535 448329120 450052044 451778307)) (n (q17 453507909 455240850 456977130 458716749) (q17 460459707 462206004 463955640 465708615)))))) (n (n (n (n (n (q17 467464929 469224582 470987574 472753905) (q17 474523575 476296584 478072932 479852619)) (n (q17 481635645 483422010 485211714 487004757) (q17 488801139 490600860 492403920 494210319))) (n (n (q17 496020057 497833134 499649550 501469305) (q17 503292399 505118832 506948604 508781715)) (n (q17 510618165 512457954 514301082 516147549) (q17 517997355 519850500 521706984 523566807)))) (n (n (n (q17 525429969 527296470 529166310 531039489) (q17 532916007 534795864 536679060 538565595)) (n (q17 540455469 542348682 544245234 546145125) (q17 548048355 549954924 551864832 553778079))) (n (n (q17 555694665 557614590 559537854 561464457) (q17 563394399 565327680 567264300 569204259)) (n (q17 571147557 573094194 575044170 576997485) (q17 578954139 580914132 582877464 584844135))))) (n (n (n (n (q17 586814145 588787494 590764182 592744209) (q17 594727575 596714280 598704324 600697707)) (n (q17 602694429 604694490 606697890 608704629) (q17 610714707 612728124 614744880 616764975))) (n (n (q17 618788409 620815182 622845294 624878745) (q17 626915535 628955664 630999132 633045939)) (n (q17 635096085 637149570 639206394 641266557) (q17 643330059 645396900 647467080 649540599)))) (n (n (n (q17 651617457 653697654 655781190 657868065) (q17 659958279 662051832 664148724 666248955)) (n (q17 668352525 670459434 672569682 674683269) (q17 676800195 678920460 681044064 683171007))) (n (n (q17 685301289 687434910 689571870 691712169) (q17 693855807 696002784 698153100 700306755)) (n (q17 702463749 704624082 706787754 708954765) (q17 711125115 713298804 715475832 717656199))))))) (n (n (n (n (n (n (q17 719839905 722026950 724217334 726411057) (q17 728608119 730808520 733012260 735219339)) (n (q17 737429757 739643514 741860610 744081045) (q17 746304819 748531932 750762384 752996175))) (n (n (q17 755233305 757473774 759717582 761964729) (q17 764215215 766469040 768726204 770986707)) (n (q17 773250549 775517730 777788250 780062109) (q17 782339307 784619844 786903720 789190935)))) (n (n (n (q17 791481489 793775382 796072614 798373185) (q17 800677095 802984344 805294932 807608859)) (n (q17 809926125 812246730 814570674 816897957) (q17 819228579 821562540 823899840 826240479))) (n (n (q17 828584457 830931774 833282430 835636425) (q17 837993759 840354432 842718444 845085795)) (n (q17 847456485 849830514 852207882 854588589) (q17 856972635 859360020 861750744 864144807))))) (n (n (n (n (q17 866542209 868942950 871347030 873754449) (q17 876165207 878579304 880996740 883417515)) (n (q17 885841629 888269082 890699874 893134005) (q17 895571475 898012284 900456432 902903919))) (n (n (q17 905354745 907808910 910266414 912727257) (q17 915191439 917658960 920129820 922604019)) (n (q17 925081557 927562434 930046650 932534205) (q17 935025099 937519332 940016904 942517815)))) (n (n (n (q17 945022065 947529654 950040582 952554849) (q17 955072455 957593400 960117684 962645307)) (n (q17 965176269 967710570 970248210 972789189) (q17 975333507 977881164 980432160 982986495))) (n (n (q17 985544169 988105182 990669534 993237225) (q17 995808255 998382624 1000960332 1003541379)) (n (q17 1006125765 1008713490 1011304554 1013898957) (q17 1016496699 1019097780 1021702200 1024309959)))))) (n (n (n (n (n (q17 1026921057 1029535494 1032153270 1034774385) (q17 1037398839 1040026632 1042657764 1045292235)) (n (q17 1047930045 1050571194 1053215682 1055863509) (q17 1058514675 1061169180 1063827024 1066488207))) (n (n (q17 1069152729 1071820590 1074491790 1077166329) (q17 1079844207 1082525424 1085209980 1087897875)) (n (q17 1090589109 1093283682 1095981594 1098682845) (q17 1101387435 1104095364 1106806632 1109521239)))) (n (n (n (q17 1112239185 1114960470 1117685094 1120413057) (q17 1123144359 1125879000 1128616980 1131358299)) (n (q17 1134102957 1136850954 1139602290 1142356965) (q17 1145114979 1147876332 1150641024 1153409055))) (n (n (q17 1156180425 1158955134 1161733182 1164514569) (q17 1167299295 1170087360 1172878764 1175673507)) (n (q17 1178471589 1181273010 1184077770 1186885869) (q17 1189697307 1192512084 1195330200 1198151655))))) (n (n (n (n (q17 1200976449 1203804582 1206636054 1209470865) (q17 1212309015 1215150504 1217995332 1220843499)) (n (q17 1223695005 1226549850 1229408034 1232269557) (q17 1235134419 1238002620 1240874160 1243749039))) (n (n (q17 1246627257 1249508814 1252393710 1255281945) (q17 1258173519 1261068432 1263966684 1266868275)) (n (q17 1269773205 1272681474 1275593082 1278508029) (q17 1281426315 1284347940 1287272904 1290201207)))) (n (n (n (q17 1293132849 1296067830 1299006150 1301947809) (q17 1304892807 1307841144 1310792820 1313747835)) (n (q17 1316706189 1319667882 1322632914 1325601285) (q17 1328572995 1331548044 1334526432 1337508159))) (n (n (q17 1340493225 1343481630 1346473374 1349468457) (q17 1352466879 1355468640 1358473740 1361482179)) (n (q17 1364493957 1367509074 1370527530 1373549325) (q17 1376574459 1379602932 1382634744 1385669895)))))))))
theorem rank_eq_114_52 : buildWUTables 114 52 = (baseRank_114_52, tailRank_114_52) := by decide +kernel
private theorem baseStats_114_52 : tailBase 114 52 = (190323, 15234744, 12497559, 1320071424) := by decide +kernel
private theorem plateStats_114_52 : tailPlate 114 52 = (3339, 252333) := by decide +kernel
theorem groupStats_305_114_52 : statsWU 305 114 52 = (831411, 149542680, 60945495, 31426952928) :=
  statsWU_of_cached (by decide) baseStats_114_52 plateStats_114_52 (by decide +kernel)
theorem groupStats_306_114_52 : statsWU 306 114 52 = (834750, 150564414, 61197828, 31739603532) :=
  statsWU_of_cached (by decide) baseStats_114_52 plateStats_114_52 (by decide +kernel)
theorem groupStats_307_114_52 : statsWU 307 114 52 = (838089, 151589487, 61450161, 32054300943) :=
  statsWU_of_cached (by decide) baseStats_114_52 plateStats_114_52 (by decide +kernel)
theorem groupStats_308_114_52 : statsWU 308 114 52 = (841428, 152617899, 61702494, 32371051839) :=
  statsWU_of_cached (by decide) baseStats_114_52 plateStats_114_52 (by decide +kernel)
theorem groupStats_309_114_52 : statsWU 309 114 52 = (844767, 153649650, 61954827, 32689862898) :=
  statsWU_of_cached (by decide) baseStats_114_52 plateStats_114_52 (by decide +kernel)
theorem groupStats_310_114_52 : statsWU 310 114 52 = (848106, 154684740, 62207160, 33010740798) :=
  statsWU_of_cached (by decide) baseStats_114_52 plateStats_114_52 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece17

section BundlePiece18

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q18 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_114_53 : BTree Nat := (n (n (n (n (n (n (n (n (q18 0 3347 6746 10204) (q18 16998 23900 30911 41250)) (n (q18 51745 62401 76370 90544) (q18 104925 122604 140532 158712))) (n (n (q18 180171 201921 223965 249266) (q18 274897 300861 330057 359619)) (n (q18 389550 422685 456219 490155) (q18 527264 564802 602772 643881)))) (n (n (n (q18 685446 727470 772596 818202) (q18 864291 913442 963094 1013250)) (n (q18 1066425 1120119 1174335 1231524) (q18 1289247 1347507 1408691 1470421))) (n (n (q18 1532700 1597851 1663557 1729821) (q18 1798902 1868544 1938750 2011716)) (n (q18 2085247 2159348 2236150 2313522) (q18 2391467 2472056 2553216 2634955))))) (n (n (n (n (q18 2719276 2804173 2889649 2977650) (q18 3066225 3155385 3247005 3339204)) (n (q18 3431986 3527171 3622932 3719282) (q18 3817970 3917239 4017095 4119232))) (n (n (q18 4221947 4325255 4430779 4536886) (q18 4643584 4752441 4861878 4971912)) (n (q18 5084040 5196753 5310061 5425406) (q18 5541333 5657861 5776361 5895448)))) (n (n (n (q18 6015134 6136735 6258920 6381710) (q18 6506350 6631579 6757411 6885036)) (n (q18 7013247 7142067 7272615 7403754) (q18 7535500 7668917 7802922 7937540))) (n (n (q18 8073764 8210581 8348009 8486986) (q18 8626553 8766737 8908405 9050668)) (n (q18 9193546 9337851 9482748 9628266) (q18 9775146 9922623 10070719 10220120)))))) (n (n (n (n (n (q18 10370115 10520735 10672595 10825054) (q18 10978136 11132401 11287262 11442752)) (n (q18 11599360 11756569 11914405 12073302) (q18 12232797 12392925 12554049 12715776))) (n (n (q18 12878134 13041431 13205328 13369862) (q18 13535270 13701283 13867931 14035396)) (n (q18 14203463 14372171 14541631 14711698) (q18 14882404 15053805 15225810 15398460)))) (n (n (n (q18 15571740 15745629 15920161 16095266) (q18 16270978 16447277 16624147 16801568)) (n (q18 16979575 17158097 17337169 17516772) (q18 17696889 17877501 18058644 18240246))) (n (n (q18 18422343 18604917 18787950 18971425) (q18 19155325 19339633 19524333 19709409)) (n (q18 19894845 20080626 20266737 20453163) (q18 20639890 20826904 21014191 21201738))))) (n (n (n (n (q18 21389532 21577560 21765810 21954270) (q18 22142928 22331773 22520794 22709980)) (n (q18 22899321 23088807 23278428 23468175) (q18 23658039 23848011 24038083 24228247))) (n (n (q18 24418495 24608820 24799215 24989673) (q18 25180188 25370754 25561365 25752016)) (n (q18 25942702 26133418 26324160 26514924) (q18 26705706 26896503 27087312 27278130)))) (n (n (n (q18 27468955 27659785 27850618 28041453) (q18 28232289 28423125 28613961 28804797)) (n (q18 28995633 29186469 29377305 29568141) (q18 29758977 29949813 30140649 30331485))) (n (n (q18 30522321 30713157 30903993 31094829) (q18 31285665 31476501 31667337 31858173)) (n (q18 32049009 32239845 32430681 32621517) (q18 32812353 33003189 33194025 33384861))))))) (n (n (n (n (n (n (q18 33575697 33766533 33957369 34148205) (q18 34339041 34529877 34720713 34911549)) (n (q18 35102385 35293221 35484057 35674893) (q18 35865729 36056565 36247401 36438237))) (n (n (q18 36629073 36819909 37010745 37201581) (q18 37392417 37583253 37774089 37964925)) (n (q18 38155761 38346597 38537433 38728269) (q18 38919105 39109941 39300777 39491613)))) (n (n (n (q18 39682449 39873285 40064121 40254957) (q18 40445793 40636629 40827465 41018301)) (n (q18 41209137 41399973 41590809 41781645) (q18 41972481 42163317 42354153 42544989))) (n (n (q18 42735825 42926661 43117497 43308333) (q18 43499169 43690005 43880841 44071677)) (n (q18 44262513 44453349 44644185 44835021) (q18 45025857 45216693 45407529 45598365))))) (n (n (n (n (q18 45789201 45980037 46170873 46361709) (q18 46552545 46743381 46934217 47125053)) (n (q18 47315889 47506725 47697561 47888397) (q18 48079233 48270069 48460905 48651741))) (n (n (q18 48842577 49033413 49224249 49415085) (q18 49605921 49796757 49987593 50178429)) (n (q18 50369265 50560101 50750937 50941773) (q18 51132609 51323445 51514281 51705117)))) (n (n (n (q18 51895953 52086789 52277625 52468461) (q18 52659297 52850133 53040969 53231805)) (n (q18 53422641 53613477 53804313 53995149) (q18 54185985 54376821 54567657 54758493))) (n (n (q18 54949329 55140165 55331001 55521837) (q18 55712673 55903509 56094345 56285181)) (n (q18 56476017 56666853 56857689 57048525) (q18 57239361 57430197 57621033 57811869)))))) (n (n (n (n (n (q18 58002705 58193541 58384377 58575213) (q18 58766049 58956885 59147721 59338557)) (n (q18 59529393 59720229 59911065 60101901) (q18 60292737 60483573 60674409 60865245))) (n (n (q18 61056081 61246917 61437753 61628589) (q18 61819425 62010261 62201097 62391933)) (n (q18 62582769 62773605 62964441 63155277) (q18 63346113 63536949 63727785 63918621)))) (n (n (n (q18 64109457 64300293 64491129 64681965) (q18 64872801 65063637 65254473 65445309)) (n (q18 65636145 65826981 66017817 66208653) (q18 66399489 66590325 66781161 66971997))) (n (n (q18 67162833 67353669 67544505 67735341) (q18 67926177 68117013 68307849 68498685)) (n (q18 68689521 68880357 69071193 69262029) (q18 69452865 69643701 69834537 70025373))))) (n (n (n (n (q18 70216209 70407045 70597881 70788717) (q18 70979553 71170389 71361225 71552061)) (n (q18 71742897 71933733 72124569 72315405) (q18 72506241 72697077 72887913 73078749))) (n (n (q18 73269585 73460421 73651257 73842093) (q18 74032929 74223765 74414601 74605437)) (n (q18 74796273 74987109 75177945 75368781) (q18 75559617 75750453 75941289 76132125)))) (n (n (n (q18 76322961 76513797 76704633 76895469) (q18 77086305 77277141 77467977 77658813)) (n (q18 77849649 78040485 78231321 78422157) (q18 78612993 78803829 78994665 79185501))) (n (n (q18 79376337 79567173 79758009 79948845) (q18 80139681 80330517 80521353 80712189)) (n (q18 80903025 81093861 81284697 81475533) (q18 81666369 81857205 82048041 82238877)))))))) (n (n (n (n (n (n (n (q18 82429713 82620549 82811385 83002221) (q18 83193057 83383893 83574729 83765565)) (n (q18 83956401 84147237 84338073 84528909) (q18 84719745 84910581 85101417 85292253))) (n (n (q18 85483089 85673925 85864761 86055597) (q18 86246433 86437269 86628105 86818941)) (n (q18 87009777 87200613 87391449 87582285) (q18 87773121 87963957 88154793 88345629)))) (n (n (n (q18 88536465 88727301 88918137 89108973) (q18 89299809 89490645 89681481 89872317)) (n (q18 90063153 90253989 90444825 90635661) (q18 90826497 91017333 91208169 91399005))) (n (n (q18 91589841 91780677 91971513 92162349) (q18 92353185 92544021 92734857 92925693)) (n (q18 93116529 93307365 93498201 93689037) (q18 93879873 94070709 94261545 94452381))))) (n (n (n (n (q18 94643217 94834053 95024889 95215725) (q18 95406561 95597397 95788233 95979069)) (n (q18 96169905 96360741 96551577 96742413) (q18 96933249 97124085 97314921 97505757))) (n (n (q18 97696593 97887429 98078265 98269101) (q18 98459937 98650773 98841609 99032445)) (n (q18 99223281 99414117 99604953 99795789) (q18 99986625 100177461 100368297 100559133)))) (n (n (n (q18 100749969 100940805 101131641 101322477) (q18 101513313 101704149 101894985 102085821)) (n (q18 102276657 102467493 102658329 102849165) (q18 103040001 103230837 103421673 103612509))) (n (n (q18 103803345 103994181 104185017 104375853) (q18 104566689 104757525 104948361 105139197)) (n (q18 105330033 105520869 105711705 105902541) (q18 106093377 106284213 106475049 106665885)))))) (n (n (n (n (n (q18 106856721 107047557 107238393 107429229) (q18 107620065 107810901 108001737 108192573)) (n (q18 108383409 108574245 108765081 108955917) (q18 109146753 109337589 109528425 109719261))) (n (n (q18 109910097 110100933 110291769 110482605) (q18 110673441 110864277 111055113 111245949)) (n (q18 111436785 111627621 111818457 112009293) (q18 112200129 112390965 112581801 112772637)))) (n (n (n (q18 112963473 113154309 113345145 113535981) (q18 113726817 113917653 114108489 114299325)) (n (q18 114490161 114680997 114871833 115062669) (q18 115253505 115444341 115635177 115826013))) (n (n (q18 116016849 116207685 116398521 116589357) (q18 116780193 116971029 117161865 117352701)) (n (q18 117543537 117734373 117925209 118116045) (q18 118306881 118497717 118688553 118879389))))) (n (n (n (n (q18 119070225 119261061 119451897 119642733) (q18 119833569 120024405 120215241 120406077)) (n (q18 120596913 120787749 120978585 121169421) (q18 121360257 121551093 121741929 121932765))) (n (n (q18 122123601 122314437 122505273 122696109) (q18 122886945 123077781 123268617 123459453)) (n (q18 123650289 123841125 124031961 124222797) (q18 124413633 124604469 124795305 124986141)))) (n (n (n (q18 125176977 125367813 125558649 125749485) (q18 125940321 126131157 126321993 126512829)) (n (q18 126703665 126894501 127085337 127276173) (q18 127467009 127657845 127848681 128039517))) (n (n (q18 128230353 128421189 128612025 128802861) (q18 128993697 129184533 129375369 129566205)) (n (q18 129757041 129947877 130138713 130329549) (q18 130520385 130711221 130902057 131092893))))))) (n (n (n (n (n (n (q18 131283729 131474565 131665401 131856237) (q18 132047073 132237909 132428745 132619581)) (n (q18 132810417 133001253 133192089 133382925) (q18 133573761 133764597 133955433 134146269))) (n (n (q18 134337105 134527941 134718777 134909613) (q18 135100449 135291285 135482121 135672957)) (n (q18 135863793 136054629 136245465 136436301) (q18 136627137 136817973 137008809 137199645)))) (n (n (n (q18 137390481 137581317 137772153 137962989) (q18 138153825 138344661 138535497 138726333)) (n (q18 138917169 139108005 139298841 139489677) (q18 139680513 139871349 140062185 140253021))) (n (n (q18 140443857 140634693 140825529 141016365) (q18 141207201 141398037 141588873 141779709)) (n (q18 141970545 142161381 142352217 142543053) (q18 142733889 142924725 143115561 143306397))))) (n (n (n (n (q18 143497233 143688069 143878905 144069741) (q18 144260577 144451413 144642249 144833085)) (n (q18 145023921 145214757 145405593 145596429) (q18 145787265 145978101 146168937 146359773))) (n (n (q18 146550609 146741445 146932281 147123117) (q18 147313953 147504789 147695625 147886461)) (n (q18 148077297 148268133 148458969 148649805) (q18 148840641 149031477 149222313 149413149)))) (n (n (n (q18 149603985 149794821 149985657 150176493) (q18 150367329 150558165 150749001 150939837)) (n (q18 151130673 151321509 151512345 151703181) (q18 151894017 152084853 152275689 152466525))) (n (n (q18 152657361 152848197 153039033 153229869) (q18 153420705 153611541 153802377 153993213)) (n (q18 154184049 154374885 154565721 154756557) (q18 154947393 155138229 155329065 155519901)))))) (n (n (n (n (n (q18 155710737 155901573 156092409 156283245) (q18 156474081 156664917 156855753 157046589)) (n (q18 157237425 157428261 157619097 157809933) (q18 158000769 158191605 158382441 158573277))) (n (n (q18 158764113 158954949 159145785 159336621) (q18 159527457 159718293 159909129 160099965)) (n (q18 160290801 160481637 160672473 160863309) (q18 161054145 161244981 161435817 161626653)))) (n (n (n (q18 161817489 162008325 162199161 162389997) (q18 162580833 162771669 162962505 163153341)) (n (q18 163344177 163535013 163725849 163916685) (q18 164107521 164298357 164489193 164680029))) (n (n (q18 164870865 165061701 165252537 165443373) (q18 165634209 165825045 166015881 166206717)) (n (q18 166397553 166588389 166779225 166970061) (q18 167160897 167351733 167542569 167733405))))) (n (n (n (n (q18 167924241 168115077 168305913 168496749) (q18 168687585 168878421 169069257 169260093)) (n (q18 169450929 169641765 169832601 170023437) (q18 170214273 170405109 170595945 170786781))) (n (n (q18 170977617 171168453 171359289 171550125) (q18 171740961 171931797 172122633 172313469)) (n (q18 172504305 172695141 172885977 173076813) (q18 173267649 173458485 173649321 173840157)))) (n (n (n (q18 174030993 174221829 174412665 174603501) (q18 174794337 174985173 175176009 175366845)) (n (q18 175557681 175748517 175939353 176130189) (q18 176321025 176511861 176702697 176893533))) (n (n (q18 177084369 177275205 177466041 177656877) (q18 177847713 178038549 178229385 178420221)) (n (q18 178611057 178801893 178992729 179183565) (q18 179374401 179565237 179756073 179946909)))))))))
def tailRank_114_53 : BTree Nat := (n (n (n (n (n (n (n (n (q18 0 1 4 10) (q18 21 39 66 105)) (n (q18 159 231 325 445) (q18 595 780 1005 1275))) (n (n (q18 1596 1974 2415 2926) (q18 3514 4186 4950 5814)) (n (q18 6786 7875 9090 10440) (q18 11935 13585 15400 17391)))) (n (n (n (q18 19569 21945 24531 27339) (q18 30381 33670 37219 41041)) (n (q18 45150 49560 54285 59340) (q18 64740 70500 76636 83164))) (n (n (q18 90100 97461 105264 113526) (q18 122265 131499 141246 151524)) (n (q18 162352 173747 185729 198315) (q18 211525 225376 239889 255080))))) (n (n (n (n (q18 270971 287578 304923 323022) (q18 341898 361566 382050 403365)) (n (q18 425534 448573 472505 497345) (q18 523117 549836 577525 606200))) (n (n (q18 635884 666592 698348 731167) (q18 765072 800079 836211 873483)) (n (q18 911919 951534 992351 1034386) (q18 1077662 1122194 1168006 1215113)))) (n (n (n (q18 1263538 1313297 1364413 1416901) (q18 1470785 1526080 1582809 1640988)) (n (q18 1700640 1761780 1824432 1888611) (q18 1954340 2021635 2090519 2161007))) (n (n (q18 2233123 2306882 2382307 2459414) (q18 2538226 2618758 2701034 2785069)) (n (q18 2870886 2958501 3047937 3139209) (q18 3232341 3327348 3424253 3523072)))))) (n (n (n (n (n (q18 3623828 3726536 3831220 3937895) (q18 4046584 4157303 4270075 4384915)) (n (q18 4501847 4620886 4742055 4865370) (q18 4990854 5118522 5248398 5380497))) (n (n (q18 5514842 5651449 5790341 5931533) (q18 6075049 6220904 6369121 6519716)) (n (q18 6672712 6828124 6985976 7146283) (q18 7309068 7474347 7642143 7812471)))) (n (n (n (q18 7985355 8160810 8338859 8519518) (q18 8702809 8888748 9077357 9268652)) (n (q18 9462654 9659380 9858850 10061081) (q18 10266093 10473903 10684530 10897992))) (n (n (q18 11114307 11333493 11555568 11780549) (q18 12008453 12239297 12473097 12709869)) (n (q18 12949629 13192392 13438173 13686987) (q18 13938848 14193770 14451767 14712852))))) (n (n (n (n (q18 14977038 15244338 15514764 15788328) (q18 16065042 16344917 16627964 16914194)) (n (q18 17203617 17496243 17792082 18091143) (q18 18393435 18698967 19007747 19319783))) (n (n (q18 19635083 19953654 20275503 20600637) (q18 20929062 21260784 21595809 21934142)) (n (q18 22275788 22620752 22969038 23320650) (q18 23675592 24033867 24395478 24760428)))) (n (n (n (q18 25128719 25500353 25875332 26253657) (q18 26635329 27020349 27408717 27800433)) (n (q18 28195497 28593909 28995669 29400777) (q18 29809233 30221037 30636189 31054689))) (n (n (q18 31476537 31901733 32330277 32762169) (q18 33197409 33635997 34077933 34523217)) (n (q18 34971849 35423829 35879157 36337833) (q18 36799857 37265229 37733949 38206017))))))) (n (n (n (n (n (n (q18 38681433 39160197 39642309 40127769) (q18 40616577 41108733 41604237 42103089)) (n (q18 42605289 43110837 43619733 44131977) (q18 44647569 45166509 45688797 46214433))) (n (n (q18 46743417 47275749 47811429 48350457) (q18 48892833 49438557 49987629 50540049)) (n (q18 51095817 51654933 52217397 52783209) (q18 53352369 53924877 54500733 55079937)))) (n (n (n (q18 55662489 56248389 56837637 57430233) (q18 58026177 58625469 59228109 59834097)) (n (q18 60443433 61056117 61672149 62291529) (q18 62914257 63540333 64169757 64802529))) (n (n (q18 65438649 66078117 66720933 67367097) (q18 68016609 68669469 69325677 69985233)) (n (q18 70648137 71314389 71983989 72656937) (q18 73333233 74012877 74695869 75382209))))) (n (n (n (n (q18 76071897 76764933 77461317 78161049) (q18 78864129 79570557 80280333 80993457)) (n (q18 81709929 82429749 83152917 83879433) (q18 84609297 85342509 86079069 86818977))) (n (n (q18 87562233 88308837 89058789 89812089) (q18 90568737 91328733 92092077 92858769)) (n (q18 93628809 94402197 95178933 95959017) (q18 96742449 97529229 98319357 99112833)))) (n (n (n (q18 99909657 100709829 101513349 102320217) (q18 103130433 103943997 104760909 105581169)) (n (q18 106404777 107231733 108062037 108895689) (q18 109732689 110573037 111416733 112263777))) (n (n (q18 113114169 113967909 114824997 115685433) (q18 116549217 117416349 118286829 119160657)) (n (q18 120037833 120918357 121802229 122689449) (q18 123580017 124473933 125371197 126271809)))))) (n (n (n (n (n (q18 127175769 128083077 128993733 129907737) (q18 130825089 131745789 132669837 133597233)) (n (q18 134527977 135462069 136399509 137340297) (q18 138284433 139231917 140182749 141136929))) (n (n (q18 142094457 143055333 144019557 144987129) (q18 145958049 146932317 147909933 148890897)) (n (q18 149875209 150862869 151853877 152848233) (q18 153845937 154846989 155851389 156859137)))) (n (n (n (q18 157870233 158884677 159902469 160923609) (q18 161948097 162975933 164007117 165041649)) (n (q18 166079529 167120757 168165333 169213257) (q18 170264529 171319149 172377117 173438433))) (n (n (q18 174503097 175571109 176642469 177717177) (q18 178795233 179876637 180961389 182049489)) (n (q18 183140937 184235733 185333877 186435369) (q18 187540209 188648397 189759933 190874817))))) (n (n (n (n (q18 191993049 193114629 194239557 195367833) (q18 196499457 197634429 198772749 199914417)) (n (q18 201059433 202207797 203359509 204514569) (q18 205672977 206834733 207999837 209168289))) (n (n (q18 210340089 211515237 212693733 213875577) (q18 215060769 216249309 217441197 218636433)) (n (q18 219835017 221036949 222242229 223450857) (q18 224662833 225878157 227096829 228318849)))) (n (n (n (q18 229544217 230772933 232004997 233240409) (q18 234479169 235721277 236966733 238215537)) (n (q18 239467689 240723189 241982037 243244233) (q18 244509777 245778669 247050909 248326497))) (n (n (q18 249605433 250887717 252173349 253462329) (q18 254754657 256050333 257349357 258651729)) (n (q18 259957449 261266517 262578933 263894697) (q18 265213809 266536269 267862077 269191233)))))))) (n (n (n (n (n (n (n (q18 270523737 271859589 273198789 274541337) (q18 275887233 277236477 278589069 279945009)) (n (q18 281304297 282666933 284032917 285402249) (q18 286774929 288150957 289530333 290913057))) (n (n (q18 292299129 293688549 295081317 296477433) (q18 297876897 299279709 300685869 302095377)) (n (q18 303508233 304924437 306343989 307766889) (q18 309193137 310622733 312055677 313491969)))) (n (n (n (q18 314931609 316374597 317820933 319270617) (q18 320723649 322180029 323639757 325102833)) (n (q18 326569257 328039029 329512149 330988617) (q18 332468433 333951597 335438109 336927969))) (n (n (q18 338421177 339917733 341417637 342920889) (q18 344427489 345937437 347450733 348967377)) (n (q18 350487369 352010709 353537397 355067433) (q18 356600817 358137549 359677629 361221057))))) (n (n (n (n (q18 362767833 364317957 365871429 367428249) (q18 368988417 370551933 372118797 373689009)) (n (q18 375262569 376839477 378419733 380003337) (q18 381590289 383180589 384774237 386371233))) (n (n (q18 387971577 389575269 391182309 392792697) (q18 394406433 396023517 397643949 399267729)) (n (q18 400894857 402525333 404159157 405796329) (q18 407436849 409080717 410727933 412378497)))) (n (n (n (q18 414032409 415689669 417350277 419014233) (q18 420681537 422352189 424026189 425703537)) (n (q18 427384233 429068277 430755669 432446409) (q18 434140497 435837933 437538717 439242849))) (n (n (q18 440950329 442661157 444375333 446092857) (q18 447813729 449537949 451265517 452996433)) (n (q18 454730697 456468309 458209269 459953577) (q18 461701233 463452237 465206589 466964289)))))) (n (n (n (n (n (q18 468725337 470489733 472257477 474028569) (q18 475803009 477580797 479361933 481146417)) (n (q18 482934249 484725429 486519957 488317833) (q18 490119057 491923629 493731549 495542817))) (n (n (q18 497357433 499175397 500996709 502821369) (q18 504649377 506480733 508315437 510153489)) (n (q18 511994889 513839637 515687733 517539177) (q18 519393969 521252109 523113597 524978433)))) (n (n (n (q18 526846617 528718149 530593029 532471257) (q18 534352833 536237757 538126029 540017649)) (n (q18 541912617 543810933 545712597 547617609) (q18 549525969 551437677 553352733 555271137))) (n (n (q18 557192889 559117989 561046437 562978233) (q18 564913377 566851869 568793709 570738897)) (n (q18 572687433 574639317 576594549 578553129) (q18 580515057 582480333 584448957 586420929))))) (n (n (n (n (q18 588396249 590374917 592356933 594342297) (q18 596331009 598323069 600318477 602317233)) (n (q18 604319337 606324789 608333589 610345737) (q18 612361233 614380077 616402269 618427809))) (n (n (q18 620456697 622488933 624524517 626563449) (q18 628605729 630651357 632700333 634752657)) (n (q18 636808329 638867349 640929717 642995433) (q18 645064497 647136909 649212669 651291777)))) (n (n (n (q18 653374233 655460037 657549189 659641689) (q18 661737537 663836733 665939277 668045169)) (n (q18 670154409 672266997 674382933 676502217) (q18 678624849 680750829 682880157 685012833))) (n (n (q18 687148857 689288229 691430949 693577017) (q18 695726433 697879197 700035309 702194769)) (n (q18 704357577 706523733 708693237 710866089) (q18 713042289 715221837 717404733 719590977))))))) (n (n (n (n (n (n (q18 721780569 723973509 726169797 728369433) (q18 730572417 732778749 734988429 737201457)) (n (q18 739417833 741637557 743860629 746087049) (q18 748316817 750549933 752786397 755026209))) (n (n (q18 757269369 759515877 761765733 764018937) (q18 766275489 768535389 770798637 773065233)) (n (q18 775335177 777608469 779885109 782165097) (q18 784448433 786735117 789025149 791318529)))) (n (n (n (q18 793615257 795915333 798218757 800525529) (q18 802835649 805149117 807465933 809786097)) (n (q18 812109609 814436469 816766677 819100233) (q18 821437137 823777389 826120989 828467937))) (n (n (q18 830818233 833171877 835528869 837889209) (q18 840252897 842619933 844990317 847364049)) (n (q18 849741129 852121557 854505333 856892457) (q18 859282929 861676749 864073917 866474433))))) (n (n (n (n (q18 868878297 871285509 873696069 876109977) (q18 878527233 880947837 883371789 885799089)) (n (q18 888229737 890663733 893101077 895541769) (q18 897985809 900433197 902883933 905338017))) (n (n (q18 907795449 910256229 912720357 915187833) (q18 917658657 920132829 922610349 925091217)) (n (q18 927575433 930062997 932553909 935048169) (q18 937545777 940046733 942551037 945058689)))) (n (n (n (q18 947569689 950084037 952601733 955122777) (q18 957647169 960174909 962705997 965240433)) (n (q18 967778217 970319349 972863829 975411657) (q18 977962833 980517357 983075229 985636449))) (n (n (q18 988201017 990768933 993340197 995914809) (q18 998492769 1001074077 1003658733 1006246737)) (n (q18 1008838089 1011432789 1014030837 1016632233) (q18 1019236977 1021845069 1024456509 1027071297)))))) (n (n (n (n (n (q18 1029689433 1032310917 1034935749 1037563929) (q18 1040195457 1042830333 1045468557 1048110129)) (n (q18 1050755049 1053403317 1056054933 1058709897) (q18 1061368209 1064029869 1066694877 1069363233))) (n (n (q18 1072034937 1074709989 1077388389 1080070137) (q18 1082755233 1085443677 1088135469 1090830609)) (n (q18 1093529097 1096230933 1098936117 1101644649) (q18 1104356529 1107071757 1109790333 1112512257)))) (n (n (n (q18 1115237529 1117966149 1120698117 1123433433) (q18 1126172097 1128914109 1131659469 1134408177)) (n (q18 1137160233 1139915637 1142674389 1145436489) (q18 1148201937 1150970733 1153742877 1156518369))) (n (n (q18 1159297209 1162079397 1164864933 1167653817) (q18 1170446049 1173241629 1176040557 1178842833)) (n (q18 1181648457 1184457429 1187269749 1190085417) (q18 1192904433 1195726797 1198552509 1201381569))))) (n (n (n (n (q18 1204213977 1207049733 1209888837 1212731289) (q18 1215577089 1218426237 1221278733 1224134577)) (n (q18 1226993769 1229856309 1232722197 1235591433) (q18 1238464017 1241339949 1244219229 1247101857))) (n (n (q18 1249987833 1252877157 1255769829 1258665849) (q18 1261565217 1264467933 1267373997 1270283409)) (n (q18 1273196169 1276112277 1279031733 1281954537) (q18 1284880689 1287810189 1290743037 1293679233)))) (n (n (n (q18 1296618777 1299561669 1302507909 1305457497) (q18 1308410433 1311366717 1314326349 1317289329)) (n (q18 1320255657 1323225333 1326198357 1329174729) (q18 1332154449 1335137517 1338123933 1341113697))) (n (n (q18 1344106809 1347103269 1350103077 1353106233) (q18 1356112737 1359122589 1362135789 1365152337)) (n (q18 1368172233 1371195477 1374222069 1377252009) (q18 1380285297 1383321933 1386361917 1389405249)))))))))
theorem rank_eq_114_53 : buildWUTables 114 53 = (baseRank_114_53, tailRank_114_53) := by decide +kernel
private theorem baseStats_114_53 : tailBase 114 53 = (190836, 15278319, 12553929, 1323913311) := by decide +kernel
private theorem plateStats_114_53 : tailPlate 114 53 = (3348, 253323) := by decide +kernel
theorem groupStats_305_114_53 : statsWU 305 114 53 = (833652, 149948271, 61191945, 31511945439) :=
  statsWU_of_cached (by decide) baseStats_114_53 plateStats_114_53 (by decide +kernel)

def baseRank_114_55 : BTree Nat := (n (n (n (n (n (n (n (n (q18 0 3359 6772 10242) (q18 17064 23994 31033 41416)) (n (q18 51957 62657 76690 90928) (q18 105372 123135 141147 159409))) (n (n (q18 180973 202827 224972 250399) (q18 276154 302238 331581 361287)) (n (q18 391357 424660 458358 492452) (q18 529750 567472 605619 646938)))) (n (n (n (q18 688707 730927 776284 822114) (q18 868418 917821 967717 1018107)) (n (q18 1071555 1125513 1179982 1237465) (q18 1295472 1354004 1415503 1477537))) (n (n (q18 1540107 1605594 1671624 1738198) (q18 1807636 1877622 1948157 2021500)) (n (q18 2095393 2169838 2247033 2324780) (q18 2403080 2484073 2565617 2647717))))) (n (n (n (n (q18 2732449 2817734 2903574 2991989) (q18 3080955 3170479 3262517 3355108)) (n (q18 3448256 3543861 3640017 3736733) (q18 3835845 3935510 4035734 4138297))) (n (n (q18 4241411 4345087 4451041 4557548) (q18 4664616 4773905 4883745 4994149)) (n (q18 5106713 5219830 5333510 5449293) (q18 5565627 5682527 5801469 5920964)))) (n (n (n (q18 6041024 6163069 6285665 6408829) (q18 6533917 6659558 6785766 6913841)) (n (q18 7042467 7171663 7302665 7434220) (q18 7566344 7700217 7834641 7969637))) (n (n (q18 8106321 8243558 8381366 8520805) (q18 8660795 8801359 8943493 9086180)) (n (q18 9229440 9374213 9519537 9665437) (q18 9812789 9960694 10109174 10259049)))))) (n (n (n (n (n (q18 10409475 10560479 10712817 10865708) (q18 11019176 11173921 11329217 11485093)) (n (q18 11642185 11799830 11958054 12117437) (q18 12277371 12437887 12599501 12761668))) (n (n (q18 12924416 13088205 13252545 13417469) (q18 13583373 13749830 13916870 14084833)) (n (q18 14253347 14422447 14592409 14762924) (q18 14934024 15105929 15278385 15451429)))) (n (n (n (q18 15625217 15799558 15974486 16150101) (q18 16326267 16503023 16680405 16858340)) (n (q18 17036864 17215957 17395602 17575779) (q18 17756525 17937766 18119539 18301825))) (n (n (q18 18484606 18667864 18851581 19035740) (q18 19220324 19405316 19590700 19776460)) (n (q18 19962580 20149045 20335840 20522950) (q18 20710361 20898059 21086030 21274261))))) (n (n (n (n (q18 21462739 21651451 21840385 22029529) (q18 22218871 22408400 22598105 22787975)) (n (q18 22978000 23168170 23358475 23548906) (q18 23739454 23930110 24120866 24311714))) (n (n (q18 24502646 24693655 24884734 25075876) (q18 25267075 25458325 25649620 25840955)) (n (q18 26032325 26223725 26415151 26606599) (q18 26798065 26989546 27181039 27372541)))) (n (n (n (q18 27564050 27755564 27947081 28138600) (q18 28330120 28521640 28713160 28904680)) (n (q18 29096200 29287720 29479240 29670760) (q18 29862280 30053800 30245320 30436840))) (n (n (q18 30628360 30819880 31011400 31202920) (q18 31394440 31585960 31777480 31969000)) (n (q18 32160520 32352040 32543560 32735080) (q18 32926600 33118120 33309640 33501160))))))) (n (n (n (n (n (n (q18 33692680 33884200 34075720 34267240) (q18 34458760 34650280 34841800 35033320)) (n (q18 35224840 35416360 35607880 35799400) (q18 35990920 36182440 36373960 36565480))) (n (n (q18 36757000 36948520 37140040 37331560) (q18 37523080 37714600 37906120 38097640)) (n (q18 38289160 38480680 38672200 38863720) (q18 39055240 39246760 39438280 39629800)))) (n (n (n (q18 39821320 40012840 40204360 40395880) (q18 40587400 40778920 40970440 41161960)) (n (q18 41353480 41545000 41736520 41928040) (q18 42119560 42311080 42502600 42694120))) (n (n (q18 42885640 43077160 43268680 43460200) (q18 43651720 43843240 44034760 44226280)) (n (q18 44417800 44609320 44800840 44992360) (q18 45183880 45375400 45566920 45758440))))) (n (n (n (n (q18 45949960 46141480 46333000 46524520) (q18 46716040 46907560 47099080 47290600)) (n (q18 47482120 47673640 47865160 48056680) (q18 48248200 48439720 48631240 48822760))) (n (n (q18 49014280 49205800 49397320 49588840) (q18 49780360 49971880 50163400 50354920)) (n (q18 50546440 50737960 50929480 51121000) (q18 51312520 51504040 51695560 51887080)))) (n (n (n (q18 52078600 52270120 52461640 52653160) (q18 52844680 53036200 53227720 53419240)) (n (q18 53610760 53802280 53993800 54185320) (q18 54376840 54568360 54759880 54951400))) (n (n (q18 55142920 55334440 55525960 55717480) (q18 55909000 56100520 56292040 56483560)) (n (q18 56675080 56866600 57058120 57249640) (q18 57441160 57632680 57824200 58015720)))))) (n (n (n (n (n (q18 58207240 58398760 58590280 58781800) (q18 58973320 59164840 59356360 59547880)) (n (q18 59739400 59930920 60122440 60313960) (q18 60505480 60697000 60888520 61080040))) (n (n (q18 61271560 61463080 61654600 61846120) (q18 62037640 62229160 62420680 62612200)) (n (q18 62803720 62995240 63186760 63378280) (q18 63569800 63761320 63952840 64144360)))) (n (n (n (q18 64335880 64527400 64718920 64910440) (q18 65101960 65293480 65485000 65676520)) (n (q18 65868040 66059560 66251080 66442600) (q18 66634120 66825640 67017160 67208680))) (n (n (q18 67400200 67591720 67783240 67974760) (q18 68166280 68357800 68549320 68740840)) (n (q18 68932360 69123880 69315400 69506920) (q18 69698440 69889960 70081480 70273000))))) (n (n (n (n (q18 70464520 70656040 70847560 71039080) (q18 71230600 71422120 71613640 71805160)) (n (q18 71996680 72188200 72379720 72571240) (q18 72762760 72954280 73145800 73337320))) (n (n (q18 73528840 73720360 73911880 74103400) (q18 74294920 74486440 74677960 74869480)) (n (q18 75061000 75252520 75444040 75635560) (q18 75827080 76018600 76210120 76401640)))) (n (n (n (q18 76593160 76784680 76976200 77167720) (q18 77359240 77550760 77742280 77933800)) (n (q18 78125320 78316840 78508360 78699880) (q18 78891400 79082920 79274440 79465960))) (n (n (q18 79657480 79849000 80040520 80232040) (q18 80423560 80615080 80806600 80998120)) (n (q18 81189640 81381160 81572680 81764200) (q18 81955720 82147240 82338760 82530280)))))))) (n (n (n (n (n (n (n (q18 82721800 82913320 83104840 83296360) (q18 83487880 83679400 83870920 84062440)) (n (q18 84253960 84445480 84637000 84828520) (q18 85020040 85211560 85403080 85594600))) (n (n (q18 85786120 85977640 86169160 86360680) (q18 86552200 86743720 86935240 87126760)) (n (q18 87318280 87509800 87701320 87892840) (q18 88084360 88275880 88467400 88658920)))) (n (n (n (q18 88850440 89041960 89233480 89425000) (q18 89616520 89808040 89999560 90191080)) (n (q18 90382600 90574120 90765640 90957160) (q18 91148680 91340200 91531720 91723240))) (n (n (q18 91914760 92106280 92297800 92489320) (q18 92680840 92872360 93063880 93255400)) (n (q18 93446920 93638440 93829960 94021480) (q18 94213000 94404520 94596040 94787560))))) (n (n (n (n (q18 94979080 95170600 95362120 95553640) (q18 95745160 95936680 96128200 96319720)) (n (q18 96511240 96702760 96894280 97085800) (q18 97277320 97468840 97660360 97851880))) (n (n (q18 98043400 98234920 98426440 98617960) (q18 98809480 99001000 99192520 99384040)) (n (q18 99575560 99767080 99958600 100150120) (q18 100341640 100533160 100724680 100916200)))) (n (n (n (q18 101107720 101299240 101490760 101682280) (q18 101873800 102065320 102256840 102448360)) (n (q18 102639880 102831400 103022920 103214440) (q18 103405960 103597480 103789000 103980520))) (n (n (q18 104172040 104363560 104555080 104746600) (q18 104938120 105129640 105321160 105512680)) (n (q18 105704200 105895720 106087240 106278760) (q18 106470280 106661800 106853320 107044840)))))) (n (n (n (n (n (q18 107236360 107427880 107619400 107810920) (q18 108002440 108193960 108385480 108577000)) (n (q18 108768520 108960040 109151560 109343080) (q18 109534600 109726120 109917640 110109160))) (n (n (q18 110300680 110492200 110683720 110875240) (q18 111066760 111258280 111449800 111641320)) (n (q18 111832840 112024360 112215880 112407400) (q18 112598920 112790440 112981960 113173480)))) (n (n (n (q18 113365000 113556520 113748040 113939560) (q18 114131080 114322600 114514120 114705640)) (n (q18 114897160 115088680 115280200 115471720) (q18 115663240 115854760 116046280 116237800))) (n (n (q18 116429320 116620840 116812360 117003880) (q18 117195400 117386920 117578440 117769960)) (n (q18 117961480 118153000 118344520 118536040) (q18 118727560 118919080 119110600 119302120))))) (n (n (n (n (q18 119493640 119685160 119876680 120068200) (q18 120259720 120451240 120642760 120834280)) (n (q18 121025800 121217320 121408840 121600360) (q18 121791880 121983400 122174920 122366440))) (n (n (q18 122557960 122749480 122941000 123132520) (q18 123324040 123515560 123707080 123898600)) (n (q18 124090120 124281640 124473160 124664680) (q18 124856200 125047720 125239240 125430760)))) (n (n (n (q18 125622280 125813800 126005320 126196840) (q18 126388360 126579880 126771400 126962920)) (n (q18 127154440 127345960 127537480 127729000) (q18 127920520 128112040 128303560 128495080))) (n (n (q18 128686600 128878120 129069640 129261160) (q18 129452680 129644200 129835720 130027240)) (n (q18 130218760 130410280 130601800 130793320) (q18 130984840 131176360 131367880 131559400))))))) (n (n (n (n (n (n (q18 131750920 131942440 132133960 132325480) (q18 132517000 132708520 132900040 133091560)) (n (q18 133283080 133474600 133666120 133857640) (q18 134049160 134240680 134432200 134623720))) (n (n (q18 134815240 135006760 135198280 135389800) (q18 135581320 135772840 135964360 136155880)) (n (q18 136347400 136538920 136730440 136921960) (q18 137113480 137305000 137496520 137688040)))) (n (n (n (q18 137879560 138071080 138262600 138454120) (q18 138645640 138837160 139028680 139220200)) (n (q18 139411720 139603240 139794760 139986280) (q18 140177800 140369320 140560840 140752360))) (n (n (q18 140943880 141135400 141326920 141518440) (q18 141709960 141901480 142093000 142284520)) (n (q18 142476040 142667560 142859080 143050600) (q18 143242120 143433640 143625160 143816680))))) (n (n (n (n (q18 144008200 144199720 144391240 144582760) (q18 144774280 144965800 145157320 145348840)) (n (q18 145540360 145731880 145923400 146114920) (q18 146306440 146497960 146689480 146881000))) (n (n (q18 147072520 147264040 147455560 147647080) (q18 147838600 148030120 148221640 148413160)) (n (q18 148604680 148796200 148987720 149179240) (q18 149370760 149562280 149753800 149945320)))) (n (n (n (q18 150136840 150328360 150519880 150711400) (q18 150902920 151094440 151285960 151477480)) (n (q18 151669000 151860520 152052040 152243560) (q18 152435080 152626600 152818120 153009640))) (n (n (q18 153201160 153392680 153584200 153775720) (q18 153967240 154158760 154350280 154541800)) (n (q18 154733320 154924840 155116360 155307880) (q18 155499400 155690920 155882440 156073960)))))) (n (n (n (n (n (q18 156265480 156457000 156648520 156840040) (q18 157031560 157223080 157414600 157606120)) (n (q18 157797640 157989160 158180680 158372200) (q18 158563720 158755240 158946760 159138280))) (n (n (q18 159329800 159521320 159712840 159904360) (q18 160095880 160287400 160478920 160670440)) (n (q18 160861960 161053480 161245000 161436520) (q18 161628040 161819560 162011080 162202600)))) (n (n (n (q18 162394120 162585640 162777160 162968680) (q18 163160200 163351720 163543240 163734760)) (n (q18 163926280 164117800 164309320 164500840) (q18 164692360 164883880 165075400 165266920))) (n (n (q18 165458440 165649960 165841480 166033000) (q18 166224520 166416040 166607560 166799080)) (n (q18 166990600 167182120 167373640 167565160) (q18 167756680 167948200 168139720 168331240))))) (n (n (n (n (q18 168522760 168714280 168905800 169097320) (q18 169288840 169480360 169671880 169863400)) (n (q18 170054920 170246440 170437960 170629480) (q18 170821000 171012520 171204040 171395560))) (n (n (q18 171587080 171778600 171970120 172161640) (q18 172353160 172544680 172736200 172927720)) (n (q18 173119240 173310760 173502280 173693800) (q18 173885320 174076840 174268360 174459880)))) (n (n (n (q18 174651400 174842920 175034440 175225960) (q18 175417480 175609000 175800520 175992040)) (n (q18 176183560 176375080 176566600 176758120) (q18 176949640 177141160 177332680 177524200))) (n (n (q18 177715720 177907240 178098760 178290280) (q18 178481800 178673320 178864840 179056360)) (n (q18 179247880 179439400 179630920 179822440) (q18 180013960 180205480 180397000 180588520)))))))))
def tailRank_114_55 : BTree Nat := (n (n (n (n (n (n (n (n (q18 0 1 4 10) (q18 21 39 66 105)) (n (q18 159 231 325 445) (q18 595 780 1005 1275))) (n (n (q18 1596 1974 2415 2926) (q18 3514 4186 4950 5814)) (n (q18 6786 7875 9090 10440) (q18 11935 13585 15400 17391)))) (n (n (n (q18 19569 21945 24531 27339) (q18 30381 33670 37219 41041)) (n (q18 45150 49560 54285 59340) (q18 64740 70500 76636 83164))) (n (n (q18 90100 97461 105264 113526) (q18 122265 131499 141246 151525)) (n (q18 162355 173754 185742 198337) (q18 211559 225426 239959 255175))))) (n (n (n (n (q18 271096 287739 305125 323272) (q18 342201 361929 382478 403865)) (n (q18 426111 449234 473255 498191) (q18 524064 550891 578693 607488))) (n (n (q18 637297 668137 700030 732993) (q18 767047 802210 838503 875943)) (n (q18 914552 954347 995349 1037576) (q18 1081049 1125785 1171806 1219129)))) (n (n (n (q18 1267775 1317762 1369111 1421839) (q18 1475968 1531515 1588501 1646944)) (n (q18 1706865 1768281 1831214 1895681) (q18 1961703 2029298 2098487 2169287))) (n (n (q18 2241720 2315803 2391557 2469000) (q18 2548153 2629033 2711662 2796057)) (n (q18 2882239 2970226 3060039 3151695) (q18 3245216 3340619 3437925 3537152)))))) (n (n (n (n (n (q18 3638321 3741449 3846558 3953665) (q18 4062791 4173954 4287175 4402471)) (n (q18 4519864 4639371 4761013 4884808) (q18 5010777 5138937 5269310 5401913))) (n (n (q18 5536767 5673890 5813303 5955023) (q18 6099072 6245467 6394229 6545376)) (n (q18 6698929 6854905 7013326 7174209) (q18 7337575 7503442 7671831 7842759)))) (n (n (n (q18 8016248 8192315 8370981 8552264) (q18 8736185 8922761 9112014 9303961)) (n (q18 9498623 9696018 9896166 10099085) (q18 10304795 10513314 10724661 10938855))) (n (n (q18 11155914 11375856 11598699 11824460) (q18 12053156 12284804 12519420 12757020)) (n (q18 12997620 13241235 13487880 13737570) (q18 13990319 14246141 14505050 14767059))))) (n (n (n (n (q18 15032181 15300429 15571815 15846351) (q18 16124049 16404920 16688975 16976225)) (n (q18 17266680 17560350 17857245 18157374) (q18 18460746 18767370 19077254 19390406))) (n (n (q18 19706834 20026545 20349546 20675844) (q18 21005445 21338355 21674580 22014125)) (n (q18 22356995 22703195 23052729 23405601) (q18 23761815 24121374 24484281 24850539)))) (n (n (n (q18 25220150 25593116 25969439 26349120) (q18 26732160 27118560 27508320 27901440)) (n (q18 28297920 28697760 29100960 29507520) (q18 29917440 30330720 30747360 31167360))) (n (n (q18 31590720 32017440 32447520 32880960) (q18 33317760 33757920 34201440 34648320)) (n (q18 35098560 35552160 36009120 36469440) (q18 36933120 37400160 37870560 38344320))))))) (n (n (n (n (n (n (q18 38821440 39301920 39785760 40272960) (q18 40763520 41257440 41754720 42255360)) (n (q18 42759360 43266720 43777440 44291520) (q18 44808960 45329760 45853920 46381440))) (n (n (q18 46912320 47446560 47984160 48525120) (q18 49069440 49617120 50168160 50722560)) (n (q18 51280320 51841440 52405920 52973760) (q18 53544960 54119520 54697440 55278720)))) (n (n (n (q18 55863360 56451360 57042720 57637440) (q18 58235520 58836960 59441760 60049920)) (n (q18 60661440 61276320 61894560 62516160) (q18 63141120 63769440 64401120 65036160))) (n (n (q18 65674560 66316320 66961440 67609920) (q18 68261760 68916960 69575520 70237440)) (n (q18 70902720 71571360 72243360 72918720) (q18 73597440 74279520 74964960 75653760))))) (n (n (n (n (q18 76345920 77041440 77740320 78442560) (q18 79148160 79857120 80569440 81285120)) (n (q18 82004160 82726560 83452320 84181440) (q18 84913920 85649760 86388960 87131520))) (n (n (q18 87877440 88626720 89379360 90135360) (q18 90894720 91657440 92423520 93192960)) (n (q18 93965760 94741920 95521440 96304320) (q18 97090560 97880160 98673120 99469440)))) (n (n (n (q18 100269120 101072160 101878560 102688320) (q18 103501440 104317920 105137760 105960960)) (n (q18 106787520 107617440 108450720 109287360) (q18 110127360 110970720 111817440 112667520))) (n (n (q18 113520960 114377760 115237920 116101440) (q18 116968320 117838560 118712160 119589120)) (n (q18 120469440 121353120 122240160 123130560) (q18 124024320 124921440 125821920 126725760)))))) (n (n (n (n (n (q18 127632960 128543520 129457440 130374720) (q18 131295360 132219360 133146720 134077440)) (n (q18 135011520 135948960 136889760 137833920) (q18 138781440 139732320 140686560 141644160))) (n (n (q18 142605120 143569440 144537120 145508160) (q18 146482560 147460320 148441440 149425920)) (n (q18 150413760 151404960 152399520 153397440) (q18 154398720 155403360 156411360 157422720)))) (n (n (n (q18 158437440 159455520 160476960 161501760) (q18 162529920 163561440 164596320 165634560)) (n (q18 166676160 167721120 168769440 169821120) (q18 170876160 171934560 172996320 174061440))) (n (n (q18 175129920 176201760 177276960 178355520) (q18 179437440 180522720 181611360 182703360)) (n (q18 183798720 184897440 185999520 187104960) (q18 188213760 189325920 190441440 191560320))))) (n (n (n (n (q18 192682560 193808160 194937120 196069440) (q18 197205120 198344160 199486560 200632320)) (n (q18 201781440 202933920 204089760 205248960) (q18 206411520 207577440 208746720 209919360))) (n (n (q18 211095360 212274720 213457440 214643520) (q18 215832960 217025760 218221920 219421440)) (n (q18 220624320 221830560 223040160 224253120) (q18 225469440 226689120 227912160 229138560)))) (n (n (n (q18 230368320 231601440 232837920 234077760) (q18 235320960 236567520 237817440 239070720)) (n (q18 240327360 241587360 242850720 244117440) (q18 245387520 246660960 247937760 249217920))) (n (n (q18 250501440 251788320 253078560 254372160) (q18 255669120 256969440 258273120 259580160)) (n (q18 260890560 262204320 263521440 264841920) (q18 266165760 267492960 268823520 270157440)))))))) (n (n (n (n (n (n (n (q18 271494720 272835360 274179360 275526720) (q18 276877440 278231520 279588960 280949760)) (n (q18 282313920 283681440 285052320 286426560) (q18 287804160 289185120 290569440 291957120))) (n (n (q18 293348160 294742560 296140320 297541440) (q18 298945920 300353760 301764960 303179520)) (n (q18 304597440 306018720 307443360 308871360) (q18 310302720 311737440 313175520 314616960)))) (n (n (n (q18 316061760 317509920 318961440 320416320) (q18 321874560 323336160 324801120 326269440)) (n (q18 327741120 329216160 330694560 332176320) (q18 333661440 335149920 336641760 338136960))) (n (n (q18 339635520 341137440 342642720 344151360) (q18 345663360 347178720 348697440 350219520)) (n (q18 351744960 353273760 354805920 356341440) (q18 357880320 359422560 360968160 362517120))))) (n (n (n (n (q18 364069440 365625120 367184160 368746560) (q18 370312320 371881440 373453920 375029760)) (n (q18 376608960 378191520 379777440 381366720) (q18 382959360 384555360 386154720 387757440))) (n (n (q18 389363520 390972960 392585760 394201920) (q18 395821440 397444320 399070560 400700160)) (n (q18 402333120 403969440 405609120 407252160) (q18 408898560 410548320 412201440 413857920)))) (n (n (n (q18 415517760 417180960 418847520 420517440) (q18 422190720 423867360 425547360 427230720)) (n (q18 428917440 430607520 432300960 433997760) (q18 435697920 437401440 439108320 440818560))) (n (n (q18 442532160 444249120 445969440 447693120) (q18 449420160 451150560 452884320 454621440)) (n (q18 456361920 458105760 459852960 461603520) (q18 463357440 465114720 466875360 468639360)))))) (n (n (n (n (n (q18 470406720 472177440 473951520 475728960) (q18 477509760 479293920 481081440 482872320)) (n (q18 484666560 486464160 488265120 490069440) (q18 491877120 493688160 495502560 497320320))) (n (n (q18 499141440 500965920 502793760 504624960) (q18 506459520 508297440 510138720 511983360)) (n (q18 513831360 515682720 517537440 519395520) (q18 521256960 523121760 524989920 526861440)))) (n (n (n (q18 528736320 530614560 532496160 534381120) (q18 536269440 538161120 540056160 541954560)) (n (q18 543856320 545761440 547669920 549581760) (q18 551496960 553415520 555337440 557262720))) (n (n (q18 559191360 561123360 563058720 564997440) (q18 566939520 568884960 570833760 572785920)) (n (q18 574741440 576700320 578662560 580628160) (q18 582597120 584569440 586545120 588524160))))) (n (n (n (n (q18 590506560 592492320 594481440 596473920) (q18 598469760 600468960 602471520 604477440)) (n (q18 606486720 608499360 610515360 612534720) (q18 614557440 616583520 618612960 620645760))) (n (n (q18 622681920 624721440 626764320 628810560) (q18 630860160 632913120 634969440 637029120)) (n (q18 639092160 641158560 643228320 645301440) (q18 647377920 649457760 651540960 653627520)))) (n (n (n (q18 655717440 657810720 659907360 662007360) (q18 664110720 666217440 668327520 670440960)) (n (q18 672557760 674677920 676801440 678928320) (q18 681058560 683192160 685329120 687469440))) (n (n (q18 689613120 691760160 693910560 696064320) (q18 698221440 700381920 702545760 704712960)) (n (q18 706883520 709057440 711234720 713415360) (q18 715599360 717786720 719977440 722171520))))))) (n (n (n (n (n (n (q18 724368960 726569760 728773920 730981440) (q18 733192320 735406560 737624160 739845120)) (n (q18 742069440 744297120 746528160 748762560) (q18 751000320 753241440 755485920 757733760))) (n (n (q18 759984960 762239520 764497440 766758720) (q18 769023360 771291360 773562720 775837440)) (n (q18 778115520 780396960 782681760 784969920) (q18 787261440 789556320 791854560 794156160)))) (n (n (n (q18 796461120 798769440 801081120 803396160) (q18 805714560 808036320 810361440 812689920)) (n (q18 815021760 817356960 819695520 822037440) (q18 824382720 826731360 829083360 831438720))) (n (n (q18 833797440 836159520 838524960 840893760) (q18 843265920 845641440 848020320 850402560)) (n (q18 852788160 855177120 857569440 859965120) (q18 862364160 864766560 867172320 869581440))))) (n (n (n (n (q18 871993920 874409760 876828960 879251520) (q18 881677440 884106720 886539360 888975360)) (n (q18 891414720 893857440 896303520 898752960) (q18 901205760 903661920 906121440 908584320))) (n (n (q18 911050560 913520160 915993120 918469440) (q18 920949120 923432160 925918560 928408320)) (n (q18 930901440 933397920 935897760 938400960) (q18 940907520 943417440 945930720 948447360)))) (n (n (n (q18 950967360 953490720 956017440 958547520) (q18 961080960 963617760 966157920 968701440)) (n (q18 971248320 973798560 976352160 978909120) (q18 981469440 984033120 986600160 989170560))) (n (n (q18 991744320 994321440 996901920 999485760) (q18 1002072960 1004663520 1007257440 1009854720)) (n (q18 1012455360 1015059360 1017666720 1020277440) (q18 1022891520 1025508960 1028129760 1030753920)))))) (n (n (n (n (n (q18 1033381440 1036012320 1038646560 1041284160) (q18 1043925120 1046569440 1049217120 1051868160)) (n (q18 1054522560 1057180320 1059841440 1062505920) (q18 1065173760 1067844960 1070519520 1073197440))) (n (n (q18 1075878720 1078563360 1081251360 1083942720) (q18 1086637440 1089335520 1092036960 1094741760)) (n (q18 1097449920 1100161440 1102876320 1105594560) (q18 1108316160 1111041120 1113769440 1116501120)))) (n (n (n (q18 1119236160 1121974560 1124716320 1127461440) (q18 1130209920 1132961760 1135716960 1138475520)) (n (q18 1141237440 1144002720 1146771360 1149543360) (q18 1152318720 1155097440 1157879520 1160664960))) (n (n (q18 1163453760 1166245920 1169041440 1171840320) (q18 1174642560 1177448160 1180257120 1183069440)) (n (q18 1185885120 1188704160 1191526560 1194352320) (q18 1197181440 1200013920 1202849760 1205688960))))) (n (n (n (n (q18 1208531520 1211377440 1214226720 1217079360) (q18 1219935360 1222794720 1225657440 1228523520)) (n (q18 1231392960 1234265760 1237141920 1240021440) (q18 1242904320 1245790560 1248680160 1251573120))) (n (n (q18 1254469440 1257369120 1260272160 1263178560) (q18 1266088320 1269001440 1271917920 1274837760)) (n (q18 1277760960 1280687520 1283617440 1286550720) (q18 1289487360 1292427360 1295370720 1298317440)))) (n (n (n (q18 1301267520 1304220960 1307177760 1310137920) (q18 1313101440 1316068320 1319038560 1322012160)) (n (q18 1324989120 1327969440 1330953120 1333940160) (q18 1336930560 1339924320 1342921440 1345921920))) (n (n (q18 1348925760 1351932960 1354943520 1357957440) (q18 1360974720 1363995360 1367019360 1370046720)) (n (q18 1373077440 1376111520 1379148960 1382189760) (q18 1385233920 1388281440 1391332320 1394386560)))))))))
theorem rank_eq_114_55 : buildWUTables 114 55 = (baseRank_114_55, tailRank_114_55) := by decide +kernel
private theorem baseStats_114_55 : tailBase 114 55 = (191520, 15336440, 12630100, 1329038200) := by decide +kernel
private theorem plateStats_114_55 : tailPlate 114 55 = (3360, 254660) := by decide +kernel
theorem groupStats_261_114_55 : statsWU 261 114 55 = (688800, 108576440, 50319780, 19719198520) :=
  statsWU_of_cached (by decide) baseStats_114_55 plateStats_114_55 (by decide +kernel)
theorem groupStats_262_114_55 : statsWU 262 114 55 = (692160, 109456760, 50574440, 19949842360) :=
  statsWU_of_cached (by decide) baseStats_114_55 plateStats_114_55 (by decide +kernel)
theorem groupStats_263_114_55 : statsWU 263 114 55 = (695520, 110340440, 50829100, 20182250200) :=
  statsWU_of_cached (by decide) baseStats_114_55 plateStats_114_55 (by decide +kernel)
theorem groupStats_264_114_55 : statsWU 264 114 55 = (698880, 111227480, 51083760, 20416428760) :=
  statsWU_of_cached (by decide) baseStats_114_55 plateStats_114_55 (by decide +kernel)
theorem groupStats_265_114_55 : statsWU 265 114 55 = (702240, 112117880, 51338420, 20652384760) :=
  statsWU_of_cached (by decide) baseStats_114_55 plateStats_114_55 (by decide +kernel)
theorem groupStats_289_114_55 : statsWU 289 114 55 = (782880, 134495480, 57450260, 26866032760) :=
  statsWU_of_cached (by decide) baseStats_114_55 plateStats_114_55 (by decide +kernel)
theorem groupStats_348_114_55 : statsWU 348 114 55 = (981120, 197734040, 72475200, 47096623000) :=
  statsWU_of_cached (by decide) baseStats_114_55 plateStats_114_55 (by decide +kernel)
theorem groupStats_367_114_55 : statsWU 367 114 55 = (1044960, 220588760, 77313740, 55280527960) :=
  statsWU_of_cached (by decide) baseStats_114_55 plateStats_114_55 (by decide +kernel)

def baseRank_114_56 : BTree Nat := (n (n (n (n (n (n (n (n (q18 0 3362 6779 10252) (q18 17082 24020 31067 41463)) (n (q18 52017 62730 76781 91037) (q18 105499 123285 141320 159605))) (n (n (q18 181197 203079 225252 250712) (q18 276500 302617 331998 361742)) (n (q18 391850 425196 458937 493074) (q18 530420 568190 606385 647757)))) (n (n (n (q18 689579 731852 777267 823155) (q18 869517 918983 968942 1019395)) (n (q18 1072911 1126937 1181474 1239030) (q18 1297110 1355715 1417292 1479404))) (n (n (q18 1542052 1607622 1673735 1740392) (q18 1809918 1879992 1950615 2024051)) (n (q18 2098037 2172574 2249866 2327708) (q18 2406103 2487193 2568834 2651028))))) (n (n (n (n (q18 2735859 2821240 2907176 2995689) (q18 3084753 3174372 3266510 3359198)) (n (q18 3452443 3548147 3644402 3741214) (q18 3840427 3940190 4040512 4143175))) (n (n (q18 4246389 4350162 4456218 4562824) (q18 4669991 4779381 4889322 4999824)) (n (q18 5112491 5225708 5339488 5455373) (q18 5571809 5688808 5807854 5927450)))) (n (n (n (q18 6047611 6169759 6292458 6415722) (q18 6540915 6666658 6792968 6921147)) (n (q18 7049877 7179174 7310282 7441940) (q18 7574167 7708145 7842674 7977772))) (n (n (q18 8114563 8251904 8389816 8529361) (q18 8669457 8810124 8952366 9095158)) (n (q18 9238523 9383403 9528834 9674838) (q18 9822299 9970310 10118896 10268879)))))) (n (n (n (n (n (q18 10419413 10570522 10722970 10875968) (q18 11029543 11184397 11339802 11495784)) (n (q18 11652987 11810740 11969072 12128565) (q18 12288609 12449232 12610958 12773234))) (n (n (q18 12936091 13099991 13264442 13429474) (q18 13595491 13762058 13929208 14097283)) (n (q18 14265909 14435118 14605194 14775820) (q18 14947031 15119049 15291618 15464772)))) (n (n (n (q18 15638675 15813128 15988168 16163897) (q18 16340177 16517044 16694542 16872590)) (n (q18 17051227 17230435 17410194 17590542) (q18 17771403 17952815 18134759 18317216))) (n (n (q18 18500168 18683597 18867485 19051815) (q18 19236570 19421733 19607288 19793219)) (n (q18 19979510 20166146 20353112 20540393) (q18 20727975 20915844 21103986 21292388))))) (n (n (n (n (q18 21481037 21669920 21859025 22048340) (q18 22237853 22427553 22617429 22807470)) (n (q18 22997666 23188007 23378483 23569085) (q18 23759804 23950631 24141558 24332577))) (n (n (q18 24523680 24714860 24906110 25097423) (q18 25288793 25480214 25671680 25863186)) (n (q18 26054727 26246298 26437895 26629514) (q18 26821151 27012803 27204467 27396140)))) (n (n (n (q18 27587820 27779505 27971193 28162883) (q18 28354574 28546265 28737956 28929647)) (n (q18 29121338 29313029 29504720 29696411) (q18 29888102 30079793 30271484 30463175))) (n (n (q18 30654866 30846557 31038248 31229939) (q18 31421630 31613321 31805012 31996703)) (n (q18 32188394 32380085 32571776 32763467) (q18 32955158 33146849 33338540 33530231))))))) (n (n (n (n (n (n (q18 33721922 33913613 34105304 34296995) (q18 34488686 34680377 34872068 35063759)) (n (q18 35255450 35447141 35638832 35830523) (q18 36022214 36213905 36405596 36597287))) (n (n (q18 36788978 36980669 37172360 37364051) (q18 37555742 37747433 37939124 38130815)) (n (q18 38322506 38514197 38705888 38897579) (q18 39089270 39280961 39472652 39664343)))) (n (n (n (q18 39856034 40047725 40239416 40431107) (q18 40622798 40814489 41006180 41197871)) (n (q18 41389562 41581253 41772944 41964635) (q18 42156326 42348017 42539708 42731399))) (n (n (q18 42923090 43114781 43306472 43498163) (q18 43689854 43881545 44073236 44264927)) (n (q18 44456618 44648309 44840000 45031691) (q18 45223382 45415073 45606764 45798455))))) (n (n (n (n (q18 45990146 46181837 46373528 46565219) (q18 46756910 46948601 47140292 47331983)) (n (q18 47523674 47715365 47907056 48098747) (q18 48290438 48482129 48673820 48865511))) (n (n (q18 49057202 49248893 49440584 49632275) (q18 49823966 50015657 50207348 50399039)) (n (q18 50590730 50782421 50974112 51165803) (q18 51357494 51549185 51740876 51932567)))) (n (n (n (q18 52124258 52315949 52507640 52699331) (q18 52891022 53082713 53274404 53466095)) (n (q18 53657786 53849477 54041168 54232859) (q18 54424550 54616241 54807932 54999623))) (n (n (q18 55191314 55383005 55574696 55766387) (q18 55958078 56149769 56341460 56533151)) (n (q18 56724842 56916533 57108224 57299915) (q18 57491606 57683297 57874988 58066679)))))) (n (n (n (n (n (q18 58258370 58450061 58641752 58833443) (q18 59025134 59216825 59408516 59600207)) (n (q18 59791898 59983589 60175280 60366971) (q18 60558662 60750353 60942044 61133735))) (n (n (q18 61325426 61517117 61708808 61900499) (q18 62092190 62283881 62475572 62667263)) (n (q18 62858954 63050645 63242336 63434027) (q18 63625718 63817409 64009100 64200791)))) (n (n (n (q18 64392482 64584173 64775864 64967555) (q18 65159246 65350937 65542628 65734319)) (n (q18 65926010 66117701 66309392 66501083) (q18 66692774 66884465 67076156 67267847))) (n (n (q18 67459538 67651229 67842920 68034611) (q18 68226302 68417993 68609684 68801375)) (n (q18 68993066 69184757 69376448 69568139) (q18 69759830 69951521 70143212 70334903))))) (n (n (n (n (q18 70526594 70718285 70909976 71101667) (q18 71293358 71485049 71676740 71868431)) (n (q18 72060122 72251813 72443504 72635195) (q18 72826886 73018577 73210268 73401959))) (n (n (q18 73593650 73785341 73977032 74168723) (q18 74360414 74552105 74743796 74935487)) (n (q18 75127178 75318869 75510560 75702251) (q18 75893942 76085633 76277324 76469015)))) (n (n (n (q18 76660706 76852397 77044088 77235779) (q18 77427470 77619161 77810852 78002543)) (n (q18 78194234 78385925 78577616 78769307) (q18 78960998 79152689 79344380 79536071))) (n (n (q18 79727762 79919453 80111144 80302835) (q18 80494526 80686217 80877908 81069599)) (n (q18 81261290 81452981 81644672 81836363) (q18 82028054 82219745 82411436 82603127)))))))) (n (n (n (n (n (n (n (q18 82794818 82986509 83178200 83369891) (q18 83561582 83753273 83944964 84136655)) (n (q18 84328346 84520037 84711728 84903419) (q18 85095110 85286801 85478492 85670183))) (n (n (q18 85861874 86053565 86245256 86436947) (q18 86628638 86820329 87012020 87203711)) (n (q18 87395402 87587093 87778784 87970475) (q18 88162166 88353857 88545548 88737239)))) (n (n (n (q18 88928930 89120621 89312312 89504003) (q18 89695694 89887385 90079076 90270767)) (n (q18 90462458 90654149 90845840 91037531) (q18 91229222 91420913 91612604 91804295))) (n (n (q18 91995986 92187677 92379368 92571059) (q18 92762750 92954441 93146132 93337823)) (n (q18 93529514 93721205 93912896 94104587) (q18 94296278 94487969 94679660 94871351))))) (n (n (n (n (q18 95063042 95254733 95446424 95638115) (q18 95829806 96021497 96213188 96404879)) (n (q18 96596570 96788261 96979952 97171643) (q18 97363334 97555025 97746716 97938407))) (n (n (q18 98130098 98321789 98513480 98705171) (q18 98896862 99088553 99280244 99471935)) (n (q18 99663626 99855317 100047008 100238699) (q18 100430390 100622081 100813772 101005463)))) (n (n (n (q18 101197154 101388845 101580536 101772227) (q18 101963918 102155609 102347300 102538991)) (n (q18 102730682 102922373 103114064 103305755) (q18 103497446 103689137 103880828 104072519))) (n (n (q18 104264210 104455901 104647592 104839283) (q18 105030974 105222665 105414356 105606047)) (n (q18 105797738 105989429 106181120 106372811) (q18 106564502 106756193 106947884 107139575)))))) (n (n (n (n (n (q18 107331266 107522957 107714648 107906339) (q18 108098030 108289721 108481412 108673103)) (n (q18 108864794 109056485 109248176 109439867) (q18 109631558 109823249 110014940 110206631))) (n (n (q18 110398322 110590013 110781704 110973395) (q18 111165086 111356777 111548468 111740159)) (n (q18 111931850 112123541 112315232 112506923) (q18 112698614 112890305 113081996 113273687)))) (n (n (n (q18 113465378 113657069 113848760 114040451) (q18 114232142 114423833 114615524 114807215)) (n (q18 114998906 115190597 115382288 115573979) (q18 115765670 115957361 116149052 116340743))) (n (n (q18 116532434 116724125 116915816 117107507) (q18 117299198 117490889 117682580 117874271)) (n (q18 118065962 118257653 118449344 118641035) (q18 118832726 119024417 119216108 119407799))))) (n (n (n (n (q18 119599490 119791181 119982872 120174563) (q18 120366254 120557945 120749636 120941327)) (n (q18 121133018 121324709 121516400 121708091) (q18 121899782 122091473 122283164 122474855))) (n (n (q18 122666546 122858237 123049928 123241619) (q18 123433310 123625001 123816692 124008383)) (n (q18 124200074 124391765 124583456 124775147) (q18 124966838 125158529 125350220 125541911)))) (n (n (n (q18 125733602 125925293 126116984 126308675) (q18 126500366 126692057 126883748 127075439)) (n (q18 127267130 127458821 127650512 127842203) (q18 128033894 128225585 128417276 128608967))) (n (n (q18 128800658 128992349 129184040 129375731) (q18 129567422 129759113 129950804 130142495)) (n (q18 130334186 130525877 130717568 130909259) (q18 131100950 131292641 131484332 131676023))))))) (n (n (n (n (n (n (q18 131867714 132059405 132251096 132442787) (q18 132634478 132826169 133017860 133209551)) (n (q18 133401242 133592933 133784624 133976315) (q18 134168006 134359697 134551388 134743079))) (n (n (q18 134934770 135126461 135318152 135509843) (q18 135701534 135893225 136084916 136276607)) (n (q18 136468298 136659989 136851680 137043371) (q18 137235062 137426753 137618444 137810135)))) (n (n (n (q18 138001826 138193517 138385208 138576899) (q18 138768590 138960281 139151972 139343663)) (n (q18 139535354 139727045 139918736 140110427) (q18 140302118 140493809 140685500 140877191))) (n (n (q18 141068882 141260573 141452264 141643955) (q18 141835646 142027337 142219028 142410719)) (n (q18 142602410 142794101 142985792 143177483) (q18 143369174 143560865 143752556 143944247))))) (n (n (n (n (q18 144135938 144327629 144519320 144711011) (q18 144902702 145094393 145286084 145477775)) (n (q18 145669466 145861157 146052848 146244539) (q18 146436230 146627921 146819612 147011303))) (n (n (q18 147202994 147394685 147586376 147778067) (q18 147969758 148161449 148353140 148544831)) (n (q18 148736522 148928213 149119904 149311595) (q18 149503286 149694977 149886668 150078359)))) (n (n (n (q18 150270050 150461741 150653432 150845123) (q18 151036814 151228505 151420196 151611887)) (n (q18 151803578 151995269 152186960 152378651) (q18 152570342 152762033 152953724 153145415))) (n (n (q18 153337106 153528797 153720488 153912179) (q18 154103870 154295561 154487252 154678943)) (n (q18 154870634 155062325 155254016 155445707) (q18 155637398 155829089 156020780 156212471)))))) (n (n (n (n (n (q18 156404162 156595853 156787544 156979235) (q18 157170926 157362617 157554308 157745999)) (n (q18 157937690 158129381 158321072 158512763) (q18 158704454 158896145 159087836 159279527))) (n (n (q18 159471218 159662909 159854600 160046291) (q18 160237982 160429673 160621364 160813055)) (n (q18 161004746 161196437 161388128 161579819) (q18 161771510 161963201 162154892 162346583)))) (n (n (n (q18 162538274 162729965 162921656 163113347) (q18 163305038 163496729 163688420 163880111)) (n (q18 164071802 164263493 164455184 164646875) (q18 164838566 165030257 165221948 165413639))) (n (n (q18 165605330 165797021 165988712 166180403) (q18 166372094 166563785 166755476 166947167)) (n (q18 167138858 167330549 167522240 167713931) (q18 167905622 168097313 168289004 168480695))))) (n (n (n (n (q18 168672386 168864077 169055768 169247459) (q18 169439150 169630841 169822532 170014223)) (n (q18 170205914 170397605 170589296 170780987) (q18 170972678 171164369 171356060 171547751))) (n (n (q18 171739442 171931133 172122824 172314515) (q18 172506206 172697897 172889588 173081279)) (n (q18 173272970 173464661 173656352 173848043) (q18 174039734 174231425 174423116 174614807)))) (n (n (n (q18 174806498 174998189 175189880 175381571) (q18 175573262 175764953 175956644 176148335)) (n (q18 176340026 176531717 176723408 176915099) (q18 177106790 177298481 177490172 177681863))) (n (n (q18 177873554 178065245 178256936 178448627) (q18 178640318 178832009 179023700 179215391)) (n (q18 179407082 179598773 179790464 179982155) (q18 180173846 180365537 180557228 180748919)))))))))
def tailRank_114_56 : BTree Nat := (n (n (n (n (n (n (n (n (q18 0 1 4 10) (q18 21 39 66 105)) (n (q18 159 231 325 445) (q18 595 780 1005 1275))) (n (n (q18 1596 1974 2415 2926) (q18 3514 4186 4950 5814)) (n (q18 6786 7875 9090 10440) (q18 11935 13585 15400 17391)))) (n (n (n (q18 19569 21945 24531 27339) (q18 30381 33670 37219 41041)) (n (q18 45150 49560 54285 59340) (q18 64740 70500 76636 83164))) (n (n (q18 90100 97461 105264 113526) (q18 122265 131499 141246 151525)) (n (q18 162355 173755 185744 198342) (q18 211567 225440 239979 255204))))) (n (n (n (n (q18 271134 287789 305187 323349) (q18 342293 362039 382606 404014)) (n (q18 426281 449428 473473 498436) (q18 524336 551193 579025 607853))) (n (n (q18 637695 668571 700500 733502) (q18 767595 802800 839135 876620)) (n (q18 915274 955117 996167 1038445) (q18 1081969 1126759 1172834 1220214)))) (n (n (n (q18 1268917 1318964 1370373 1423164) (q18 1477356 1532969 1590021 1648533)) (n (q18 1708523 1770011 1833016 1897558) (q18 1963655 2031328 2100595 2171476))) (n (n (q18 2243990 2318157 2393995 2471525) (q18 2550765 2631735 2714454 2798942)) (n (q18 2885217 2973300 3063209 3154964) (q18 3248584 3344089 3441497 3540829)))))) (n (n (n (n (n (q18 3642103 3745339 3850556 3957774) (q18 4067011 4178288 4291623 4407036)) (n (q18 4524546 4644173 4765935 4889853) (q18 5015945 5144231 5274730 5407462))) (n (n (q18 5542445 5679700 5819245 5961100) (q18 6105284 6251817 6400717 6552005)) (n (q18 6705699 6861819 7020384 7181414) (q18 7344927 7510944 7679483 7850564)))) (n (n (n (q18 8024206 8200429 8379251 8560693) (q18 8744773 8931511 9120926 9313038)) (n (q18 9507865 9705428 9905745 10108836) (q18 10314720 10523416 10734943 10949320))) (n (n (q18 11166565 11386696 11609731 11835687) (q18 12064581 12296430 12531250 12769057)) (n (q18 13009867 13253695 13500556 13750465) (q18 14003436 14259483 14518620 14780860))))) (n (n (n (n (q18 15046216 15314701 15586327 15861106) (q18 16139050 16420170 16704477 16991982)) (n (q18 17282695 17576626 17873785 18174181) (q18 18477823 18784720 19094880 19408311))) (n (n (q18 19725021 20045017 20368306 20694895) (q18 21024790 21357997 21694522 22034370)) (n (q18 22377546 22724055 23073901 23427088) (q18 23783620 24143500 24506731 24873316)))) (n (n (n (q18 25243257 25616556 25993215 26373235) (q18 26756617 27143362 27533470 27926941)) (n (q18 28323775 28723972 29127532 29534455) (q18 29944741 30358390 30775402 31195777))) (n (n (q18 31619515 32046616 32477080 32910907) (q18 33348097 33788650 34232566 34679845)) (n (q18 35130487 35584492 36041860 36502591) (q18 36966685 37434142 37904962 38379145))))))) (n (n (n (n (n (n (q18 38856691 39337600 39821872 40309507) (q18 40800505 41294866 41792590 42293677)) (n (q18 42798127 43305940 43817116 44331655) (q18 44849557 45370822 45895450 46423441))) (n (n (q18 46954795 47489512 48027592 48569035) (q18 49113841 49662010 50213542 50768437)) (n (q18 51326695 51888316 52453300 53021647) (q18 53593357 54168430 54746866 55328665)))) (n (n (n (q18 55913827 56502352 57094240 57689491) (q18 58288105 58890082 59495422 60104125)) (n (q18 60716191 61331620 61950412 62572567) (q18 63198085 63826966 64459210 65094817))) (n (n (q18 65733787 66376120 67021816 67670875) (q18 68323297 68979082 69638230 70300741)) (n (q18 70966615 71635852 72308452 72984415) (q18 73663741 74346430 75032482 75721897))))) (n (n (n (n (q18 76414675 77110816 77810320 78513187) (q18 79219417 79929010 80641966 81358285)) (n (q18 82077967 82801012 83527420 84257191) (q18 84990325 85726822 86466682 87209905))) (n (n (q18 87956491 88706440 89459752 90216427) (q18 90976465 91739866 92506630 93276757)) (n (q18 94050247 94827100 95607316 96390895) (q18 97177837 97968142 98761810 99558841)))) (n (n (n (q18 100359235 101162992 101970112 102780595) (q18 103594441 104411650 105232222 106056157)) (n (q18 106883455 107714116 108548140 109385527) (q18 110226277 111070390 111917866 112768705))) (n (n (q18 113622907 114480472 115341400 116205691) (q18 117073345 117944362 118818742 119696485)) (n (q18 120577591 121462060 122349892 123241087) (q18 124135645 125033566 125934850 126839497)))))) (n (n (n (n (n (q18 127747507 128658880 129573616 130491715) (q18 131413177 132338002 133266190 134197741)) (n (q18 135132655 136070932 137012572 137957575) (q18 138905941 139857670 140812762 141771217))) (n (n (q18 142733035 143698216 144666760 145638667) (q18 146613937 147592570 148574566 149559925)) (n (q18 150548647 151540732 152536180 153534991) (q18 154537165 155542702 156551602 157563865)))) (n (n (n (q18 158579491 159598480 160620832 161646547) (q18 162675625 163708066 164743870 165783037)) (n (q18 166825567 167871460 168920716 169973335) (q18 171029317 172088662 173151370 174217441))) (n (n (q18 175286875 176359672 177435832 178515355) (q18 179598241 180684490 181774102 182867077)) (n (q18 183963415 185063116 186166180 187272607) (q18 188382397 189495550 190612066 191731945))))) (n (n (n (n (q18 192855187 193981792 195111760 196245091) (q18 197381785 198521842 199665262 200812045)) (n (q18 201962191 203115700 204272572 205432807) (q18 206596405 207763366 208933690 210107377))) (n (n (q18 211284427 212464840 213648616 214835755) (q18 216026257 217220122 218417350 219617941)) (n (q18 220821895 222029212 223239892 224453935) (q18 225671341 226892110 228116242 229343737)))) (n (n (n (q18 230574595 231808816 233046400 234287347) (q18 235531657 236779330 238030366 239284765)) (n (q18 240542527 241803652 243068140 244335991) (q18 245607205 246881782 248159722 249441025))) (n (n (q18 250725691 252013720 253305112 254599867) (q18 255897985 257199466 258504310 259812517)) (n (q18 261124087 262439020 263757316 265078975) (q18 266403997 267732382 269064130 270399241)))))))) (n (n (n (n (n (n (n (q18 271737715 273079552 274424752 275773315) (q18 277125241 278480530 279839182 281201197)) (n (q18 282566575 283935316 285307420 286682887) (q18 288061717 289443910 290829466 292218385))) (n (n (q18 293610667 295006312 296405320 297807691) (q18 299213425 300622522 302034982 303450805)) (n (q18 304869991 306292540 307718452 309147727) (q18 310580365 312016366 313455730 314898457)))) (n (n (n (q18 316344547 317794000 319246816 320702995) (q18 322162537 323625442 325091710 326561341)) (n (q18 328034335 329510692 330990412 332473495) (q18 333959941 335449750 336942922 338439457))) (n (n (q18 339939355 341442616 342949240 344459227) (q18 345972577 347489290 349009366 350532805)) (n (q18 352059607 353589772 355123300 356660191) (q18 358200445 359744062 361291042 362841385))))) (n (n (n (n (q18 364395091 365952160 367512592 369076387) (q18 370643545 372214066 373787950 375365197)) (n (q18 376945807 378529780 380117116 381707815) (q18 383301877 384899302 386500090 388104241))) (n (n (q18 389711755 391322632 392936872 394554475) (q18 396175441 397799770 399427462 401058517)) (n (q18 402692935 404330716 405971860 407616367) (q18 409264237 410915470 412570066 414228025)))) (n (n (n (q18 415889347 417554032 419222080 420893491) (q18 422568265 424246402 425927902 427612765)) (n (q18 429300991 430992580 432687532 434385847) (q18 436087525 437792566 439500970 441212737))) (n (n (q18 442927867 444646360 446368216 448093435) (q18 449822017 451553962 453289270 455027941)) (n (q18 456769975 458515372 460264132 462016255) (q18 463771741 465530590 467292802 469058377)))))) (n (n (n (n (n (q18 470827315 472599616 474375280 476154307) (q18 477936697 479722450 481511566 483304045)) (n (q18 485099887 486899092 488701660 490507591) (q18 492316885 494129542 495945562 497764945))) (n (n (q18 499587691 501413800 503243272 505076107) (q18 506912305 508751866 510594790 512441077)) (n (q18 514290727 516143740 518000116 519859855) (q18 521722957 523589422 525459250 527332441)))) (n (n (n (q18 529208995 531088912 532972192 534858835) (q18 536748841 538642210 540538942 542439037)) (n (q18 544342495 546249316 548159500 550073047) (q18 551989957 553910230 555833866 557760865))) (n (n (q18 559691227 561624952 563562040 565502491) (q18 567446305 569393482 571344022 573297925)) (n (q18 575255191 577215820 579179812 581147167) (q18 583117885 585091966 587069410 589050217))))) (n (n (n (n (q18 591034387 593021920 595012816 597007075) (q18 599004697 601005682 603010030 605017741)) (n (q18 607028815 609043252 611061052 613082215) (q18 615106741 617134630 619165882 621200497))) (n (n (q18 623238475 625279816 627324520 629372587) (q18 631424017 633478810 635536966 637598485)) (n (q18 639663367 641731612 643803220 645878191) (q18 647956525 650038222 652123282 654211705)))) (n (n (n (q18 656303491 658398640 660497152 662599027) (q18 664704265 666812866 668924830 671040157)) (n (q18 673158847 675280900 677406316 679535095) (q18 681667237 683802742 685941610 688083841))) (n (n (q18 690229435 692378392 694530712 696686395) (q18 698845441 701007850 703173622 705342757)) (n (q18 707515255 709691116 711870340 714052927) (q18 716238877 718428190 720620866 722816905))))))) (n (n (n (n (n (n (q18 725016307 727219072 729425200 731634691) (q18 733847545 736063762 738283342 740506285)) (n (q18 742732591 744962260 747195292 749431687) (q18 751671445 753914566 756161050 758410897))) (n (n (q18 760664107 762920680 765180616 767443915) (q18 769710577 771980602 774253990 776530741)) (n (q18 778810855 781094332 783381172 785671375) (q18 787964941 790261870 792562162 794865817)))) (n (n (n (q18 797172835 799483216 801796960 804114067) (q18 806434537 808758370 811085566 813416125)) (n (q18 815750047 818087332 820427980 822771991) (q18 825119365 827470102 829824202 832181665))) (n (n (q18 834542491 836906680 839274232 841645147) (q18 844019425 846397066 848778070 851162437)) (n (q18 853550167 855941260 858335716 860733535) (q18 863134717 865539262 867947170 870358441))))) (n (n (n (n (q18 872773075 875191072 877612432 880037155) (q18 882465241 884896690 887331502 889769677)) (n (q18 892211215 894656116 897104380 899556007) (q18 902010997 904469350 906931066 909396145))) (n (n (q18 911864587 914336392 916811560 919290091) (q18 921771985 924257242 926745862 929237845)) (n (q18 931733191 934231900 936733972 939239407) (q18 941748205 944260366 946775890 949294777)))) (n (n (n (q18 951817027 954342640 956871616 959403955) (q18 961939657 964478722 967021150 969566941)) (n (q18 972116095 974668612 977224492 979783735) (q18 982346341 984912310 987481642 990054337))) (n (n (q18 992630395 995209816 997792600 1000378747) (q18 1002968257 1005561130 1008157366 1010756965)) (n (q18 1013359927 1015966252 1018575940 1021188991) (q18 1023805405 1026425182 1029048322 1031674825)))))) (n (n (n (n (n (q18 1034304691 1036937920 1039574512 1042214467) (q18 1044857785 1047504466 1050154510 1052807917)) (n (q18 1055464687 1058124820 1060788316 1063455175) (q18 1066125397 1068798982 1071475930 1074156241))) (n (n (q18 1076839915 1079526952 1082217352 1084911115) (q18 1087608241 1090308730 1093012582 1095719797)) (n (q18 1098430375 1101144316 1103861620 1106582287) (q18 1109306317 1112033710 1114764466 1117498585)))) (n (n (n (q18 1120236067 1122976912 1125721120 1128468691) (q18 1131219625 1133973922 1136731582 1139492605)) (n (q18 1142256991 1145024740 1147795852 1150570327) (q18 1153348165 1156129366 1158913930 1161701857))) (n (n (q18 1164493147 1167287800 1170085816 1172887195) (q18 1175691937 1178500042 1181311510 1184126341)) (n (q18 1186944535 1189766092 1192591012 1195419295) (q18 1198250941 1201085950 1203924322 1206766057))))) (n (n (n (n (q18 1209611155 1212459616 1215311440 1218166627) (q18 1221025177 1223887090 1226752366 1229621005)) (n (q18 1232493007 1235368372 1238247100 1241129191) (q18 1244014645 1246903462 1249795642 1252691185))) (n (n (q18 1255590091 1258492360 1261397992 1264306987) (q18 1267219345 1270135066 1273054150 1275976597)) (n (q18 1278902407 1281831580 1284764116 1287700015) (q18 1290639277 1293581902 1296527890 1299477241)))) (n (n (n (q18 1302429955 1305386032 1308345472 1311308275) (q18 1314274441 1317243970 1320216862 1323193117)) (n (q18 1326172735 1329155716 1332142060 1335131767) (q18 1338124837 1341121270 1344121066 1347124225))) (n (n (q18 1350130747 1353140632 1356153880 1359170491) (q18 1362190465 1365213802 1368240502 1371270565)) (n (q18 1374303991 1377340780 1380380932 1383424447) (q18 1386471325 1389521566 1392575170 1395632137)))))))))
theorem rank_eq_114_56 : buildWUTables 114 56 = (baseRank_114_56, tailRank_114_56) := by decide +kernel
private theorem baseStats_114_56 : tailBase 114 56 = (191691, 15350974, 12649421, 1330319846) := by decide +kernel
private theorem plateStats_114_56 : tailPlate 114 56 = (3363, 254999) := by decide +kernel
theorem groupStats_261_114_56 : statsWU 261 114 56 = (689415, 108674224, 50389273, 19736899952) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)
theorem groupStats_262_114_56 : statsWU 262 114 56 = (692778, 109555330, 50644272, 19967749724) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)
theorem groupStats_263_114_56 : statsWU 263 114 56 = (696141, 110439799, 50899271, 20200365071) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)
theorem groupStats_264_114_56 : statsWU 264 114 56 = (699504, 111327631, 51154270, 20434752719) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)
theorem groupStats_266_114_56 : statsWU 266 114 56 = (706230, 113113384, 51664268, 20908871822) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)
theorem groupStats_267_114_56 : statsWU 267 114 56 = (709593, 114011305, 51919267, 21148616729) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)
theorem groupStats_289_114_56 : statsWU 289 114 56 = (783579, 134616406, 57529245, 26890115294) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)
theorem groupStats_290_114_56 : statsWU 290 114 56 = (786942, 135591676, 57784244, 27172943594) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)
theorem groupStats_311_114_56 : statsWU 311 114 56 = (857565, 156849199, 63139223, 33574047527) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)
theorem groupStats_347_114_56 : statsWU 347 114 56 = (978633, 196741105, 72319187, 46731495809) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)
theorem groupStats_348_114_56 : statsWU 348 114 56 = (981996, 197911429, 72574186, 47138768561) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)
theorem groupStats_349_114_56 : statsWU 349 114 56 = (985359, 199085116, 72829185, 47548385324) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)
theorem groupStats_350_114_56 : statsWU 350 114 56 = (988722, 200262166, 73084184, 47960352824) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)

def baseRank_115_56 : BTree Nat := (n (n (n (n (n (n (n (n (q18 0 3419 6893 10424) (q18 17368 24421 31584 42152)) (n (q18 52880 63768 78050 92540) (q18 107237 125314 143644 162225))) (n (n (q18 184169 206408 228939 254813) (q18 281021 307559 337417 367645)) (n (q18 398238 432125 466415 501102) (q18 539054 577439 616250 658294)))) (n (n (n (q18 700798 743754 789908 836546) (q18 883659 933932 984710 1035983)) (n (q18 1090375 1145290 1200717 1259219) (q18 1318259 1377825 1440419 1503563))) (n (n (q18 1567244 1633903 1701121 1768884) (q18 1839572 1910825 1982628 2057300)) (n (q18 2132540 2208332 2286935 2366107) (q18 2445833 2528310 2611358 2694959))))) (n (n (n (n (q18 2781253 2868117 2955536 3045587) (q18 3136210 3227387 3321138 3415460)) (n (q18 3510338 3607729 3705693 3804212) (q18 3905186 4006732 4108835 4213332))) (n (n (q18 4318403 4424030 4531993 4640529) (q18 4749623 4860992 4972936 5085437)) (n (q18 5200155 5315447 5431298 5549305) (q18 5667888 5787029 5908268 6030082)))) (n (n (n (q18 6152456 6276867 6401855 6527402) (q18 6654928 6783030 6911693 7042274)) (n (q18 7173433 7305152 7438731 7572887) (q18 7707605 7844122 7981218 8118875))) (n (n (q18 8258273 8398249 8538788 8681007) (q18 8823806 8967167 9112150 9257712)) (n (q18 9403838 9551525 9699793 9848624) (q18 9998958 10149872 10301351 10454272)))))) (n (n (n (n (n (q18 10607775 10761842 10917293 11073325) (q18 11229923 11387844 11546348 11705417)) (n (q18 11865751 12026667 12188150 12350837) (q18 12514108 12677945 12842928 13008494))) (n (n (q18 13174628 13341847 13509651 13678022) (q18 13847420 14017402 14187953 14359470)) (n (q18 14531573 14704244 14877823 15051987) (q18 15226721 15402302 15578470 15755207)))) (n (n (n (q18 15932733 16110845 16289528 16468939) (q18 16648938 16829507 17010746 17192572)) (n (q18 17374970 17557977 17741573 17925740) (q18 18110458 18295765 18481585 18667956))) (n (n (q18 18854859 19042275 19230186 19418574) (q18 19607421 19796710 19986424 20176546)) (n (q18 20367060 20557950 20749200 20940795) (q18 21132720 21324960 21517501 21710329))))) (n (n (n (n (q18 21903430 22096791 22290399 22484241) (q18 22678305 22872579 23067051 23261710)) (n (q18 23456545 23651545 23846700 24042000) (q18 24237435 24432996 24628674 24824460))) (n (n (q18 25020346 25216324 25412386 25608525) (q18 25804734 26001006 26197335 26393715)) (n (q18 26590140 26786605 26983105 27179635) (q18 27376191 27572769 27769365 27965976)))) (n (n (n (q18 28162599 28359231 28555870 28752514) (q18 28949161 29145810 29342460 29539110)) (n (q18 29735760 29932410 30129060 30325710) (q18 30522360 30719010 30915660 31112310))) (n (n (q18 31308960 31505610 31702260 31898910) (q18 32095560 32292210 32488860 32685510)) (n (q18 32882160 33078810 33275460 33472110) (q18 33668760 33865410 34062060 34258710))))))) (n (n (n (n (n (n (q18 34455360 34652010 34848660 35045310) (q18 35241960 35438610 35635260 35831910)) (n (q18 36028560 36225210 36421860 36618510) (q18 36815160 37011810 37208460 37405110))) (n (n (q18 37601760 37798410 37995060 38191710) (q18 38388360 38585010 38781660 38978310)) (n (q18 39174960 39371610 39568260 39764910) (q18 39961560 40158210 40354860 40551510)))) (n (n (n (q18 40748160 40944810 41141460 41338110) (q18 41534760 41731410 41928060 42124710)) (n (q18 42321360 42518010 42714660 42911310) (q18 43107960 43304610 43501260 43697910))) (n (n (q18 43894560 44091210 44287860 44484510) (q18 44681160 44877810 45074460 45271110)) (n (q18 45467760 45664410 45861060 46057710) (q18 46254360 46451010 46647660 46844310))))) (n (n (n (n (q18 47040960 47237610 47434260 47630910) (q18 47827560 48024210 48220860 48417510)) (n (q18 48614160 48810810 49007460 49204110) (q18 49400760 49597410 49794060 49990710))) (n (n (q18 50187360 50384010 50580660 50777310) (q18 50973960 51170610 51367260 51563910)) (n (q18 51760560 51957210 52153860 52350510) (q18 52547160 52743810 52940460 53137110)))) (n (n (n (q18 53333760 53530410 53727060 53923710) (q18 54120360 54317010 54513660 54710310)) (n (q18 54906960 55103610 55300260 55496910) (q18 55693560 55890210 56086860 56283510))) (n (n (q18 56480160 56676810 56873460 57070110) (q18 57266760 57463410 57660060 57856710)) (n (q18 58053360 58250010 58446660 58643310) (q18 58839960 59036610 59233260 59429910)))))) (n (n (n (n (n (q18 59626560 59823210 60019860 60216510) (q18 60413160 60609810 60806460 61003110)) (n (q18 61199760 61396410 61593060 61789710) (q18 61986360 62183010 62379660 62576310))) (n (n (q18 62772960 62969610 63166260 63362910) (q18 63559560 63756210 63952860 64149510)) (n (q18 64346160 64542810 64739460 64936110) (q18 65132760 65329410 65526060 65722710)))) (n (n (n (q18 65919360 66116010 66312660 66509310) (q18 66705960 66902610 67099260 67295910)) (n (q18 67492560 67689210 67885860 68082510) (q18 68279160 68475810 68672460 68869110))) (n (n (q18 69065760 69262410 69459060 69655710) (q18 69852360 70049010 70245660 70442310)) (n (q18 70638960 70835610 71032260 71228910) (q18 71425560 71622210 71818860 72015510))))) (n (n (n (n (q18 72212160 72408810 72605460 72802110) (q18 72998760 73195410 73392060 73588710)) (n (q18 73785360 73982010 74178660 74375310) (q18 74571960 74768610 74965260 75161910))) (n (n (q18 75358560 75555210 75751860 75948510) (q18 76145160 76341810 76538460 76735110)) (n (q18 76931760 77128410 77325060 77521710) (q18 77718360 77915010 78111660 78308310)))) (n (n (n (q18 78504960 78701610 78898260 79094910) (q18 79291560 79488210 79684860 79881510)) (n (q18 80078160 80274810 80471460 80668110) (q18 80864760 81061410 81258060 81454710))) (n (n (q18 81651360 81848010 82044660 82241310) (q18 82437960 82634610 82831260 83027910)) (n (q18 83224560 83421210 83617860 83814510) (q18 84011160 84207810 84404460 84601110)))))))) (n (n (n (n (n (n (n (q18 84797760 84994410 85191060 85387710) (q18 85584360 85781010 85977660 86174310)) (n (q18 86370960 86567610 86764260 86960910) (q18 87157560 87354210 87550860 87747510))) (n (n (q18 87944160 88140810 88337460 88534110) (q18 88730760 88927410 89124060 89320710)) (n (q18 89517360 89714010 89910660 90107310) (q18 90303960 90500610 90697260 90893910)))) (n (n (n (q18 91090560 91287210 91483860 91680510) (q18 91877160 92073810 92270460 92467110)) (n (q18 92663760 92860410 93057060 93253710) (q18 93450360 93647010 93843660 94040310))) (n (n (q18 94236960 94433610 94630260 94826910) (q18 95023560 95220210 95416860 95613510)) (n (q18 95810160 96006810 96203460 96400110) (q18 96596760 96793410 96990060 97186710))))) (n (n (n (n (q18 97383360 97580010 97776660 97973310) (q18 98169960 98366610 98563260 98759910)) (n (q18 98956560 99153210 99349860 99546510) (q18 99743160 99939810 100136460 100333110))) (n (n (q18 100529760 100726410 100923060 101119710) (q18 101316360 101513010 101709660 101906310)) (n (q18 102102960 102299610 102496260 102692910) (q18 102889560 103086210 103282860 103479510)))) (n (n (n (q18 103676160 103872810 104069460 104266110) (q18 104462760 104659410 104856060 105052710)) (n (q18 105249360 105446010 105642660 105839310) (q18 106035960 106232610 106429260 106625910))) (n (n (q18 106822560 107019210 107215860 107412510) (q18 107609160 107805810 108002460 108199110)) (n (q18 108395760 108592410 108789060 108985710) (q18 109182360 109379010 109575660 109772310)))))) (n (n (n (n (n (q18 109968960 110165610 110362260 110558910) (q18 110755560 110952210 111148860 111345510)) (n (q18 111542160 111738810 111935460 112132110) (q18 112328760 112525410 112722060 112918710))) (n (n (q18 113115360 113312010 113508660 113705310) (q18 113901960 114098610 114295260 114491910)) (n (q18 114688560 114885210 115081860 115278510) (q18 115475160 115671810 115868460 116065110)))) (n (n (n (q18 116261760 116458410 116655060 116851710) (q18 117048360 117245010 117441660 117638310)) (n (q18 117834960 118031610 118228260 118424910) (q18 118621560 118818210 119014860 119211510))) (n (n (q18 119408160 119604810 119801460 119998110) (q18 120194760 120391410 120588060 120784710)) (n (q18 120981360 121178010 121374660 121571310) (q18 121767960 121964610 122161260 122357910))))) (n (n (n (n (q18 122554560 122751210 122947860 123144510) (q18 123341160 123537810 123734460 123931110)) (n (q18 124127760 124324410 124521060 124717710) (q18 124914360 125111010 125307660 125504310))) (n (n (q18 125700960 125897610 126094260 126290910) (q18 126487560 126684210 126880860 127077510)) (n (q18 127274160 127470810 127667460 127864110) (q18 128060760 128257410 128454060 128650710)))) (n (n (n (q18 128847360 129044010 129240660 129437310) (q18 129633960 129830610 130027260 130223910)) (n (q18 130420560 130617210 130813860 131010510) (q18 131207160 131403810 131600460 131797110))) (n (n (q18 131993760 132190410 132387060 132583710) (q18 132780360 132977010 133173660 133370310)) (n (q18 133566960 133763610 133960260 134156910) (q18 134353560 134550210 134746860 134943510))))))) (n (n (n (n (n (n (q18 135140160 135336810 135533460 135730110) (q18 135926760 136123410 136320060 136516710)) (n (q18 136713360 136910010 137106660 137303310) (q18 137499960 137696610 137893260 138089910))) (n (n (q18 138286560 138483210 138679860 138876510) (q18 139073160 139269810 139466460 139663110)) (n (q18 139859760 140056410 140253060 140449710) (q18 140646360 140843010 141039660 141236310)))) (n (n (n (q18 141432960 141629610 141826260 142022910) (q18 142219560 142416210 142612860 142809510)) (n (q18 143006160 143202810 143399460 143596110) (q18 143792760 143989410 144186060 144382710))) (n (n (q18 144579360 144776010 144972660 145169310) (q18 145365960 145562610 145759260 145955910)) (n (q18 146152560 146349210 146545860 146742510) (q18 146939160 147135810 147332460 147529110))))) (n (n (n (n (q18 147725760 147922410 148119060 148315710) (q18 148512360 148709010 148905660 149102310)) (n (q18 149298960 149495610 149692260 149888910) (q18 150085560 150282210 150478860 150675510))) (n (n (q18 150872160 151068810 151265460 151462110) (q18 151658760 151855410 152052060 152248710)) (n (q18 152445360 152642010 152838660 153035310) (q18 153231960 153428610 153625260 153821910)))) (n (n (n (q18 154018560 154215210 154411860 154608510) (q18 154805160 155001810 155198460 155395110)) (n (q18 155591760 155788410 155985060 156181710) (q18 156378360 156575010 156771660 156968310))) (n (n (q18 157164960 157361610 157558260 157754910) (q18 157951560 158148210 158344860 158541510)) (n (q18 158738160 158934810 159131460 159328110) (q18 159524760 159721410 159918060 160114710)))))) (n (n (n (n (n (q18 160311360 160508010 160704660 160901310) (q18 161097960 161294610 161491260 161687910)) (n (q18 161884560 162081210 162277860 162474510) (q18 162671160 162867810 163064460 163261110))) (n (n (q18 163457760 163654410 163851060 164047710) (q18 164244360 164441010 164637660 164834310)) (n (q18 165030960 165227610 165424260 165620910) (q18 165817560 166014210 166210860 166407510)))) (n (n (n (q18 166604160 166800810 166997460 167194110) (q18 167390760 167587410 167784060 167980710)) (n (q18 168177360 168374010 168570660 168767310) (q18 168963960 169160610 169357260 169553910))) (n (n (q18 169750560 169947210 170143860 170340510) (q18 170537160 170733810 170930460 171127110)) (n (q18 171323760 171520410 171717060 171913710) (q18 172110360 172307010 172503660 172700310))))) (n (n (n (n (q18 172896960 173093610 173290260 173486910) (q18 173683560 173880210 174076860 174273510)) (n (q18 174470160 174666810 174863460 175060110) (q18 175256760 175453410 175650060 175846710))) (n (n (q18 176043360 176240010 176436660 176633310) (q18 176829960 177026610 177223260 177419910)) (n (q18 177616560 177813210 178009860 178206510) (q18 178403160 178599810 178796460 178993110)))) (n (n (n (q18 179189760 179386410 179583060 179779710) (q18 179976360 180173010 180369660 180566310)) (n (q18 180762960 180959610 181156260 181352910) (q18 181549560 181746210 181942860 182139510))) (n (n (q18 182336160 182532810 182729460 182926110) (q18 183122760 183319410 183516060 183712710)) (n (q18 183909360 184106010 184302660 184499310) (q18 184695960 184892610 185089260 185285910)))))))))
def tailRank_115_56 : BTree Nat := (n (n (n (n (n (n (n (n (q18 0 1 4 10) (q18 21 39 66 105)) (n (q18 159 231 325 445) (q18 595 780 1005 1275))) (n (n (q18 1596 1974 2415 2926) (q18 3514 4186 4950 5814)) (n (q18 6786 7875 9090 10440) (q18 11935 13585 15400 17391)))) (n (n (n (q18 19569 21945 24531 27339) (q18 30381 33670 37219 41041)) (n (q18 45150 49560 54285 59340) (q18 64740 70500 76636 83164))) (n (n (q18 90100 97461 105264 113526) (q18 122265 131499 141246 151525)) (n (q18 162355 173755 185744 198342) (q18 211567 225440 239979 255205))))) (n (n (n (n (q18 271136 287793 305194 323360) (q18 342309 362062 382637 404055)) (n (q18 426334 449495 473556 498538) (q18 524459 551340 579199 608057))) (n (n (q18 637932 668845 700814 733860) (q18 768001 803258 839649 877195)) (n (q18 915914 955827 996952 1039310) (q18 1082919 1127800 1173971 1221453)))) (n (n (n (q18 1270264 1320425 1371954 1424872) (q18 1479197 1534950 1592149 1650815)) (n (q18 1710966 1772623 1835804 1900530) (q18 1966819 2034692 2104167 2175265))) (n (n (q18 2248004 2322405 2398486 2476268) (q18 2555769 2637010 2720009 2804787)) (n (q18 2891362 2979755 3069984 3162070) (q18 3256031 3351888 3449659 3549365)))))) (n (n (n (n (n (q18 3651024 3754657 3860282 3967920) (q18 4077589 4189310 4303101 4418983)) (n (q18 4536974 4657095 4779364 4903802) (q18 5030427 5159260 5290319 5423625))) (n (n (q18 5559196 5697053 5837214 5979700) (q18 6124529 6271722 6421297 6573275)) (n (q18 6727674 6884515 7043816 7205598) (q18 7369879 7536680 7706019 7877917)))) (n (n (n (q18 8052392 8229465 8409154 8591480) (q18 8776461 8964118 9154469 9347535)) (n (q18 9543334 9741887 9943212 10147330) (q18 10354259 10564019 10776629 10992108))) (n (n (q18 11210475 11431749 11655948 11883090) (q18 12113193 12346274 12582350 12821438)) (n (q18 13063554 13308714 13556934 13808229) (q18 14062614 14320104 14580713 14844455))))) (n (n (n (n (q18 15111344 15381393 15654615 15931023) (q18 16210629 16493445 16779483 17068754)) (n (q18 17361269 17657039 17956074 18258384) (q18 18563979 18872868 19185060 19500564))) (n (n (q18 19819388 20141540 20467028 20795859) (q18 21128040 21463578 21802479 22144749)) (n (q18 22490394 22839419 23191829 23547629) (q18 23906823 24269415 24635409 25004808)))) (n (n (n (q18 25377615 25753833 26133464 26516510) (q18 26902973 27292854 27686154 28082874)) (n (q18 28483014 28886574 29293554 29703954) (q18 30117774 30535014 30955674 31379754))) (n (n (q18 31807254 32238174 32672514 33110274) (q18 33551454 33996054 34444074 34895514)) (n (q18 35350374 35808654 36270354 36735474) (q18 37204014 37675974 38151354 38630154))))))) (n (n (n (n (n (n (q18 39112374 39598014 40087074 40579554) (q18 41075454 41574774 42077514 42583674)) (n (q18 43093254 43606254 44122674 44642514) (q18 45165774 45692454 46222554 46756074))) (n (n (q18 47293014 47833374 48377154 48924354) (q18 49474974 50029014 50586474 51147354)) (n (q18 51711654 52279374 52850514 53425074) (q18 54003054 54584454 55169274 55757514)))) (n (n (n (q18 56349174 56944254 57542754 58144674) (q18 58750014 59358774 59970954 60586554)) (n (q18 61205574 61828014 62453874 63083154) (q18 63715854 64351974 64991514 65634474))) (n (n (q18 66280854 66930654 67583874 68240514) (q18 68900574 69564054 70230954 70901274)) (n (q18 71575014 72252174 72932754 73616754) (q18 74304174 74995014 75689274 76386954))))) (n (n (n (n (q18 77088054 77792574 78500514 79211874) (q18 79926654 80644854 81366474 82091514)) (n (q18 82819974 83551854 84287154 85025874) (q18 85768014 86513574 87262554 88014954))) (n (n (q18 88770774 89530014 90292674 91058754) (q18 91828254 92601174 93377514 94157274)) (n (q18 94940454 95727054 96517074 97310514) (q18 98107374 98907654 99711354 100518474)))) (n (n (n (q18 101329014 102142974 102960354 103781154) (q18 104605374 105433014 106264074 107098554)) (n (q18 107936454 108777774 109622514 110470674) (q18 111322254 112177254 113035674 113897514))) (n (n (q18 114762774 115631454 116503554 117379074) (q18 118258014 119140374 120026154 120915354)) (n (q18 121807974 122704014 123603474 124506354) (q18 125412654 126322374 127235514 128152074)))))) (n (n (n (n (n (q18 129072054 129995454 130922274 131852514) (q18 132786174 133723254 134663754 135607674)) (n (q18 136555014 137505774 138459954 139417554) (q18 140378574 141343014 142310874 143282154))) (n (n (q18 144256854 145234974 146216514 147201474) (q18 148189854 149181654 150176874 151175514)) (n (q18 152177574 153183054 154191954 155204274) (q18 156220014 157239174 158261754 159287754)))) (n (n (n (q18 160317174 161350014 162386274 163425954) (q18 164469054 165515574 166565514 167618874)) (n (q18 168675654 169735854 170799474 171866514) (q18 172936974 174010854 175088154 176168874))) (n (n (q18 177253014 178340574 179431554 180525954) (q18 181623774 182725014 183829674 184937754)) (n (q18 186049254 187164174 188282514 189404274) (q18 190529454 191658054 192790074 193925514))))) (n (n (n (n (q18 195064374 196206654 197352354 198501474) (q18 199654014 200809974 201969354 203132154)) (n (q18 204298374 205468014 206641074 207817554) (q18 208997454 210180774 211367514 212557674))) (n (n (q18 213751254 214948254 216148674 217352514) (q18 218559774 219770454 220984554 222202074)) (n (q18 223423014 224647374 225875154 227106354) (q18 228340974 229579014 230820474 232065354)))) (n (n (n (q18 233313654 234565374 235820514 237079074) (q18 238341054 239606454 240875274 242147514)) (n (q18 243423174 244702254 245984754 247270674) (q18 248560014 249852774 251148954 252448554))) (n (n (q18 253751574 255058014 256367874 257681154) (q18 258997854 260317974 261641514 262968474)) (n (q18 264298854 265632654 266969874 268310514) (q18 269654574 271002054 272352954 273707274)))))))) (n (n (n (n (n (n (n (q18 275065014 276426174 277790754 279158754) (q18 280530174 281905014 283283274 284664954)) (n (q18 286050054 287438574 288830514 290225874) (q18 291624654 293026854 294432474 295841514))) (n (n (q18 297253974 298669854 300089154 301511874) (q18 302938014 304367574 305800554 307236954)) (n (q18 308676774 310120014 311566674 313016754) (q18 314470254 315927174 317387514 318851274)))) (n (n (n (q18 320318454 321789054 323263074 324740514) (q18 326221374 327705654 329193354 330684474)) (n (q18 332179014 333676974 335178354 336683154) (q18 338191374 339703014 341218074 342736554))) (n (n (q18 344258454 345783774 347312514 348844674) (q18 350380254 351919254 353461674 355007514)) (n (q18 356556774 358109454 359665554 361225074) (q18 362788014 364354374 365924154 367497354))))) (n (n (n (n (q18 369073974 370654014 372237474 373824354) (q18 375414654 377008374 378605514 380206074)) (n (q18 381810054 383417454 385028274 386642514) (q18 388260174 389881254 391505754 393133674))) (n (n (q18 394765014 396399774 398037954 399679554) (q18 401324574 402973014 404624874 406280154)) (n (q18 407938854 409600974 411266514 412935474) (q18 414607854 416283654 417962874 419645514)))) (n (n (n (q18 421331574 423021054 424713954 426410274) (q18 428110014 429813174 431519754 433229754)) (n (q18 434943174 436660014 438380274 440103954) (q18 441831054 443561574 445295514 447032874))) (n (n (q18 448773654 450517854 452265474 454016514) (q18 455770974 457528854 459290154 461054874)) (n (q18 462823014 464594574 466369554 468147954) (q18 469929774 471715014 473503674 475295754)))))) (n (n (n (n (n (q18 477091254 478890174 480692514 482498274) (q18 484307454 486120054 487936074 489755514)) (n (q18 491578374 493404654 495234354 497067474) (q18 498904014 500743974 502587354 504434154))) (n (n (q18 506284374 508138014 509995074 511855554) (q18 513719454 515586774 517457514 519331674)) (n (q18 521209254 523090254 524974674 526862514) (q18 528753774 530648454 532546554 534448074)))) (n (n (n (q18 536353014 538261374 540173154 542088354) (q18 544006974 545929014 547854474 549783354)) (n (q18 551715654 553651374 555590514 557533074) (q18 559479054 561428454 563381274 565337514))) (n (n (q18 567297174 569260254 571226754 573196674) (q18 575170014 577146774 579126954 581110554)) (n (q18 583097574 585088014 587081874 589079154) (q18 591079854 593083974 595091514 597102474))))) (n (n (n (n (q18 599116854 601134654 603155874 605180514) (q18 607208574 609240054 611274954 613313274)) (n (q18 615355014 617400174 619448754 621500754) (q18 623556174 625615014 627677274 629742954))) (n (n (q18 631812054 633884574 635960514 638039874) (q18 640122654 642208854 644298474 646391514)) (n (q18 648487974 650587854 652691154 654797874) (q18 656908014 659021574 661138554 663258954)))) (n (n (n (q18 665382774 667510014 669640674 671774754) (q18 673912254 676053174 678197514 680345274)) (n (q18 682496454 684651054 686809074 688970514) (q18 691135374 693303654 695475354 697650474))) (n (n (q18 699829014 702010974 704196354 706385154) (q18 708577374 710773014 712972074 715174554)) (n (q18 717380454 719589774 721802514 724018674) (q18 726238254 728461254 730687674 732917514))))))) (n (n (n (n (n (n (q18 735150774 737387454 739627554 741871074) (q18 744118014 746368374 748622154 750879354)) (n (q18 753139974 755404014 757671474 759942354) (q18 762216654 764494374 766775514 769060074))) (n (n (q18 771348054 773639454 775934274 778232514) (q18 780534174 782839254 785147754 787459674)) (n (q18 789775014 792093774 794415954 796741554) (q18 799070574 801403014 803738874 806078154)))) (n (n (n (q18 808420854 810766974 813116514 815469474) (q18 817825854 820185654 822548874 824915514)) (n (q18 827285574 829659054 832035954 834416274) (q18 836800014 839187174 841577754 843971754))) (n (n (q18 846369174 848770014 851174274 853581954) (q18 855993054 858407574 860825514 863246874)) (n (q18 865671654 868099854 870531474 872966514) (q18 875404974 877846854 880292154 882740874))))) (n (n (n (n (q18 885193014 887648574 890107554 892569954) (q18 895035774 897505014 899977674 902453754)) (n (q18 904933254 907416174 909902514 912392274) (q18 914885454 917382054 919882074 922385514))) (n (n (q18 924892374 927402654 929916354 932433474) (q18 934954014 937477974 940005354 942536154)) (n (q18 945070374 947608014 950149074 952693554) (q18 955241454 957792774 960347514 962905674)))) (n (n (n (q18 965467254 968032254 970600674 973172514) (q18 975747774 978326454 980908554 983494074)) (n (q18 986083014 988675374 991271154 993870354) (q18 996472974 999079014 1001688474 1004301354))) (n (n (q18 1006917654 1009537374 1012160514 1014787074) (q18 1017417054 1020050454 1022687274 1025327514)) (n (q18 1027971174 1030618254 1033268754 1035922674) (q18 1038580014 1041240774 1043904954 1046572554)))))) (n (n (n (n (n (q18 1049243574 1051918014 1054595874 1057277154) (q18 1059961854 1062649974 1065341514 1068036474)) (n (q18 1070734854 1073436654 1076141874 1078850514) (q18 1081562574 1084278054 1086996954 1089719274))) (n (n (q18 1092445014 1095174174 1097906754 1100642754) (q18 1103382174 1106125014 1108871274 1111620954)) (n (q18 1114374054 1117130574 1119890514 1122653874) (q18 1125420654 1128190854 1130964474 1133741514)))) (n (n (n (q18 1136521974 1139305854 1142093154 1144883874) (q18 1147678014 1150475574 1153276554 1156080954)) (n (q18 1158888774 1161700014 1164514674 1167332754) (q18 1170154254 1172979174 1175807514 1178639274))) (n (n (q18 1181474454 1184313054 1187155074 1190000514) (q18 1192849374 1195701654 1198557354 1201416474)) (n (q18 1204279014 1207144974 1210014354 1212887154) (q18 1215763374 1218643014 1221526074 1224412554))))) (n (n (n (n (q18 1227302454 1230195774 1233092514 1235992674) (q18 1238896254 1241803254 1244713674 1247627514)) (n (q18 1250544774 1253465454 1256389554 1259317074) (q18 1262248014 1265182374 1268120154 1271061354))) (n (n (q18 1274005974 1276954014 1279905474 1282860354) (q18 1285818654 1288780374 1291745514 1294714074)) (n (q18 1297686054 1300661454 1303640274 1306622514) (q18 1309608174 1312597254 1315589754 1318585674)))) (n (n (n (q18 1321585014 1324587774 1327593954 1330603554) (q18 1333616574 1336633014 1339652874 1342676154)) (n (q18 1345702854 1348732974 1351766514 1354803474) (q18 1357843854 1360887654 1363934874 1366985514))) (n (n (q18 1370039574 1373097054 1376157954 1379222274) (q18 1382290014 1385361174 1388435754 1391513754)) (n (q18 1394595174 1397680014 1400768274 1403859954) (q18 1406955054 1410053574 1413155514 1416260874)))))))))
theorem rank_eq_115_56 : buildWUTables 115 56 = (baseRank_115_56, tailRank_115_56) := by decide +kernel
private theorem baseStats_115_56 : tailBase 115 56 = (196650, 15887040, 13087960, 1388915010) := by decide +kernel
private theorem plateStats_115_56 : tailPlate 115 56 = (3420, 261554) := by decide +kernel
theorem groupStats_263_115_56 : statsWU 263 115 56 = (706230, 112197660, 52059506, 20534345190) :=
  statsWU_of_cached (by decide) baseStats_115_56 plateStats_115_56 (by decide +kernel)
theorem groupStats_291_115_56 : statsWU 291 115 56 = (801990, 138771060, 59383018, 27914712030) :=
  statsWU_of_cached (by decide) baseStats_115_56 plateStats_115_56 (by decide +kernel)

def baseRank_115_57 : BTree Nat := (n (n (n (n (n (n (n (n (q18 0 3421 6898 10431) (q18 17381 24440 31608 42186)) (n (q18 52923 63819 78115 92617) (q18 107325 125420 143765 162360))) (n (n (q18 184326 206583 229131 255031) (q18 281260 307818 337706 367958)) (n (q18 398574 432495 466812 501525) (q18 539515 577930 616770 658856)))) (n (n (n (q18 701393 744381 790581 837255) (q18 884403 934726 985543 1036854)) (n (q18 1091300 1146257 1201725 1260285) (q18 1319370 1378980 1441636 1504828))) (n (n (q18 1568556 1635281 1702550 1770363) (q18 1841121 1912428 1984284 2059030)) (n (q18 2134327 2210175 2288855 2368086) (q18 2447868 2530424 2613530 2697188))))) (n (n (n (n (q18 2783561 2870484 2957959 3048091) (q18 3138772 3230006 3323838 3418219)) (n (q18 3513153 3610627 3708649 3807225) (q18 3908282 4009887 4112046 4216628))) (n (n (q18 4321757 4427441 4535489 4644084) (q18 4753234 4864690 4976692 5089250)) (n (q18 5204055 5319406 5435313 5553409) (q18 5672050 5791248 5912576 6034449)))) (n (n (n (q18 6156879 6281381 6406427 6532031) (q18 6659648 6787809 6916528 7047202)) (n (q18 7178419 7310195 7443867 7578082) (q18 7712856 7849468 7986622 8124336))) (n (n (q18 8263829 8403864 8544459 8686775) (q18 8829632 8973050 9118130 9263751)) (n (q18 9409933 9557719 9706045 9854933) (q18 10005366 10156339 10307874 10460896)))))) (n (n (n (n (n (q18 10614457 10768581 10924133 11080224) (q18 11236878 11394902 11553464 11712590)) (n (q18 11873027 12034002 12195541 12358333) (q18 12521662 12685556 12850644 13016269))) (n (n (q18 13182459 13349785 13517647 13686075) (q18 13855580 14025621 14196228 14367854)) (n (q18 14540015 14712743 14886431 15060654) (q18 15235444 15411136 15587362 15764156)))) (n (n (n (q18 15941793 16119964 16298703 16478227) (q18 16658284 16838910 17020262 17202147)) (n (q18 17384601 17567723 17751377 17935601) (q18 18120434 18305799 18491734 18678220))) (n (n (q18 18865238 19052769 19240795 19429298) (q18 19618260 19807664 19997493 20187730)) (n (q18 20378359 20569364 20760729 20952439) (q18 21144479 21336834 21529490 21722433))))) (n (n (n (n (q18 21915649 22109125 22302848 22496805) (q18 22690984 22885373 23079960 23274734)) (n (q18 23469684 23664799 23860069 24055484) (q18 24251034 24446710 24642503 24838404))) (n (n (q18 25034405 25230498 25426675 25622929) (q18 25819253 26015640 26212084 26408579)) (n (q18 26605119 26801699 26998314 27194959) (q18 27391630 27588323 27785034 27981760)))) (n (n (n (q18 28178498 28375245 28571999 28768758) (q18 28965520 29162284 29359049 29555814)) (n (q18 29752579 29949344 30146109 30342874) (q18 30539639 30736404 30933169 31129934))) (n (n (q18 31326699 31523464 31720229 31916994) (q18 32113759 32310524 32507289 32704054)) (n (q18 32900819 33097584 33294349 33491114) (q18 33687879 33884644 34081409 34278174))))))) (n (n (n (n (n (n (q18 34474939 34671704 34868469 35065234) (q18 35261999 35458764 35655529 35852294)) (n (q18 36049059 36245824 36442589 36639354) (q18 36836119 37032884 37229649 37426414))) (n (n (q18 37623179 37819944 38016709 38213474) (q18 38410239 38607004 38803769 39000534)) (n (q18 39197299 39394064 39590829 39787594) (q18 39984359 40181124 40377889 40574654)))) (n (n (n (q18 40771419 40968184 41164949 41361714) (q18 41558479 41755244 41952009 42148774)) (n (q18 42345539 42542304 42739069 42935834) (q18 43132599 43329364 43526129 43722894))) (n (n (q18 43919659 44116424 44313189 44509954) (q18 44706719 44903484 45100249 45297014)) (n (q18 45493779 45690544 45887309 46084074) (q18 46280839 46477604 46674369 46871134))))) (n (n (n (n (q18 47067899 47264664 47461429 47658194) (q18 47854959 48051724 48248489 48445254)) (n (q18 48642019 48838784 49035549 49232314) (q18 49429079 49625844 49822609 50019374))) (n (n (q18 50216139 50412904 50609669 50806434) (q18 51003199 51199964 51396729 51593494)) (n (q18 51790259 51987024 52183789 52380554) (q18 52577319 52774084 52970849 53167614)))) (n (n (n (q18 53364379 53561144 53757909 53954674) (q18 54151439 54348204 54544969 54741734)) (n (q18 54938499 55135264 55332029 55528794) (q18 55725559 55922324 56119089 56315854))) (n (n (q18 56512619 56709384 56906149 57102914) (q18 57299679 57496444 57693209 57889974)) (n (q18 58086739 58283504 58480269 58677034) (q18 58873799 59070564 59267329 59464094)))))) (n (n (n (n (n (q18 59660859 59857624 60054389 60251154) (q18 60447919 60644684 60841449 61038214)) (n (q18 61234979 61431744 61628509 61825274) (q18 62022039 62218804 62415569 62612334))) (n (n (q18 62809099 63005864 63202629 63399394) (q18 63596159 63792924 63989689 64186454)) (n (q18 64383219 64579984 64776749 64973514) (q18 65170279 65367044 65563809 65760574)))) (n (n (n (q18 65957339 66154104 66350869 66547634) (q18 66744399 66941164 67137929 67334694)) (n (q18 67531459 67728224 67924989 68121754) (q18 68318519 68515284 68712049 68908814))) (n (n (q18 69105579 69302344 69499109 69695874) (q18 69892639 70089404 70286169 70482934)) (n (q18 70679699 70876464 71073229 71269994) (q18 71466759 71663524 71860289 72057054))))) (n (n (n (n (q18 72253819 72450584 72647349 72844114) (q18 73040879 73237644 73434409 73631174)) (n (q18 73827939 74024704 74221469 74418234) (q18 74614999 74811764 75008529 75205294))) (n (n (q18 75402059 75598824 75795589 75992354) (q18 76189119 76385884 76582649 76779414)) (n (q18 76976179 77172944 77369709 77566474) (q18 77763239 77960004 78156769 78353534)))) (n (n (n (q18 78550299 78747064 78943829 79140594) (q18 79337359 79534124 79730889 79927654)) (n (q18 80124419 80321184 80517949 80714714) (q18 80911479 81108244 81305009 81501774))) (n (n (q18 81698539 81895304 82092069 82288834) (q18 82485599 82682364 82879129 83075894)) (n (q18 83272659 83469424 83666189 83862954) (q18 84059719 84256484 84453249 84650014)))))))) (n (n (n (n (n (n (n (q18 84846779 85043544 85240309 85437074) (q18 85633839 85830604 86027369 86224134)) (n (q18 86420899 86617664 86814429 87011194) (q18 87207959 87404724 87601489 87798254))) (n (n (q18 87995019 88191784 88388549 88585314) (q18 88782079 88978844 89175609 89372374)) (n (q18 89569139 89765904 89962669 90159434) (q18 90356199 90552964 90749729 90946494)))) (n (n (n (q18 91143259 91340024 91536789 91733554) (q18 91930319 92127084 92323849 92520614)) (n (q18 92717379 92914144 93110909 93307674) (q18 93504439 93701204 93897969 94094734))) (n (n (q18 94291499 94488264 94685029 94881794) (q18 95078559 95275324 95472089 95668854)) (n (q18 95865619 96062384 96259149 96455914) (q18 96652679 96849444 97046209 97242974))))) (n (n (n (n (q18 97439739 97636504 97833269 98030034) (q18 98226799 98423564 98620329 98817094)) (n (q18 99013859 99210624 99407389 99604154) (q18 99800919 99997684 100194449 100391214))) (n (n (q18 100587979 100784744 100981509 101178274) (q18 101375039 101571804 101768569 101965334)) (n (q18 102162099 102358864 102555629 102752394) (q18 102949159 103145924 103342689 103539454)))) (n (n (n (q18 103736219 103932984 104129749 104326514) (q18 104523279 104720044 104916809 105113574)) (n (q18 105310339 105507104 105703869 105900634) (q18 106097399 106294164 106490929 106687694))) (n (n (q18 106884459 107081224 107277989 107474754) (q18 107671519 107868284 108065049 108261814)) (n (q18 108458579 108655344 108852109 109048874) (q18 109245639 109442404 109639169 109835934)))))) (n (n (n (n (n (q18 110032699 110229464 110426229 110622994) (q18 110819759 111016524 111213289 111410054)) (n (q18 111606819 111803584 112000349 112197114) (q18 112393879 112590644 112787409 112984174))) (n (n (q18 113180939 113377704 113574469 113771234) (q18 113967999 114164764 114361529 114558294)) (n (q18 114755059 114951824 115148589 115345354) (q18 115542119 115738884 115935649 116132414)))) (n (n (n (q18 116329179 116525944 116722709 116919474) (q18 117116239 117313004 117509769 117706534)) (n (q18 117903299 118100064 118296829 118493594) (q18 118690359 118887124 119083889 119280654))) (n (n (q18 119477419 119674184 119870949 120067714) (q18 120264479 120461244 120658009 120854774)) (n (q18 121051539 121248304 121445069 121641834) (q18 121838599 122035364 122232129 122428894))))) (n (n (n (n (q18 122625659 122822424 123019189 123215954) (q18 123412719 123609484 123806249 124003014)) (n (q18 124199779 124396544 124593309 124790074) (q18 124986839 125183604 125380369 125577134))) (n (n (q18 125773899 125970664 126167429 126364194) (q18 126560959 126757724 126954489 127151254)) (n (q18 127348019 127544784 127741549 127938314) (q18 128135079 128331844 128528609 128725374)))) (n (n (n (q18 128922139 129118904 129315669 129512434) (q18 129709199 129905964 130102729 130299494)) (n (q18 130496259 130693024 130889789 131086554) (q18 131283319 131480084 131676849 131873614))) (n (n (q18 132070379 132267144 132463909 132660674) (q18 132857439 133054204 133250969 133447734)) (n (q18 133644499 133841264 134038029 134234794) (q18 134431559 134628324 134825089 135021854))))))) (n (n (n (n (n (n (q18 135218619 135415384 135612149 135808914) (q18 136005679 136202444 136399209 136595974)) (n (q18 136792739 136989504 137186269 137383034) (q18 137579799 137776564 137973329 138170094))) (n (n (q18 138366859 138563624 138760389 138957154) (q18 139153919 139350684 139547449 139744214)) (n (q18 139940979 140137744 140334509 140531274) (q18 140728039 140924804 141121569 141318334)))) (n (n (n (q18 141515099 141711864 141908629 142105394) (q18 142302159 142498924 142695689 142892454)) (n (q18 143089219 143285984 143482749 143679514) (q18 143876279 144073044 144269809 144466574))) (n (n (q18 144663339 144860104 145056869 145253634) (q18 145450399 145647164 145843929 146040694)) (n (q18 146237459 146434224 146630989 146827754) (q18 147024519 147221284 147418049 147614814))))) (n (n (n (n (q18 147811579 148008344 148205109 148401874) (q18 148598639 148795404 148992169 149188934)) (n (q18 149385699 149582464 149779229 149975994) (q18 150172759 150369524 150566289 150763054))) (n (n (q18 150959819 151156584 151353349 151550114) (q18 151746879 151943644 152140409 152337174)) (n (q18 152533939 152730704 152927469 153124234) (q18 153320999 153517764 153714529 153911294)))) (n (n (n (q18 154108059 154304824 154501589 154698354) (q18 154895119 155091884 155288649 155485414)) (n (q18 155682179 155878944 156075709 156272474) (q18 156469239 156666004 156862769 157059534))) (n (n (q18 157256299 157453064 157649829 157846594) (q18 158043359 158240124 158436889 158633654)) (n (q18 158830419 159027184 159223949 159420714) (q18 159617479 159814244 160011009 160207774)))))) (n (n (n (n (n (q18 160404539 160601304 160798069 160994834) (q18 161191599 161388364 161585129 161781894)) (n (q18 161978659 162175424 162372189 162568954) (q18 162765719 162962484 163159249 163356014))) (n (n (q18 163552779 163749544 163946309 164143074) (q18 164339839 164536604 164733369 164930134)) (n (q18 165126899 165323664 165520429 165717194) (q18 165913959 166110724 166307489 166504254)))) (n (n (n (q18 166701019 166897784 167094549 167291314) (q18 167488079 167684844 167881609 168078374)) (n (q18 168275139 168471904 168668669 168865434) (q18 169062199 169258964 169455729 169652494))) (n (n (q18 169849259 170046024 170242789 170439554) (q18 170636319 170833084 171029849 171226614)) (n (q18 171423379 171620144 171816909 172013674) (q18 172210439 172407204 172603969 172800734))))) (n (n (n (n (q18 172997499 173194264 173391029 173587794) (q18 173784559 173981324 174178089 174374854)) (n (q18 174571619 174768384 174965149 175161914) (q18 175358679 175555444 175752209 175948974))) (n (n (q18 176145739 176342504 176539269 176736034) (q18 176932799 177129564 177326329 177523094)) (n (q18 177719859 177916624 178113389 178310154) (q18 178506919 178703684 178900449 179097214)))) (n (n (n (q18 179293979 179490744 179687509 179884274) (q18 180081039 180277804 180474569 180671334)) (n (q18 180868099 181064864 181261629 181458394) (q18 181655159 181851924 182048689 182245454))) (n (n (q18 182442219 182638984 182835749 183032514) (q18 183229279 183426044 183622809 183819574)) (n (q18 184016339 184213104 184409869 184606634) (q18 184803399 185000164 185196929 185393694)))))))))
def tailRank_115_57 : BTree Nat := (n (n (n (n (n (n (n (n (q18 0 1 4 10) (q18 21 39 66 105)) (n (q18 159 231 325 445) (q18 595 780 1005 1275))) (n (n (q18 1596 1974 2415 2926) (q18 3514 4186 4950 5814)) (n (q18 6786 7875 9090 10440) (q18 11935 13585 15400 17391)))) (n (n (n (q18 19569 21945 24531 27339) (q18 30381 33670 37219 41041)) (n (q18 45150 49560 54285 59340) (q18 64740 70500 76636 83164))) (n (n (q18 90100 97461 105264 113526) (q18 122265 131499 141246 151525)) (n (q18 162355 173755 185745 198344) (q18 211572 225448 239992 255223))))) (n (n (n (n (q18 271161 287825 305235 323410) (q18 342370 362134 382722 404153)) (n (q18 426447 449623 473701 498700) (q18 524640 551540 579420 608299))) (n (n (q18 638197 669133 701127 734198) (q18 768366 803650 840070 877645)) (n (q18 916395 956339 997497 1039888) (q18 1083532 1128448 1174656 1222175)))) (n (n (n (q18 1271025 1321225 1372795 1425754) (q18 1480122 1535918 1593162 1651873)) (n (q18 1712071 1773775 1837005 1901780) (q18 1968120 2036044 2105572 2176723))) (n (n (q18 2249517 2323973 2400111 2477950) (q18 2557510 2638810 2721870 2806709)) (n (q18 2893347 2981803 3072097 3164248) (q18 3258276 3354200 3452040 3551815)))))) (n (n (n (n (n (q18 3653545 3757249 3862947 3970658) (q18 4080402 4192198 4306066 4422025)) (n (q18 4540095 4660295 4782645 4907164) (q18 5033872 5162788 5293932 5427323))) (n (n (q18 5562981 5700925 5841175 5983750) (q18 6128670 6275954 6425622 6577693)) (n (q18 6732187 6889123 7048521 7210400) (q18 7374780 7541680 7711120 7883119)))) (n (n (n (q18 8057697 8234873 8414667 8597098) (q18 8782186 8969950 9160410 9353585)) (n (q18 9549495 9748159 9949597 10153828) (q18 10360872 10570748 10783476 10999075))) (n (n (q18 11217564 11438962 11663287 11890557) (q18 12120790 12354003 12590213 12829437)) (n (q18 13071691 13316991 13565353 13816792) (q18 14071323 14328961 14589720 14853614))))) (n (n (n (n (q18 15120657 15390862 15664242 15940810) (q18 16220578 16503558 16789762 17079201)) (n (q18 17371886 17667828 17967037 18269523) (q18 18575296 18884365 19196739 19512427))) (n (n (q18 19831437 20153777 20479455 20808478) (q18 21140853 21476587 21815686 22158156)) (n (q18 22504003 22853232 23205848 23561856) (q18 23921260 24284064 24650272 25019887)))) (n (n (n (q18 25392912 25769350 26149203 26532473) (q18 26919162 27309271 27702801 28099753)) (n (q18 28500127 28903923 29311141 29721781) (q18 30135843 30553327 30974233 31398561))) (n (n (q18 31826311 32257483 32692077 33130093) (q18 33571531 34016391 34464673 34916377)) (n (q18 35371503 35830051 36292021 36757413) (q18 37226227 37698463 38174121 38653201))))))) (n (n (n (n (n (n (q18 39135703 39621627 40110973 40603741) (q18 41099931 41599543 42102577 42609033)) (n (q18 43118911 43632211 44148933 44669077) (q18 45192643 45719631 46250041 46783873))) (n (n (q18 47321127 47861803 48405901 48953421) (q18 49504363 50058727 50616513 51177721)) (n (q18 51742351 52310403 52881877 53456773) (q18 54035091 54616831 55201993 55790577)))) (n (n (n (q18 56382583 56978011 57576861 58179133) (q18 58784827 59393943 60006481 60622441)) (n (q18 61241823 61864627 62490853 63120501) (q18 63753571 64390063 65029977 65673313))) (n (n (q18 66320071 66970251 67623853 68280877) (q18 68941323 69605191 70272481 70943193)) (n (q18 71617327 72294883 72975861 73660261) (q18 74348083 75039327 75733993 76432081))))) (n (n (n (n (q18 77133591 77838523 78546877 79258653) (q18 79973851 80692471 81414513 82139977)) (n (q18 82868863 83601171 84336901 85076053) (q18 85818627 86564623 87314041 88066881))) (n (n (q18 88823143 89582827 90345933 91112461) (q18 91882411 92655783 93432577 94212793)) (n (q18 94996431 95783491 96573973 97367877) (q18 98165203 98965951 99770121 100577713)))) (n (n (n (q18 101388727 102203163 103021021 103842301) (q18 104667003 105495127 106326673 107161641)) (n (q18 108000031 108841843 109687077 110535733) (q18 111387811 112243311 113102233 113964577))) (n (n (q18 114830343 115699531 116572141 117448173) (q18 118327627 119210503 120096801 120986521)) (n (q18 121879663 122776227 123676213 124579621) (q18 125486451 126396703 127310377 128227473)))))) (n (n (n (n (n (q18 129147991 130071931 130999293 131930077) (q18 132864283 133801911 134742961 135687433)) (n (q18 136635327 137586643 138541381 139499541) (q18 140461123 141426127 142394553 143366401))) (n (n (q18 144341671 145320363 146302477 147288013) (q18 148276971 149269351 150265153 151264377)) (n (q18 152267023 153273091 154282581 155295493) (q18 156311827 157331583 158354761 159381361)))) (n (n (n (q18 160411383 161444827 162481693 163521981) (q18 164565691 165612823 166663377 167717353)) (n (q18 168774751 169835571 170899813 171967477) (q18 173038563 174113071 175191001 176272353))) (n (n (q18 177357127 178445323 179536941 180631981) (q18 181730443 182832327 183937633 185046361)) (n (q18 186158511 187274083 188393077 189515493) (q18 190641331 191770591 192903273 194039377))))) (n (n (n (n (q18 195178903 196321851 197468221 198618013) (q18 199771227 200927863 202087921 203251401)) (n (q18 204418303 205588627 206762373 207939541) (q18 209120131 210304143 211491577 212682433))) (n (n (q18 213876711 215074411 216275533 217480077) (q18 218688043 219899431 221114241 222332473)) (n (q18 223554127 224779203 226007701 227239621) (q18 228474963 229713727 230955913 232201521)))) (n (n (n (q18 233450551 234703003 235958877 237218173) (q18 238480891 239747031 241016593 242289577)) (n (q18 243565983 244845811 246129061 247415733) (q18 248705827 249999343 251296281 252596641))) (n (n (q18 253900423 255207627 256518253 257832301) (q18 259149771 260470663 261794977 263122713)) (n (q18 264453871 265788451 267126453 268467877) (q18 269812723 271160991 272512681 273867793)))))))) (n (n (n (n (n (n (n (q18 275226327 276588283 277953661 279322461) (q18 280694683 282070327 283449393 284831881)) (n (q18 286217791 287607123 288999877 290396053) (q18 291795651 293198671 294605113 296014977))) (n (n (q18 297428263 298844971 300265101 301688653) (q18 303115627 304546023 305979841 307417081)) (n (q18 308857743 310301827 311749333 313200261) (q18 314654611 316112383 317573577 319038193)))) (n (n (n (q18 320506231 321977691 323452573 324930877) (q18 326412603 327897751 329386321 330878313)) (n (q18 332373727 333872563 335374821 336880501) (q18 338389603 339902127 341418073 342937441))) (n (n (q18 344460231 345986443 347516077 349049133) (q18 350585611 352125511 353668833 355215577)) (n (q18 356765743 358319331 359876341 361436773) (q18 363000627 364567903 366138601 367712721))))) (n (n (n (n (q18 369290263 370871227 372455613 374043421) (q18 375634651 377229303 378827377 380428873)) (n (q18 382033791 383642131 385253893 386869077) (q18 388487683 390109711 391735161 393364033))) (n (n (q18 394996327 396632043 398271181 399913741) (q18 401559723 403209127 404861953 406518201)) (n (q18 408177871 409840963 411507477 413177413) (q18 414850771 416527551 418207753 419891377)))) (n (n (n (q18 421578423 423268891 424962781 426660093) (q18 428360827 430064983 431772561 433483561)) (n (q18 435197983 436915827 438637093 440361781) (q18 442089891 443821423 445556377 447294753))) (n (n (q18 449036551 450781771 452530413 454282477) (q18 456037963 457796871 459559201 461324953)) (n (q18 463094127 464866723 466642741 468422181) (q18 470205043 471991327 473781033 475574161)))))) (n (n (n (n (n (q18 477370711 479170683 480974077 482780893) (q18 484591131 486404791 488221873 490042377)) (n (q18 491866303 493693651 495524421 497358613) (q18 499196227 501037263 502881721 504729601))) (n (n (q18 506580903 508435627 510293773 512155341) (q18 514020331 515888743 517760577 519635833)) (n (q18 521514511 523396611 525282133 527171077) (q18 529063443 530959231 532858441 534761073)))) (n (n (n (q18 536667127 538576603 540489501 542405821) (q18 544325563 546248727 548175313 550105321)) (n (q18 552038751 553975603 555915877 557859573) (q18 559806691 561757231 563711193 565668577))) (n (n (q18 567629383 569593611 571561261 573532333) (q18 575506827 577484743 579466081 581450841)) (n (q18 583439023 585430627 587425653 589424101) (q18 591425971 593431263 595439977 597452113))))) (n (n (n (n (q18 599467671 601486651 603509053 605534877) (q18 607564123 609596791 611632881 613672393)) (n (q18 615715327 617761683 619811461 621864661) (q18 623921283 625981327 628044793 630111681))) (n (n (q18 632181991 634255723 636332877 638413453) (q18 640497451 642584871 644675713 646769977)) (n (q18 648867663 650968771 653073301 655181253) (q18 657292627 659407423 661525641 663647281)))) (n (n (n (q18 665772343 667900827 670032733 672168061) (q18 674306811 676448983 678594577 680743593)) (n (q18 682896031 685051891 687211173 689373877) (q18 691540003 693709551 695882521 698058913))) (n (n (q18 700238727 702421963 704608621 706798701) (q18 708992203 711189127 713389473 715593241)) (n (q18 717800431 720011043 722225077 724442533) (q18 726663411 728887711 731115433 733346577))))))) (n (n (n (n (n (n (q18 735581143 737819131 740060541 742305373) (q18 744553627 746805303 749060401 751318921)) (n (q18 753580863 755846227 758115013 760387221) (q18 762662851 764941903 767224377 769510273))) (n (n (q18 771799591 774092331 776388493 778688077) (q18 780991083 783297511 785607361 787920633)) (n (q18 790237327 792557443 794880981 797207941) (q18 799538323 801872127 804209353 806550001)))) (n (n (n (q18 808894071 811241563 813592477 815946813) (q18 818304571 820665751 823030353 825398377)) (n (q18 827769823 830144691 832522981 834904693) (q18 837289827 839678383 842070361 844465761))) (n (n (q18 846864583 849266827 851672493 854081581) (q18 856494091 858910023 861329377 863752153)) (n (q18 866178351 868607971 871041013 873477477) (q18 875917363 878360671 880807401 883257553))))) (n (n (n (n (q18 885711127 888168123 890628541 893092381) (q18 895559643 898030327 900504433 902981961)) (n (q18 905462911 907947283 910435077 912926293) (q18 915420931 917918991 920420473 922925377))) (n (n (q18 925433703 927945451 930460621 932979213) (q18 935501227 938026663 940555521 943087801)) (n (q18 945623503 948162627 950705173 953251141) (q18 955800531 958353343 960909577 963469233)))) (n (n (n (q18 966032311 968598811 971168733 973742077) (q18 976318843 978899031 981482641 984069673)) (n (q18 986660127 989254003 991851301 994452021) (q18 997056163 999663727 1002274713 1004889121))) (n (n (q18 1007506951 1010128203 1012752877 1015380973) (q18 1018012491 1020647431 1023285793 1025927577)) (n (q18 1028572783 1031221411 1033873461 1036528933) (q18 1039187827 1041850143 1044515881 1047185041)))))) (n (n (n (n (n (q18 1049857623 1052533627 1055213053 1057895901) (q18 1060582171 1063271863 1065964977 1068661513)) (n (q18 1071361471 1074064851 1076771653 1079481877) (q18 1082195523 1084912591 1087633081 1090356993))) (n (n (q18 1093084327 1095815083 1098549261 1101286861) (q18 1104027883 1106772327 1109520193 1112271481)) (n (q18 1115026191 1117784323 1120545877 1123310853) (q18 1126079251 1128851071 1131626313 1134404977)))) (n (n (n (q18 1137187063 1139972571 1142761501 1145553853) (q18 1148349627 1151148823 1153951441 1156757481)) (n (q18 1159566943 1162379827 1165196133 1168015861) (q18 1170839011 1173665583 1176495577 1179328993))) (n (n (q18 1182165831 1185006091 1187849773 1190696877) (q18 1193547403 1196401351 1199258721 1202119513)) (n (q18 1204983727 1207851363 1210722421 1213596901) (q18 1216474803 1219356127 1222240873 1225129041))))) (n (n (n (n (q18 1228020631 1230915643 1233814077 1236715933) (q18 1239621211 1242529911 1245442033 1248357577)) (n (q18 1251276543 1254198931 1257124741 1260053973) (q18 1262986627 1265922703 1268862201 1271805121))) (n (n (q18 1274751463 1277701227 1280654413 1283611021) (q18 1286571051 1289534503 1292501377 1295471673)) (n (q18 1298445391 1301422531 1304403093 1307387077) (q18 1310374483 1313365311 1316359561 1319357233)))) (n (n (n (q18 1322358327 1325362843 1328370781 1331382141) (q18 1334396923 1337415127 1340436753 1343461801)) (n (q18 1346490271 1349522163 1352557477 1355596213) (q18 1358638371 1361683951 1364732953 1367785377))) (n (n (q18 1370841223 1373900491 1376963181 1380029293) (q18 1383098827 1386171783 1389248161 1392327961)) (n (q18 1395411183 1398497827 1401587893 1404681381) (q18 1407778291 1410878623 1413982377 1417089553)))))))))
theorem rank_eq_115_57 : buildWUTables 115 57 = (baseRank_115_57, tailRank_115_57) := by decide +kernel
private theorem baseStats_115_57 : tailBase 115 57 = (196765, 15896901, 13101127, 1389792259) := by decide +kernel
private theorem plateStats_115_57 : tailPlate 115 57 = (3422, 261783) := by decide +kernel
theorem groupStats_370_115_57 : statsWU 370 115 57 = (1072797, 228334661, 80117575, 57690178819) :=
  statsWU_of_cached (by decide) baseStats_115_57 plateStats_115_57 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece18

section BundlePiece19

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q19 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_116_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData587
def tailRank_116_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData291
theorem rank_eq_116_54 : buildWUTables 116 54 = (baseRank_116_54, tailRank_116_54) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_116_54
private theorem baseStats_116_54 : tailBase 116 54 = (200970, 16374435, 13455750, 1443940575) := by decide +kernel
private theorem plateStats_116_54 : tailPlate 116 54 = (3465, 266805) := by decide +kernel
theorem groupStats_373_116_54 : statsWU 373 116 54 = (1094940, 234950100, 82291440, 59844467760) :=
  statsWU_of_cached (by decide) baseStats_116_54 plateStats_116_54 (by decide +kernel)
theorem groupStats_383_116_54 : statsWU 383 116 54 = (1129590, 248065125, 84959490, 64808790585) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_383_116_54

def baseRank_116_55 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData588
def tailRank_116_55 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData297
theorem rank_eq_116_55 : buildWUTables 116 55 = (baseRank_116_55, tailRank_116_55) :=
  Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_116_55
private theorem baseStats_116_55 : tailBase 116 55 = (201376, 16409540, 13501600, 1447090540) := by decide +kernel
private theorem plateStats_116_55 : tailPlate 116 55 = (3472, 267596) := by decide +kernel
theorem groupStats_374_116_55 : statsWU 374 116 55 = (1100624, 236725300, 82808964, 60451248060) :=
  statsWU_of_cached (by decide) baseStats_116_55 plateStats_116_55 (by decide +kernel)

def baseRank_116_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData589
def tailRank_116_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData301
theorem rank_eq_116_56 : buildWUTables 116 56 = (baseRank_116_56, tailRank_116_56) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_116_56
theorem groupStats_378_116_56 : statsWU 378 116 56 = (1116117, 242304017, 84062308, 62509977713) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_378_116_56

def baseRank_116_57 : BTree Nat := (n (n (n (n (n (n (n (n (q19 0 3479 7014 10606) (q19 17672 24848 32135 42888)) (n (q19 53802 64878 79409 94149) (q19 109099 127490 146135 165035))) (n (n (q19 187359 209979 232896 259217) (q19 285873 312865 343238 373982)) (n (q19 405098 439569 474444 509724) (q19 548330 587370 626845 669614)))) (n (n (n (q19 712844 756536 803487 850923) (q19 898845 949988 1001637 1053793)) (n (q19 1109129 1164989 1221374 1280895) (q19 1340955 1401555 1465244 1529484))) (n (n (q19 1594276 1662107 1730498 1799450) (q19 1871388 1943892 2016963 2092964)) (n (q19 2169534 2246674 2326685 2407266) (q19 2488418 2572382 2656915 2742021))))) (n (n (n (n (q19 2829878 2918305 3007305 3098997) (q19 3191258 3284094 3379561 3475598)) (n (q19 3572210 3671394 3771147 3871477) (q19 3974318 4077729 4181717 4288157))) (n (n (q19 4395166 4502754 4612733 4723282) (q19 4834410 4947870 5061899 5176509)) (n (q19 5293390 5410841 5528873 5649117) (q19 5769930 5891326 6014873 6138990)))) (n (n (n (q19 6263690 6390482 6517843 6645789) (q19 6775766 6906313 7037445 7170549)) (n (q19 7304222 7438482 7574653 7711394) (q19 7848722 7987902 8127651 8267989))) (n (n (q19 8410118 8552817 8696105 8841125) (q19 8986714 9132894 9280745 9429166)) (n (q19 9578178 9728802 9879995 10031781) (q19 10185118 10339025 10493525 10649517)))))) (n (n (n (n (n (q19 10806078 10963234 11121821 11280978) (q19 11440730 11601854 11763547 11925837)) (n (q19 12089438 12253609 12418377 12584397) (q19 12750986 12918174 13086553 13255502))) (n (n (q19 13425050 13595730 13766979 13938829) (q19 14111750 14285241 14459333 14634437)) (n (q19 14810110 14986386 15163613 15341410) (q19 15519810 15699102 15878963 16059429)))) (n (n (n (q19 16240726 16422593 16605065 16788309) (q19 16972122 17156542 17341673 17527374)) (n (q19 17713682 17900642 18088171 18276309) (q19 18465038 18654337 18844245 19034685))) (n (n (q19 19225695 19417256 19609349 19801955) (q19 19995056 20188634 20382671 20577150)) (n (q19 20772054 20967366 21163070 21359150) (q19 21555590 21752375 21949490 22146920))))) (n (n (n (n (q19 22344651 22542669 22740960 22939511) (q19 23138309 23337341 23536595 23736059)) (n (q19 23935721 24135570 24335595 24535785) (q19 24736130 24936620 25137245 25337996))) (n (n (q19 25538864 25739840 25940916 26142084) (q19 26343336 26544665 26746064 26947526)) (n (q19 27149045 27350615 27552230 27753885) (q19 27955575 28157295 28359041 28560809)))) (n (n (n (q19 28762595 28964396 29166209 29368031) (q19 29569860 29771694 29973531 30175370)) (n (q19 30377210 30579050 30780890 30982730) (q19 31184570 31386410 31588250 31790090))) (n (n (q19 31991930 32193770 32395610 32597450) (q19 32799290 33001130 33202970 33404810)) (n (q19 33606650 33808490 34010330 34212170) (q19 34414010 34615850 34817690 35019530))))))) (n (n (n (n (n (n (q19 35221370 35423210 35625050 35826890) (q19 36028730 36230570 36432410 36634250)) (n (q19 36836090 37037930 37239770 37441610) (q19 37643450 37845290 38047130 38248970))) (n (n (q19 38450810 38652650 38854490 39056330) (q19 39258170 39460010 39661850 39863690)) (n (q19 40065530 40267370 40469210 40671050) (q19 40872890 41074730 41276570 41478410)))) (n (n (n (q19 41680250 41882090 42083930 42285770) (q19 42487610 42689450 42891290 43093130)) (n (q19 43294970 43496810 43698650 43900490) (q19 44102330 44304170 44506010 44707850))) (n (n (q19 44909690 45111530 45313370 45515210) (q19 45717050 45918890 46120730 46322570)) (n (q19 46524410 46726250 46928090 47129930) (q19 47331770 47533610 47735450 47937290))))) (n (n (n (n (q19 48139130 48340970 48542810 48744650) (q19 48946490 49148330 49350170 49552010)) (n (q19 49753850 49955690 50157530 50359370) (q19 50561210 50763050 50964890 51166730))) (n (n (q19 51368570 51570410 51772250 51974090) (q19 52175930 52377770 52579610 52781450)) (n (q19 52983290 53185130 53386970 53588810) (q19 53790650 53992490 54194330 54396170)))) (n (n (n (q19 54598010 54799850 55001690 55203530) (q19 55405370 55607210 55809050 56010890)) (n (q19 56212730 56414570 56616410 56818250) (q19 57020090 57221930 57423770 57625610))) (n (n (q19 57827450 58029290 58231130 58432970) (q19 58634810 58836650 59038490 59240330)) (n (q19 59442170 59644010 59845850 60047690) (q19 60249530 60451370 60653210 60855050)))))) (n (n (n (n (n (q19 61056890 61258730 61460570 61662410) (q19 61864250 62066090 62267930 62469770)) (n (q19 62671610 62873450 63075290 63277130) (q19 63478970 63680810 63882650 64084490))) (n (n (q19 64286330 64488170 64690010 64891850) (q19 65093690 65295530 65497370 65699210)) (n (q19 65901050 66102890 66304730 66506570) (q19 66708410 66910250 67112090 67313930)))) (n (n (n (q19 67515770 67717610 67919450 68121290) (q19 68323130 68524970 68726810 68928650)) (n (q19 69130490 69332330 69534170 69736010) (q19 69937850 70139690 70341530 70543370))) (n (n (q19 70745210 70947050 71148890 71350730) (q19 71552570 71754410 71956250 72158090)) (n (q19 72359930 72561770 72763610 72965450) (q19 73167290 73369130 73570970 73772810))))) (n (n (n (n (q19 73974650 74176490 74378330 74580170) (q19 74782010 74983850 75185690 75387530)) (n (q19 75589370 75791210 75993050 76194890) (q19 76396730 76598570 76800410 77002250))) (n (n (q19 77204090 77405930 77607770 77809610) (q19 78011450 78213290 78415130 78616970)) (n (q19 78818810 79020650 79222490 79424330) (q19 79626170 79828010 80029850 80231690)))) (n (n (n (q19 80433530 80635370 80837210 81039050) (q19 81240890 81442730 81644570 81846410)) (n (q19 82048250 82250090 82451930 82653770) (q19 82855610 83057450 83259290 83461130))) (n (n (q19 83662970 83864810 84066650 84268490) (q19 84470330 84672170 84874010 85075850)) (n (q19 85277690 85479530 85681370 85883210) (q19 86085050 86286890 86488730 86690570)))))))) (n (n (n (n (n (n (n (q19 86892410 87094250 87296090 87497930) (q19 87699770 87901610 88103450 88305290)) (n (q19 88507130 88708970 88910810 89112650) (q19 89314490 89516330 89718170 89920010))) (n (n (q19 90121850 90323690 90525530 90727370) (q19 90929210 91131050 91332890 91534730)) (n (q19 91736570 91938410 92140250 92342090) (q19 92543930 92745770 92947610 93149450)))) (n (n (n (q19 93351290 93553130 93754970 93956810) (q19 94158650 94360490 94562330 94764170)) (n (q19 94966010 95167850 95369690 95571530) (q19 95773370 95975210 96177050 96378890))) (n (n (q19 96580730 96782570 96984410 97186250) (q19 97388090 97589930 97791770 97993610)) (n (q19 98195450 98397290 98599130 98800970) (q19 99002810 99204650 99406490 99608330))))) (n (n (n (n (q19 99810170 100012010 100213850 100415690) (q19 100617530 100819370 101021210 101223050)) (n (q19 101424890 101626730 101828570 102030410) (q19 102232250 102434090 102635930 102837770))) (n (n (q19 103039610 103241450 103443290 103645130) (q19 103846970 104048810 104250650 104452490)) (n (q19 104654330 104856170 105058010 105259850) (q19 105461690 105663530 105865370 106067210)))) (n (n (n (q19 106269050 106470890 106672730 106874570) (q19 107076410 107278250 107480090 107681930)) (n (q19 107883770 108085610 108287450 108489290) (q19 108691130 108892970 109094810 109296650))) (n (n (q19 109498490 109700330 109902170 110104010) (q19 110305850 110507690 110709530 110911370)) (n (q19 111113210 111315050 111516890 111718730) (q19 111920570 112122410 112324250 112526090)))))) (n (n (n (n (n (q19 112727930 112929770 113131610 113333450) (q19 113535290 113737130 113938970 114140810)) (n (q19 114342650 114544490 114746330 114948170) (q19 115150010 115351850 115553690 115755530))) (n (n (q19 115957370 116159210 116361050 116562890) (q19 116764730 116966570 117168410 117370250)) (n (q19 117572090 117773930 117975770 118177610) (q19 118379450 118581290 118783130 118984970)))) (n (n (n (q19 119186810 119388650 119590490 119792330) (q19 119994170 120196010 120397850 120599690)) (n (q19 120801530 121003370 121205210 121407050) (q19 121608890 121810730 122012570 122214410))) (n (n (q19 122416250 122618090 122819930 123021770) (q19 123223610 123425450 123627290 123829130)) (n (q19 124030970 124232810 124434650 124636490) (q19 124838330 125040170 125242010 125443850))))) (n (n (n (n (q19 125645690 125847530 126049370 126251210) (q19 126453050 126654890 126856730 127058570)) (n (q19 127260410 127462250 127664090 127865930) (q19 128067770 128269610 128471450 128673290))) (n (n (q19 128875130 129076970 129278810 129480650) (q19 129682490 129884330 130086170 130288010)) (n (q19 130489850 130691690 130893530 131095370) (q19 131297210 131499050 131700890 131902730)))) (n (n (n (q19 132104570 132306410 132508250 132710090) (q19 132911930 133113770 133315610 133517450)) (n (q19 133719290 133921130 134122970 134324810) (q19 134526650 134728490 134930330 135132170))) (n (n (q19 135334010 135535850 135737690 135939530) (q19 136141370 136343210 136545050 136746890)) (n (q19 136948730 137150570 137352410 137554250) (q19 137756090 137957930 138159770 138361610))))))) (n (n (n (n (n (n (q19 138563450 138765290 138967130 139168970) (q19 139370810 139572650 139774490 139976330)) (n (q19 140178170 140380010 140581850 140783690) (q19 140985530 141187370 141389210 141591050))) (n (n (q19 141792890 141994730 142196570 142398410) (q19 142600250 142802090 143003930 143205770)) (n (q19 143407610 143609450 143811290 144013130) (q19 144214970 144416810 144618650 144820490)))) (n (n (n (q19 145022330 145224170 145426010 145627850) (q19 145829690 146031530 146233370 146435210)) (n (q19 146637050 146838890 147040730 147242570) (q19 147444410 147646250 147848090 148049930))) (n (n (q19 148251770 148453610 148655450 148857290) (q19 149059130 149260970 149462810 149664650)) (n (q19 149866490 150068330 150270170 150472010) (q19 150673850 150875690 151077530 151279370))))) (n (n (n (n (q19 151481210 151683050 151884890 152086730) (q19 152288570 152490410 152692250 152894090)) (n (q19 153095930 153297770 153499610 153701450) (q19 153903290 154105130 154306970 154508810))) (n (n (q19 154710650 154912490 155114330 155316170) (q19 155518010 155719850 155921690 156123530)) (n (q19 156325370 156527210 156729050 156930890) (q19 157132730 157334570 157536410 157738250)))) (n (n (n (q19 157940090 158141930 158343770 158545610) (q19 158747450 158949290 159151130 159352970)) (n (q19 159554810 159756650 159958490 160160330) (q19 160362170 160564010 160765850 160967690))) (n (n (q19 161169530 161371370 161573210 161775050) (q19 161976890 162178730 162380570 162582410)) (n (q19 162784250 162986090 163187930 163389770) (q19 163591610 163793450 163995290 164197130)))))) (n (n (n (n (n (q19 164398970 164600810 164802650 165004490) (q19 165206330 165408170 165610010 165811850)) (n (q19 166013690 166215530 166417370 166619210) (q19 166821050 167022890 167224730 167426570))) (n (n (q19 167628410 167830250 168032090 168233930) (q19 168435770 168637610 168839450 169041290)) (n (q19 169243130 169444970 169646810 169848650) (q19 170050490 170252330 170454170 170656010)))) (n (n (n (q19 170857850 171059690 171261530 171463370) (q19 171665210 171867050 172068890 172270730)) (n (q19 172472570 172674410 172876250 173078090) (q19 173279930 173481770 173683610 173885450))) (n (n (q19 174087290 174289130 174490970 174692810) (q19 174894650 175096490 175298330 175500170)) (n (q19 175702010 175903850 176105690 176307530) (q19 176509370 176711210 176913050 177114890))))) (n (n (n (n (q19 177316730 177518570 177720410 177922250) (q19 178124090 178325930 178527770 178729610)) (n (q19 178931450 179133290 179335130 179536970) (q19 179738810 179940650 180142490 180344330))) (n (n (q19 180546170 180748010 180949850 181151690) (q19 181353530 181555370 181757210 181959050)) (n (q19 182160890 182362730 182564570 182766410) (q19 182968250 183170090 183371930 183573770)))) (n (n (n (q19 183775610 183977450 184179290 184381130) (q19 184582970 184784810 184986650 185188490)) (n (q19 185390330 185592170 185794010 185995850) (q19 186197690 186399530 186601370 186803210))) (n (n (q19 187005050 187206890 187408730 187610570) (q19 187812410 188014250 188216090 188417930)) (n (q19 188619770 188821610 189023450 189225290) (q19 189427130 189628970 189830810 190032650)))))))))
def tailRank_116_57 : BTree Nat := (n (n (n (n (n (n (n (n (q19 0 1 4 10) (q19 21 39 66 105)) (n (q19 159 231 325 445) (q19 595 780 1005 1275))) (n (n (q19 1596 1974 2415 2926) (q19 3514 4186 4950 5814)) (n (q19 6786 7875 9090 10440) (q19 11935 13585 15400 17391)))) (n (n (n (q19 19569 21945 24531 27339) (q19 30381 33670 37219 41041)) (n (q19 45150 49560 54285 59340) (q19 64740 70500 76636 83164))) (n (n (q19 90100 97461 105264 113526) (q19 122265 131499 141246 151525)) (n (q19 162355 173755 185745 198344) (q19 211572 225448 239993 255225))))) (n (n (n (n (q19 271165 287832 305246 323426) (q19 342393 362165 382763 404206)) (n (q19 426514 449706 473803 498823) (q19 524787 551714 579624 608536))) (n (n (q19 638471 669447 701485 734604) (q19 768824 804164 840645 878285)) (n (q19 917105 957124 998362 1040838) (q19 1084573 1129585 1175895 1223522)))) (n (n (n (q19 1272486 1322806 1374503 1427595) (q19 1482103 1538046 1595444 1654316)) (n (q19 1714683 1776563 1839977 1904944) (q19 1971484 2039616 2109361 2180737))) (n (n (q19 2253765 2328464 2404854 2482954) (q19 2562785 2644365 2727715 2812854)) (n (q19 2899802 2988578 3079203 3171695) (q19 3266075 3362362 3460576 3560736)))))) (n (n (n (n (n (q19 3662863 3766975 3873093 3981236) (q19 4091424 4203676 4318013 4434453)) (n (q19 4553017 4673724 4796594 4921646) (q19 5048901 5178377 5310095 5444074))) (n (n (q19 5580334 5718894 5859775 6002995) (q19 6148575 6296534 6446892 6599668)) (n (q19 6754883 6912555 7072705 7235352) (q19 7400516 7568216 7738473 7911305)))) (n (n (n (q19 8086733 8264776 8445454 8628786) (q19 8814793 9003493 9194907 9389054)) (n (q19 9585954 9785626 9988091 10193367) (q19 10401475 10612434 10826264 11042984))) (n (n (q19 11262614 11485173 11710680 11939154) (q19 12170613 12405075 12642558 12883079)) (n (q19 13126655 13373303 13623039 13875879) (q19 14131839 14390934 14653179 14918589))))) (n (n (n (n (q19 15187178 15458960 15733949 16012158) (q19 16293600 16578288 16866234 17157450)) (n (q19 17451948 17749739 18050834 18355244) (q19 18662979 18974049 19288464 19606233))) (n (n (q19 19927365 20251869 20579753 20911025) (q19 21245693 21583764 21925245 22270143)) (n (q19 22618464 22970214 23325399 23684024) (q19 24046094 24411614 24780588 25153020)))) (n (n (n (q19 25528914 25908273 26291100 26677398) (q19 27067169 27460415 27857138 28257339)) (n (q19 28661019 29068179 29478819 29892939) (q19 30310539 30731619 31156179 31584219))) (n (n (q19 32015739 32450739 32889219 33331179) (q19 33776619 34225539 34677939 35133819)) (n (q19 35593179 36056019 36522339 36992139) (q19 37465419 37942179 38422419 38906139))))))) (n (n (n (n (n (n (q19 39393339 39884019 40378179 40875819) (q19 41376939 41881539 42389619 42901179)) (n (q19 43416219 43934739 44456739 44982219) (q19 45511179 46043619 46579539 47118939))) (n (n (q19 47661819 48208179 48758019 49311339) (q19 49868139 50428419 50992179 51559419)) (n (q19 52130139 52704339 53282019 53863179) (q19 54447819 55035939 55627539 56222619)))) (n (n (n (q19 56821179 57423219 58028739 58637739) (q19 59250219 59866179 60485619 61108539)) (n (q19 61734939 62364819 62998179 63635019) (q19 64275339 64919139 65566419 66217179))) (n (n (q19 66871419 67529139 68190339 68855019) (q19 69523179 70194819 70869939 71548539)) (n (q19 72230619 72916179 73605219 74297739) (q19 74993739 75693219 76396179 77102619))))) (n (n (n (n (q19 77812539 78525939 79242819 79963179) (q19 80687019 81414339 82145139 82879419)) (n (q19 83617179 84358419 85103139 85851339) (q19 86603019 87358179 88116819 88878939))) (n (n (q19 89644539 90413619 91186179 91962219) (q19 92741739 93524739 94311219 95101179)) (n (q19 95894619 96691539 97491939 98295819) (q19 99103179 99914019 100728339 101546139)))) (n (n (n (q19 102367419 103192179 104020419 104852139) (q19 105687339 106526019 107368179 108213819)) (n (q19 109062939 109915539 110771619 111631179) (q19 112494219 113360739 114230739 115104219))) (n (n (q19 115981179 116861619 117745539 118632939) (q19 119523819 120418179 121316019 122217339)) (n (q19 123122139 124030419 124942179 125857419) (q19 126776139 127698339 128624019 129553179)))))) (n (n (n (n (n (q19 130485819 131421939 132361539 133304619) (q19 134251179 135201219 136154739 137111739)) (n (q19 138072219 139036179 140003619 140974539) (q19 141948939 142926819 143908179 144893019))) (n (n (q19 145881339 146873139 147868419 148867179) (q19 149869419 150875139 151884339 152897019)) (n (q19 153913179 154932819 155955939 156982539) (q19 158012619 159046179 160083219 161123739)))) (n (n (n (q19 162167739 163215219 164266179 165320619) (q19 166378539 167439939 168504819 169573179)) (n (q19 170645019 171720339 172799139 173881419) (q19 174967179 176056419 177149139 178245339))) (n (n (q19 179345019 180448179 181554819 182664939) (q19 183778539 184895619 186016179 187140219)) (n (q19 188267739 189398739 190533219 191671179) (q19 192812619 193957539 195105939 196257819))))) (n (n (n (n (q19 197413179 198572019 199734339 200900139) (q19 202069419 203242179 204418419 205598139)) (n (q19 206781339 207968019 209158179 210351819) (q19 211548939 212749539 213953619 215161179))) (n (n (q19 216372219 217586739 218804739 220026219) (q19 221251179 222479619 223711539 224946939)) (n (q19 226185819 227428179 228674019 229923339) (q19 231176139 232432419 233692179 234955419)))) (n (n (n (q19 236222139 237492339 238766019 240043179) (q19 241323819 242607939 243895539 245186619)) (n (q19 246481179 247779219 249080739 250385739) (q19 251694219 253006179 254321619 255640539))) (n (n (q19 256962939 258288819 259618179 260951019) (q19 262287339 263627139 264970419 266317179)) (n (q19 267667419 269021139 270378339 271739019) (q19 273103179 274470819 275841939 277216539)))))))) (n (n (n (n (n (n (n (q19 278594619 279976179 281361219 282749739) (q19 284141739 285537219 286936179 288338619)) (n (q19 289744539 291153939 292566819 293983179) (q19 295403019 296826339 298253139 299683419))) (n (n (q19 301117179 302554419 303995139 305439339) (q19 306887019 308338179 309792819 311250939)) (n (q19 312712539 314177619 315646179 317118219) (q19 318593739 320072739 321555219 323041179)))) (n (n (n (q19 324530619 326023539 327519939 329019819) (q19 330523179 332030019 333540339 335054139)) (n (q19 336571419 338092179 339616419 341144139) (q19 342675339 344210019 345748179 347289819))) (n (n (q19 348834939 350383539 351935619 353491179) (q19 355050219 356612739 358178739 359748219)) (n (q19 361321179 362897619 364477539 366060939) (q19 367647819 369238179 370832019 372429339))))) (n (n (n (n (q19 374030139 375634419 377242179 378853419) (q19 380468139 382086339 383708019 385333179)) (n (q19 386961819 388593939 390229539 391868619) (q19 393511179 395157219 396806739 398459739))) (n (n (q19 400116219 401776179 403439619 405106539) (q19 406776939 408450819 410128179 411809019)) (n (q19 413493339 415181139 416872419 418567179) (q19 420265419 421967139 423672339 425381019)))) (n (n (n (q19 427093179 428808819 430527939 432250539) (q19 433976619 435706179 437439219 439175739)) (n (q19 440915739 442659219 444406179 446156619) (q19 447910539 449667939 451428819 453193179))) (n (n (q19 454961019 456732339 458507139 460285419) (q19 462067179 463852419 465641139 467433339)) (n (q19 469229019 471028179 472830819 474636939) (q19 476446539 478259619 480076179 481896219)))))) (n (n (n (n (n (q19 483719739 485546739 487377219 489211179) (q19 491048619 492889539 494733939 496581819)) (n (q19 498433179 500288019 502146339 504008139) (q19 505873419 507742179 509614419 511490139))) (n (n (q19 513369339 515252019 517138179 519027819) (q19 520920939 522817539 524717619 526621179)) (n (q19 528528219 530438739 532352739 534270219) (q19 536191179 538115619 540043539 541974939)))) (n (n (n (q19 543909819 545848179 547790019 549735339) (q19 551684139 553636419 555592179 557551419)) (n (q19 559514139 561480339 563450019 565423179) (q19 567399819 569379939 571363539 573350619))) (n (n (q19 575341179 577335219 579332739 581333739) (q19 583338219 585346179 587357619 589372539)) (n (q19 591390939 593412819 595438179 597467019) (q19 599499339 601535139 603574419 605617179))))) (n (n (n (n (q19 607663419 609713139 611766339 613823019) (q19 615883179 617946819 620013939 622084539)) (n (q19 624158619 626236179 628317219 630401739) (q19 632489739 634581219 636676179 638774619))) (n (n (q19 640876539 642981939 645090819 647203179) (q19 649319019 651438339 653561139 655687419)) (n (q19 657817179 659950419 662087139 664227339) (q19 666371019 668518179 670668819 672822939)))) (n (n (n (q19 674980539 677141619 679306179 681474219) (q19 683645739 685820739 687999219 690181179)) (n (q19 692366619 694555539 696747939 698943819) (q19 701143179 703346019 705552339 707762139))) (n (n (q19 709975419 712192179 714412419 716636139) (q19 718863339 721094019 723328179 725565819)) (n (q19 727806939 730051539 732299619 734551179) (q19 736806219 739064739 741326739 743592219))))))) (n (n (n (n (n (n (q19 745861179 748133619 750409539 752688939) (q19 754971819 757258179 759548019 761841339)) (n (q19 764138139 766438419 768742179 771049419) (q19 773360139 775674339 777992019 780313179))) (n (n (q19 782637819 784965939 787297539 789632619) (q19 791971179 794313219 796658739 799007739)) (n (q19 801360219 803716179 806075619 808438539) (q19 810804939 813174819 815548179 817925019)))) (n (n (n (q19 820305339 822689139 825076419 827467179) (q19 829861419 832259139 834660339 837065019)) (n (q19 839473179 841884819 844299939 846718539) (q19 849140619 851566179 853995219 856427739))) (n (n (q19 858863739 861303219 863746179 866192619) (q19 868642539 871095939 873552819 876013179)) (n (q19 878477019 880944339 883415139 885889419) (q19 888367179 890848419 893333139 895821339))))) (n (n (n (n (q19 898313019 900808179 903306819 905808939) (q19 908314539 910823619 913336179 915852219)) (n (q19 918371739 920894739 923421219 925951179) (q19 928484619 931021539 933561939 936105819))) (n (n (q19 938653179 941204019 943758339 946316139) (q19 948877419 951442179 954010419 956582139)) (n (q19 959157339 961736019 964318179 966903819) (q19 969492939 972085539 974681619 977281179)))) (n (n (n (q19 979884219 982490739 985100739 987714219) (q19 990331179 992951619 995575539 998202939)) (n (q19 1000833819 1003468179 1006106019 1008747339) (q19 1011392139 1014040419 1016692179 1019347419))) (n (n (q19 1022006139 1024668339 1027334019 1030003179) (q19 1032675819 1035351939 1038031539 1040714619)) (n (q19 1043401179 1046091219 1048784739 1051481739) (q19 1054182219 1056886179 1059593619 1062304539)))))) (n (n (n (n (n (q19 1065018939 1067736819 1070458179 1073183019) (q19 1075911339 1078643139 1081378419 1084117179)) (n (q19 1086859419 1089605139 1092354339 1095107019) (q19 1097863179 1100622819 1103385939 1106152539))) (n (n (q19 1108922619 1111696179 1114473219 1117253739) (q19 1120037739 1122825219 1125616179 1128410619)) (n (q19 1131208539 1134009939 1136814819 1139623179) (q19 1142435019 1145250339 1148069139 1150891419)))) (n (n (n (q19 1153717179 1156546419 1159379139 1162215339) (q19 1165055019 1167898179 1170744819 1173594939)) (n (q19 1176448539 1179305619 1182166179 1185030219) (q19 1187897739 1190768739 1193643219 1196521179))) (n (n (q19 1199402619 1202287539 1205175939 1208067819) (q19 1210963179 1213862019 1216764339 1219670139)) (n (q19 1222579419 1225492179 1228408419 1231328139) (q19 1234251339 1237178019 1240108179 1243041819))))) (n (n (n (n (q19 1245978939 1248919539 1251863619 1254811179) (q19 1257762219 1260716739 1263674739 1266636219)) (n (q19 1269601179 1272569619 1275541539 1278516939) (q19 1281495819 1284478179 1287464019 1290453339))) (n (n (q19 1293446139 1296442419 1299442179 1302445419) (q19 1305452139 1308462339 1311476019 1314493179)) (n (q19 1317513819 1320537939 1323565539 1326596619) (q19 1329631179 1332669219 1335710739 1338755739)))) (n (n (n (q19 1341804219 1344856179 1347911619 1350970539) (q19 1354032939 1357098819 1360168179 1363241019)) (n (q19 1366317339 1369397139 1372480419 1375567179) (q19 1378657419 1381751139 1384848339 1387949019))) (n (n (q19 1391053179 1394160819 1397271939 1400386539) (q19 1403504619 1406626179 1409751219 1412879739)) (n (q19 1416011739 1419147219 1422286179 1425428619) (q19 1428574539 1431723939 1434876819 1438033179)))))))))
theorem rank_eq_116_57 : buildWUTables 116 57 = (baseRank_116_57, tailRank_116_57) := by decide +kernel
private theorem baseStats_116_57 : tailBase 116 57 = (201840, 16449670, 13554658, 1450691650) := by decide +kernel
private theorem plateStats_116_57 : tailPlate 116 57 = (3480, 268511) := by decide +kernel
theorem groupStats_372_116_57 : statsWU 372 116 57 = (1096200, 234673510, 82561985, 59619866050) :=
  statsWU_of_cached (by decide) baseStats_116_57 plateStats_116_57 (by decide +kernel)
theorem groupStats_373_116_57 : statsWU 373 116 57 = (1099680, 235971550, 82830496, 60104034970) :=
  statsWU_of_cached (by decide) baseStats_116_57 plateStats_116_57 (by decide +kernel)

def baseRank_116_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData590
def tailRank_116_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData305
theorem rank_eq_116_58 : buildWUTables 116 58 = (baseRank_116_58, tailRank_116_58) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_116_58
private theorem baseStats_116_58 : tailBase 116 58 = (201898, 16454687, 13561386, 1451141875) := by decide +kernel
private theorem plateStats_116_58 : tailPlate 116 58 = (3481, 268627) := by decide +kernel
theorem groupStats_373_116_58 : statsWU 373 116 58 = (1099996, 236039648, 82867152, 60121339604) :=
  statsWU_of_cached (by decide) baseStats_116_58 plateStats_116_58 (by decide +kernel)
theorem groupStats_383_116_58 : statsWU 383 116 58 = (1134806, 249215233, 85553422, 65108585709) :=
  statsWU_of_cached (by decide) baseStats_116_58 plateStats_116_58 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece19

section BundlePiece20

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q20 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_117_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData592
def tailRank_117_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData292
theorem rank_eq_117_54 : buildWUTables 117 54 = (baseRank_117_54, tailRank_117_54) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_117_54
private theorem baseStats_117_54 : tailBase 117 54 = (205920, 16922400, 13896300, 1505169600) := by decide +kernel
private theorem plateStats_117_54 : tailPlate 117 54 = (3520, 273240) := by decide +kernel
theorem groupStats_340_117_54 : statsWU 340 117 54 = (994400, 197090080, 75102060, 45970316480) :=
  statsWU_of_cached (by decide) baseStats_117_54 plateStats_117_54 (by decide +kernel)

def baseRank_117_56 : BTree Nat := (n (n (n (n (n (n (n (n (q20 0 3533 7121 10768) (q20 17940 25223 32618 43530)) (n (q20 54604 65842 80585 95539) (q20 110706 129363 148277 167450))) (n (n (q20 190095 213040 236287 262985) (q20 290023 317403 348210 379394)) (n (q20 410957 445920 481294 517081) (q20 556238 595837 635880 679260)))) (n (n (n (q20 723110 767432 815055 863173) (q20 911788 963665 1016059 1068972)) (n (q20 1125105 1181774 1238981 1299363) (q20 1360297 1421785 1486400 1551580))) (n (n (q20 1617327 1686150 1755548 1825523) (q20 1898520 1972099 2046262 2123390)) (n (q20 2201104 2279406 2360614 2442410) (q20 2524798 2610031 2695855 2782272))))) (n (n (n (n (q20 2871475 2961268 3051658 3144770) (q20 3238475 3332776 3429740 3527295)) (n (q20 3625450 3726204 3827552 3929499) (q20 4033986 4139065 4244747 4352905))) (n (n (q20 4461658 4571013 4682785 4795150) (q20 4908121 5023445 5139365 5255890)) (n (q20 5374709 5494122 5614144 5736396) (q20 5859245 5982702 6108330 6234553)))) (n (n (n (q20 6361388 6490330 6619870 6750021) (q20 6882220 7015015 7148425 7283819)) (n (q20 7419812 7556419 7694951 7834080) (q20 7973827 8115435 8257643 8400468))) (n (n (q20 8545095 8690320 8836166 8983750) (q20 9131935 9280740 9431224 9582307)) (n (q20 9734014 9887336 10041260 10195807) (q20 10351910 10508613 10665943 10824765)))))) (n (n (n (n (n (q20 10984190 11144241 11305725 11467810) (q20 11630525 11794609 11959297 12124614)) (n (q20 12291241 12458470 12626332 12795440) (q20 12965153 13135498 13307030 13479165))) (n (n (q20 13651936 13825830 14000330 14175465) (q20 14351664 14528467 14705909 14884351)) (n (q20 15063400 15243087 15423715 15604948) (q20 15786823 15969575 16152935 16336936)))) (n (n (n (q20 16521755 16707180 16893250 17080074) (q20 17267507 17455584 17644356 17833735)) (n (q20 18023762 18214420 18405688 18597603) (q20 18790090 18983186 19176871 19371127))) (n (n (q20 19565934 19761330 19957239 20153699) (q20 20350691 20548196 20746196 20944673)) (n (q20 21143609 21342987 21542790 21743001) (q20 21943604 22144583 22345922 22547606))))) (n (n (n (n (q20 22749620 22951949 23154579 23357496) (q20 23560686 23764136 23967833 24171764)) (n (q20 24375917 24580280 24784841 24989589) (q20 25194513 25399602 25604846 25810235))) (n (n (q20 26015759 26221409 26427176 26633051) (q20 26839026 27045093 27251244 27457472)) (n (q20 27663770 27870131 28076549 28283018) (q20 28489532 28696086 28902675 29109294)))) (n (n (n (q20 29315939 29522606 29729291 29935991) (q20 30142703 30349424 30556152 30762885)) (n (q20 30969621 31176359 31383098 31589837) (q20 31796576 32003315 32210054 32416793))) (n (n (q20 32623532 32830271 33037010 33243749) (q20 33450488 33657227 33863966 34070705)) (n (q20 34277444 34484183 34690922 34897661) (q20 35104400 35311139 35517878 35724617))))))) (n (n (n (n (n (n (q20 35931356 36138095 36344834 36551573) (q20 36758312 36965051 37171790 37378529)) (n (q20 37585268 37792007 37998746 38205485) (q20 38412224 38618963 38825702 39032441))) (n (n (q20 39239180 39445919 39652658 39859397) (q20 40066136 40272875 40479614 40686353)) (n (q20 40893092 41099831 41306570 41513309) (q20 41720048 41926787 42133526 42340265)))) (n (n (n (q20 42547004 42753743 42960482 43167221) (q20 43373960 43580699 43787438 43994177)) (n (q20 44200916 44407655 44614394 44821133) (q20 45027872 45234611 45441350 45648089))) (n (n (q20 45854828 46061567 46268306 46475045) (q20 46681784 46888523 47095262 47302001)) (n (q20 47508740 47715479 47922218 48128957) (q20 48335696 48542435 48749174 48955913))))) (n (n (n (n (q20 49162652 49369391 49576130 49782869) (q20 49989608 50196347 50403086 50609825)) (n (q20 50816564 51023303 51230042 51436781) (q20 51643520 51850259 52056998 52263737))) (n (n (q20 52470476 52677215 52883954 53090693) (q20 53297432 53504171 53710910 53917649)) (n (q20 54124388 54331127 54537866 54744605) (q20 54951344 55158083 55364822 55571561)))) (n (n (n (q20 55778300 55985039 56191778 56398517) (q20 56605256 56811995 57018734 57225473)) (n (q20 57432212 57638951 57845690 58052429) (q20 58259168 58465907 58672646 58879385))) (n (n (q20 59086124 59292863 59499602 59706341) (q20 59913080 60119819 60326558 60533297)) (n (q20 60740036 60946775 61153514 61360253) (q20 61566992 61773731 61980470 62187209)))))) (n (n (n (n (n (q20 62393948 62600687 62807426 63014165) (q20 63220904 63427643 63634382 63841121)) (n (q20 64047860 64254599 64461338 64668077) (q20 64874816 65081555 65288294 65495033))) (n (n (q20 65701772 65908511 66115250 66321989) (q20 66528728 66735467 66942206 67148945)) (n (q20 67355684 67562423 67769162 67975901) (q20 68182640 68389379 68596118 68802857)))) (n (n (n (q20 69009596 69216335 69423074 69629813) (q20 69836552 70043291 70250030 70456769)) (n (q20 70663508 70870247 71076986 71283725) (q20 71490464 71697203 71903942 72110681))) (n (n (q20 72317420 72524159 72730898 72937637) (q20 73144376 73351115 73557854 73764593)) (n (q20 73971332 74178071 74384810 74591549) (q20 74798288 75005027 75211766 75418505))))) (n (n (n (n (q20 75625244 75831983 76038722 76245461) (q20 76452200 76658939 76865678 77072417)) (n (q20 77279156 77485895 77692634 77899373) (q20 78106112 78312851 78519590 78726329))) (n (n (q20 78933068 79139807 79346546 79553285) (q20 79760024 79966763 80173502 80380241)) (n (q20 80586980 80793719 81000458 81207197) (q20 81413936 81620675 81827414 82034153)))) (n (n (n (q20 82240892 82447631 82654370 82861109) (q20 83067848 83274587 83481326 83688065)) (n (q20 83894804 84101543 84308282 84515021) (q20 84721760 84928499 85135238 85341977))) (n (n (q20 85548716 85755455 85962194 86168933) (q20 86375672 86582411 86789150 86995889)) (n (q20 87202628 87409367 87616106 87822845) (q20 88029584 88236323 88443062 88649801)))))))) (n (n (n (n (n (n (n (q20 88856540 89063279 89270018 89476757) (q20 89683496 89890235 90096974 90303713)) (n (q20 90510452 90717191 90923930 91130669) (q20 91337408 91544147 91750886 91957625))) (n (n (q20 92164364 92371103 92577842 92784581) (q20 92991320 93198059 93404798 93611537)) (n (q20 93818276 94025015 94231754 94438493) (q20 94645232 94851971 95058710 95265449)))) (n (n (n (q20 95472188 95678927 95885666 96092405) (q20 96299144 96505883 96712622 96919361)) (n (q20 97126100 97332839 97539578 97746317) (q20 97953056 98159795 98366534 98573273))) (n (n (q20 98780012 98986751 99193490 99400229) (q20 99606968 99813707 100020446 100227185)) (n (q20 100433924 100640663 100847402 101054141) (q20 101260880 101467619 101674358 101881097))))) (n (n (n (n (q20 102087836 102294575 102501314 102708053) (q20 102914792 103121531 103328270 103535009)) (n (q20 103741748 103948487 104155226 104361965) (q20 104568704 104775443 104982182 105188921))) (n (n (q20 105395660 105602399 105809138 106015877) (q20 106222616 106429355 106636094 106842833)) (n (q20 107049572 107256311 107463050 107669789) (q20 107876528 108083267 108290006 108496745)))) (n (n (n (q20 108703484 108910223 109116962 109323701) (q20 109530440 109737179 109943918 110150657)) (n (q20 110357396 110564135 110770874 110977613) (q20 111184352 111391091 111597830 111804569))) (n (n (q20 112011308 112218047 112424786 112631525) (q20 112838264 113045003 113251742 113458481)) (n (q20 113665220 113871959 114078698 114285437) (q20 114492176 114698915 114905654 115112393)))))) (n (n (n (n (n (q20 115319132 115525871 115732610 115939349) (q20 116146088 116352827 116559566 116766305)) (n (q20 116973044 117179783 117386522 117593261) (q20 117800000 118006739 118213478 118420217))) (n (n (q20 118626956 118833695 119040434 119247173) (q20 119453912 119660651 119867390 120074129)) (n (q20 120280868 120487607 120694346 120901085) (q20 121107824 121314563 121521302 121728041)))) (n (n (n (q20 121934780 122141519 122348258 122554997) (q20 122761736 122968475 123175214 123381953)) (n (q20 123588692 123795431 124002170 124208909) (q20 124415648 124622387 124829126 125035865))) (n (n (q20 125242604 125449343 125656082 125862821) (q20 126069560 126276299 126483038 126689777)) (n (q20 126896516 127103255 127309994 127516733) (q20 127723472 127930211 128136950 128343689))))) (n (n (n (n (q20 128550428 128757167 128963906 129170645) (q20 129377384 129584123 129790862 129997601)) (n (q20 130204340 130411079 130617818 130824557) (q20 131031296 131238035 131444774 131651513))) (n (n (q20 131858252 132064991 132271730 132478469) (q20 132685208 132891947 133098686 133305425)) (n (q20 133512164 133718903 133925642 134132381) (q20 134339120 134545859 134752598 134959337)))) (n (n (n (q20 135166076 135372815 135579554 135786293) (q20 135993032 136199771 136406510 136613249)) (n (q20 136819988 137026727 137233466 137440205) (q20 137646944 137853683 138060422 138267161))) (n (n (q20 138473900 138680639 138887378 139094117) (q20 139300856 139507595 139714334 139921073)) (n (q20 140127812 140334551 140541290 140748029) (q20 140954768 141161507 141368246 141574985))))))) (n (n (n (n (n (n (q20 141781724 141988463 142195202 142401941) (q20 142608680 142815419 143022158 143228897)) (n (q20 143435636 143642375 143849114 144055853) (q20 144262592 144469331 144676070 144882809))) (n (n (q20 145089548 145296287 145503026 145709765) (q20 145916504 146123243 146329982 146536721)) (n (q20 146743460 146950199 147156938 147363677) (q20 147570416 147777155 147983894 148190633)))) (n (n (n (q20 148397372 148604111 148810850 149017589) (q20 149224328 149431067 149637806 149844545)) (n (q20 150051284 150258023 150464762 150671501) (q20 150878240 151084979 151291718 151498457))) (n (n (q20 151705196 151911935 152118674 152325413) (q20 152532152 152738891 152945630 153152369)) (n (q20 153359108 153565847 153772586 153979325) (q20 154186064 154392803 154599542 154806281))))) (n (n (n (n (q20 155013020 155219759 155426498 155633237) (q20 155839976 156046715 156253454 156460193)) (n (q20 156666932 156873671 157080410 157287149) (q20 157493888 157700627 157907366 158114105))) (n (n (q20 158320844 158527583 158734322 158941061) (q20 159147800 159354539 159561278 159768017)) (n (q20 159974756 160181495 160388234 160594973) (q20 160801712 161008451 161215190 161421929)))) (n (n (n (q20 161628668 161835407 162042146 162248885) (q20 162455624 162662363 162869102 163075841)) (n (q20 163282580 163489319 163696058 163902797) (q20 164109536 164316275 164523014 164729753))) (n (n (q20 164936492 165143231 165349970 165556709) (q20 165763448 165970187 166176926 166383665)) (n (q20 166590404 166797143 167003882 167210621) (q20 167417360 167624099 167830838 168037577)))))) (n (n (n (n (n (q20 168244316 168451055 168657794 168864533) (q20 169071272 169278011 169484750 169691489)) (n (q20 169898228 170104967 170311706 170518445) (q20 170725184 170931923 171138662 171345401))) (n (n (q20 171552140 171758879 171965618 172172357) (q20 172379096 172585835 172792574 172999313)) (n (q20 173206052 173412791 173619530 173826269) (q20 174033008 174239747 174446486 174653225)))) (n (n (n (q20 174859964 175066703 175273442 175480181) (q20 175686920 175893659 176100398 176307137)) (n (q20 176513876 176720615 176927354 177134093) (q20 177340832 177547571 177754310 177961049))) (n (n (q20 178167788 178374527 178581266 178788005) (q20 178994744 179201483 179408222 179614961)) (n (q20 179821700 180028439 180235178 180441917) (q20 180648656 180855395 181062134 181268873))))) (n (n (n (n (q20 181475612 181682351 181889090 182095829) (q20 182302568 182509307 182716046 182922785)) (n (q20 183129524 183336263 183543002 183749741) (q20 183956480 184163219 184369958 184576697))) (n (n (q20 184783436 184990175 185196914 185403653) (q20 185610392 185817131 186023870 186230609)) (n (q20 186437348 186644087 186850826 187057565) (q20 187264304 187471043 187677782 187884521)))) (n (n (n (q20 188091260 188297999 188504738 188711477) (q20 188918216 189124955 189331694 189538433)) (n (q20 189745172 189951911 190158650 190365389) (q20 190572128 190778867 190985606 191192345))) (n (n (q20 191399084 191605823 191812562 192019301) (q20 192226040 192432779 192639518 192846257)) (n (q20 193052996 193259735 193466474 193673213) (q20 193879952 194086691 194293430 194500169)))))))))
def tailRank_117_56 : BTree Nat := (n (n (n (n (n (n (n (n (q20 0 1 4 10) (q20 21 39 66 105)) (n (q20 159 231 325 445) (q20 595 780 1005 1275))) (n (n (q20 1596 1974 2415 2926) (q20 3514 4186 4950 5814)) (n (q20 6786 7875 9090 10440) (q20 11935 13585 15400 17391)))) (n (n (n (q20 19569 21945 24531 27339) (q20 30381 33670 37219 41041)) (n (q20 45150 49560 54285 59340) (q20 64740 70500 76636 83164))) (n (n (q20 90100 97461 105264 113526) (q20 122265 131499 141246 151525)) (n (q20 162355 173755 185744 198342) (q20 211567 225440 239979 255205))))) (n (n (n (n (q20 271136 287794 305196 323365) (q20 342318 362077 382660 404089)) (n (q20 426381 449559 473640 498646) (q20 524595 551509 579405 608306))) (n (n (q20 638229 669196 701225 734338) (q20 768552 803890 840369 878011)) (n (q20 916834 956860 998106 1040595) (q20 1084344 1129375 1175706 1223359)))) (n (n (n (q20 1272351 1322705 1374438 1427572) (q20 1482125 1538119 1595571 1654504)) (n (q20 1714935 1776886 1840375 1905424) (q20 1972050 2040276 2110119 2181601))) (n (n (q20 2254740 2329558 2406072 2484305) (q20 2564274 2646001 2729504 2814805)) (n (q20 2901921 2990875 3081684 3174370) (q20 3268951 3365449 3463881 3564270)))))) (n (n (n (n (n (q20 3666633 3770992 3877365 3985774) (q20 4096236 4208774 4323405 4440151)) (n (q20 4559030 4680064 4803270 4928671) (q20 5056284 5186131 5318230 5452603))) (n (n (q20 5589267 5728245 5869554 6013216) (q20 6159249 6307675 6458511 6611780)) (n (q20 6767499 6925690 7086371 7249564) (q20 7415286 7583560 7754403 7927837)))) (n (n (n (q20 8103880 8282554 8463876 8647869) (q20 8834550 9023941 9216060 9410929)) (n (q20 9608565 9808991 10012224 10218286) (q20 10427195 10638972 10853635 11071205))) (n (n (q20 11291700 11515140 11741544 11970931) (q20 12203320 12438730 12677179 12918685)) (n (q20 13163266 13410939 13661721 13915629) (q20 14172679 14432887 14696269 14962840))))) (n (n (n (n (q20 15232615 15505609 15781836 16061310) (q20 16344045 16630054 16919350 17211946)) (n (q20 17507854 17807086 18109654 18415569) (q20 18724842 19037484 19353505 19672915))) (n (n (q20 19995724 20321941 20651575 20984635) (q20 21321129 21661065 22004451 22351294)) (n (q20 22701601 23055379 23412634 23773372) (q20 24137599 24505320 24876540 25251264)))) (n (n (n (q20 25629496 26011240 26396500 26785279) (q20 27177580 27573406 27972759 28375641)) (n (q20 28782054 29191999 29605477 30022489) (q20 30443035 30867115 31294729 31725877))) (n (n (q20 32160559 32598775 33040525 33485809) (q20 33934627 34386979 34842865 35302285)) (n (q20 35765239 36231727 36701749 37175305) (q20 37652395 38133019 38617177 39104869))))))) (n (n (n (n (n (n (q20 39596095 40090855 40589149 41090977) (q20 41596339 42105235 42617665 43133629)) (n (q20 43653127 44176159 44702725 45232825) (q20 45766459 46303627 46844329 47388565))) (n (n (q20 47936335 48487639 49042477 49600849) (q20 50162755 50728195 51297169 51869677)) (n (q20 52445719 53025295 53608405 54195049) (q20 54785227 55378939 55976185 56576965)))) (n (n (n (q20 57181279 57789127 58400509 59015425) (q20 59633875 60255859 60881377 61510429)) (n (q20 62143015 62779135 63418789 64061977) (q20 64708699 65358955 66012745 66670069))) (n (n (q20 67330927 67995319 68663245 69334705) (q20 70009699 70688227 71370289 72055885)) (n (q20 72745015 73437679 74133877 74833609) (q20 75536875 76243675 76954009 77667877))))) (n (n (n (n (q20 78385279 79106215 79830685 80558689) (q20 81290227 82025299 82763905 83506045)) (n (q20 84251719 85000927 85753669 86509945) (q20 87269755 88033099 88799977 89570389))) (n (n (q20 90344335 91121815 91902829 92687377) (q20 93475459 94267075 95062225 95860909)) (n (q20 96663127 97468879 98278165 99090985) (q20 99907339 100727227 101550649 102377605)))) (n (n (n (q20 103208095 104042119 104879677 105720769) (q20 106565395 107413555 108265249 109120477)) (n (q20 109979239 110841535 111707365 112576729) (q20 113449627 114326059 115206025 116089525))) (n (n (q20 116976559 117867127 118761229 119658865) (q20 120560035 121464739 122372977 123284749)) (n (q20 124200055 125118895 126041269 126967177) (q20 127896619 128829595 129766105 130706149)))))) (n (n (n (n (n (q20 131649727 132596839 133547485 134501665) (q20 135459379 136420627 137385409 138353725)) (n (q20 139325575 140300959 141279877 142262329) (q20 143248315 144237835 145230889 146227477))) (n (n (q20 147227599 148231255 149238445 150249169) (q20 151263427 152281219 153302545 154327405)) (n (q20 155355799 156387727 157423189 158462185) (q20 159504715 160550779 161600377 162653509)))) (n (n (n (q20 163710175 164770375 165834109 166901377) (q20 167972179 169046515 170124385 171205789)) (n (q20 172290727 173379199 174471205 175566745) (q20 176665819 177768427 178874569 179984245))) (n (n (q20 181097455 182214199 183334477 184458289) (q20 185585635 186716515 187850929 188988877)) (n (q20 190130359 191275375 192423925 193576009) (q20 194731627 195890779 197053465 198219685))))) (n (n (n (n (q20 199389439 200562727 201739549 202919905) (q20 204103795 205291219 206482177 207676669)) (n (q20 208874695 210076255 211281349 212489977) (q20 213702139 214917835 216137065 217359829))) (n (n (q20 218586127 219815959 221049325 222286225) (q20 223526659 224770627 226018129 227269165)) (n (q20 228523735 229781839 231043477 232308649) (q20 233577355 234849595 236125369 237404677)))) (n (n (n (q20 238687519 239973895 241263805 242557249) (q20 243854227 245154739 246458785 247766365)) (n (q20 249077479 250392127 251710309 253032025) (q20 254357275 255686059 257018377 258354229))) (n (n (q20 259693615 261036535 262382989 263732977) (q20 265086499 266443555 267804145 269168269)) (n (q20 270535927 271907119 273281845 274660105) (q20 276041899 277427227 278816089 280208485)))))))) (n (n (n (n (n (n (n (q20 281604415 283003879 284406877 285813409) (q20 287223475 288637075 290054209 291474877)) (n (q20 292899079 294326815 295758085 297192889) (q20 298631227 300073099 301518505 302967445))) (n (n (q20 304419919 305875927 307335469 308798545) (q20 310265155 311735299 313208977 314686189)) (n (q20 316166935 317651215 319139029 320630377) (q20 322125259 323623675 325125625 326631109)))) (n (n (n (q20 328140127 329652679 331168765 332688385) (q20 334211539 335738227 337268449 338802205)) (n (q20 340339495 341880319 343424677 344972569) (q20 346523995 348078955 349637449 351199477))) (n (n (q20 352765039 354334135 355906765 357482929) (q20 359062627 360645859 362232625 363822925)) (n (q20 365416759 367014127 368615029 370219465) (q20 371827435 373438939 375053977 376672549))))) (n (n (n (n (q20 378294655 379920295 381549469 383182177) (q20 384818419 386458195 388101505 389748349)) (n (q20 391398727 393052639 394710085 396371065) (q20 398035579 399703627 401375209 403050325))) (n (n (q20 404728975 406411159 408096877 409786129) (q20 411478915 413175235 414875089 416578477)) (n (q20 418285399 419995855 421709845 423427369) (q20 425148427 426873019 428601145 430332805)))) (n (n (n (q20 432067999 433806727 435548989 437294785) (q20 439044115 440796979 442553377 444313309)) (n (q20 446076775 447843775 449614309 451388377) (q20 453165979 454947115 456731785 458519989))) (n (n (q20 460311727 462106999 463905805 465708145) (q20 467514019 469323427 471136369 472952845)) (n (q20 474772855 476596399 478423477 480254089) (q20 482088235 483925915 485767129 487611877)))))) (n (n (n (n (n (q20 489460159 491311975 493167325 495026209) (q20 496888627 498754579 500624065 502497085)) (n (q20 504373639 506253727 508137349 510024505) (q20 511915195 513809419 515707177 517608469))) (n (n (q20 519513295 521421655 523333549 525248977) (q20 527167939 529090435 531016465 532946029)) (n (q20 534879127 536815759 538755925 540699625) (q20 542646859 544597627 546551929 548509765)))) (n (n (n (q20 550471135 552436039 554404477 556376449) (q20 558351955 560330995 562313569 564299677)) (n (q20 566289319 568282495 570279205 572279449) (q20 574283227 576290539 578301385 580315765))) (n (n (q20 582333679 584355127 586380109 588408625) (q20 590440675 592476259 594515377 596558029)) (n (q20 598604215 600653935 602707189 604763977) (q20 606824299 608888155 610955545 613026469))))) (n (n (n (n (q20 615100927 617178919 619260445 621345505) (q20 623434099 625526227 627621889 629721085)) (n (q20 631823815 633930079 636039877 638153209) (q20 640270075 642390475 644514409 646641877))) (n (n (q20 648772879 650907415 653045485 655187089) (q20 657332227 659480899 661633105 663788845)) (n (q20 665948119 668110927 670277269 672447145) (q20 674620555 676797499 678977977 681161989)))) (n (n (n (q20 683349535 685540615 687735229 689933377) (q20 692135059 694340275 696549025 698761309)) (n (q20 700977127 703196479 705419365 707645785) (q20 709875739 712109227 714346249 716586805))) (n (n (q20 718830895 721078519 723329677 725584369) (q20 727842595 730104355 732369649 734638477)) (n (q20 736910839 739186735 741466165 743749129) (q20 746035627 748325659 750619225 752916325))))))) (n (n (n (n (n (n (q20 755216959 757521127 759828829 762140065) (q20 764454835 766773139 769094977 771420349)) (n (q20 773749255 776081695 778417669 780757177) (q20 783100219 785446795 787796905 790150549))) (n (n (q20 792507727 794868439 797232685 799600465) (q20 801971779 804346627 806725009 809106925)) (n (q20 811492375 813881359 816273877 818669929) (q20 821069515 823472635 825879289 828289477)))) (n (n (n (q20 830703199 833120455 835541245 837965569) (q20 840393427 842824819 845259745 847698205)) (n (q20 850140199 852585727 855034789 857487385) (q20 859943515 862403179 864866377 867333109))) (n (n (q20 869803375 872277175 874754509 877235377) (q20 879719779 882207715 884699185 887194189)) (n (q20 889692727 892194799 894700405 897209545) (q20 899722219 902238427 904758169 907281445))))) (n (n (n (n (q20 909808255 912338599 914872477 917409889) (q20 919950835 922495315 925043329 927594877)) (n (q20 930149959 932708575 935270725 937836409) (q20 940405627 942978379 945554665 948134485))) (n (n (q20 950717839 953304727 955895149 958489105) (q20 961086595 963687619 966292177 968900269)) (n (q20 971511895 974127055 976745749 979367977) (q20 981993739 984623035 987255865 989892229)))) (n (n (n (q20 992532127 995175559 997822525 1000473025) (q20 1003127059 1005784627 1008445729 1011110365)) (n (q20 1013778535 1016450239 1019125477 1021804249) (q20 1024486555 1027172395 1029861769 1032554677))) (n (n (q20 1035251119 1037951095 1040654605 1043361649) (q20 1046072227 1048786339 1051503985 1054225165)) (n (q20 1056949879 1059678127 1062409909 1065145225) (q20 1067884075 1070626459 1073372377 1076121829)))))) (n (n (n (n (n (q20 1078874815 1081631335 1084391389 1087154977) (q20 1089922099 1092692755 1095466945 1098244669)) (n (q20 1101025927 1103810719 1106599045 1109390905) (q20 1112186299 1114985227 1117787689 1120593685))) (n (n (q20 1123403215 1126216279 1129032877 1131853009) (q20 1134676675 1137503875 1140334609 1143168877)) (n (q20 1146006679 1148848015 1151692885 1154541289) (q20 1157393227 1160248699 1163107705 1165970245)))) (n (n (n (q20 1168836319 1171705927 1174579069 1177455745) (q20 1180335955 1183219699 1186106977 1188997789)) (n (q20 1191892135 1194790015 1197691429 1200596377) (q20 1203504859 1206416875 1209332425 1212251509))) (n (n (q20 1215174127 1218100279 1221029965 1223963185) (q20 1226899939 1229840227 1232784049 1235731405)) (n (q20 1238682295 1241636719 1244594677 1247556169) (q20 1250521195 1253489755 1256461849 1259437477))))) (n (n (n (n (q20 1262416639 1265399335 1268385565 1271375329) (q20 1274368627 1277365459 1280365825 1283369725)) (n (q20 1286377159 1289388127 1292402629 1295420665) (q20 1298442235 1301467339 1304495977 1307528149))) (n (n (q20 1310563855 1313603095 1316645869 1319692177) (q20 1322742019 1325795395 1328852305 1331912749)) (n (q20 1334976727 1338044239 1341115285 1344189865) (q20 1347267979 1350349627 1353434809 1356523525)))) (n (n (n (q20 1359615775 1362711559 1365810877 1368913729) (q20 1372020115 1375130035 1378243489 1381360477)) (n (q20 1384480999 1387605055 1390732645 1393863769) (q20 1396998427 1400136619 1403278345 1406423605))) (n (n (q20 1409572399 1412724727 1415880589 1419039985) (q20 1422202915 1425369379 1428539377 1431712909)) (n (q20 1434889975 1438070575 1441254709 1444442377) (q20 1447633579 1450828315 1454026585 1457228389)))))))))
theorem rank_eq_117_56 : buildWUTables 117 56 = (baseRank_117_56, tailRank_117_56) := by decide +kernel
private theorem baseStats_117_56 : tailBase 117 56 = (206739, 16993828, 13989548, 1511634338) := by decide +kernel
private theorem plateStats_117_56 : tailPlate 117 56 = (3534, 274835) := by decide +kernel
theorem groupStats_371_117_56 : statsWU 371 117 56 = (1107909, 236879308, 84072473, 60046831298) :=
  statsWU_of_cached (by decide) baseStats_117_56 plateStats_117_56 (by decide +kernel)

def baseRank_118_53 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData595
def tailRank_118_53 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData286
theorem rank_eq_118_53 : buildWUTables 118 53 = (baseRank_118_53, tailRank_118_53) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_118_53
private theorem baseStats_118_53 : tailBase 118 53 = (210276, 17424693, 14271543, 1563044769) := by decide +kernel
private theorem plateStats_118_53 : tailPlate 118 53 = (3564, 278487) := by decide +kernel
theorem groupStats_342_118_53 : statsWU 342 118 53 = (1012176, 201861693, 76931118, 47366503569) :=
  statsWU_of_cached (by decide) baseStats_118_53 plateStats_118_53 (by decide +kernel)
theorem groupStats_343_118_53 : statsWU 343 118 53 = (1015740, 203084145, 77209605, 47785804605) :=
  statsWU_of_cached (by decide) baseStats_118_53 plateStats_118_53 (by decide +kernel)
theorem groupStats_344_118_53 : statsWU 344 118 53 = (1019304, 204310161, 77488092, 48207554109) :=
  statsWU_of_cached (by decide) baseStats_118_53 plateStats_118_53 (by decide +kernel)
theorem groupStats_345_118_53 : statsWU 345 118 53 = (1022868, 205539741, 77766579, 48631759209) :=
  statsWU_of_cached (by decide) baseStats_118_53 plateStats_118_53 (by decide +kernel)

def baseRank_118_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData596
def tailRank_118_54 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData293
theorem rank_eq_118_54 : buildWUTables 118 54 = (baseRank_118_54, tailRank_118_54) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_118_54
theorem groupStats_320_118_54 : statsWU 320 118 54 = (936650, 176415525, 71129960, 38866888775) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_320_118_54

def baseRank_118_55 : BTree Nat := (n (n (n (n (n (n (n (n (q20 0 3583 7220 10918) (q20 18188 25570 33065 44124)) (n (q20 55345 66733 81670 96820) (q20 112185 131084 150242 169662))) (n (n (q20 192597 215835 239379 266416) (q20 293797 321525 352721 384299)) (n (q20 416262 451665 487485 523725) (q20 563374 603472 644022 687947)))) (n (n (n (q20 732350 777234 825456 874182) (q20 923415 975946 1029004 1082592)) (n (q20 1139435 1196825 1254765 1315914) (q20 1377627 1439907 1505347 1571365))) (n (n (q20 1637964 1707671 1777967 1848855) (q20 1922796 1997334 2072472 2150605)) (n (q20 2229340 2308681 2390957 2473840) (q20 2557333 2643702 2730680 2818274))))) (n (n (n (n (q20 2908681 2999702 3091340 3185732) (q20 3280737 3376365 3474681 3573615)) (n (q20 3673170 3775354 3878153 3981579) (q20 4087567 4194175 4301408 4411144))) (n (n (q20 4521497 4632481 4745901 4859943) (q20 4974614 5091662 5209329 5327631)) (n (q20 5448243 5569479 5691348 5815468) (q20 5940209 6065589 6193153 6321343)))) (n (n (n (q20 6450170 6581122 6712697 6844915) (q20 6979191 7114095 7249640 7387184)) (n (q20 7525353 7664169 7804917 7946295) (q20 8088318 8232214 8376737 8521911))) (n (n (q20 8668891 8816503 8964764 9114772) (q20 9265409 9416701 9569673 9723279)) (n (q20 9877538 10033418 10189929 10347099) (q20 10505823 10665183 10825200 10986712)))))) (n (n (n (n (n (q20 11148857 11311665 11475901 11640775) (q20 11806310 11973214 12140753 12308959)) (n (q20 12478467 12648615 12819428 12991484) (q20 13164177 13337541 13512081 13687263))) (n (n (q20 13863114 14040082 14217689 14395971) (q20 14575303 14755279 14935928 15117568)) (n (q20 15299849 15482809 15666693 15851223) (q20 16036430 16222502 16409217 16596615)))) (n (n (n (q20 16784811 16973655 17163180 17353444) (q20 17544353 17735949 17928217 18121135)) (n (q20 18314738 18508954 18703818 18899309) (q20 19095411 19292103 19489421 19687292))) (n (n (q20 19885752 20084781 20284362 20484475) (q20 20685157 20886334 21088043 21290265)) (n (q20 21492982 21696176 21899829 22103924) (q20 22308444 22513372 22718692 22924388))))) (n (n (n (n (q20 23130444 23336845 23543576 23750622) (q20 23957969 24165603 24373510 24581677)) (n (q20 24790091 24998739 25207609 25416689) (q20 25625967 25835432 26045073 26254879))) (n (n (q20 26464840 26674946 26885187 27095554) (q20 27306038 27516630 27727322 27938106)) (n (q20 28148974 28359919 28570934 28782012) (q20 28993147 29204333 29415564 29626835)))) (n (n (n (q20 29838141 30049477 30260839 30472223) (q20 30683625 30895042 31106471 31317909)) (n (q20 31529354 31740804 31952257 32163712) (q20 32375168 32586624 32798080 33009536))) (n (n (q20 33220992 33432448 33643904 33855360) (q20 34066816 34278272 34489728 34701184)) (n (q20 34912640 35124096 35335552 35547008) (q20 35758464 35969920 36181376 36392832))))))) (n (n (n (n (n (n (q20 36604288 36815744 37027200 37238656) (q20 37450112 37661568 37873024 38084480)) (n (q20 38295936 38507392 38718848 38930304) (q20 39141760 39353216 39564672 39776128))) (n (n (q20 39987584 40199040 40410496 40621952) (q20 40833408 41044864 41256320 41467776)) (n (q20 41679232 41890688 42102144 42313600) (q20 42525056 42736512 42947968 43159424)))) (n (n (n (q20 43370880 43582336 43793792 44005248) (q20 44216704 44428160 44639616 44851072)) (n (q20 45062528 45273984 45485440 45696896) (q20 45908352 46119808 46331264 46542720))) (n (n (q20 46754176 46965632 47177088 47388544) (q20 47600000 47811456 48022912 48234368)) (n (q20 48445824 48657280 48868736 49080192) (q20 49291648 49503104 49714560 49926016))))) (n (n (n (n (q20 50137472 50348928 50560384 50771840) (q20 50983296 51194752 51406208 51617664)) (n (q20 51829120 52040576 52252032 52463488) (q20 52674944 52886400 53097856 53309312))) (n (n (q20 53520768 53732224 53943680 54155136) (q20 54366592 54578048 54789504 55000960)) (n (q20 55212416 55423872 55635328 55846784) (q20 56058240 56269696 56481152 56692608)))) (n (n (n (q20 56904064 57115520 57326976 57538432) (q20 57749888 57961344 58172800 58384256)) (n (q20 58595712 58807168 59018624 59230080) (q20 59441536 59652992 59864448 60075904))) (n (n (q20 60287360 60498816 60710272 60921728) (q20 61133184 61344640 61556096 61767552)) (n (q20 61979008 62190464 62401920 62613376) (q20 62824832 63036288 63247744 63459200)))))) (n (n (n (n (n (q20 63670656 63882112 64093568 64305024) (q20 64516480 64727936 64939392 65150848)) (n (q20 65362304 65573760 65785216 65996672) (q20 66208128 66419584 66631040 66842496))) (n (n (q20 67053952 67265408 67476864 67688320) (q20 67899776 68111232 68322688 68534144)) (n (q20 68745600 68957056 69168512 69379968) (q20 69591424 69802880 70014336 70225792)))) (n (n (n (q20 70437248 70648704 70860160 71071616) (q20 71283072 71494528 71705984 71917440)) (n (q20 72128896 72340352 72551808 72763264) (q20 72974720 73186176 73397632 73609088))) (n (n (q20 73820544 74032000 74243456 74454912) (q20 74666368 74877824 75089280 75300736)) (n (q20 75512192 75723648 75935104 76146560) (q20 76358016 76569472 76780928 76992384))))) (n (n (n (n (q20 77203840 77415296 77626752 77838208) (q20 78049664 78261120 78472576 78684032)) (n (q20 78895488 79106944 79318400 79529856) (q20 79741312 79952768 80164224 80375680))) (n (n (q20 80587136 80798592 81010048 81221504) (q20 81432960 81644416 81855872 82067328)) (n (q20 82278784 82490240 82701696 82913152) (q20 83124608 83336064 83547520 83758976)))) (n (n (n (q20 83970432 84181888 84393344 84604800) (q20 84816256 85027712 85239168 85450624)) (n (q20 85662080 85873536 86084992 86296448) (q20 86507904 86719360 86930816 87142272))) (n (n (q20 87353728 87565184 87776640 87988096) (q20 88199552 88411008 88622464 88833920)) (n (q20 89045376 89256832 89468288 89679744) (q20 89891200 90102656 90314112 90525568)))))))) (n (n (n (n (n (n (n (q20 90737024 90948480 91159936 91371392) (q20 91582848 91794304 92005760 92217216)) (n (q20 92428672 92640128 92851584 93063040) (q20 93274496 93485952 93697408 93908864))) (n (n (q20 94120320 94331776 94543232 94754688) (q20 94966144 95177600 95389056 95600512)) (n (q20 95811968 96023424 96234880 96446336) (q20 96657792 96869248 97080704 97292160)))) (n (n (n (q20 97503616 97715072 97926528 98137984) (q20 98349440 98560896 98772352 98983808)) (n (q20 99195264 99406720 99618176 99829632) (q20 100041088 100252544 100464000 100675456))) (n (n (q20 100886912 101098368 101309824 101521280) (q20 101732736 101944192 102155648 102367104)) (n (q20 102578560 102790016 103001472 103212928) (q20 103424384 103635840 103847296 104058752))))) (n (n (n (n (q20 104270208 104481664 104693120 104904576) (q20 105116032 105327488 105538944 105750400)) (n (q20 105961856 106173312 106384768 106596224) (q20 106807680 107019136 107230592 107442048))) (n (n (q20 107653504 107864960 108076416 108287872) (q20 108499328 108710784 108922240 109133696)) (n (q20 109345152 109556608 109768064 109979520) (q20 110190976 110402432 110613888 110825344)))) (n (n (n (q20 111036800 111248256 111459712 111671168) (q20 111882624 112094080 112305536 112516992)) (n (q20 112728448 112939904 113151360 113362816) (q20 113574272 113785728 113997184 114208640))) (n (n (q20 114420096 114631552 114843008 115054464) (q20 115265920 115477376 115688832 115900288)) (n (q20 116111744 116323200 116534656 116746112) (q20 116957568 117169024 117380480 117591936)))))) (n (n (n (n (n (q20 117803392 118014848 118226304 118437760) (q20 118649216 118860672 119072128 119283584)) (n (q20 119495040 119706496 119917952 120129408) (q20 120340864 120552320 120763776 120975232))) (n (n (q20 121186688 121398144 121609600 121821056) (q20 122032512 122243968 122455424 122666880)) (n (q20 122878336 123089792 123301248 123512704) (q20 123724160 123935616 124147072 124358528)))) (n (n (n (q20 124569984 124781440 124992896 125204352) (q20 125415808 125627264 125838720 126050176)) (n (q20 126261632 126473088 126684544 126896000) (q20 127107456 127318912 127530368 127741824))) (n (n (q20 127953280 128164736 128376192 128587648) (q20 128799104 129010560 129222016 129433472)) (n (q20 129644928 129856384 130067840 130279296) (q20 130490752 130702208 130913664 131125120))))) (n (n (n (n (q20 131336576 131548032 131759488 131970944) (q20 132182400 132393856 132605312 132816768)) (n (q20 133028224 133239680 133451136 133662592) (q20 133874048 134085504 134296960 134508416))) (n (n (q20 134719872 134931328 135142784 135354240) (q20 135565696 135777152 135988608 136200064)) (n (q20 136411520 136622976 136834432 137045888) (q20 137257344 137468800 137680256 137891712)))) (n (n (n (q20 138103168 138314624 138526080 138737536) (q20 138948992 139160448 139371904 139583360)) (n (q20 139794816 140006272 140217728 140429184) (q20 140640640 140852096 141063552 141275008))) (n (n (q20 141486464 141697920 141909376 142120832) (q20 142332288 142543744 142755200 142966656)) (n (q20 143178112 143389568 143601024 143812480) (q20 144023936 144235392 144446848 144658304))))))) (n (n (n (n (n (n (q20 144869760 145081216 145292672 145504128) (q20 145715584 145927040 146138496 146349952)) (n (q20 146561408 146772864 146984320 147195776) (q20 147407232 147618688 147830144 148041600))) (n (n (q20 148253056 148464512 148675968 148887424) (q20 149098880 149310336 149521792 149733248)) (n (q20 149944704 150156160 150367616 150579072) (q20 150790528 151001984 151213440 151424896)))) (n (n (n (q20 151636352 151847808 152059264 152270720) (q20 152482176 152693632 152905088 153116544)) (n (q20 153328000 153539456 153750912 153962368) (q20 154173824 154385280 154596736 154808192))) (n (n (q20 155019648 155231104 155442560 155654016) (q20 155865472 156076928 156288384 156499840)) (n (q20 156711296 156922752 157134208 157345664) (q20 157557120 157768576 157980032 158191488))))) (n (n (n (n (q20 158402944 158614400 158825856 159037312) (q20 159248768 159460224 159671680 159883136)) (n (q20 160094592 160306048 160517504 160728960) (q20 160940416 161151872 161363328 161574784))) (n (n (q20 161786240 161997696 162209152 162420608) (q20 162632064 162843520 163054976 163266432)) (n (q20 163477888 163689344 163900800 164112256) (q20 164323712 164535168 164746624 164958080)))) (n (n (n (q20 165169536 165380992 165592448 165803904) (q20 166015360 166226816 166438272 166649728)) (n (q20 166861184 167072640 167284096 167495552) (q20 167707008 167918464 168129920 168341376))) (n (n (q20 168552832 168764288 168975744 169187200) (q20 169398656 169610112 169821568 170033024)) (n (q20 170244480 170455936 170667392 170878848) (q20 171090304 171301760 171513216 171724672)))))) (n (n (n (n (n (q20 171936128 172147584 172359040 172570496) (q20 172781952 172993408 173204864 173416320)) (n (q20 173627776 173839232 174050688 174262144) (q20 174473600 174685056 174896512 175107968))) (n (n (q20 175319424 175530880 175742336 175953792) (q20 176165248 176376704 176588160 176799616)) (n (q20 177011072 177222528 177433984 177645440) (q20 177856896 178068352 178279808 178491264)))) (n (n (n (q20 178702720 178914176 179125632 179337088) (q20 179548544 179760000 179971456 180182912)) (n (q20 180394368 180605824 180817280 181028736) (q20 181240192 181451648 181663104 181874560))) (n (n (q20 182086016 182297472 182508928 182720384) (q20 182931840 183143296 183354752 183566208)) (n (q20 183777664 183989120 184200576 184412032) (q20 184623488 184834944 185046400 185257856))))) (n (n (n (n (q20 185469312 185680768 185892224 186103680) (q20 186315136 186526592 186738048 186949504)) (n (q20 187160960 187372416 187583872 187795328) (q20 188006784 188218240 188429696 188641152))) (n (n (q20 188852608 189064064 189275520 189486976) (q20 189698432 189909888 190121344 190332800)) (n (q20 190544256 190755712 190967168 191178624) (q20 191390080 191601536 191812992 192024448)))) (n (n (n (q20 192235904 192447360 192658816 192870272) (q20 193081728 193293184 193504640 193716096)) (n (q20 193927552 194139008 194350464 194561920) (q20 194773376 194984832 195196288 195407744))) (n (n (q20 195619200 195830656 196042112 196253568) (q20 196465024 196676480 196887936 197099392)) (n (q20 197310848 197522304 197733760 197945216) (q20 198156672 198368128 198579584 198791040)))))))))
def tailRank_118_55 : BTree Nat := (n (n (n (n (n (n (n (n (q20 0 1 4 10) (q20 21 39 66 105)) (n (q20 159 231 325 445) (q20 595 780 1005 1275))) (n (n (q20 1596 1974 2415 2926) (q20 3514 4186 4950 5814)) (n (q20 6786 7875 9090 10440) (q20 11935 13585 15400 17391)))) (n (n (n (q20 19569 21945 24531 27339) (q20 30381 33670 37219 41041)) (n (q20 45150 49560 54285 59340) (q20 64740 70500 76636 83164))) (n (n (q20 90100 97461 105264 113526) (q20 122265 131499 141246 151525)) (n (q20 162355 173754 185742 198337) (q20 211559 225426 239959 255175))))) (n (n (n (n (q20 271096 287739 305126 323274) (q20 342206 361938 382494 403890)) (n (q20 426150 449290 473334 498298) (q20 524206 551074 578926 607778))) (n (n (q20 637654 668570 700550 733610) (q20 767774 803058 839486 877074)) (n (q20 915846 955818 997014 1039450) (q20 1083150 1128130 1174414 1222018)))) (n (n (n (q20 1270966 1321274 1372966 1426058) (q20 1480574 1536530 1593950 1652850)) (n (q20 1713254 1775178 1838646 1903674) (q20 1970286 2038498 2108334 2179810))) (n (n (q20 2252950 2327770 2404294 2482538) (q20 2562526 2644274 2727806 2813138)) (n (q20 2900294 2989290 3080150 3172890) (q20 3267534 3364098 3462606 3563074)))))) (n (n (n (n (n (q20 3665526 3769978 3876454 3984970) (q20 4095550 4208210 4322974 4439858)) (n (q20 4558886 4680074 4803446 4929018) (q20 5056814 5186850 5319150 5453730))) (n (n (q20 5590614 5729818 5871366 6015274) (q20 6161566 6310258 6461374 6614930)) (n (q20 6770950 6929450 7090454 7253978) (q20 7420046 7588674 7759886 7933698)))) (n (n (n (q20 8110134 8289210 8470950 8655370) (q20 8842494 9032338 9224926 9420274)) (n (q20 9618406 9819338 10023093 10229688) (q20 10439145 10651481 10866718 11084873))) (n (n (q20 11305967 11530018 11757046 11987069) (q20 12220107 12456178 12695301 12937495)) (n (q20 13182778 13431168 13682683 13937340) (q20 14195156 14456148 14720332 14987724))))) (n (n (n (n (q20 15258340 15532195 15809304 16089682) (q20 16373343 16660301 16950570 17244163)) (n (q20 17541093 17841373 18145015 18452031) (q20 18762433 19076232 19393439 19714065))) (n (n (q20 20038120 20365614 20696557 21030958) (q20 21368826 21710170 22054998 22403318)) (n (q20 22755138 23110465 23469306 23831668) (q20 24197557 24566979 24939940 25316445)))) (n (n (n (q20 25696499 26080107 26467273 26858001) (q20 27252295 27650158 28051593 28456603)) (n (q20 28865190 29277356 29693103 30112432) (q20 30535344 30961840 31391920 31825584))) (n (n (q20 32262832 32703664 33148080 33596080) (q20 34047664 34502832 34961584 35423920)) (n (q20 35889840 36359344 36832432 37309104) (q20 37789360 38273200 38760624 39251632))))))) (n (n (n (n (n (n (q20 39746224 40244400 40746160 41251504) (q20 41760432 42272944 42789040 43308720)) (n (q20 43831984 44358832 44889264 45423280) (q20 45960880 46502064 47046832 47595184))) (n (n (q20 48147120 48702640 49261744 49824432) (q20 50390704 50960560 51534000 52111024)) (n (q20 52691632 53275824 53863600 54454960) (q20 55049904 55648432 56250544 56856240)))) (n (n (n (q20 57465520 58078384 58694832 59314864) (q20 59938480 60565680 61196464 61830832)) (n (q20 62468784 63110320 63755440 64404144) (q20 65056432 65712304 66371760 67034800))) (n (n (q20 67701424 68371632 69045424 69722800) (q20 70403760 71088304 71776432 72468144)) (n (q20 73163440 73862320 74564784 75270832) (q20 75980464 76693680 77410480 78130864))))) (n (n (n (n (q20 78854832 79582384 80313520 81048240) (q20 81786544 82528432 83273904 84022960)) (n (q20 84775600 85531824 86291632 87055024) (q20 87822000 88592560 89366704 90144432))) (n (n (q20 90925744 91710640 92499120 93291184) (q20 94086832 94886064 95688880 96495280)) (n (q20 97305264 98118832 98935984 99756720) (q20 100581040 101408944 102240432 103075504)))) (n (n (n (q20 103914160 104756400 105602224 106451632) (q20 107304624 108161200 109021360 109885104)) (n (q20 110752432 111623344 112497840 113375920) (q20 114257584 115142832 116031664 116924080))) (n (n (q20 117820080 118719664 119622832 120529584) (q20 121439920 122353840 123271344 124192432)) (n (q20 125117104 126045360 126977200 127912624) (q20 128851632 129794224 130740400 131690160)))))) (n (n (n (n (n (q20 132643504 133600432 134560944 135525040) (q20 136492720 137463984 138438832 139417264)) (n (q20 140399280 141384880 142374064 143366832) (q20 144363184 145363120 146366640 147373744))) (n (n (q20 148384432 149398704 150416560 151438000) (q20 152463024 153491632 154523824 155559600)) (n (q20 156598960 157641904 158688432 159738544) (q20 160792240 161849520 162910384 163974832)))) (n (n (n (q20 165042864 166114480 167189680 168268464) (q20 169350832 170436784 171526320 172619440)) (n (q20 173716144 174816432 175920304 177027760) (q20 178138800 179253424 180371632 181493424))) (n (n (q20 182618800 183747760 184880304 186016432) (q20 187156144 188299440 189446320 190596784)) (n (q20 191750832 192908464 194069680 195234480) (q20 196402864 197574832 198750384 199929520))))) (n (n (n (n (q20 201112240 202298544 203488432 204681904) (q20 205878960 207079600 208283824 209491632)) (n (q20 210703024 211918000 213136560 214358704) (q20 215584432 216813744 218046640 219283120))) (n (n (q20 220523184 221766832 223014064 224264880) (q20 225519280 226777264 228038832 229303984)) (n (q20 230572720 231845040 233120944 234400432) (q20 235683504 236970160 238260400 239554224)))) (n (n (n (q20 240851632 242152624 243457200 244765360) (q20 246077104 247392432 248711344 250033840)) (n (q20 251359920 252689584 254022832 255359664) (q20 256700080 258044080 259391664 260742832))) (n (n (q20 262097584 263455920 264817840 266183344) (q20 267552432 268925104 270301360 271681200)) (n (q20 273064624 274451632 275842224 277236400) (q20 278634160 280035504 281440432 282848944)))))))) (n (n (n (n (n (n (n (q20 284261040 285676720 287095984 288518832) (q20 289945264 291375280 292808880 294246064)) (n (q20 295686832 297131184 298579120 300030640) (q20 301485744 302944432 304406704 305872560))) (n (n (q20 307342000 308815024 310291632 311771824) (q20 313255600 314742960 316233904 317728432)) (n (q20 319226544 320728240 322233520 323742384) (q20 325254832 326770864 328290480 329813680)))) (n (n (n (q20 331340464 332870832 334404784 335942320) (q20 337483440 339028144 340576432 342128304)) (n (q20 343683760 345242800 346805424 348371632) (q20 349941424 351514800 353091760 354672304))) (n (n (q20 356256432 357844144 359435440 361030320) (q20 362628784 364230832 365836464 367445680)) (n (q20 369058480 370674864 372294832 373918384) (q20 375545520 377176240 378810544 380448432))))) (n (n (n (n (q20 382089904 383734960 385383600 387035824) (q20 388691632 390351024 392014000 393680560)) (n (q20 395350704 397024432 398701744 400382640) (q20 402067120 403755184 405446832 407142064))) (n (n (q20 408840880 410543280 412249264 413958832) (q20 415671984 417388720 419109040 420832944)) (n (q20 422560432 424291504 426026160 427764400) (q20 429506224 431251632 433000624 434753200)))) (n (n (n (q20 436509360 438269104 440032432 441799344) (q20 443569840 445343920 447121584 448902832)) (n (q20 450687664 452476080 454268080 456063664) (q20 457862832 459665584 461471920 463281840))) (n (n (q20 465095344 466912432 468733104 470557360) (q20 472385200 474216624 476051632 477890224)) (n (q20 479732400 481578160 483427504 485280432) (q20 487136944 488997040 490860720 492727984)))))) (n (n (n (n (n (q20 494598832 496473264 498351280 500232880) (q20 502118064 504006832 505899184 507795120)) (n (q20 509694640 511597744 513504432 515414704) (q20 517328560 519246000 521167024 523091632))) (n (n (q20 525019824 526951600 528886960 530825904) (q20 532768432 534714544 536664240 538617520)) (n (q20 540574384 542534832 544498864 546466480) (q20 548437680 550412464 552390832 554372784)))) (n (n (n (q20 556358320 558347440 560340144 562336432) (q20 564336304 566339760 568346800 570357424)) (n (q20 572371632 574389424 576410800 578435760) (q20 580464304 582496432 584532144 586571440))) (n (n (q20 588614320 590660784 592710832 594764464) (q20 596821680 598882480 600946864 603014832)) (n (q20 605086384 607161520 609240240 611322544) (q20 613408432 615497904 617590960 619687600))))) (n (n (n (n (q20 621787824 623891632 625999024 628110000) (q20 630224560 632342704 634464432 636589744)) (n (q20 638718640 640851120 642987184 645126832) (q20 647270064 649416880 651567280 653721264))) (n (n (q20 655878832 658039984 660204720 662373040) (q20 664544944 666720432 668899504 671082160)) (n (q20 673268400 675458224 677651632 679848624) (q20 682049200 684253360 686461104 688672432)))) (n (n (n (q20 690887344 693105840 695327920 697553584) (q20 699782832 702015664 704252080 706492080)) (n (q20 708735664 710982832 713233584 715487920) (q20 717745840 720007344 722272432 724541104))) (n (n (q20 726813360 729089200 731368624 733651632) (q20 735938224 738228400 740522160 742819504)) (n (q20 745120432 747424944 749733040 752044720) (q20 754359984 756678832 759001264 761327280))))))) (n (n (n (n (n (n (q20 763656880 765990064 768326832 770667184) (q20 773011120 775358640 777709744 780064432)) (n (q20 782422704 784784560 787150000 789519024) (q20 791891632 794267824 796647600 799030960))) (n (n (q20 801417904 803808432 806202544 808600240) (q20 811001520 813406384 815814832 818226864)) (n (q20 820642480 823061680 825484464 827910832) (q20 830340784 832774320 835211440 837652144)))) (n (n (n (q20 840096432 842544304 844995760 847450800) (q20 849909424 852371632 854837424 857306800)) (n (q20 859779760 862256304 864736432 867220144) (q20 869707440 872198320 874692784 877190832))) (n (n (q20 879692464 882197680 884706480 887218864) (q20 889734832 892254384 894777520 897304240)) (n (q20 899834544 902368432 904905904 907446960) (q20 909991600 912539824 915091632 917647024))))) (n (n (n (n (q20 920206000 922768560 925334704 927904432) (q20 930477744 933054640 935635120 938219184)) (n (q20 940806832 943398064 945992880 948591280) (q20 951193264 953798832 956407984 959020720))) (n (n (q20 961637040 964256944 966880432 969507504) (q20 972138160 974772400 977410224 980051632)) (n (q20 982696624 985345200 987997360 990653104) (q20 993312432 995975344 998641840 1001311920)))) (n (n (n (q20 1003985584 1006662832 1009343664 1012028080) (q20 1014716080 1017407664 1020102832 1022801584)) (n (q20 1025503920 1028209840 1030919344 1033632432) (q20 1036349104 1039069360 1041793200 1044520624))) (n (n (q20 1047251632 1049986224 1052724400 1055466160) (q20 1058211504 1060960432 1063712944 1066469040)) (n (q20 1069228720 1071991984 1074758832 1077529264) (q20 1080303280 1083080880 1085862064 1088646832)))))) (n (n (n (n (n (q20 1091435184 1094227120 1097022640 1099821744) (q20 1102624432 1105430704 1108240560 1111054000)) (n (q20 1113871024 1116691632 1119515824 1122343600) (q20 1125174960 1128009904 1130848432 1133690544))) (n (n (q20 1136536240 1139385520 1142238384 1145094832) (q20 1147954864 1150818480 1153685680 1156556464)) (n (q20 1159430832 1162308784 1165190320 1168075440) (q20 1170964144 1173856432 1176752304 1179651760)))) (n (n (n (q20 1182554800 1185461424 1188371632 1191285424) (q20 1194202800 1197123760 1200048304 1202976432)) (n (q20 1205908144 1208843440 1211782320 1214724784) (q20 1217670832 1220620464 1223573680 1226530480))) (n (n (q20 1229490864 1232454832 1235422384 1238393520) (q20 1241368240 1244346544 1247328432 1250313904)) (n (q20 1253302960 1256295600 1259291824 1262291632) (q20 1265295024 1268302000 1271312560 1274326704))))) (n (n (n (n (q20 1277344432 1280365744 1283390640 1286419120) (q20 1289451184 1292486832 1295526064 1298568880)) (n (q20 1301615280 1304665264 1307718832 1310775984) (q20 1313836720 1316901040 1319968944 1323040432))) (n (n (q20 1326115504 1329194160 1332276400 1335362224) (q20 1338451632 1341544624 1344641200 1347741360)) (n (q20 1350845104 1353952432 1357063344 1360177840) (q20 1363295920 1366417584 1369542832 1372671664)))) (n (n (n (q20 1375804080 1378940080 1382079664 1385222832) (q20 1388369584 1391519920 1394673840 1397831344)) (n (q20 1400992432 1404157104 1407325360 1410497200) (q20 1413672624 1416851632 1420034224 1423220400))) (n (n (q20 1426410160 1429603504 1432800432 1436000944) (q20 1439205040 1442412720 1445623984 1448838832)) (n (q20 1452057264 1455279280 1458504880 1461734064) (q20 1464966832 1468203184 1471443120 1474686640)))))))))
theorem rank_eq_118_55 : buildWUTables 118 55 = (baseRank_118_55, tailRank_118_55) := by decide +kernel
private theorem baseStats_118_55 : tailBase 118 55 = (211456, 17528448, 14405244, 1572514944) := by decide +kernel
private theorem plateStats_118_55 : tailPlate 118 55 = (3584, 280756) := by decide +kernel
theorem groupStats_371_118_55 : statsWU 371 118 55 = (1121792, 240105600, 85717268, 60886822528) :=
  statsWU_of_cached (by decide) baseStats_118_55 plateStats_118_55 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece20

section BundlePiece21

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q21 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_118_56 : BTree Nat := (n (n (n (n (n (n (n (n (q21 0 3590 7235 10940) (q21 18226 25624 33135 44219)) (n (q21 55466 66879 81852 97038) (q21 112439 131385 150591 170058))) (n (n (q21 193052 216350 239952 267060) (q21 294513 322310 353589 385251)) (n (q21 417294 452792 488708 525039) (q21 564795 605001 645653 689697)))) (n (n (n (q21 734220 779217 827570 876428) (q21 925785 978459 1031661 1085384)) (n (q21 1142382 1199928 1258014 1319330) (q21 1381211 1443648 1509267 1575465))) (n (n (q21 1642232 1712130 1782618 1853685) (q21 1927829 2002571 2077899 2156247)) (n (q21 2235198 2314739 2397241 2480349) (q21 2564051 2650653 2737865 2825672))))) (n (n (n (n (q21 2916320 3007578 3099435 3194069) (q21 3289317 3385162 3483725 3582900)) (n (q21 3682676 3785105 3888150 3991794) (q21 4098032 4204884 4312339 4422323))) (n (n (q21 4532925 4644128 4757801 4872090) (q21 4986984 5104283 5222202 5340724)) (n (q21 5461592 5583078 5705171 5829545) (q21 5954541 6080142 6207965 6336408)))) (n (n (n (q21 6465460 6596669 6728502 6860942) (q21 6995480 7130640 7266411 7404215)) (n (q21 7542645 7681684 7822697 7964334) (q21 8106584 8250743 8395530 8540928))) (n (n (q21 8688176 8836050 8984539 9134813) (q21 9285717 9437234 9590477 9744348)) (n (q21 9898836 10054985 10211766 10369162) (q21 10528160 10687788 10848035 11009819)))))) (n (n (n (n (n (q21 11172237 11335272 11499785 11664930) (q21 11830696 11997875 12165690 12334124)) (n (q21 12503912 12674334 12845379 13017713) (q21 13190685 13364278 13539101 13714560))) (n (n (q21 13890644 14067893 14245782 14424294) (q21 14603912 14784168 14965051 15146975)) (n (q21 15329541 15512732 15696905 15881718) (q21 16067160 16253519 16440522 16628152)))) (n (n (n (q21 16816640 17005770 17195531 17386085) (q21 17577285 17769114 17961677 18154884)) (n (q21 18348724 18543233 18738390 18934178) (q21 19130576 19327621 19525238 19723464))) (n (n (q21 19922279 20121665 20321602 20522128) (q21 20723167 20924757 21126879 21329514)) (n (q21 21532644 21736251 21940317 22144825) (q21 22349758 22555099 22760832 22966941))))) (n (n (n (n (q21 23173410 23380224 23587368 23794827) (q21 24002587 24210634 24418954 24627534)) (n (q21 24836361 25045422 25254705 25464198) (q21 25673889 25883767 26093821 26304040))) (n (n (q21 26514414 26724933 26935587 27146367) (q21 27357264 27568269 27779374 27990571)) (n (q21 28201852 28413210 28624638 28836129) (q21 29047677 29259276 29470920 29682604)))) (n (n (n (q21 29894323 30106072 30317847 30529644) (q21 30741459 30953289 31165131 31376982)) (n (q21 31588840 31800703 32012569 32224437) (q21 32436306 32648175 32860044 33071913))) (n (n (q21 33283782 33495651 33707520 33919389) (q21 34131258 34343127 34554996 34766865)) (n (q21 34978734 35190603 35402472 35614341) (q21 35826210 36038079 36249948 36461817))))))) (n (n (n (n (n (n (q21 36673686 36885555 37097424 37309293) (q21 37521162 37733031 37944900 38156769)) (n (q21 38368638 38580507 38792376 39004245) (q21 39216114 39427983 39639852 39851721))) (n (n (q21 40063590 40275459 40487328 40699197) (q21 40911066 41122935 41334804 41546673)) (n (q21 41758542 41970411 42182280 42394149) (q21 42606018 42817887 43029756 43241625)))) (n (n (n (q21 43453494 43665363 43877232 44089101) (q21 44300970 44512839 44724708 44936577)) (n (q21 45148446 45360315 45572184 45784053) (q21 45995922 46207791 46419660 46631529))) (n (n (q21 46843398 47055267 47267136 47479005) (q21 47690874 47902743 48114612 48326481)) (n (q21 48538350 48750219 48962088 49173957) (q21 49385826 49597695 49809564 50021433))))) (n (n (n (n (q21 50233302 50445171 50657040 50868909) (q21 51080778 51292647 51504516 51716385)) (n (q21 51928254 52140123 52351992 52563861) (q21 52775730 52987599 53199468 53411337))) (n (n (q21 53623206 53835075 54046944 54258813) (q21 54470682 54682551 54894420 55106289)) (n (q21 55318158 55530027 55741896 55953765) (q21 56165634 56377503 56589372 56801241)))) (n (n (n (q21 57013110 57224979 57436848 57648717) (q21 57860586 58072455 58284324 58496193)) (n (q21 58708062 58919931 59131800 59343669) (q21 59555538 59767407 59979276 60191145))) (n (n (q21 60403014 60614883 60826752 61038621) (q21 61250490 61462359 61674228 61886097)) (n (q21 62097966 62309835 62521704 62733573) (q21 62945442 63157311 63369180 63581049)))))) (n (n (n (n (n (q21 63792918 64004787 64216656 64428525) (q21 64640394 64852263 65064132 65276001)) (n (q21 65487870 65699739 65911608 66123477) (q21 66335346 66547215 66759084 66970953))) (n (n (q21 67182822 67394691 67606560 67818429) (q21 68030298 68242167 68454036 68665905)) (n (q21 68877774 69089643 69301512 69513381) (q21 69725250 69937119 70148988 70360857)))) (n (n (n (q21 70572726 70784595 70996464 71208333) (q21 71420202 71632071 71843940 72055809)) (n (q21 72267678 72479547 72691416 72903285) (q21 73115154 73327023 73538892 73750761))) (n (n (q21 73962630 74174499 74386368 74598237) (q21 74810106 75021975 75233844 75445713)) (n (q21 75657582 75869451 76081320 76293189) (q21 76505058 76716927 76928796 77140665))))) (n (n (n (n (q21 77352534 77564403 77776272 77988141) (q21 78200010 78411879 78623748 78835617)) (n (q21 79047486 79259355 79471224 79683093) (q21 79894962 80106831 80318700 80530569))) (n (n (q21 80742438 80954307 81166176 81378045) (q21 81589914 81801783 82013652 82225521)) (n (q21 82437390 82649259 82861128 83072997) (q21 83284866 83496735 83708604 83920473)))) (n (n (n (q21 84132342 84344211 84556080 84767949) (q21 84979818 85191687 85403556 85615425)) (n (q21 85827294 86039163 86251032 86462901) (q21 86674770 86886639 87098508 87310377))) (n (n (q21 87522246 87734115 87945984 88157853) (q21 88369722 88581591 88793460 89005329)) (n (q21 89217198 89429067 89640936 89852805) (q21 90064674 90276543 90488412 90700281)))))))) (n (n (n (n (n (n (n (q21 90912150 91124019 91335888 91547757) (q21 91759626 91971495 92183364 92395233)) (n (q21 92607102 92818971 93030840 93242709) (q21 93454578 93666447 93878316 94090185))) (n (n (q21 94302054 94513923 94725792 94937661) (q21 95149530 95361399 95573268 95785137)) (n (q21 95997006 96208875 96420744 96632613) (q21 96844482 97056351 97268220 97480089)))) (n (n (n (q21 97691958 97903827 98115696 98327565) (q21 98539434 98751303 98963172 99175041)) (n (q21 99386910 99598779 99810648 100022517) (q21 100234386 100446255 100658124 100869993))) (n (n (q21 101081862 101293731 101505600 101717469) (q21 101929338 102141207 102353076 102564945)) (n (q21 102776814 102988683 103200552 103412421) (q21 103624290 103836159 104048028 104259897))))) (n (n (n (n (q21 104471766 104683635 104895504 105107373) (q21 105319242 105531111 105742980 105954849)) (n (q21 106166718 106378587 106590456 106802325) (q21 107014194 107226063 107437932 107649801))) (n (n (q21 107861670 108073539 108285408 108497277) (q21 108709146 108921015 109132884 109344753)) (n (q21 109556622 109768491 109980360 110192229) (q21 110404098 110615967 110827836 111039705)))) (n (n (n (q21 111251574 111463443 111675312 111887181) (q21 112099050 112310919 112522788 112734657)) (n (q21 112946526 113158395 113370264 113582133) (q21 113794002 114005871 114217740 114429609))) (n (n (q21 114641478 114853347 115065216 115277085) (q21 115488954 115700823 115912692 116124561)) (n (q21 116336430 116548299 116760168 116972037) (q21 117183906 117395775 117607644 117819513)))))) (n (n (n (n (n (q21 118031382 118243251 118455120 118666989) (q21 118878858 119090727 119302596 119514465)) (n (q21 119726334 119938203 120150072 120361941) (q21 120573810 120785679 120997548 121209417))) (n (n (q21 121421286 121633155 121845024 122056893) (q21 122268762 122480631 122692500 122904369)) (n (q21 123116238 123328107 123539976 123751845) (q21 123963714 124175583 124387452 124599321)))) (n (n (n (q21 124811190 125023059 125234928 125446797) (q21 125658666 125870535 126082404 126294273)) (n (q21 126506142 126718011 126929880 127141749) (q21 127353618 127565487 127777356 127989225))) (n (n (q21 128201094 128412963 128624832 128836701) (q21 129048570 129260439 129472308 129684177)) (n (q21 129896046 130107915 130319784 130531653) (q21 130743522 130955391 131167260 131379129))))) (n (n (n (n (q21 131590998 131802867 132014736 132226605) (q21 132438474 132650343 132862212 133074081)) (n (q21 133285950 133497819 133709688 133921557) (q21 134133426 134345295 134557164 134769033))) (n (n (q21 134980902 135192771 135404640 135616509) (q21 135828378 136040247 136252116 136463985)) (n (q21 136675854 136887723 137099592 137311461) (q21 137523330 137735199 137947068 138158937)))) (n (n (n (q21 138370806 138582675 138794544 139006413) (q21 139218282 139430151 139642020 139853889)) (n (q21 140065758 140277627 140489496 140701365) (q21 140913234 141125103 141336972 141548841))) (n (n (q21 141760710 141972579 142184448 142396317) (q21 142608186 142820055 143031924 143243793)) (n (q21 143455662 143667531 143879400 144091269) (q21 144303138 144515007 144726876 144938745))))))) (n (n (n (n (n (n (q21 145150614 145362483 145574352 145786221) (q21 145998090 146209959 146421828 146633697)) (n (q21 146845566 147057435 147269304 147481173) (q21 147693042 147904911 148116780 148328649))) (n (n (q21 148540518 148752387 148964256 149176125) (q21 149387994 149599863 149811732 150023601)) (n (q21 150235470 150447339 150659208 150871077) (q21 151082946 151294815 151506684 151718553)))) (n (n (n (q21 151930422 152142291 152354160 152566029) (q21 152777898 152989767 153201636 153413505)) (n (q21 153625374 153837243 154049112 154260981) (q21 154472850 154684719 154896588 155108457))) (n (n (q21 155320326 155532195 155744064 155955933) (q21 156167802 156379671 156591540 156803409)) (n (q21 157015278 157227147 157439016 157650885) (q21 157862754 158074623 158286492 158498361))))) (n (n (n (n (q21 158710230 158922099 159133968 159345837) (q21 159557706 159769575 159981444 160193313)) (n (q21 160405182 160617051 160828920 161040789) (q21 161252658 161464527 161676396 161888265))) (n (n (q21 162100134 162312003 162523872 162735741) (q21 162947610 163159479 163371348 163583217)) (n (q21 163795086 164006955 164218824 164430693) (q21 164642562 164854431 165066300 165278169)))) (n (n (n (q21 165490038 165701907 165913776 166125645) (q21 166337514 166549383 166761252 166973121)) (n (q21 167184990 167396859 167608728 167820597) (q21 168032466 168244335 168456204 168668073))) (n (n (q21 168879942 169091811 169303680 169515549) (q21 169727418 169939287 170151156 170363025)) (n (q21 170574894 170786763 170998632 171210501) (q21 171422370 171634239 171846108 172057977)))))) (n (n (n (n (n (q21 172269846 172481715 172693584 172905453) (q21 173117322 173329191 173541060 173752929)) (n (q21 173964798 174176667 174388536 174600405) (q21 174812274 175024143 175236012 175447881))) (n (n (q21 175659750 175871619 176083488 176295357) (q21 176507226 176719095 176930964 177142833)) (n (q21 177354702 177566571 177778440 177990309) (q21 178202178 178414047 178625916 178837785)))) (n (n (n (q21 179049654 179261523 179473392 179685261) (q21 179897130 180108999 180320868 180532737)) (n (q21 180744606 180956475 181168344 181380213) (q21 181592082 181803951 182015820 182227689))) (n (n (q21 182439558 182651427 182863296 183075165) (q21 183287034 183498903 183710772 183922641)) (n (q21 184134510 184346379 184558248 184770117) (q21 184981986 185193855 185405724 185617593))))) (n (n (n (n (q21 185829462 186041331 186253200 186465069) (q21 186676938 186888807 187100676 187312545)) (n (q21 187524414 187736283 187948152 188160021) (q21 188371890 188583759 188795628 189007497))) (n (n (q21 189219366 189431235 189643104 189854973) (q21 190066842 190278711 190490580 190702449)) (n (q21 190914318 191126187 191338056 191549925) (q21 191761794 191973663 192185532 192397401)))) (n (n (n (q21 192609270 192821139 193033008 193244877) (q21 193456746 193668615 193880484 194092353)) (n (q21 194304222 194516091 194727960 194939829) (q21 195151698 195363567 195575436 195787305))) (n (n (q21 195999174 196211043 196422912 196634781) (q21 196846650 197058519 197270388 197482257)) (n (q21 197694126 197905995 198117864 198329733) (q21 198541602 198753471 198965340 199177209)))))))))
def tailRank_118_56 : BTree Nat := (n (n (n (n (n (n (n (n (q21 0 1 4 10) (q21 21 39 66 105)) (n (q21 159 231 325 445) (q21 595 780 1005 1275))) (n (n (q21 1596 1974 2415 2926) (q21 3514 4186 4950 5814)) (n (q21 6786 7875 9090 10440) (q21 11935 13585 15400 17391)))) (n (n (n (q21 19569 21945 24531 27339) (q21 30381 33670 37219 41041)) (n (q21 45150 49560 54285 59340) (q21 64740 70500 76636 83164))) (n (n (q21 90100 97461 105264 113526) (q21 122265 131499 141246 151525)) (n (q21 162355 173755 185744 198342) (q21 211567 225440 239979 255205))))) (n (n (n (n (q21 271136 287794 305196 323365) (q21 342318 362078 382662 404093)) (n (q21 426388 449570 473656 498669) (q21 524626 551550 579458 608373))) (n (n (q21 638312 669298 701348 734485) (q21 768726 804094 840606 878285)) (n (q21 917148 957218 998512 1041053) (q21 1084858 1129950 1176346 1224069)))) (n (n (n (q21 1273136 1323570 1375388 1428613) (q21 1483262 1539358 1596918 1655965)) (n (q21 1716516 1778594 1842216 1907405) (q21 1974178 2042558 2112562 2184213))) (n (n (q21 2257528 2332530 2409236 2487669) (q21 2567846 2649790 2733518 2819053)) (n (q21 2906412 2995618 3086688 3179645) (q21 3274506 3371294 3470026 3570725)))))) (n (n (n (n (n (q21 3673408 3778098 3884812 3993573) (q21 4104398 4217310 4332326 4449469)) (n (q21 4568756 4690210 4813848 4939693) (q21 5067762 5198078 5330658 5465525))) (n (n (q21 5602696 5742194 5884036 6028245) (q21 6174838 6323838 6475262 6629133)) (n (q21 6785468 6944290 7105616 7269469) (q21 7435866 7604830 7776378 7950533)))) (n (n (n (q21 8127312 8306738 8488828 8673605) (q21 8861086 9051294 9244246 9439965)) (n (q21 9638468 9839778 10043912 10250893) (q21 10460738 10673469 10889104 11107664))) (n (n (q21 11329167 11553634 11781083 12011534) (q21 12245006 12481518 12721089 12963738)) (n (q21 13209483 13458342 13710333 13965473) (q21 14223779 14485268 14749956 15017859))))) (n (n (n (n (q21 15288993 15563373 15841014 16121931) (q21 16406138 16693649 16984478 17278638)) (n (q21 17576142 17877003 18181233 18488844) (q21 18799848 19114256 19432079 19753328))) (n (n (q21 20078013 20406144 20737731 21072783) (q21 21411309 21753318 22098818 22447817)) (n (q21 22800323 23156343 23515884 23878953) (q21 24245556 24615699 24989388 25366628)))) (n (n (n (q21 25747424 26131781 26519703 26911194) (q21 27306258 27704898 28107117 28512918)) (n (q21 28922303 29335274 29751833 30171981) (q21 30595719 31023048 31453968 31888479))) (n (n (q21 32326581 32768274 33213558 33662433) (q21 34114899 34570956 35030604 35493843)) (n (q21 35960673 36431094 36905106 37382709) (q21 37863903 38348688 38837064 39329031))))))) (n (n (n (n (n (n (q21 39824589 40323738 40826478 41332809) (q21 41842731 42356244 42873348 43394043)) (n (q21 43918329 44446206 44977674 45512733) (q21 46051383 46593624 47139456 47688879))) (n (n (q21 48241893 48798498 49358694 49922481) (q21 50489859 51060828 51635388 52213539)) (n (q21 52795281 53380614 53969538 54562053) (q21 55158159 55757856 56361144 56968023)))) (n (n (n (q21 57578493 58192554 58810206 59431449) (q21 60056283 60684708 61316724 61952331)) (n (q21 62591529 63234318 63880698 64530669) (q21 65184231 65841384 66502128 67166463))) (n (n (q21 67834389 68505906 69181014 69859713) (q21 70542003 71227884 71917356 72610419)) (n (q21 73307073 74007318 74711154 75418581) (q21 76129599 76844208 77562408 78284199))))) (n (n (n (n (q21 79009581 79738554 80471118 81207273) (q21 81947019 82690356 83437284 84187803)) (n (q21 84941913 85699614 86460906 87225789) (q21 87994263 88766328 89541984 90321231))) (n (n (q21 91104069 91890498 92680518 93474129) (q21 94271331 95072124 95876508 96684483)) (n (q21 97496049 98311206 99129954 99952293) (q21 100778223 101607744 102440856 103277559)))) (n (n (n (q21 104117853 104961738 105809214 106660281) (q21 107514939 108373188 109235028 110100459)) (n (q21 110969481 111842094 112718298 113598093) (q21 114481479 115368456 116259024 117153183))) (n (n (q21 118050933 118952274 119857206 120765729) (q21 121677843 122593548 123512844 124435731)) (n (q21 125362209 126292278 127225938 128163189) (q21 129104031 130048464 130996488 131948103)))))) (n (n (n (n (n (q21 132903309 133862106 134824494 135790473) (q21 136760043 137733204 138709956 139690299)) (n (q21 140674233 141661758 142652874 143647581) (q21 144645879 145647768 146653248 147662319))) (n (n (q21 148674981 149691234 150711078 151734513) (q21 152761539 153792156 154826364 155864163)) (n (q21 156905553 157950534 158999106 160051269) (q21 161107023 162166368 163229304 164295831)))) (n (n (n (q21 165365949 166439658 167516958 168597849) (q21 169682331 170770404 171862068 172957323)) (n (q21 174056169 175158606 176264634 177374253) (q21 178487463 179604264 180724656 181848639))) (n (n (q21 182976213 184107378 185242134 186380481) (q21 187522419 188667948 189817068 190969779)) (n (q21 192126081 193285974 194449458 195616533) (q21 196787199 197961456 199139304 200320743))))) (n (n (n (n (q21 201505773 202694394 203886606 205082409) (q21 206281803 207484788 208691364 209901531)) (n (q21 211115289 212332638 213553578 214778109) (q21 216006231 217237944 218473248 219712143))) (n (n (q21 220954629 222200706 223450374 224703633) (q21 225960483 227220924 228484956 229752579)) (n (q21 231023793 232298598 233576994 234858981) (q21 236144559 237433728 238726488 240022839)))) (n (n (n (q21 241322781 242626314 243933438 245244153) (q21 246558459 247876356 249197844 250522923)) (n (q21 251851593 253183854 254519706 255859149) (q21 257202183 258548808 259899024 261252831))) (n (n (q21 262610229 263971218 265335798 266703969) (q21 268075731 269451084 270830028 272212563)) (n (q21 273598689 274988406 276381714 277778613) (q21 279179103 280583184 281990856 283402119)))))))) (n (n (n (n (n (n (n (q21 284816973 286235418 287657454 289083081) (q21 290512299 291945108 293381508 294821499)) (n (q21 296265081 297712254 299163018 300617373) (q21 302075319 303536856 305001984 306470703))) (n (n (q21 307943013 309418914 310898406 312381489) (q21 313868163 315358428 316852284 318349731)) (n (q21 319850769 321355398 322863618 324375429) (q21 325890831 327409824 328932408 330458583)))) (n (n (n (q21 331988349 333521706 335058654 336599193) (q21 338143323 339691044 341242356 342797259)) (n (q21 344355753 345917838 347483514 349052781) (q21 350625639 352202088 353782128 355365759))) (n (n (q21 356952981 358543794 360138198 361736193) (q21 363337779 364942956 366551724 368164083)) (n (q21 369780033 371399574 373022706 374649429) (q21 376279743 377913648 379551144 381192231))))) (n (n (n (n (q21 382836909 384485178 386137038 387792489) (q21 389451531 391114164 392780388 394450203)) (n (q21 396123609 397800606 399481194 401165373) (q21 402853143 404544504 406239456 407937999))) (n (n (q21 409640133 411345858 413055174 414768081) (q21 416484579 418204668 419928348 421655619)) (n (q21 423386481 425120934 426858978 428600613) (q21 430345839 432094656 433847064 435603063)))) (n (n (n (q21 437362653 439125834 440892606 442662969) (q21 444436923 446214468 447995604 449780331)) (n (q21 451568649 453360558 455156058 456955149) (q21 458757831 460564104 462373968 464187423))) (n (n (q21 466004469 467825106 469649334 471477153) (q21 473308563 475143564 476982156 478824339)) (n (q21 480670113 482519478 484372434 486228981) (q21 488089119 489952848 491820168 493691079)))))) (n (n (n (n (n (q21 495565581 497443674 499325358 501210633) (q21 503099499 504991956 506888004 508787643)) (n (q21 510690873 512597694 514508106 516422109) (q21 518339703 520260888 522185664 524114031))) (n (n (q21 526045989 527981538 529920678 531863409) (q21 533809731 535759644 537713148 539670243)) (n (q21 541630929 543595206 545563074 547534533) (q21 549509583 551488224 553470456 555456279)))) (n (n (n (q21 557445693 559438698 561435294 563435481) (q21 565439259 567446628 569457588 571472139)) (n (q21 573490281 575512014 577537338 579566253) (q21 581598759 583634856 585674544 587717823))) (n (n (q21 589764693 591815154 593869206 595926849) (q21 597988083 600052908 602121324 604193331)) (n (q21 606268929 608348118 610430898 612517269) (q21 614607231 616700784 618797928 620898663))))) (n (n (n (n (q21 623002989 625110906 627222414 629337513) (q21 631456203 633578484 635704356 637833819)) (n (q21 639966873 642103518 644243754 646387581) (q21 648534999 650686008 652840608 654998799))) (n (n (q21 657160581 659325954 661494918 663667473) (q21 665843619 668023356 670206684 672393603)) (n (q21 674584113 676778214 678975906 681177189) (q21 683382063 685590528 687802584 690018231)))) (n (n (n (q21 692237469 694460298 696686718 698916729) (q21 701150331 703387524 705628308 707872683)) (n (q21 710120649 712372206 714627354 716886093) (q21 719148423 721414344 723683856 725956959))) (n (n (q21 728233653 730513938 732797814 735085281) (q21 737376339 739670988 741969228 744271059)) (n (q21 746576481 748885494 751198098 753514293) (q21 755834079 758157456 760484424 762814983))))))) (n (n (n (n (n (n (q21 765149133 767486874 769828206 772173129) (q21 774521643 776873748 779229444 781588731)) (n (q21 783951609 786318078 788688138 791061789) (q21 793439031 795819864 798204288 800592303))) (n (n (q21 802983909 805379106 807777894 810180273) (q21 812586243 814995804 817408956 819825699)) (n (q21 822246033 824669958 827097474 829528581) (q21 831963279 834401568 836843448 839288919)))) (n (n (n (q21 841737981 844190634 846646878 849106713) (q21 851570139 854037156 856507764 858981963)) (n (q21 861459753 863941134 866426106 868914669) (q21 871406823 873902568 876401904 878904831))) (n (n (q21 881411349 883921458 886435158 888952449) (q21 891473331 893997804 896525868 899057523)) (n (q21 901592769 904131606 906674034 909220053) (q21 911769663 914322864 916879656 919440039))))) (n (n (n (n (q21 922004013 924571578 927142734 929717481) (q21 932295819 934877748 937463268 940052379)) (n (q21 942645081 945241374 947841258 950444733) (q21 953051799 955662456 958276704 960894543))) (n (n (q21 963515973 966140994 968769606 971401809) (q21 974037603 976676988 979319964 981966531)) (n (q21 984616689 987270438 989927778 992588709) (q21 995253231 997921344 1000593048 1003268343)))) (n (n (n (q21 1005947229 1008629706 1011315774 1014005433) (q21 1016698683 1019395524 1022095956 1024799979)) (n (q21 1027507593 1030218798 1032933594 1035651981) (q21 1038373959 1041099528 1043828688 1046561439))) (n (n (q21 1049297781 1052037714 1054781238 1057528353) (q21 1060279059 1063033356 1065791244 1068552723)) (n (q21 1071317793 1074086454 1076858706 1079634549) (q21 1082413983 1085197008 1087983624 1090773831)))))) (n (n (n (n (n (q21 1093567629 1096365018 1099165998 1101970569) (q21 1104778731 1107590484 1110405828 1113224763)) (n (q21 1116047289 1118873406 1121703114 1124536413) (q21 1127373303 1130213784 1133057856 1135905519))) (n (n (q21 1138756773 1141611618 1144470054 1147332081) (q21 1150197699 1153066908 1155939708 1158816099)) (n (q21 1161696081 1164579654 1167466818 1170357573) (q21 1173251919 1176149856 1179051384 1181956503)))) (n (n (n (q21 1184865213 1187777514 1190693406 1193612889) (q21 1196535963 1199462628 1202392884 1205326731)) (n (q21 1208264169 1211205198 1214149818 1217098029) (q21 1220049831 1223005224 1225964208 1228926783))) (n (n (q21 1231892949 1234862706 1237836054 1240812993) (q21 1243793523 1246777644 1249765356 1252756659)) (n (q21 1255751553 1258750038 1261752114 1264757781) (q21 1267767039 1270779888 1273796328 1276816359))))) (n (n (n (n (q21 1279839981 1282867194 1285897998 1288932393) (q21 1291970379 1295011956 1298057124 1301105883)) (n (q21 1304158233 1307214174 1310273706 1313336829) (q21 1316403543 1319473848 1322547744 1325625231))) (n (n (q21 1328706309 1331790978 1334879238 1337971089) (q21 1341066531 1344165564 1347268188 1350374403)) (n (q21 1353484209 1356597606 1359714594 1362835173) (q21 1365959343 1369087104 1372218456 1375353399)))) (n (n (n (q21 1378491933 1381634058 1384779774 1387929081) (q21 1391081979 1394238468 1397398548 1400562219)) (n (q21 1403729481 1406900334 1410074778 1413252813) (q21 1416434439 1419619656 1422808464 1426000863))) (n (n (q21 1429196853 1432396434 1435599606 1438806369) (q21 1442016723 1445230668 1448448204 1451669331)) (n (q21 1454894049 1458122358 1461354258 1464589749) (q21 1467828831 1471071504 1474317768 1477567623)))))))))
theorem rank_eq_118_56 : buildWUTables 118 56 = (baseRank_118_56, tailRank_118_56) := by decide +kernel
private theorem baseStats_118_56 : tailBase 118 56 = (211869, 17564778, 14452711, 1575831348) := by decide +kernel
private theorem plateStats_118_56 : tailPlate 118 56 = (3591, 281561) := by decide +kernel
theorem groupStats_372_118_56 : statsWU 372 118 56 = (1127574, 241912503, 86250766, 61502924133) :=
  statsWU_of_cached (by decide) baseStats_118_56 plateStats_118_56 (by decide +kernel)

def baseRank_118_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData597
def tailRank_118_57 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData304
theorem rank_eq_118_57 : buildWUTables 118 57 = (baseRank_118_57, tailRank_118_57) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_118_57
private theorem baseStats_118_57 : tailBase 118 57 = (212164, 17590733, 14486921, 1578200793) := by decide +kernel
private theorem plateStats_118_57 : tailPlate 118 57 = (3596, 282141) := by decide +kernel
theorem groupStats_275_118_57 : statsWU 275 118 57 = (780332, 129235745, 59065199, 24698377133) :=
  statsWU_of_cached (by decide) baseStats_118_57 plateStats_118_57 (by decide +kernel)
theorem groupStats_303_118_57 : statsWU 303 118 57 = (881020, 158384921, 66965147, 33143633477) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_303_118_57
theorem groupStats_324_118_57 : statsWU 324 118 57 = (956536, 182096945, 72890108, 40591977933) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_324_118_57
theorem groupStats_334_118_57 : statsWU 334 118 57 = (992496, 193945765, 75711518, 44496460793) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_334_118_57
theorem groupStats_360_118_57 : statsWU 360 118 57 = (1085992, 226435625, 83047184, 55791946293) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_360_118_57
theorem groupStats_363_118_57 : statsWU 363 118 57 = (1096780, 230340881, 83893607, 57205656157) :=
  statsWU_of_cached (by decide) baseStats_118_57 plateStats_118_57 (by decide +kernel)
theorem groupStats_377_118_57 : statsWU 377 118 57 = (1147124, 248993333, 87843581, 64117207713) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_377_118_57

def baseRank_120_56 : BTree Nat := (n (n (n (n (n (n (n (n (q21 0 3704 7463 11284) (q21 18798 26426 34169 45597)) (n (q21 57190 68953 84386 100036) (q21 115905 135429 155217 175272))) (n (n (q21 198963 222963 247275 275201) (q21 303478 332109 364329 396939)) (n (q21 429942 466506 503496 540915) (q21 581864 623272 665142 710508)))) (n (n (n (q21 756363 802710 852516 902838) (q21 953679 1007939 1062739 1118082)) (n (q21 1176801 1236081 1295925 1359099) (q21 1422852 1487187 1554803 1623013))) (n (n (q21 1691820 1763856 1836498 1909749) (q21 1986174 2063214 2140872 2221646)) (n (q21 2303041 2385060 2470135 2555835) (q21 2642165 2731489 2821443 2912030))))) (n (n (n (n (q21 3005551 3099703 3194494 3292154) (q21 3390450 3489385 3591129 3693507)) (n (q21 3796530 3902294 4008697 4115743) (q21 4225470 4335833 4446845 4560470))) (n (n (q21 4674736 4789649 4907115 5025219) (q21 5143976 5265218 5387103 5509639)) (n (q21 5634600 5760201 5886459 6015074) (q21 6144334 6274249 6406461 6539315)))) (n (n (n (q21 6672830 6808574 6944965 7082015) (q21 7221234 7361097 7501625 7644254)) (n (q21 7787532 7931473 8077455 8224083) (q21 8371380 8520650 8670571 8821159))) (n (n (q21 8973660 9126809 9280631 9436298) (q21 9592618 9749609 9908385 10067811)) (n (q21 10227914 10389734 10552209 10715359) (q21 10880166 11045625 11211765 11379494)))))) (n (n (n (n (n (q21 11547880 11716945 11887539 12058787) (q21 12230720 12404114 12578167 12752903)) (n (q21 12929040 13105833 13283315 13462130) (q21 13641606 13821769 14003205 14185299))) (n (n (q21 14368086 14552078 14736733 14922079) (q21 15108570 15295721 15483569 15672494)) (n (q21 15862084 16052369 16243671 16435635) (q21 16628300 16821914 17016195 17211175)))) (n (n (n (q21 17407044 17603577 17800815 17998874) (q21 18197602 18397033 18597225 18798083)) (n (q21 18999650 19201910 19404841 19608479) (q21 19812750 20017690 20223278 20429497))) (n (n (q21 20636326 20843802 21051850 21260507) (q21 21469753 21679570 21889938 22100895)) (n (q21 22312365 22524386 22736939 22950005) (q21 23163566 23377604 23592101 23807040))))) (n (n (n (n (q21 24022404 24238176 24454340 24670880) (q21 24887780 25105025 25322600 25540490)) (n (q21 25758681 25977159 26195910 26414921) (q21 26634179 26853671 27073385 27293309))) (n (n (q21 27513431 27733740 27954225 28174875) (q21 28395680 28616630 28837715 29058926)) (n (q21 29280254 29501690 29723226 29944854) (q21 30166566 30388355 30610214 30832136)))) (n (n (n (q21 31054115 31276145 31498220 31720335) (q21 31942485 32164665 32386871 32609099)) (n (q21 32831345 33053606 33275879 33498161) (q21 33720450 33942744 34165041 34387340))) (n (n (q21 34609640 34831940 35054240 35276540) (q21 35498840 35721140 35943440 36165740)) (n (q21 36388040 36610340 36832640 37054940) (q21 37277240 37499540 37721840 37944140))))))) (n (n (n (n (n (n (q21 38166440 38388740 38611040 38833340) (q21 39055640 39277940 39500240 39722540)) (n (q21 39944840 40167140 40389440 40611740) (q21 40834040 41056340 41278640 41500940))) (n (n (q21 41723240 41945540 42167840 42390140) (q21 42612440 42834740 43057040 43279340)) (n (q21 43501640 43723940 43946240 44168540) (q21 44390840 44613140 44835440 45057740)))) (n (n (n (q21 45280040 45502340 45724640 45946940) (q21 46169240 46391540 46613840 46836140)) (n (q21 47058440 47280740 47503040 47725340) (q21 47947640 48169940 48392240 48614540))) (n (n (q21 48836840 49059140 49281440 49503740) (q21 49726040 49948340 50170640 50392940)) (n (q21 50615240 50837540 51059840 51282140) (q21 51504440 51726740 51949040 52171340))))) (n (n (n (n (q21 52393640 52615940 52838240 53060540) (q21 53282840 53505140 53727440 53949740)) (n (q21 54172040 54394340 54616640 54838940) (q21 55061240 55283540 55505840 55728140))) (n (n (q21 55950440 56172740 56395040 56617340) (q21 56839640 57061940 57284240 57506540)) (n (q21 57728840 57951140 58173440 58395740) (q21 58618040 58840340 59062640 59284940)))) (n (n (n (q21 59507240 59729540 59951840 60174140) (q21 60396440 60618740 60841040 61063340)) (n (q21 61285640 61507940 61730240 61952540) (q21 62174840 62397140 62619440 62841740))) (n (n (q21 63064040 63286340 63508640 63730940) (q21 63953240 64175540 64397840 64620140)) (n (q21 64842440 65064740 65287040 65509340) (q21 65731640 65953940 66176240 66398540)))))) (n (n (n (n (n (q21 66620840 66843140 67065440 67287740) (q21 67510040 67732340 67954640 68176940)) (n (q21 68399240 68621540 68843840 69066140) (q21 69288440 69510740 69733040 69955340))) (n (n (q21 70177640 70399940 70622240 70844540) (q21 71066840 71289140 71511440 71733740)) (n (q21 71956040 72178340 72400640 72622940) (q21 72845240 73067540 73289840 73512140)))) (n (n (n (q21 73734440 73956740 74179040 74401340) (q21 74623640 74845940 75068240 75290540)) (n (q21 75512840 75735140 75957440 76179740) (q21 76402040 76624340 76846640 77068940))) (n (n (q21 77291240 77513540 77735840 77958140) (q21 78180440 78402740 78625040 78847340)) (n (q21 79069640 79291940 79514240 79736540) (q21 79958840 80181140 80403440 80625740))))) (n (n (n (n (q21 80848040 81070340 81292640 81514940) (q21 81737240 81959540 82181840 82404140)) (n (q21 82626440 82848740 83071040 83293340) (q21 83515640 83737940 83960240 84182540))) (n (n (q21 84404840 84627140 84849440 85071740) (q21 85294040 85516340 85738640 85960940)) (n (q21 86183240 86405540 86627840 86850140) (q21 87072440 87294740 87517040 87739340)))) (n (n (n (q21 87961640 88183940 88406240 88628540) (q21 88850840 89073140 89295440 89517740)) (n (q21 89740040 89962340 90184640 90406940) (q21 90629240 90851540 91073840 91296140))) (n (n (q21 91518440 91740740 91963040 92185340) (q21 92407640 92629940 92852240 93074540)) (n (q21 93296840 93519140 93741440 93963740) (q21 94186040 94408340 94630640 94852940)))))))) (n (n (n (n (n (n (n (q21 95075240 95297540 95519840 95742140) (q21 95964440 96186740 96409040 96631340)) (n (q21 96853640 97075940 97298240 97520540) (q21 97742840 97965140 98187440 98409740))) (n (n (q21 98632040 98854340 99076640 99298940) (q21 99521240 99743540 99965840 100188140)) (n (q21 100410440 100632740 100855040 101077340) (q21 101299640 101521940 101744240 101966540)))) (n (n (n (q21 102188840 102411140 102633440 102855740) (q21 103078040 103300340 103522640 103744940)) (n (q21 103967240 104189540 104411840 104634140) (q21 104856440 105078740 105301040 105523340))) (n (n (q21 105745640 105967940 106190240 106412540) (q21 106634840 106857140 107079440 107301740)) (n (q21 107524040 107746340 107968640 108190940) (q21 108413240 108635540 108857840 109080140))))) (n (n (n (n (q21 109302440 109524740 109747040 109969340) (q21 110191640 110413940 110636240 110858540)) (n (q21 111080840 111303140 111525440 111747740) (q21 111970040 112192340 112414640 112636940))) (n (n (q21 112859240 113081540 113303840 113526140) (q21 113748440 113970740 114193040 114415340)) (n (q21 114637640 114859940 115082240 115304540) (q21 115526840 115749140 115971440 116193740)))) (n (n (n (q21 116416040 116638340 116860640 117082940) (q21 117305240 117527540 117749840 117972140)) (n (q21 118194440 118416740 118639040 118861340) (q21 119083640 119305940 119528240 119750540))) (n (n (q21 119972840 120195140 120417440 120639740) (q21 120862040 121084340 121306640 121528940)) (n (q21 121751240 121973540 122195840 122418140) (q21 122640440 122862740 123085040 123307340)))))) (n (n (n (n (n (q21 123529640 123751940 123974240 124196540) (q21 124418840 124641140 124863440 125085740)) (n (q21 125308040 125530340 125752640 125974940) (q21 126197240 126419540 126641840 126864140))) (n (n (q21 127086440 127308740 127531040 127753340) (q21 127975640 128197940 128420240 128642540)) (n (q21 128864840 129087140 129309440 129531740) (q21 129754040 129976340 130198640 130420940)))) (n (n (n (q21 130643240 130865540 131087840 131310140) (q21 131532440 131754740 131977040 132199340)) (n (q21 132421640 132643940 132866240 133088540) (q21 133310840 133533140 133755440 133977740))) (n (n (q21 134200040 134422340 134644640 134866940) (q21 135089240 135311540 135533840 135756140)) (n (q21 135978440 136200740 136423040 136645340) (q21 136867640 137089940 137312240 137534540))))) (n (n (n (n (q21 137756840 137979140 138201440 138423740) (q21 138646040 138868340 139090640 139312940)) (n (q21 139535240 139757540 139979840 140202140) (q21 140424440 140646740 140869040 141091340))) (n (n (q21 141313640 141535940 141758240 141980540) (q21 142202840 142425140 142647440 142869740)) (n (q21 143092040 143314340 143536640 143758940) (q21 143981240 144203540 144425840 144648140)))) (n (n (n (q21 144870440 145092740 145315040 145537340) (q21 145759640 145981940 146204240 146426540)) (n (q21 146648840 146871140 147093440 147315740) (q21 147538040 147760340 147982640 148204940))) (n (n (q21 148427240 148649540 148871840 149094140) (q21 149316440 149538740 149761040 149983340)) (n (q21 150205640 150427940 150650240 150872540) (q21 151094840 151317140 151539440 151761740))))))) (n (n (n (n (n (n (q21 151984040 152206340 152428640 152650940) (q21 152873240 153095540 153317840 153540140)) (n (q21 153762440 153984740 154207040 154429340) (q21 154651640 154873940 155096240 155318540))) (n (n (q21 155540840 155763140 155985440 156207740) (q21 156430040 156652340 156874640 157096940)) (n (q21 157319240 157541540 157763840 157986140) (q21 158208440 158430740 158653040 158875340)))) (n (n (n (q21 159097640 159319940 159542240 159764540) (q21 159986840 160209140 160431440 160653740)) (n (q21 160876040 161098340 161320640 161542940) (q21 161765240 161987540 162209840 162432140))) (n (n (q21 162654440 162876740 163099040 163321340) (q21 163543640 163765940 163988240 164210540)) (n (q21 164432840 164655140 164877440 165099740) (q21 165322040 165544340 165766640 165988940))))) (n (n (n (n (q21 166211240 166433540 166655840 166878140) (q21 167100440 167322740 167545040 167767340)) (n (q21 167989640 168211940 168434240 168656540) (q21 168878840 169101140 169323440 169545740))) (n (n (q21 169768040 169990340 170212640 170434940) (q21 170657240 170879540 171101840 171324140)) (n (q21 171546440 171768740 171991040 172213340) (q21 172435640 172657940 172880240 173102540)))) (n (n (n (q21 173324840 173547140 173769440 173991740) (q21 174214040 174436340 174658640 174880940)) (n (q21 175103240 175325540 175547840 175770140) (q21 175992440 176214740 176437040 176659340))) (n (n (q21 176881640 177103940 177326240 177548540) (q21 177770840 177993140 178215440 178437740)) (n (q21 178660040 178882340 179104640 179326940) (q21 179549240 179771540 179993840 180216140)))))) (n (n (n (n (n (q21 180438440 180660740 180883040 181105340) (q21 181327640 181549940 181772240 181994540)) (n (q21 182216840 182439140 182661440 182883740) (q21 183106040 183328340 183550640 183772940))) (n (n (q21 183995240 184217540 184439840 184662140) (q21 184884440 185106740 185329040 185551340)) (n (q21 185773640 185995940 186218240 186440540) (q21 186662840 186885140 187107440 187329740)))) (n (n (n (q21 187552040 187774340 187996640 188218940) (q21 188441240 188663540 188885840 189108140)) (n (q21 189330440 189552740 189775040 189997340) (q21 190219640 190441940 190664240 190886540))) (n (n (q21 191108840 191331140 191553440 191775740) (q21 191998040 192220340 192442640 192664940)) (n (q21 192887240 193109540 193331840 193554140) (q21 193776440 193998740 194221040 194443340))))) (n (n (n (n (q21 194665640 194887940 195110240 195332540) (q21 195554840 195777140 195999440 196221740)) (n (q21 196444040 196666340 196888640 197110940) (q21 197333240 197555540 197777840 198000140))) (n (n (q21 198222440 198444740 198667040 198889340) (q21 199111640 199333940 199556240 199778540)) (n (q21 200000840 200223140 200445440 200667740) (q21 200890040 201112340 201334640 201556940)))) (n (n (n (q21 201779240 202001540 202223840 202446140) (q21 202668440 202890740 203113040 203335340)) (n (q21 203557640 203779940 204002240 204224540) (q21 204446840 204669140 204891440 205113740))) (n (n (q21 205336040 205558340 205780640 206002940) (q21 206225240 206447540 206669840 206892140)) (n (q21 207114440 207336740 207559040 207781340) (q21 208003640 208225940 208448240 208670540)))))))))
def tailRank_120_56 : BTree Nat := (n (n (n (n (n (n (n (n (q21 0 1 4 10) (q21 21 39 66 105)) (n (q21 159 231 325 445) (q21 595 780 1005 1275))) (n (n (q21 1596 1974 2415 2926) (q21 3514 4186 4950 5814)) (n (q21 6786 7875 9090 10440) (q21 11935 13585 15400 17391)))) (n (n (n (q21 19569 21945 24531 27339) (q21 30381 33670 37219 41041)) (n (q21 45150 49560 54285 59340) (q21 64740 70500 76636 83164))) (n (n (q21 90100 97461 105264 113526) (q21 122265 131499 141246 151525)) (n (q21 162355 173755 185744 198342) (q21 211567 225440 239979 255205))))) (n (n (n (n (q21 271136 287794 305196 323365) (q21 342318 362078 382662 404094)) (n (q21 426390 449575 473665 498684) (q21 524649 551584 579505 608437))) (n (n (q21 638396 669406 701484 734654) (q21 768932 804343 840903 878636)) (n (q21 917559 957696 999063 1041685) (q21 1085578 1130766 1177266 1225102)))) (n (n (n (q21 1274290 1324855 1376813 1430188) (q21 1484997 1541264 1599005 1658245)) (n (q21 1719000 1781294 1845144 1910574) (q21 1977600 2046247 2116531 2188476))) (n (n (q21 2262099 2337424 2414467 2493253) (q21 2573798 2656126 2740254 2826206)) (n (q21 2913998 3003655 3095193 3188636) (q21 3284001 3381312 3480585 3581845)))))) (n (n (n (n (n (q21 3685108 3790398 3897732 4007134) (q21 4118620 4232215 4347935 4465804)) (n (q21 4585839 4708064 4832495 4959157) (q21 5088066 5219246 5352714 5488494))) (n (n (q21 5626602 5767063 5909893 6055116) (q21 6202749 6352816 6505333 6660325)) (n (q21 6817808 6977806 7140336 7305422) (q21 7473080 7643335 7816203 7991708)))) (n (n (n (q21 8169867 8350704 8534235 8720485) (q21 8909470 9101214 9295734 9493054)) (n (q21 9693190 9896167 10102001 10310716) (q21 10522329 10736863 10954335 11174768))) (n (n (q21 11398179 11624590 11854019 12086487) (q21 12322012 12560615 12802314 13047129)) (n (q21 13295079 13546183 13800460 14057929) (q21 14318608 14582515 14849668 15120084))))) (n (n (n (n (q21 15393780 15670773 15951079 16234714) (q21 16521694 16812034 17105749 17402854)) (n (q21 17703363 18007290 18314649 18625453) (q21 18939715 19257448 19578664 19903375))) (n (n (q21 20231593 20563329 20898594 21237399) (q21 21579754 21925669 22275154 22628218)) (n (q21 22984870 23345119 23708973 24076440) (q21 24447528 24822244 25200595 25582588)))) (n (n (n (q21 25968229 26357524 26750479 27147099) (q21 27547389 27951354 28358998 28770325)) (n (q21 29185339 29604043 30026440 30452533) (q21 30882324 31315815 31753008 32193904))) (n (n (q21 32638504 33086809 33538819 33994534) (q21 34453954 34917079 35383909 35854444)) (n (q21 36328684 36806629 37288279 37773634) (q21 38262694 38755459 39251929 39752104))))))) (n (n (n (n (n (n (q21 40255984 40763569 41274859 41789854) (q21 42308554 42830959 43357069 43886884)) (n (q21 44420404 44957629 45498559 46043194) (q21 46591534 47143579 47699329 48258784))) (n (n (q21 48821944 49388809 49959379 50533654) (q21 51111634 51693319 52278709 52867804)) (n (q21 53460604 54057109 54657319 55261234) (q21 55868854 56480179 57095209 57713944)))) (n (n (n (q21 58336384 58962529 59592379 60225934) (q21 60863194 61504159 62148829 62797204)) (n (q21 63449284 64105069 64764559 65427754) (q21 66094654 66765259 67439569 68117584))) (n (n (q21 68799304 69484729 70173859 70866694) (q21 71563234 72263479 72967429 73675084)) (n (q21 74386444 75101509 75820279 76542754) (q21 77268934 77998819 78732409 79469704))))) (n (n (n (n (q21 80210704 80955409 81703819 82455934) (q21 83211754 83971279 84734509 85501444)) (n (q21 86272084 87046429 87824479 88606234) (q21 89391694 90180859 90973729 91770304))) (n (n (q21 92570584 93374569 94182259 94993654) (q21 95808754 96627559 97450069 98276284)) (n (q21 99106204 99939829 100777159 101618194) (q21 102462934 103311379 104163529 105019384)))) (n (n (n (q21 105878944 106742209 107609179 108479854) (q21 109354234 110232319 111114109 111999604)) (n (q21 112888804 113781709 114678319 115578634) (q21 116482654 117390379 118301809 119216944))) (n (n (q21 120135784 121058329 121984579 122914534) (q21 123848194 124785559 125726629 126671404)) (n (q21 127619884 128572069 129527959 130487554) (q21 131450854 132417859 133388569 134362984)))))) (n (n (n (n (n (q21 135341104 136322929 137308459 138297694) (q21 139290634 140287279 141287629 142291684)) (n (q21 143299444 144310909 145326079 146344954) (q21 147367534 148393819 149423809 150457504))) (n (n (q21 151494904 152536009 153580819 154629334) (q21 155681554 156737479 157797109 158860444)) (n (q21 159927484 160998229 162072679 163150834) (q21 164232694 165318259 166407529 167500504)))) (n (n (n (q21 168597184 169697569 170801659 171909454) (q21 173020954 174136159 175255069 176377684)) (n (q21 177504004 178634029 179767759 180905194) (q21 182046334 183191179 184339729 185491984))) (n (n (q21 186647944 187807609 188970979 190138054) (q21 191308834 192483319 193661509 194843404)) (n (q21 196029004 197218309 198411319 199608034) (q21 200808454 202012579 203220409 204431944))))) (n (n (n (n (q21 205647184 206866129 208088779 209315134) (q21 210545194 211778959 213016429 214257604)) (n (q21 215502484 216751069 218003359 219259354) (q21 220519054 221782459 223049569 224320384))) (n (n (q21 225594904 226873129 228155059 229440694) (q21 230730034 232023079 233319829 234620284)) (n (q21 235924444 237232309 238543879 239859154) (q21 241178134 242500819 243827209 245157304)))) (n (n (n (q21 246491104 247828609 249169819 250514734) (q21 251863354 253215679 254571709 255931444)) (n (q21 257294884 258662029 260032879 261407434) (q21 262785694 264167659 265553329 266942704))) (n (n (q21 268335784 269732569 271133059 272537254) (q21 273945154 275356759 276772069 278191084)) (n (q21 279613804 281040229 282470359 283904194) (q21 285341734 286782979 288227929 289676584)))))))) (n (n (n (n (n (n (n (q21 291128944 292585009 294044779 295508254) (q21 296975434 298446319 299920909 301399204)) (n (q21 302881204 304366909 305856319 307349434) (q21 308846254 310346779 311851009 313358944))) (n (n (q21 314870584 316385929 317904979 319427734) (q21 320954194 322484359 324018229 325555804)) (n (q21 327097084 328642069 330190759 331743154) (q21 333299254 334859059 336422569 337989784)))) (n (n (n (q21 339560704 341135329 342713659 344295694) (q21 345881434 347470879 349064029 350660884)) (n (q21 352261444 353865709 355473679 357085354) (q21 358700734 360319819 361942609 363569104))) (n (n (q21 365199304 366833209 368470819 370112134) (q21 371757154 373405879 375058309 376714444)) (n (q21 378374284 380037829 381705079 383376034) (q21 385050694 386729059 388411129 390096904))))) (n (n (n (n (q21 391786384 393479569 395176459 396877054) (q21 398581354 400289359 402001069 403716484)) (n (q21 405435604 407158429 408884959 410615194) (q21 412349134 414086779 415828129 417573184))) (n (n (q21 419321944 421074409 422830579 424590454) (q21 426354034 428121319 429892309 431667004)) (n (q21 433445404 435227509 437013319 438802834) (q21 440596054 442392979 444193609 445997944)))) (n (n (n (q21 447805984 449617729 451433179 453252334) (q21 455075194 456901759 458732029 460566004)) (n (q21 462403684 464245069 466090159 467938954) (q21 469791454 471647659 473507569 475371184))) (n (n (q21 477238504 479109529 480984259 482862694) (q21 484744834 486630679 488520229 490413484)) (n (q21 492310444 494211109 496115479 498023554) (q21 499935334 501850819 503770009 505692904)))))) (n (n (n (n (n (q21 507619504 509549809 511483819 513421534) (q21 515362954 517308079 519256909 521209444)) (n (q21 523165684 525125629 527089279 529056634) (q21 531027694 533002459 534980929 536963104))) (n (n (q21 538948984 540938569 542931859 544928854) (q21 546929554 548933959 550942069 552953884)) (n (q21 554969404 556988629 559011559 561038194) (q21 563068534 565102579 567140329 569181784)))) (n (n (n (q21 571226944 573275809 575328379 577384654) (q21 579444634 581508319 583575709 585646804)) (n (q21 587721604 589800109 591882319 593968234) (q21 596057854 598151179 600248209 602348944))) (n (n (q21 604453384 606561529 608673379 610788934) (q21 612908194 615031159 617157829 619288204)) (n (q21 621422284 623560069 625701559 627846754) (q21 629995654 632148259 634304569 636464584))))) (n (n (n (n (q21 638628304 640795729 642966859 645141694) (q21 647320234 649502479 651688429 653878084)) (n (q21 656071444 658268509 660469279 662673754) (q21 664881934 667093819 669309409 671528704))) (n (n (q21 673751704 675978409 678208819 680442934) (q21 682680754 684922279 687167509 689416444)) (n (q21 691669084 693925429 696185479 698449234) (q21 700716694 702987859 705262729 707541304)))) (n (n (n (q21 709823584 712109569 714399259 716692654) (q21 718989754 721290559 723595069 725903284)) (n (q21 728215204 730530829 732850159 735173194) (q21 737499934 739830379 742164529 744502384))) (n (n (q21 746843944 749189209 751538179 753890854) (q21 756247234 758607319 760971109 763338604)) (n (q21 765709804 768084709 770463319 772845634) (q21 775231654 777621379 780014809 782411944))))))) (n (n (n (n (n (n (q21 784812784 787217329 789625579 792037534) (q21 794453194 796872559 799295629 801722404)) (n (q21 804152884 806587069 809024959 811466554) (q21 813911854 816360859 818813569 821269984))) (n (n (q21 823730104 826193929 828661459 831132694) (q21 833607634 836086279 838568629 841054684)) (n (q21 843544444 846037909 848535079 851035954) (q21 853540534 856048819 858560809 861076504)))) (n (n (n (q21 863595904 866119009 868645819 871176334) (q21 873710554 876248479 878790109 881335444)) (n (q21 883884484 886437229 888993679 891553834) (q21 894117694 896685259 899256529 901831504))) (n (n (q21 904410184 906992569 909578659 912168454) (q21 914761954 917359159 919960069 922564684)) (n (q21 925173004 927785029 930400759 933020194) (q21 935643334 938270179 940900729 943534984))))) (n (n (n (n (q21 946172944 948814609 951459979 954109054) (q21 956761834 959418319 962078509 964742404)) (n (q21 967410004 970081309 972756319 975435034) (q21 978117454 980803579 983493409 986186944))) (n (n (q21 988884184 991585129 994289779 996998134) (q21 999710194 1002425959 1005145429 1007868604)) (n (q21 1010595484 1013326069 1016060359 1018798354) (q21 1021540054 1024285459 1027034569 1029787384)))) (n (n (n (q21 1032543904 1035304129 1038068059 1040835694) (q21 1043607034 1046382079 1049160829 1051943284)) (n (q21 1054729444 1057519309 1060312879 1063110154) (q21 1065911134 1068715819 1071524209 1074336304))) (n (n (q21 1077152104 1079971609 1082794819 1085621734) (q21 1088452354 1091286679 1094124709 1096966444)) (n (q21 1099811884 1102661029 1105513879 1108370434) (q21 1111230694 1114094659 1116962329 1119833704)))))) (n (n (n (n (n (q21 1122708784 1125587569 1128470059 1131356254) (q21 1134246154 1137139759 1140037069 1142938084)) (n (q21 1145842804 1148751229 1151663359 1154579194) (q21 1157498734 1160421979 1163348929 1166279584))) (n (n (q21 1169213944 1172152009 1175093779 1178039254) (q21 1180988434 1183941319 1186897909 1189858204)) (n (q21 1192822204 1195789909 1198761319 1201736434) (q21 1204715254 1207697779 1210684009 1213673944)))) (n (n (n (q21 1216667584 1219664929 1222665979 1225670734) (q21 1228679194 1231691359 1234707229 1237726804)) (n (q21 1240750084 1243777069 1246807759 1249842154) (q21 1252880254 1255922059 1258967569 1262016784))) (n (n (q21 1265069704 1268126329 1271186659 1274250694) (q21 1277318434 1280389879 1283465029 1286543884)) (n (q21 1289626444 1292712709 1295802679 1298896354) (q21 1301993734 1305094819 1308199609 1311308104))))) (n (n (n (n (q21 1314420304 1317536209 1320655819 1323779134) (q21 1326906154 1330036879 1333171309 1336309444)) (n (q21 1339451284 1342596829 1345746079 1348899034) (q21 1352055694 1355216059 1358380129 1361547904))) (n (n (q21 1364719384 1367894569 1371073459 1374256054) (q21 1377442354 1380632359 1383826069 1387023484)) (n (q21 1390224604 1393429429 1396637959 1399850194) (q21 1403066134 1406285779 1409509129 1412736184)))) (n (n (n (q21 1415966944 1419201409 1422439579 1425681454) (q21 1428927034 1432176319 1435429309 1438686004)) (n (q21 1441946404 1445210509 1448478319 1451749834) (q21 1455025054 1458303979 1461586609 1464872944))) (n (n (q21 1468162984 1471456729 1474754179 1478055334) (q21 1481360194 1484668759 1487981029 1491297004)) (n (q21 1494616684 1497940069 1501267159 1504597954) (q21 1507932454 1511270659 1514612569 1517958184)))))))))
theorem rank_eq_120_56 : buildWUTables 120 56 = (baseRank_120_56, tailRank_120_56) := by decide +kernel
private theorem baseStats_120_56 : tailBase 120 56 = (222300, 18742360, 15404060, 1710084740) := by decide +kernel
private theorem plateStats_120_56 : tailPlate 120 56 = (3705, 295184) := by decide +kernel
theorem groupStats_383_120_56 : statsWU 383 120 56 = (1200420, 264739540, 93332636, 69259214960) :=
  statsWU_of_cached (by decide) baseStats_120_56 plateStats_120_56 (by decide +kernel)

def baseRank_120_58 : BTree Nat := (n (n (n (n (n (n (n (n (q21 0 3716 7489 11322) (q21 18864 26520 34291 45763)) (n (q21 57402 69209 84706 100420) (q21 116352 135960 155832 175969))) (n (n (q21 199765 223869 248282 276334) (q21 304735 333486 365853 398607)) (n (q21 431749 468481 505635 543212) (q21 584350 625942 667989 713565)))) (n (n (n (q21 759624 806167 856204 906750) (q21 957806 1012318 1067362 1122939)) (n (q21 1181931 1241475 1301572 1365040) (q21 1429077 1493684 1561615 1630129))) (n (n (q21 1699227 1771599 1844565 1918126) (q21 1994908 2072292 2150279 2231431)) (n (q21 2313190 2395557 2481030 2567112) (q21 2653805 2743543 2833892 2924853))))) (n (n (n (n (q21 3018799 3113355 3208526 3306618) (q21 3405322 3504640 3606819 3709608)) (n (q21 3813014 3919217 4026032 4133463) (q21 4243631 4354409 4465806 4579876))) (n (n (q21 4694558 4809858 4927771 5046294) (q21 5165438 5287131 5409436 5532361)) (n (q21 5657775 5783799 5910446 6039518) (q21 6169202 6299508 6432179 6565460)))) (n (n (n (q21 6699366 6835573 6972392 7109835) (q21 7249519 7389813 7530734 7673832)) (n (q21 7817542 7961878 8108331 8255394) (q21 8403086 8552831 8703188 8854173))) (n (n (q21 9007151 9160739 9314958 9471106) (q21 9627866 9785256 9944515 10104384)) (n (q21 10264886 10427193 10590112 10753663) (q21 10918959 11084865 11251406 11419628)))))) (n (n (n (n (n (q21 11588462 11757930 11929019 12100718) (q21 12273054 12446947 12621452 12796593)) (n (q21 12973231 13150479 13328366 13507686) (q21 13687618 13868188 14050131 14232684))) (n (n (q21 14415878 14600381 14785496 14971251) (q21 15158255 15345869 15534126 15723568)) (n (q21 15913622 16104318 16296139 16488570) (q21 16681646 16875783 17070532 17265925)))) (n (n (n (q21 17462319 17659323 17856974 18055562) (q21 18254762 18454608 18655331 18856664)) (n (q21 19058646 19261441 19464848 19668903) (q21 19873711 20079129 20285198 20491956))) (n (n (q21 20699326 20907346 21115995 21325255) (q21 21535105 21745584 21956614 22168234)) (n (q21 22380424 22593165 22806438 23020224) (q21 23234505 23449263 23664480 23880139))))) (n (n (n (n (q21 24096223 24312715 24529599 24746859) (q21 24964479 25182444 25400739 25619349)) (n (q21 25838260 26057458 26276929 26496660) (q21 26716638 26936850 27157284 27377928))) (n (n (q21 27598770 27819799 28041004 28262374) (q21 28483899 28705569 28927374 29149305)) (n (q21 29371353 29593509 29815765 30038113) (q21 30260545 30483054 30705633 30928275)))) (n (n (n (q21 31150974 31373724 31596519 31819354) (q21 32042224 32265124 32488050 32710998)) (n (q21 32933964 33156945 33379938 33602940) (q21 33825949 34048963 34271980 34494999))) (n (n (q21 34718019 34941039 35164059 35387079) (q21 35610099 35833119 36056139 36279159)) (n (q21 36502179 36725199 36948219 37171239) (q21 37394259 37617279 37840299 38063319))))))) (n (n (n (n (n (n (q21 38286339 38509359 38732379 38955399) (q21 39178419 39401439 39624459 39847479)) (n (q21 40070499 40293519 40516539 40739559) (q21 40962579 41185599 41408619 41631639))) (n (n (q21 41854659 42077679 42300699 42523719) (q21 42746739 42969759 43192779 43415799)) (n (q21 43638819 43861839 44084859 44307879) (q21 44530899 44753919 44976939 45199959)))) (n (n (n (q21 45422979 45645999 45869019 46092039) (q21 46315059 46538079 46761099 46984119)) (n (q21 47207139 47430159 47653179 47876199) (q21 48099219 48322239 48545259 48768279))) (n (n (q21 48991299 49214319 49437339 49660359) (q21 49883379 50106399 50329419 50552439)) (n (q21 50775459 50998479 51221499 51444519) (q21 51667539 51890559 52113579 52336599))))) (n (n (n (n (q21 52559619 52782639 53005659 53228679) (q21 53451699 53674719 53897739 54120759)) (n (q21 54343779 54566799 54789819 55012839) (q21 55235859 55458879 55681899 55904919))) (n (n (q21 56127939 56350959 56573979 56796999) (q21 57020019 57243039 57466059 57689079)) (n (q21 57912099 58135119 58358139 58581159) (q21 58804179 59027199 59250219 59473239)))) (n (n (n (q21 59696259 59919279 60142299 60365319) (q21 60588339 60811359 61034379 61257399)) (n (q21 61480419 61703439 61926459 62149479) (q21 62372499 62595519 62818539 63041559))) (n (n (q21 63264579 63487599 63710619 63933639) (q21 64156659 64379679 64602699 64825719)) (n (q21 65048739 65271759 65494779 65717799) (q21 65940819 66163839 66386859 66609879)))))) (n (n (n (n (n (q21 66832899 67055919 67278939 67501959) (q21 67724979 67947999 68171019 68394039)) (n (q21 68617059 68840079 69063099 69286119) (q21 69509139 69732159 69955179 70178199))) (n (n (q21 70401219 70624239 70847259 71070279) (q21 71293299 71516319 71739339 71962359)) (n (q21 72185379 72408399 72631419 72854439) (q21 73077459 73300479 73523499 73746519)))) (n (n (n (q21 73969539 74192559 74415579 74638599) (q21 74861619 75084639 75307659 75530679)) (n (q21 75753699 75976719 76199739 76422759) (q21 76645779 76868799 77091819 77314839))) (n (n (q21 77537859 77760879 77983899 78206919) (q21 78429939 78652959 78875979 79098999)) (n (q21 79322019 79545039 79768059 79991079) (q21 80214099 80437119 80660139 80883159))))) (n (n (n (n (q21 81106179 81329199 81552219 81775239) (q21 81998259 82221279 82444299 82667319)) (n (q21 82890339 83113359 83336379 83559399) (q21 83782419 84005439 84228459 84451479))) (n (n (q21 84674499 84897519 85120539 85343559) (q21 85566579 85789599 86012619 86235639)) (n (q21 86458659 86681679 86904699 87127719) (q21 87350739 87573759 87796779 88019799)))) (n (n (n (q21 88242819 88465839 88688859 88911879) (q21 89134899 89357919 89580939 89803959)) (n (q21 90026979 90249999 90473019 90696039) (q21 90919059 91142079 91365099 91588119))) (n (n (q21 91811139 92034159 92257179 92480199) (q21 92703219 92926239 93149259 93372279)) (n (q21 93595299 93818319 94041339 94264359) (q21 94487379 94710399 94933419 95156439)))))))) (n (n (n (n (n (n (n (q21 95379459 95602479 95825499 96048519) (q21 96271539 96494559 96717579 96940599)) (n (q21 97163619 97386639 97609659 97832679) (q21 98055699 98278719 98501739 98724759))) (n (n (q21 98947779 99170799 99393819 99616839) (q21 99839859 100062879 100285899 100508919)) (n (q21 100731939 100954959 101177979 101400999) (q21 101624019 101847039 102070059 102293079)))) (n (n (n (q21 102516099 102739119 102962139 103185159) (q21 103408179 103631199 103854219 104077239)) (n (q21 104300259 104523279 104746299 104969319) (q21 105192339 105415359 105638379 105861399))) (n (n (q21 106084419 106307439 106530459 106753479) (q21 106976499 107199519 107422539 107645559)) (n (q21 107868579 108091599 108314619 108537639) (q21 108760659 108983679 109206699 109429719))))) (n (n (n (n (q21 109652739 109875759 110098779 110321799) (q21 110544819 110767839 110990859 111213879)) (n (q21 111436899 111659919 111882939 112105959) (q21 112328979 112551999 112775019 112998039))) (n (n (q21 113221059 113444079 113667099 113890119) (q21 114113139 114336159 114559179 114782199)) (n (q21 115005219 115228239 115451259 115674279) (q21 115897299 116120319 116343339 116566359)))) (n (n (n (q21 116789379 117012399 117235419 117458439) (q21 117681459 117904479 118127499 118350519)) (n (q21 118573539 118796559 119019579 119242599) (q21 119465619 119688639 119911659 120134679))) (n (n (q21 120357699 120580719 120803739 121026759) (q21 121249779 121472799 121695819 121918839)) (n (q21 122141859 122364879 122587899 122810919) (q21 123033939 123256959 123479979 123702999)))))) (n (n (n (n (n (q21 123926019 124149039 124372059 124595079) (q21 124818099 125041119 125264139 125487159)) (n (q21 125710179 125933199 126156219 126379239) (q21 126602259 126825279 127048299 127271319))) (n (n (q21 127494339 127717359 127940379 128163399) (q21 128386419 128609439 128832459 129055479)) (n (q21 129278499 129501519 129724539 129947559) (q21 130170579 130393599 130616619 130839639)))) (n (n (n (q21 131062659 131285679 131508699 131731719) (q21 131954739 132177759 132400779 132623799)) (n (q21 132846819 133069839 133292859 133515879) (q21 133738899 133961919 134184939 134407959))) (n (n (q21 134630979 134853999 135077019 135300039) (q21 135523059 135746079 135969099 136192119)) (n (q21 136415139 136638159 136861179 137084199) (q21 137307219 137530239 137753259 137976279))))) (n (n (n (n (q21 138199299 138422319 138645339 138868359) (q21 139091379 139314399 139537419 139760439)) (n (q21 139983459 140206479 140429499 140652519) (q21 140875539 141098559 141321579 141544599))) (n (n (q21 141767619 141990639 142213659 142436679) (q21 142659699 142882719 143105739 143328759)) (n (q21 143551779 143774799 143997819 144220839) (q21 144443859 144666879 144889899 145112919)))) (n (n (n (q21 145335939 145558959 145781979 146004999) (q21 146228019 146451039 146674059 146897079)) (n (q21 147120099 147343119 147566139 147789159) (q21 148012179 148235199 148458219 148681239))) (n (n (q21 148904259 149127279 149350299 149573319) (q21 149796339 150019359 150242379 150465399)) (n (q21 150688419 150911439 151134459 151357479) (q21 151580499 151803519 152026539 152249559))))))) (n (n (n (n (n (n (q21 152472579 152695599 152918619 153141639) (q21 153364659 153587679 153810699 154033719)) (n (q21 154256739 154479759 154702779 154925799) (q21 155148819 155371839 155594859 155817879))) (n (n (q21 156040899 156263919 156486939 156709959) (q21 156932979 157155999 157379019 157602039)) (n (q21 157825059 158048079 158271099 158494119) (q21 158717139 158940159 159163179 159386199)))) (n (n (n (q21 159609219 159832239 160055259 160278279) (q21 160501299 160724319 160947339 161170359)) (n (q21 161393379 161616399 161839419 162062439) (q21 162285459 162508479 162731499 162954519))) (n (n (q21 163177539 163400559 163623579 163846599) (q21 164069619 164292639 164515659 164738679)) (n (q21 164961699 165184719 165407739 165630759) (q21 165853779 166076799 166299819 166522839))))) (n (n (n (n (q21 166745859 166968879 167191899 167414919) (q21 167637939 167860959 168083979 168306999)) (n (q21 168530019 168753039 168976059 169199079) (q21 169422099 169645119 169868139 170091159))) (n (n (q21 170314179 170537199 170760219 170983239) (q21 171206259 171429279 171652299 171875319)) (n (q21 172098339 172321359 172544379 172767399) (q21 172990419 173213439 173436459 173659479)))) (n (n (n (q21 173882499 174105519 174328539 174551559) (q21 174774579 174997599 175220619 175443639)) (n (q21 175666659 175889679 176112699 176335719) (q21 176558739 176781759 177004779 177227799))) (n (n (q21 177450819 177673839 177896859 178119879) (q21 178342899 178565919 178788939 179011959)) (n (q21 179234979 179457999 179681019 179904039) (q21 180127059 180350079 180573099 180796119)))))) (n (n (n (n (n (q21 181019139 181242159 181465179 181688199) (q21 181911219 182134239 182357259 182580279)) (n (q21 182803299 183026319 183249339 183472359) (q21 183695379 183918399 184141419 184364439))) (n (n (q21 184587459 184810479 185033499 185256519) (q21 185479539 185702559 185925579 186148599)) (n (q21 186371619 186594639 186817659 187040679) (q21 187263699 187486719 187709739 187932759)))) (n (n (n (q21 188155779 188378799 188601819 188824839) (q21 189047859 189270879 189493899 189716919)) (n (q21 189939939 190162959 190385979 190608999) (q21 190832019 191055039 191278059 191501079))) (n (n (q21 191724099 191947119 192170139 192393159) (q21 192616179 192839199 193062219 193285239)) (n (q21 193508259 193731279 193954299 194177319) (q21 194400339 194623359 194846379 195069399))))) (n (n (n (n (q21 195292419 195515439 195738459 195961479) (q21 196184499 196407519 196630539 196853559)) (n (q21 197076579 197299599 197522619 197745639) (q21 197968659 198191679 198414699 198637719))) (n (n (q21 198860739 199083759 199306779 199529799) (q21 199752819 199975839 200198859 200421879)) (n (q21 200644899 200867919 201090939 201313959) (q21 201536979 201759999 201983019 202206039)))) (n (n (n (q21 202429059 202652079 202875099 203098119) (q21 203321139 203544159 203767179 203990199)) (n (q21 204213219 204436239 204659259 204882279) (q21 205105299 205328319 205551339 205774359))) (n (n (q21 205997379 206220399 206443419 206666439) (q21 206889459 207112479 207335499 207558519)) (n (q21 207781539 208004559 208227579 208450599) (q21 208673619 208896639 209119659 209342679)))))))))
def tailRank_120_58 : BTree Nat := (n (n (n (n (n (n (n (n (q21 0 1 4 10) (q21 21 39 66 105)) (n (q21 159 231 325 445) (q21 595 780 1005 1275))) (n (n (q21 1596 1974 2415 2926) (q21 3514 4186 4950 5814)) (n (q21 6786 7875 9090 10440) (q21 11935 13585 15400 17391)))) (n (n (n (q21 19569 21945 24531 27339) (q21 30381 33670 37219 41041)) (n (q21 45150 49560 54285 59340) (q21 64740 70500 76636 83164))) (n (n (q21 90100 97461 105264 113526) (q21 122265 131499 141246 151525)) (n (q21 162355 173755 185745 198345) (q21 211574 225453 240001 255239))))) (n (n (n (n (q21 271186 287864 305291 323490) (q21 342479 362280 382912 404397)) (n (q21 426753 450003 474165 499261) (q21 525310 552334 580351 609384))) (n (n (q21 639451 670574 702772 736067) (q21 770477 806025 842729 880611)) (n (q21 919690 959988 1001523 1044318) (q21 1088391 1133764 1180456 1228489)))) (n (n (n (q21 1277881 1328655 1380829 1434425) (q21 1489462 1545962 1603943 1663428)) (n (q21 1724435 1786986 1851100 1916799) (q21 1984101 2053029 2123601 2195839))) (n (n (q21 2269762 2345392 2422747 2501850) (q21 2582719 2665376 2749840 2836133)) (n (q21 2924273 3014283 3106181 3199989) (q21 3295726 3393414 3493071 3594720)))))) (n (n (n (n (n (q21 3698379 3804070 3911812 4021627) (q21 4133533 4247553 4363705 4482011)) (n (q21 4602490 4725164 4850051 4977174) (q21 5106551 5238204 5372152 5508417))) (n (n (q21 5647017 5787975 5931309 6077041) (q21 6225190 6375778 6528823 6684348)) (n (q21 6842371 7002914 7165996 7331639) (q21 7499861 7670685 7844129 8020215)))) (n (n (n (q21 8198962 8380392 8564523 8751378) (q21 8940975 9133336 9328480 9526429)) (n (q21 9727201 9930819 10137301 10346669) (q21 10558942 10774142 10992287 11213400))) (n (n (q21 11437499 11664606 11894740 12127922) (q21 12364171 12603508 12845952 13091523)) (n (q21 13340241 13592125 13847194 14105467) (q21 14366962 14631697 14899690 15170958))))) (n (n (n (n (q21 15445518 15723387 16004581 16289116) (q21 16577008 16868272 17162923 17460976)) (n (q21 17762445 18067344 18375687 18687487) (q21 19002757 19321510 19643758 19969513))) (n (n (q21 20298787 20631591 20967936 21307833) (q21 21651292 21998323 22348936 22703140)) (n (q21 23060944 23422357 23787387 24156042) (q21 24528330 24904258 25283833 25667062)))) (n (n (n (q21 26053951 26444506 26838733 27236637) (q21 27638223 28043496 28452460 28865119)) (n (q21 29281477 29701537 30125302 30552775) (q21 30983958 31418853 31857462 32299786))) (n (n (q21 32745826 33195583 33649057 34106248) (q21 34567156 35031781 35500123 35972182)) (n (q21 36447958 36927451 37410661 37897588) (q21 38388232 38882593 39380671 39882466))))))) (n (n (n (n (n (n (q21 40387978 40897207 41410153 41926816) (q21 42447196 42971293 43499107 44030638)) (n (q21 44565886 45104851 45647533 46193932) (q21 46744048 47297881 47855431 48416698))) (n (n (q21 48981682 49550383 50122801 50698936) (q21 51278788 51862357 52449643 53040646)) (n (q21 53635366 54233803 54835957 55441828) (q21 56051416 56664721 57281743 57902482)))) (n (n (n (q21 58526938 59155111 59787001 60422608) (q21 61061932 61704973 62351731 63002206)) (n (q21 63656398 64314307 64975933 65641276) (q21 66310336 66983113 67659607 68339818))) (n (n (q21 69023746 69711391 70402753 71097832) (q21 71796628 72499141 73205371 73915318)) (n (q21 74628982 75346363 76067461 76792276) (q21 77520808 78253057 78989023 79728706))))) (n (n (n (n (q21 80472106 81219223 81970057 82724608) (q21 83482876 84244861 85010563 85779982)) (n (q21 86553118 87329971 88110541 88894828) (q21 89682832 90474553 91269991 92069146))) (n (n (q21 92872018 93678607 94488913 95302936) (q21 96120676 96942133 97767307 98596198)) (n (q21 99428806 100265131 101105173 101948932) (q21 102796408 103647601 104502511 105361138)))) (n (n (n (q21 106223482 107089543 107959321 108832816) (q21 109710028 110590957 111475603 112363966)) (n (q21 113256046 114151843 115051357 115954588) (q21 116861536 117772201 118686583 119604682))) (n (n (q21 120526498 121452031 122381281 123314248) (q21 124250932 125191333 126135451 127083286)) (n (q21 128034838 128990107 129949093 130911796) (q21 131878216 132848353 133822207 134799778)))))) (n (n (n (n (n (q21 135781066 136766071 137754793 138747232) (q21 139743388 140743261 141746851 142754158)) (n (q21 143765182 144779923 145798381 146820556) (q21 147846448 148876057 149909383 150946426))) (n (n (q21 151987186 153031663 154079857 155131768) (q21 156187396 157246741 158309803 159376582)) (n (q21 160447078 161521291 162599221 163680868) (q21 164766232 165855313 166948111 168044626)))) (n (n (n (q21 169144858 170248807 171356473 172467856) (q21 173582956 174701773 175824307 176950558)) (n (q21 178080526 179214211 180351613 181492732) (q21 182637568 183786121 184938391 186094378))) (n (n (q21 187254082 188417503 189584641 190755496) (q21 191930068 193108357 194290363 195476086)) (n (q21 196665526 197858683 199055557 200256148) (q21 201460456 202668481 203880223 205095682))))) (n (n (n (n (q21 206314858 207537751 208764361 209994688) (q21 211228732 212466493 213707971 214953166)) (n (q21 216202078 217454707 218711053 219971116) (q21 221234896 222502393 223773607 225048538))) (n (n (q21 226327186 227609551 228895633 230185432) (q21 231478948 232776181 234077131 235381798)) (n (q21 236690182 238002283 239318101 240637636) (q21 241960888 243287857 244618543 245952946)))) (n (n (n (q21 247291066 248632903 249978457 251327728) (q21 252680716 254037421 255397843 256761982)) (n (q21 258129838 259501411 260876701 262255708) (q21 263638432 265024873 266415031 267808906))) (n (n (q21 269206498 270607807 272012833 273421576) (q21 274834036 276250213 277670107 279093718)) (n (q21 280521046 281952091 283386853 284825332) (q21 286267528 287713441 289163071 290616418)))))))) (n (n (n (n (n (n (n (q21 292073482 293534263 294998761 296466976) (q21 297938908 299414557 300893923 302377006)) (n (q21 303863806 305354323 306848557 308346508) (q21 309848176 311353561 312862663 314375482))) (n (n (q21 315892018 317412271 318936241 320463928) (q21 321995332 323530453 325069291 326611846)) (n (q21 328158118 329708107 331261813 332819236) (q21 334380376 335945233 337513807 339086098)))) (n (n (n (q21 340662106 342241831 343825273 345412432) (q21 347003308 348597901 350196211 351798238)) (n (q21 353403982 355013443 356626621 358243516) (q21 359864128 361488457 363116503 364748266))) (n (n (q21 366383746 368022943 369665857 371312488) (q21 372962836 374616901 376274683 377936182)) (n (q21 379601398 381270331 382942981 384619348) (q21 386299432 387983233 389670751 391361986))))) (n (n (n (n (q21 393056938 394755607 396457993 398164096) (q21 399873916 401587453 403304707 405025678)) (n (q21 406750366 408478771 410210893 411946732) (q21 413686288 415429561 417176551 418927258))) (n (n (q21 420681682 422439823 424201681 425967256) (q21 427736548 429509557 431286283 433066726)) (n (q21 434850886 436638763 438430357 440225668) (q21 442024696 443827441 445633903 447444082)))) (n (n (n (q21 449257978 451075591 452896921 454721968) (q21 456550732 458383213 460219411 462059326)) (n (q21 463902958 465750307 467601373 469456156) (q21 471314656 473176873 475042807 476912458))) (n (n (q21 478785826 480662911 482543713 484428232) (q21 486316468 488208421 490104091 492003478)) (n (q21 493906582 495813403 497723941 499638196) (q21 501556168 503477857 505403263 507332386)))))) (n (n (n (n (n (q21 509265226 511201783 513142057 515086048) (q21 517033756 518985181 520940323 522899182)) (n (q21 524861758 526828051 528798061 530771788) (q21 532749232 534730393 536715271 538703866))) (n (n (q21 540696178 542692207 544691953 546695416) (q21 548702596 550713493 552728107 554746438)) (n (q21 556768486 558794251 560823733 562856932) (q21 564893848 566934481 568978831 571026898)))) (n (n (n (q21 573078682 575134183 577193401 579256336) (q21 581322988 583393357 585467443 587545246)) (n (q21 589626766 591712003 593800957 595893628) (q21 597990016 600090121 602193943 604301482))) (n (n (q21 606412738 608527711 610646401 612768808) (q21 614894932 617024773 619158331 621295606)) (n (q21 623436598 625581307 627729733 629881876) (q21 632037736 634197313 636360607 638527618))))) (n (n (n (n (q21 640698346 642872791 645050953 647232832) (q21 649418428 651607741 653800771 655997518)) (n (q21 658197982 660402163 662610061 664821676) (q21 667037008 669256057 671478823 673705306))) (n (n (q21 675935506 678169423 680407057 682648408) (q21 684893476 687142261 689394763 691650982)) (n (q21 693910918 696174571 698441941 700713028) (q21 702987832 705266353 707548591 709834546)))) (n (n (n (q21 712124218 714417607 716714713 719015536) (q21 721320076 723628333 725940307 728255998)) (n (q21 730575406 732898531 735225373 737555932) (q21 739890208 742228201 744569911 746915338))) (n (n (q21 749264482 751617343 753973921 756334216) (q21 758698228 761065957 763437403 765812566)) (n (q21 768191446 770574043 772960357 775350388) (q21 777744136 780141601 782542783 784947682))))))) (n (n (n (n (n (n (q21 787356298 789768631 792184681 794604448) (q21 797027932 799455133 801886051 804320686)) (n (q21 806759038 809201107 811646893 814096396) (q21 816549616 819006553 821467207 823931578))) (n (n (q21 826399666 828871471 831346993 833826232) (q21 836309188 838795861 841286251 843780358)) (n (q21 846278182 848779723 851284981 853793956) (q21 856306648 858823057 861343183 863867026)))) (n (n (n (q21 866394586 868925863 871460857 873999568) (q21 876541996 879088141 881638003 884191582)) (n (q21 886748878 889309891 891874621 894443068) (q21 897015232 899591113 902170711 904754026))) (n (n (q21 907341058 909931807 912526273 915124456) (q21 917726356 920331973 922941307 925554358)) (n (q21 928171126 930791611 933415813 936043732) (q21 938675368 941310721 943949791 946592578))))) (n (n (n (n (q21 949239082 951889303 954543241 957200896) (q21 959862268 962527357 965196163 967868686)) (n (q21 970544926 973224883 975908557 978595948) (q21 981287056 983981881 986680423 989382682))) (n (n (q21 992088658 994798351 997511761 1000228888) (q21 1002949732 1005674293 1008402571 1011134566)) (n (q21 1013870278 1016609707 1019352853 1022099716) (q21 1024850296 1027604593 1030362607 1033124338)))) (n (n (n (q21 1035889786 1038658951 1041431833 1044208432) (q21 1046988748 1049772781 1052560531 1055351998)) (n (q21 1058147182 1060946083 1063748701 1066555036) (q21 1069365088 1072178857 1074996343 1077817546))) (n (n (q21 1080642466 1083471103 1086303457 1089139528) (q21 1091979316 1094822821 1097670043 1100520982)) (n (q21 1103375638 1106234011 1109096101 1111961908) (q21 1114831432 1117704673 1120581631 1123462306)))))) (n (n (n (n (n (q21 1126346698 1129234807 1132126633 1135022176) (q21 1137921436 1140824413 1143731107 1146641518)) (n (q21 1149555646 1152473491 1155395053 1158320332) (q21 1161249328 1164182041 1167118471 1170058618))) (n (n (q21 1173002482 1175950063 1178901361 1181856376) (q21 1184815108 1187777557 1190743723 1193713606)) (n (q21 1196687206 1199664523 1202645557 1205630308) (q21 1208618776 1211610961 1214606863 1217606482)))) (n (n (n (q21 1220609818 1223616871 1226627641 1229642128) (q21 1232660332 1235682253 1238707891 1241737246)) (n (q21 1244770318 1247807107 1250847613 1253891836) (q21 1256939776 1259991433 1263046807 1266105898))) (n (n (q21 1269168706 1272235231 1275305473 1278379432) (q21 1281457108 1284538501 1287623611 1290712438)) (n (q21 1293804982 1296901243 1300001221 1303104916) (q21 1306212328 1309323457 1312438303 1315556866))))) (n (n (n (n (q21 1318679146 1321805143 1324934857 1328068288) (q21 1331205436 1334346301 1337490883 1340639182)) (n (q21 1343791198 1346946931 1350106381 1353269548) (q21 1356436432 1359607033 1362781351 1365959386))) (n (n (q21 1369141138 1372326607 1375515793 1378708696) (q21 1381905316 1385105653 1388309707 1391517478)) (n (q21 1394728966 1397944171 1401163093 1404385732) (q21 1407612088 1410842161 1414075951 1417313458)))) (n (n (n (q21 1420554682 1423799623 1427048281 1430300656) (q21 1433556748 1436816557 1440080083 1443347326)) (n (q21 1446618286 1449892963 1453171357 1456453468) (q21 1459739296 1463028841 1466322103 1469619082))) (n (n (q21 1472919778 1476224191 1479532321 1482844168) (q21 1486159732 1489479013 1492802011 1496128726)) (n (q21 1499459158 1502793307 1506131173 1509472756) (q21 1512818056 1516167073 1519519807 1522876258)))))))))
theorem rank_eq_120_58 : buildWUTables 120 58 = (baseRank_120_58, tailRank_120_58) := by decide +kernel
private theorem baseStats_120_58 : tailBase 120 58 = (223020, 18806781, 15488562, 1716065799) := by decide +kernel
private theorem plateStats_120_58 : tailPlate 120 58 = (3717, 296593) := by decide +kernel
theorem groupStats_383_120_58 : statsWU 383 120 58 = (1204308, 265600713, 93789114, 69483978627) :=
  statsWU_of_cached (by decide) baseStats_120_58 plateStats_120_58 (by decide +kernel)

def baseRank_122_55 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData601
def tailRank_122_55 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData298
theorem rank_eq_122_55 : buildWUTables 122 55 = (baseRank_122_55, tailRank_122_55) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_122_55
theorem groupStats_336_122_55 : statsWU 336 122 55 = (1051008, 207394152, 82476576, 47934847912) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_336_122_55
theorem groupStats_355_122_55 : statsWU 355 122 55 = (1123360, 232427944, 88323788, 56598710504) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_355_122_55


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece21

section BundlePiece22

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q22 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_122_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData602
def tailRank_122_56 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData302
theorem rank_eq_122_56 : buildWUTables 122 56 = (baseRank_122_56, tailRank_122_56) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_122_56
theorem groupStats_383_122_56 : statsWU 383 122 56 = (1233537, 272614223, 97356323, 71369058275) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_383_122_56

def baseRank_122_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData603
def tailRank_122_58 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData308
theorem rank_eq_122_58 : buildWUTables 122 58 = (baseRank_122_58, tailRank_122_58) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.rank_eq_122_58
private theorem baseStats_122_58 : tailBase 122 58 = (233935, 20057050, 16504660, 1860780350) := by decide +kernel
private theorem plateStats_122_58 : tailPlate 122 58 = (3835, 310930) := by decide +kernel
theorem groupStats_373_122_58 : statsWU 373 122 58 = (1200355, 259246000, 94859020, 66174259580) :=
  statsWU_of_cached (by decide) baseStats_122_58 plateStats_122_58 (by decide +kernel)
theorem groupStats_383_122_58 : statsWU 383 122 58 = (1238705, 273761475, 97968320, 71668683255) :=
  Koala7000.Anchor25QCert.ClosingRegularCache7045.groupStats_383_122_58


end Koala7000.Anchor25QCert.RegularCache7045

end BundlePiece22
