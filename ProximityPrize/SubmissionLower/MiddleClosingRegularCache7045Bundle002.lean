import ProximityPrize.SubmissionLower.AnchorStatsTail7034
import ProximityPrize.SubmissionLower.PackedRankData7040Part002
import ProximityPrize.SubmissionLower.PackedRankData7040Part000
import ProximityPrize.SubmissionLower.PackedRankData7040Part001
import ProximityPrize.SubmissionLower.PackedRankData7040Part003

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q0 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_78_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData432
def tailRank_78_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData152
theorem rank_eq_78_40 : buildWUTables 78 40 = (baseRank_78_40, tailRank_78_40) := by decide +kernel
private theorem baseStats_78_40 : tailBase 78 40 = (62400, 3406000, 2808260, 201401200) := by decide +kernel
private theorem plateStats_78_40 : tailPlate 78 40 = (1600, 82940) := by decide +kernel
theorem groupStats_231_78_40 : statsWU 231 78 40 = (308800, 41474800, 15581020, 6569978800) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_243_78_40 : statsWU 243 78 40 = (328000, 46034800, 16576300, 7653207600) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_244_78_40 : statsWU 244 78 40 = (329600, 46425200, 16659240, 7748465200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_245_78_40 : statsWU 245 78 40 = (331200, 46817200, 16742180, 7844505200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_246_78_40 : statsWU 246 78 40 = (332800, 47210800, 16825120, 7941330800) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_247_78_40 : statsWU 247 78 40 = (334400, 47606000, 16908060, 8038945200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_250_78_40 : statsWU 250 78 40 = (339200, 48801200, 17156880, 8336553200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_251_78_40 : statsWU 251 78 40 = (340800, 49202800, 17239820, 8437354800) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_252_78_40 : statsWU 252 78 40 = (342400, 49606000, 17322760, 8538961200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_253_78_40 : statsWU 253 78 40 = (344000, 50010800, 17405700, 8641375600) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_254_78_40 : statsWU 254 78 40 = (345600, 50417200, 17488640, 8744601200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_255_78_40 : statsWU 255 78 40 = (347200, 50825200, 17571580, 8848641200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_256_78_40 : statsWU 256 78 40 = (348800, 51234800, 17654520, 8953498800) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_257_78_40 : statsWU 257 78 40 = (350400, 51646000, 17737460, 9059177200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_261_78_40 : statsWU 261 78 40 = (356800, 53306800, 18069220, 9490162800) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_263_78_40 : statsWU 263 78 40 = (360000, 54146800, 18235100, 9710663600) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_268_78_40 : statsWU 268 78 40 = (368000, 56274800, 18649800, 10276727600) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_269_78_40 : statsWU 269 78 40 = (369600, 56705200, 18732740, 10392505200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_270_78_40 : statsWU 270 78 40 = (371200, 57137200, 18815680, 10509145200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_276_78_40 : statsWU 276 78 40 = (380800, 59762800, 19313320, 11227274800) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_277_78_40 : statsWU 277 78 40 = (382400, 60206000, 19396260, 11350041200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_278_78_40 : statsWU 278 78 40 = (384000, 60650800, 19479200, 11473695600) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_279_78_40 : statsWU 279 78 40 = (385600, 61097200, 19562140, 11598241200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_280_78_40 : statsWU 280 78 40 = (387200, 61545200, 19645080, 11723681200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_281_78_40 : statsWU 281 78 40 = (388800, 61994800, 19728020, 11850018800) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_282_78_40 : statsWU 282 78 40 = (390400, 62446000, 19810960, 11977257200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_283_78_40 : statsWU 283 78 40 = (392000, 62898800, 19893900, 12105399600) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_284_78_40 : statsWU 284 78 40 = (393600, 63353200, 19976840, 12234449200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_285_78_40 : statsWU 285 78 40 = (395200, 63809200, 20059780, 12364409200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_286_78_40 : statsWU 286 78 40 = (396800, 64266800, 20142720, 12495282800) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)
theorem groupStats_287_78_40 : statsWU 287 78 40 = (398400, 64726000, 20225660, 12627073200) :=
  statsWU_of_cached (by decide) baseStats_78_40 plateStats_78_40 (by decide +kernel)

def baseRank_78_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData432
def tailRank_78_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData152
theorem rank_eq_78_41 : buildWUTables 78 41 = (baseRank_78_41, tailRank_78_41) := by decide +kernel
private theorem baseStats_78_41 : tailBase 78 41 = (62400, 3406000, 2808260, 201401200) := by decide +kernel
private theorem plateStats_78_41 : tailPlate 78 41 = (1600, 82940) := by decide +kernel
theorem groupStats_238_78_41 : statsWU 238 78 41 = (320000, 44106800, 16161600, 7188543600) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_243_78_41 : statsWU 243 78 41 = (328000, 46034800, 16576300, 7653207600) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_244_78_41 : statsWU 244 78 41 = (329600, 46425200, 16659240, 7748465200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_245_78_41 : statsWU 245 78 41 = (331200, 46817200, 16742180, 7844505200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_246_78_41 : statsWU 246 78 41 = (332800, 47210800, 16825120, 7941330800) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_247_78_41 : statsWU 247 78 41 = (334400, 47606000, 16908060, 8038945200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_251_78_41 : statsWU 251 78 41 = (340800, 49202800, 17239820, 8437354800) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_252_78_41 : statsWU 252 78 41 = (342400, 49606000, 17322760, 8538961200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_253_78_41 : statsWU 253 78 41 = (344000, 50010800, 17405700, 8641375600) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_254_78_41 : statsWU 254 78 41 = (345600, 50417200, 17488640, 8744601200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_255_78_41 : statsWU 255 78 41 = (347200, 50825200, 17571580, 8848641200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_256_78_41 : statsWU 256 78 41 = (348800, 51234800, 17654520, 8953498800) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_257_78_41 : statsWU 257 78 41 = (350400, 51646000, 17737460, 9059177200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_261_78_41 : statsWU 261 78 41 = (356800, 53306800, 18069220, 9490162800) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_262_78_41 : statsWU 262 78 41 = (358400, 53726000, 18152160, 9599993200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_263_78_41 : statsWU 263 78 41 = (360000, 54146800, 18235100, 9710663600) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_268_78_41 : statsWU 268 78 41 = (368000, 56274800, 18649800, 10276727600) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_269_78_41 : statsWU 269 78 41 = (369600, 56705200, 18732740, 10392505200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_270_78_41 : statsWU 270 78 41 = (371200, 57137200, 18815680, 10509145200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_276_78_41 : statsWU 276 78 41 = (380800, 59762800, 19313320, 11227274800) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_277_78_41 : statsWU 277 78 41 = (382400, 60206000, 19396260, 11350041200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_278_78_41 : statsWU 278 78 41 = (384000, 60650800, 19479200, 11473695600) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_279_78_41 : statsWU 279 78 41 = (385600, 61097200, 19562140, 11598241200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_280_78_41 : statsWU 280 78 41 = (387200, 61545200, 19645080, 11723681200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_281_78_41 : statsWU 281 78 41 = (388800, 61994800, 19728020, 11850018800) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_282_78_41 : statsWU 282 78 41 = (390400, 62446000, 19810960, 11977257200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_283_78_41 : statsWU 283 78 41 = (392000, 62898800, 19893900, 12105399600) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_284_78_41 : statsWU 284 78 41 = (393600, 63353200, 19976840, 12234449200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_285_78_41 : statsWU 285 78 41 = (395200, 63809200, 20059780, 12364409200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_286_78_41 : statsWU 286 78 41 = (396800, 64266800, 20142720, 12495282800) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)
theorem groupStats_287_78_41 : statsWU 287 78 41 = (398400, 64726000, 20225660, 12627073200) :=
  statsWU_of_cached (by decide) baseStats_78_41 plateStats_78_41 (by decide +kernel)

def baseRank_78_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData432
def tailRank_78_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData152
theorem rank_eq_78_42 : buildWUTables 78 42 = (baseRank_78_42, tailRank_78_42) := by decide +kernel
private theorem baseStats_78_42 : tailBase 78 42 = (62400, 3406000, 2808260, 201401200) := by decide +kernel
private theorem plateStats_78_42 : tailPlate 78 42 = (1600, 82940) := by decide +kernel
theorem groupStats_238_78_42 : statsWU 238 78 42 = (320000, 44106800, 16161600, 7188543600) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_243_78_42 : statsWU 243 78 42 = (328000, 46034800, 16576300, 7653207600) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_244_78_42 : statsWU 244 78 42 = (329600, 46425200, 16659240, 7748465200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_245_78_42 : statsWU 245 78 42 = (331200, 46817200, 16742180, 7844505200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_246_78_42 : statsWU 246 78 42 = (332800, 47210800, 16825120, 7941330800) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_247_78_42 : statsWU 247 78 42 = (334400, 47606000, 16908060, 8038945200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_251_78_42 : statsWU 251 78 42 = (340800, 49202800, 17239820, 8437354800) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_252_78_42 : statsWU 252 78 42 = (342400, 49606000, 17322760, 8538961200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_253_78_42 : statsWU 253 78 42 = (344000, 50010800, 17405700, 8641375600) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_254_78_42 : statsWU 254 78 42 = (345600, 50417200, 17488640, 8744601200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_255_78_42 : statsWU 255 78 42 = (347200, 50825200, 17571580, 8848641200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_256_78_42 : statsWU 256 78 42 = (348800, 51234800, 17654520, 8953498800) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_257_78_42 : statsWU 257 78 42 = (350400, 51646000, 17737460, 9059177200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_261_78_42 : statsWU 261 78 42 = (356800, 53306800, 18069220, 9490162800) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_262_78_42 : statsWU 262 78 42 = (358400, 53726000, 18152160, 9599993200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_263_78_42 : statsWU 263 78 42 = (360000, 54146800, 18235100, 9710663600) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_268_78_42 : statsWU 268 78 42 = (368000, 56274800, 18649800, 10276727600) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_269_78_42 : statsWU 269 78 42 = (369600, 56705200, 18732740, 10392505200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_270_78_42 : statsWU 270 78 42 = (371200, 57137200, 18815680, 10509145200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_276_78_42 : statsWU 276 78 42 = (380800, 59762800, 19313320, 11227274800) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_277_78_42 : statsWU 277 78 42 = (382400, 60206000, 19396260, 11350041200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_278_78_42 : statsWU 278 78 42 = (384000, 60650800, 19479200, 11473695600) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_279_78_42 : statsWU 279 78 42 = (385600, 61097200, 19562140, 11598241200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_280_78_42 : statsWU 280 78 42 = (387200, 61545200, 19645080, 11723681200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_281_78_42 : statsWU 281 78 42 = (388800, 61994800, 19728020, 11850018800) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_282_78_42 : statsWU 282 78 42 = (390400, 62446000, 19810960, 11977257200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_283_78_42 : statsWU 283 78 42 = (392000, 62898800, 19893900, 12105399600) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_284_78_42 : statsWU 284 78 42 = (393600, 63353200, 19976840, 12234449200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_285_78_42 : statsWU 285 78 42 = (395200, 63809200, 20059780, 12364409200) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)
theorem groupStats_286_78_42 : statsWU 286 78 42 = (396800, 64266800, 20142720, 12495282800) :=
  statsWU_of_cached (by decide) baseStats_78_42 plateStats_78_42 (by decide +kernel)

def baseRank_79_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData433
def tailRank_79_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData131
theorem rank_eq_79_36 : buildWUTables 79 36 = (baseRank_79_36, tailRank_79_36) := by decide +kernel
private theorem baseStats_79_36 : tailBase 79 36 = (64306, 3553924, 2916266, 212835766) := by decide +kernel
private theorem plateStats_79_36 : tailPlate 79 36 = (1628, 85174) := by decide +kernel
theorem groupStats_273_79_36 : statsWU 273 79 36 = (381766, 59426884, 19525196, 11052401646) :=
  statsWU_of_cached (by decide) baseStats_79_36 plateStats_79_36 (by decide +kernel)
theorem groupStats_274_79_36 : statsWU 274 79 36 = (383394, 59872956, 19610370, 11174625374) :=
  statsWU_of_cached (by decide) baseStats_79_36 plateStats_79_36 (by decide +kernel)
theorem groupStats_275_79_36 : statsWU 275 79 36 = (385022, 60320656, 19695544, 11297742874) :=
  statsWU_of_cached (by decide) baseStats_79_36 plateStats_79_36 (by decide +kernel)
theorem groupStats_276_79_36 : statsWU 276 79 36 = (386650, 60769984, 19780718, 11421757402) :=
  statsWU_of_cached (by decide) baseStats_79_36 plateStats_79_36 (by decide +kernel)
theorem groupStats_277_79_36 : statsWU 277 79 36 = (388278, 61220940, 19865892, 11546672214) :=
  statsWU_of_cached (by decide) baseStats_79_36 plateStats_79_36 (by decide +kernel)
theorem groupStats_278_79_36 : statsWU 278 79 36 = (389906, 61673524, 19951066, 11672490566) :=
  statsWU_of_cached (by decide) baseStats_79_36 plateStats_79_36 (by decide +kernel)
theorem groupStats_279_79_36 : statsWU 279 79 36 = (391534, 62127736, 20036240, 11799215714) :=
  statsWU_of_cached (by decide) baseStats_79_36 plateStats_79_36 (by decide +kernel)
theorem groupStats_280_79_36 : statsWU 280 79 36 = (393162, 62583576, 20121414, 11926850914) :=
  statsWU_of_cached (by decide) baseStats_79_36 plateStats_79_36 (by decide +kernel)
theorem groupStats_281_79_36 : statsWU 281 79 36 = (394790, 63041044, 20206588, 12055399422) :=
  statsWU_of_cached (by decide) baseStats_79_36 plateStats_79_36 (by decide +kernel)
theorem groupStats_282_79_36 : statsWU 282 79 36 = (396418, 63500140, 20291762, 12184864494) :=
  statsWU_of_cached (by decide) baseStats_79_36 plateStats_79_36 (by decide +kernel)

def baseRank_79_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData434
def tailRank_79_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData138
theorem rank_eq_79_37 : buildWUTables 79 37 = (baseRank_79_37, tailRank_79_37) := by decide +kernel
private theorem baseStats_79_37 : tailBase 79 37 = (64543, 3567839, 2934379, 213683899) := by decide +kernel
private theorem plateStats_79_37 : tailPlate 79 37 = (1634, 85633) := by decide +kernel
theorem groupStats_206_79_37 : statsWU 206 79 37 = (273695, 33371999, 13895403, 4746321467) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)
theorem groupStats_217_79_37 : statsWU 217 79 37 = (291669, 37182487, 14837366, 5554324663) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)
theorem groupStats_218_79_37 : statsWU 218 79 37 = (293303, 37538699, 14922999, 5631978879) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)
theorem groupStats_219_79_37 : statsWU 219 79 37 = (294937, 37896545, 15008632, 5710347153) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)
theorem groupStats_220_79_37 : statsWU 220 79 37 = (296571, 38256025, 15094265, 5789432753) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)
theorem groupStats_221_79_37 : statsWU 221 79 37 = (298205, 38617139, 15179898, 5869238947) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)
theorem groupStats_222_79_37 : statsWU 222 79 37 = (299839, 38979887, 15265531, 5949769003) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)
theorem groupStats_272_79_37 : statsWU 272 79 37 = (381539, 59200637, 19547181, 10971418653) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)
theorem groupStats_273_79_37 : statsWU 273 79 37 = (383173, 59646719, 19632814, 11093199039) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)
theorem groupStats_274_79_37 : statsWU 274 79 37 = (384807, 60094435, 19718447, 11215873223) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)
theorem groupStats_275_79_37 : statsWU 275 79 37 = (386441, 60543785, 19804080, 11339444473) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)
theorem groupStats_276_79_37 : statsWU 276 79 37 = (388075, 60994769, 19889713, 11463916057) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)
theorem groupStats_277_79_37 : statsWU 277 79 37 = (389709, 61447387, 19975346, 11589291243) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)
theorem groupStats_278_79_37 : statsWU 278 79 37 = (391343, 61901639, 20060979, 11715573299) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)
theorem groupStats_279_79_37 : statsWU 279 79 37 = (392977, 62357525, 20146612, 11842765493) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)
theorem groupStats_280_79_37 : statsWU 280 79 37 = (394611, 62815045, 20232245, 11970871093) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)
theorem groupStats_281_79_37 : statsWU 281 79 37 = (396245, 63274199, 20317878, 12099893367) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)
theorem groupStats_287_79_37 : statsWU 287 79 37 = (406049, 66063437, 20831676, 12893460173) :=
  statsWU_of_cached (by decide) baseStats_79_37 plateStats_79_37 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q1 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_79_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData435
def tailRank_79_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData146
theorem rank_eq_79_38 : buildWUTables 79 38 = (baseRank_79_38, tailRank_79_38) := by decide +kernel
private theorem baseStats_79_38 : tailBase 79 38 = (64701, 3577119, 2946619, 214249581) := by decide +kernel
private theorem plateStats_79_38 : tailPlate 79 38 = (1638, 85943) := by decide +kernel
theorem groupStats_217_79_38 : statsWU 217 79 38 = (292383, 37274055, 14892696, 5567964129) :=
  statsWU_of_cached (by decide) baseStats_79_38 plateStats_79_38 (by decide +kernel)
theorem groupStats_218_79_38 : statsWU 218 79 38 = (294021, 37631139, 14978639, 5645808441) :=
  statsWU_of_cached (by decide) baseStats_79_38 plateStats_79_38 (by decide +kernel)
theorem groupStats_219_79_38 : statsWU 219 79 38 = (295659, 37989861, 15064582, 5724368559) :=
  statsWU_of_cached (by decide) baseStats_79_38 plateStats_79_38 (by decide +kernel)
theorem groupStats_272_79_38 : statsWU 272 79 38 = (382473, 59346105, 19619561, 10998319059) :=
  statsWU_of_cached (by decide) baseStats_79_38 plateStats_79_38 (by decide +kernel)
theorem groupStats_273_79_38 : statsWU 273 79 38 = (384111, 59793279, 19705504, 11120397561) :=
  statsWU_of_cached (by decide) baseStats_79_38 plateStats_79_38 (by decide +kernel)
theorem groupStats_274_79_38 : statsWU 274 79 38 = (385749, 60242091, 19791447, 11243372049) :=
  statsWU_of_cached (by decide) baseStats_79_38 plateStats_79_38 (by decide +kernel)
theorem groupStats_275_79_38 : statsWU 275 79 38 = (387387, 60692541, 19877390, 11367245799) :=
  statsWU_of_cached (by decide) baseStats_79_38 plateStats_79_38 (by decide +kernel)
theorem groupStats_276_79_38 : statsWU 276 79 38 = (389025, 61144629, 19963333, 11492022087) :=
  statsWU_of_cached (by decide) baseStats_79_38 plateStats_79_38 (by decide +kernel)
theorem groupStats_277_79_38 : statsWU 277 79 38 = (390663, 61598355, 20049276, 11617704189) :=
  statsWU_of_cached (by decide) baseStats_79_38 plateStats_79_38 (by decide +kernel)
theorem groupStats_278_79_38 : statsWU 278 79 38 = (392301, 62053719, 20135219, 11744295381) :=
  statsWU_of_cached (by decide) baseStats_79_38 plateStats_79_38 (by decide +kernel)
theorem groupStats_279_79_38 : statsWU 279 79 38 = (393939, 62510721, 20221162, 11871798939) :=
  statsWU_of_cached (by decide) baseStats_79_38 plateStats_79_38 (by decide +kernel)
theorem groupStats_280_79_38 : statsWU 280 79 38 = (395577, 62969361, 20307105, 12000218139) :=
  statsWU_of_cached (by decide) baseStats_79_38 plateStats_79_38 (by decide +kernel)
theorem groupStats_286_79_38 : statsWU 286 79 38 = (405405, 65755599, 20822763, 12790145277) :=
  statsWU_of_cached (by decide) baseStats_79_38 plateStats_79_38 (by decide +kernel)
theorem groupStats_287_79_38 : statsWU 287 79 38 = (407043, 66225705, 20908706, 12925065699) :=
  statsWU_of_cached (by decide) baseStats_79_38 plateStats_79_38 (by decide +kernel)

def baseRank_79_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData436
def tailRank_79_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData153
theorem rank_eq_79_39 : buildWUTables 79 39 = (baseRank_79_39, tailRank_79_39) := by decide +kernel
private theorem baseStats_79_39 : tailBase 79 39 = (64780, 3581760, 2952820, 214532500) := by decide +kernel
private theorem plateStats_79_39 : tailPlate 79 39 = (1640, 86100) := by decide +kernel
theorem groupStats_217_79_39 : statsWU 217 79 39 = (292740, 37319840, 14920720, 5574783940) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_218_79_39 : statsWU 218 79 39 = (294380, 37677360, 15006820, 5652723300) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_219_79_39 : statsWU 219 79 39 = (296020, 38036520, 15092920, 5731379340) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_242_79_39 : statsWU 242 79 39 = (333740, 46749840, 17073220, 7745815940) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_243_79_39 : statsWU 243 79 39 = (335380, 47148360, 17159320, 7842656300) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_244_79_39 : statsWU 244 79 39 = (337020, 47548520, 17245420, 7940295340) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_245_79_39 : statsWU 245 79 39 = (338660, 47950320, 17331520, 8038736340) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_246_79_39 : statsWU 246 79 39 = (340300, 48353760, 17417620, 8137982580) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_247_79_39 : statsWU 247 79 39 = (341940, 48758840, 17503720, 8238037340) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_248_79_39 : statsWU 248 79 39 = (343580, 49165560, 17589820, 8338903900) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_249_79_39 : statsWU 249 79 39 = (345220, 49573920, 17675920, 8440585540) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_250_79_39 : statsWU 250 79 39 = (346860, 49983920, 17762020, 8543085540) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_251_79_39 : statsWU 251 79 39 = (348500, 50395560, 17848120, 8646407180) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_252_79_39 : statsWU 252 79 39 = (350140, 50808840, 17934220, 8750553740) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_253_79_39 : statsWU 253 79 39 = (351780, 51223760, 18020320, 8855528500) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_259_79_39 : statsWU 259 79 39 = (361620, 53747720, 18536920, 9502952940) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_262_79_39 : statsWU 262 79 39 = (366540, 55031840, 18795220, 9838111540) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_263_79_39 : statsWU 263 79 39 = (368180, 55463160, 18881320, 9951548700) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_264_79_39 : statsWU 264 79 39 = (369820, 55896120, 18967420, 10065850140) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_265_79_39 : statsWU 265 79 39 = (371460, 56330720, 19053520, 10181019140) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_266_79_39 : statsWU 266 79 39 = (373100, 56766960, 19139620, 10297058980) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_271_79_39 : statsWU 271 79 39 = (381300, 58972760, 19570120, 10890435580) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_272_79_39 : statsWU 272 79 39 = (382940, 59418840, 19656220, 11011769340) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_273_79_39 : statsWU 273 79 39 = (384580, 59866560, 19742320, 11133996900) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_274_79_39 : statsWU 274 79 39 = (386220, 60315920, 19828420, 11257121540) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_275_79_39 : statsWU 275 79 39 = (387860, 60766920, 19914520, 11381146540) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_276_79_39 : statsWU 276 79 39 = (389500, 61219560, 20000620, 11506075180) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_277_79_39 : statsWU 277 79 39 = (391140, 61673840, 20086720, 11631910740) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_278_79_39 : statsWU 278 79 39 = (392780, 62129760, 20172820, 11758656500) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_279_79_39 : statsWU 279 79 39 = (394420, 62587320, 20258920, 11886315740) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_280_79_39 : statsWU 280 79 39 = (396060, 63046520, 20345020, 12014891740) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_286_79_39 : statsWU 286 79 39 = (405900, 65836160, 20861620, 12805783380) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)
theorem groupStats_287_79_39 : statsWU 287 79 39 = (407540, 66306840, 20947720, 12940868540) :=
  statsWU_of_cached (by decide) baseStats_79_39 plateStats_79_39 (by decide +kernel)

def baseRank_79_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData436
def tailRank_79_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData153
theorem rank_eq_79_40 : buildWUTables 79 40 = (baseRank_79_40, tailRank_79_40) := by decide +kernel
private theorem baseStats_79_40 : tailBase 79 40 = (64780, 3581760, 2952820, 214532500) := by decide +kernel
private theorem plateStats_79_40 : tailPlate 79 40 = (1640, 86100) := by decide +kernel
theorem groupStats_241_79_40 : statsWU 241 79 40 = (332100, 46352960, 16987120, 7649770980) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_242_79_40 : statsWU 242 79 40 = (333740, 46749840, 17073220, 7745815940) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_243_79_40 : statsWU 243 79 40 = (335380, 47148360, 17159320, 7842656300) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_244_79_40 : statsWU 244 79 40 = (337020, 47548520, 17245420, 7940295340) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_245_79_40 : statsWU 245 79 40 = (338660, 47950320, 17331520, 8038736340) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_246_79_40 : statsWU 246 79 40 = (340300, 48353760, 17417620, 8137982580) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_247_79_40 : statsWU 247 79 40 = (341940, 48758840, 17503720, 8238037340) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_248_79_40 : statsWU 248 79 40 = (343580, 49165560, 17589820, 8338903900) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_251_79_40 : statsWU 251 79 40 = (348500, 50395560, 17848120, 8646407180) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_252_79_40 : statsWU 252 79 40 = (350140, 50808840, 17934220, 8750553740) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_253_79_40 : statsWU 253 79 40 = (351780, 51223760, 18020320, 8855528500) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_258_79_40 : statsWU 258 79 40 = (359980, 53322960, 18450820, 9392940100) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_262_79_40 : statsWU 262 79 40 = (366540, 55031840, 18795220, 9838111540) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_263_79_40 : statsWU 263 79 40 = (368180, 55463160, 18881320, 9951548700) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_264_79_40 : statsWU 264 79 40 = (369820, 55896120, 18967420, 10065850140) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_265_79_40 : statsWU 265 79 40 = (371460, 56330720, 19053520, 10181019140) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_271_79_40 : statsWU 271 79 40 = (381300, 58972760, 19570120, 10890435580) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_272_79_40 : statsWU 272 79 40 = (382940, 59418840, 19656220, 11011769340) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_273_79_40 : statsWU 273 79 40 = (384580, 59866560, 19742320, 11133996900) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_274_79_40 : statsWU 274 79 40 = (386220, 60315920, 19828420, 11257121540) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_275_79_40 : statsWU 275 79 40 = (387860, 60766920, 19914520, 11381146540) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_276_79_40 : statsWU 276 79 40 = (389500, 61219560, 20000620, 11506075180) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_277_79_40 : statsWU 277 79 40 = (391140, 61673840, 20086720, 11631910740) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_278_79_40 : statsWU 278 79 40 = (392780, 62129760, 20172820, 11758656500) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_279_79_40 : statsWU 279 79 40 = (394420, 62587320, 20258920, 11886315740) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)
theorem groupStats_280_79_40 : statsWU 280 79 40 = (396060, 63046520, 20345020, 12014891740) :=
  statsWU_of_cached (by decide) baseStats_79_40 plateStats_79_40 (by decide +kernel)

def baseRank_79_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData436
def tailRank_79_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData153
theorem rank_eq_79_41 : buildWUTables 79 41 = (baseRank_79_41, tailRank_79_41) := by decide +kernel
private theorem baseStats_79_41 : tailBase 79 41 = (64780, 3581760, 2952820, 214532500) := by decide +kernel
private theorem plateStats_79_41 : tailPlate 79 41 = (1640, 86100) := by decide +kernel
theorem groupStats_241_79_41 : statsWU 241 79 41 = (332100, 46352960, 16987120, 7649770980) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_242_79_41 : statsWU 242 79 41 = (333740, 46749840, 17073220, 7745815940) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_243_79_41 : statsWU 243 79 41 = (335380, 47148360, 17159320, 7842656300) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_244_79_41 : statsWU 244 79 41 = (337020, 47548520, 17245420, 7940295340) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_245_79_41 : statsWU 245 79 41 = (338660, 47950320, 17331520, 8038736340) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_246_79_41 : statsWU 246 79 41 = (340300, 48353760, 17417620, 8137982580) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_247_79_41 : statsWU 247 79 41 = (341940, 48758840, 17503720, 8238037340) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_248_79_41 : statsWU 248 79 41 = (343580, 49165560, 17589820, 8338903900) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_249_79_41 : statsWU 249 79 41 = (345220, 49573920, 17675920, 8440585540) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_250_79_41 : statsWU 250 79 41 = (346860, 49983920, 17762020, 8543085540) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_251_79_41 : statsWU 251 79 41 = (348500, 50395560, 17848120, 8646407180) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_252_79_41 : statsWU 252 79 41 = (350140, 50808840, 17934220, 8750553740) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_253_79_41 : statsWU 253 79 41 = (351780, 51223760, 18020320, 8855528500) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_257_79_41 : statsWU 257 79 41 = (358340, 52899840, 18364720, 9283775140) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_258_79_41 : statsWU 258 79 41 = (359980, 53322960, 18450820, 9392940100) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_261_79_41 : statsWU 261 79 41 = (364900, 54602160, 18709120, 9725535380) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_262_79_41 : statsWU 262 79 41 = (366540, 55031840, 18795220, 9838111540) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_263_79_41 : statsWU 263 79 41 = (368180, 55463160, 18881320, 9951548700) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_264_79_41 : statsWU 264 79 41 = (369820, 55896120, 18967420, 10065850140) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_265_79_41 : statsWU 265 79 41 = (371460, 56330720, 19053520, 10181019140) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_271_79_41 : statsWU 271 79 41 = (381300, 58972760, 19570120, 10890435580) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_272_79_41 : statsWU 272 79 41 = (382940, 59418840, 19656220, 11011769340) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_273_79_41 : statsWU 273 79 41 = (384580, 59866560, 19742320, 11133996900) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_274_79_41 : statsWU 274 79 41 = (386220, 60315920, 19828420, 11257121540) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_275_79_41 : statsWU 275 79 41 = (387860, 60766920, 19914520, 11381146540) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_276_79_41 : statsWU 276 79 41 = (389500, 61219560, 20000620, 11506075180) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_277_79_41 : statsWU 277 79 41 = (391140, 61673840, 20086720, 11631910740) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_278_79_41 : statsWU 278 79 41 = (392780, 62129760, 20172820, 11758656500) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_279_79_41 : statsWU 279 79 41 = (394420, 62587320, 20258920, 11886315740) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)
theorem groupStats_280_79_41 : statsWU 280 79 41 = (396060, 63046520, 20345020, 12014891740) :=
  statsWU_of_cached (by decide) baseStats_79_41 plateStats_79_41 (by decide +kernel)

def baseRank_79_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData436
def tailRank_79_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData153
theorem rank_eq_79_42 : buildWUTables 79 42 = (baseRank_79_42, tailRank_79_42) := by decide +kernel
private theorem baseStats_79_42 : tailBase 79 42 = (64780, 3581760, 2952820, 214532500) := by decide +kernel
private theorem plateStats_79_42 : tailPlate 79 42 = (1640, 86100) := by decide +kernel
theorem groupStats_241_79_42 : statsWU 241 79 42 = (332100, 46352960, 16987120, 7649770980) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_242_79_42 : statsWU 242 79 42 = (333740, 46749840, 17073220, 7745815940) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_243_79_42 : statsWU 243 79 42 = (335380, 47148360, 17159320, 7842656300) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_244_79_42 : statsWU 244 79 42 = (337020, 47548520, 17245420, 7940295340) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_245_79_42 : statsWU 245 79 42 = (338660, 47950320, 17331520, 8038736340) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_246_79_42 : statsWU 246 79 42 = (340300, 48353760, 17417620, 8137982580) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_247_79_42 : statsWU 247 79 42 = (341940, 48758840, 17503720, 8238037340) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_248_79_42 : statsWU 248 79 42 = (343580, 49165560, 17589820, 8338903900) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_250_79_42 : statsWU 250 79 42 = (346860, 49983920, 17762020, 8543085540) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_251_79_42 : statsWU 251 79 42 = (348500, 50395560, 17848120, 8646407180) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_252_79_42 : statsWU 252 79 42 = (350140, 50808840, 17934220, 8750553740) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_253_79_42 : statsWU 253 79 42 = (351780, 51223760, 18020320, 8855528500) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_256_79_42 : statsWU 256 79 42 = (356700, 52478360, 18278620, 9175454780) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_257_79_42 : statsWU 257 79 42 = (358340, 52899840, 18364720, 9283775140) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_258_79_42 : statsWU 258 79 42 = (359980, 53322960, 18450820, 9392940100) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_261_79_42 : statsWU 261 79 42 = (364900, 54602160, 18709120, 9725535380) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_262_79_42 : statsWU 262 79 42 = (366540, 55031840, 18795220, 9838111540) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_263_79_42 : statsWU 263 79 42 = (368180, 55463160, 18881320, 9951548700) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_264_79_42 : statsWU 264 79 42 = (369820, 55896120, 18967420, 10065850140) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_265_79_42 : statsWU 265 79 42 = (371460, 56330720, 19053520, 10181019140) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_271_79_42 : statsWU 271 79 42 = (381300, 58972760, 19570120, 10890435580) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_272_79_42 : statsWU 272 79 42 = (382940, 59418840, 19656220, 11011769340) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_273_79_42 : statsWU 273 79 42 = (384580, 59866560, 19742320, 11133996900) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_274_79_42 : statsWU 274 79 42 = (386220, 60315920, 19828420, 11257121540) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_275_79_42 : statsWU 275 79 42 = (387860, 60766920, 19914520, 11381146540) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_276_79_42 : statsWU 276 79 42 = (389500, 61219560, 20000620, 11506075180) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_277_79_42 : statsWU 277 79 42 = (391140, 61673840, 20086720, 11631910740) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_278_79_42 : statsWU 278 79 42 = (392780, 62129760, 20172820, 11758656500) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_279_79_42 : statsWU 279 79 42 = (394420, 62587320, 20258920, 11886315740) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)
theorem groupStats_280_79_42 : statsWU 280 79 42 = (396060, 63046520, 20345020, 12014891740) :=
  statsWU_of_cached (by decide) baseStats_79_42 plateStats_79_42 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q2 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_80_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData437
def tailRank_80_36 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData132
theorem rank_eq_80_36 : buildWUTables 80 36 = (baseRank_80_36, tailRank_80_36) := by decide +kernel
private theorem baseStats_80_36 : tailBase 80 36 = (66600, 3727380, 3054720, 226064820) := by decide +kernel
private theorem plateStats_80_36 : tailPlate 80 36 = (1665, 88134) := by decide +kernel
theorem groupStats_217_80_36 : statsWU 217 80 36 = (296370, 37848225, 15217212, 5657636145) :=
  statsWU_of_cached (by decide) baseStats_80_36 plateStats_80_36 (by decide +kernel)
theorem groupStats_255_80_36 : statsWU 255 80 36 = (359640, 52811580, 18566304, 9204077820) :=
  statsWU_of_cached (by decide) baseStats_80_36 plateStats_80_36 (by decide +kernel)

def baseRank_80_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData438
def tailRank_80_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData139
theorem rank_eq_80_37 : buildWUTables 80 37 = (baseRank_80_37, tailRank_80_37) := by decide +kernel
private theorem baseStats_80_37 : tailBase 80 37 = (66880, 3744026, 3076252, 227092294) := by decide +kernel
private theorem plateStats_80_37 : tailPlate 80 37 = (1672, 88673) := by decide +kernel
theorem groupStats_267_80_37 : statsWU 267 80 37 = (381216, 58281322, 19746776, 10615111254) :=
  statsWU_of_cached (by decide) baseStats_80_37 plateStats_80_37 (by decide +kernel)
theorem groupStats_268_80_37 : statsWU 268 80 37 = (382888, 58729418, 19835449, 10735200982) :=
  statsWU_of_cached (by decide) baseStats_80_37 plateStats_80_37 (by decide +kernel)
theorem groupStats_269_80_37 : statsWU 269 80 37 = (384560, 59179186, 19924122, 10856188574) :=
  statsWU_of_cached (by decide) baseStats_80_37 plateStats_80_37 (by decide +kernel)
theorem groupStats_270_80_37 : statsWU 270 80 37 = (386232, 59630626, 20012795, 10978077374) :=
  statsWU_of_cached (by decide) baseStats_80_37 plateStats_80_37 (by decide +kernel)
theorem groupStats_271_80_37 : statsWU 271 80 37 = (387904, 60083738, 20101468, 11100870726) :=
  statsWU_of_cached (by decide) baseStats_80_37 plateStats_80_37 (by decide +kernel)
theorem groupStats_272_80_37 : statsWU 272 80 37 = (389576, 60538522, 20190141, 11224571974) :=
  statsWU_of_cached (by decide) baseStats_80_37 plateStats_80_37 (by decide +kernel)
theorem groupStats_273_80_37 : statsWU 273 80 37 = (391248, 60994978, 20278814, 11349184462) :=
  statsWU_of_cached (by decide) baseStats_80_37 plateStats_80_37 (by decide +kernel)
theorem groupStats_274_80_37 : statsWU 274 80 37 = (392920, 61453106, 20367487, 11474711534) :=
  statsWU_of_cached (by decide) baseStats_80_37 plateStats_80_37 (by decide +kernel)

def baseRank_80_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData439
def tailRank_80_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData147
theorem rank_eq_80_38 : buildWUTables 80 38 = (baseRank_80_38, tailRank_80_38) := by decide +kernel
private theorem baseStats_80_38 : tailBase 80 38 = (67080, 3755921, 3091842, 227826599) := by decide +kernel
private theorem plateStats_80_38 : tailPlate 80 38 = (1677, 89063) := by decide +kernel
theorem groupStats_267_80_38 : statsWU 267 80 38 = (382356, 58456307, 19835686, 10646910209) :=
  statsWU_of_cached (by decide) baseStats_80_38 plateStats_80_38 (by decide +kernel)
theorem groupStats_268_80_38 : statsWU 268 80 38 = (384033, 58905743, 19924749, 10767359057) :=
  statsWU_of_cached (by decide) baseStats_80_38 plateStats_80_38 (by decide +kernel)
theorem groupStats_269_80_38 : statsWU 269 80 38 = (385710, 59356856, 20013812, 10888708454) :=
  statsWU_of_cached (by decide) baseStats_80_38 plateStats_80_38 (by decide +kernel)
theorem groupStats_270_80_38 : statsWU 270 80 38 = (387387, 59809646, 20102875, 11010961754) :=
  statsWU_of_cached (by decide) baseStats_80_38 plateStats_80_38 (by decide +kernel)
theorem groupStats_271_80_38 : statsWU 271 80 38 = (389064, 60264113, 20191938, 11134122311) :=
  statsWU_of_cached (by decide) baseStats_80_38 plateStats_80_38 (by decide +kernel)
theorem groupStats_272_80_38 : statsWU 272 80 38 = (390741, 60720257, 20281001, 11258193479) :=
  statsWU_of_cached (by decide) baseStats_80_38 plateStats_80_38 (by decide +kernel)
theorem groupStats_273_80_38 : statsWU 273 80 38 = (392418, 61178078, 20370064, 11383178612) :=
  statsWU_of_cached (by decide) baseStats_80_38 plateStats_80_38 (by decide +kernel)
theorem groupStats_274_80_38 : statsWU 274 80 38 = (394095, 61637576, 20459127, 11509081064) :=
  statsWU_of_cached (by decide) baseStats_80_38 plateStats_80_38 (by decide +kernel)

def baseRank_80_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData440
def tailRank_80_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData154
theorem rank_eq_80_39 : buildWUTables 80 39 = (baseRank_80_39, tailRank_80_39) := by decide +kernel
private theorem baseStats_80_39 : tailBase 80 39 = (67200, 3763060, 3101320, 228267340) := by decide +kernel
private theorem plateStats_80_39 : tailPlate 80 39 = (1680, 89300) := by decide +kernel
theorem groupStats_217_80_39 : statsWU 217 80 39 = (299040, 38191300, 15424720, 5708771740) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_243_80_39 : statsWU 243 80 39 = (342720, 48259540, 17746520, 8031958060) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_244_80_39 : statsWU 244 80 39 = (344400, 48669460, 17835820, 8131978540) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_245_80_39 : statsWU 245 80 39 = (346080, 49081060, 17925120, 8232820540) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_249_80_39 : statsWU 249 80 39 = (352800, 50744260, 18282320, 8644470940) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_257_80_39 : statsWU 257 80 39 = (366240, 54151300, 18996720, 9508226140) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_259_80_39 : statsWU 259 80 39 = (369600, 55019860, 19175320, 9732749740) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_260_80_39 : statsWU 260 80 39 = (371280, 55456660, 19264620, 9846317740) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_261_80_39 : statsWU 261 80 39 = (372960, 55895140, 19353920, 9960761020) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_262_80_39 : statsWU 262 80 39 = (374640, 56335300, 19443220, 10076082940) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_265_80_39 : statsWU 265 80 39 = (379680, 57665860, 19711120, 10427354140) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_266_80_39 : statsWU 266 80 39 = (381360, 58112740, 19800420, 10546224220) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_267_80_39 : statsWU 267 80 39 = (383040, 58561300, 19889720, 10665989740) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_268_80_39 : statsWU 268 80 39 = (384720, 59011540, 19979020, 10786654060) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_269_80_39 : statsWU 269 80 39 = (386400, 59463460, 20068320, 10908220540) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_270_80_39 : statsWU 270 80 39 = (388080, 59917060, 20157620, 11030692540) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_271_80_39 : statsWU 271 80 39 = (389760, 60372340, 20246920, 11154073420) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_272_80_39 : statsWU 272 80 39 = (391440, 60829300, 20336220, 11278366540) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_273_80_39 : statsWU 273 80 39 = (393120, 61287940, 20425520, 11403575260) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_274_80_39 : statsWU 274 80 39 = (394800, 61748260, 20514820, 11529702940) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_275_80_39 : statsWU 275 80 39 = (396480, 62210260, 20604120, 11656752940) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)

def baseRank_80_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData441
def tailRank_80_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData160
theorem rank_eq_80_40 : buildWUTables 80 40 = (baseRank_80_40, tailRank_80_40) := by decide +kernel
private theorem baseStats_80_40 : tailBase 80 40 = (67240, 3765440, 3104520, 228414280) := by decide +kernel
private theorem plateStats_80_40 : tailPlate 80 40 = (1681, 89380) := by decide +kernel
theorem groupStats_241_80_40 : statsWU 241 80 40 = (339562, 47473121, 17584080, 7839042601) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_243_80_40 : statsWU 243 80 40 = (342924, 48288406, 17762840, 8036750054) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_244_80_40 : statsWU 244 80 40 = (344605, 48698570, 17852220, 8136830070) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_247_80_40 : statsWU 247 80 40 = (349648, 49939148, 18120360, 8442015620) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_257_80_40 : statsWU 257 80 40 = (366458, 54183673, 19014160, 9513896865) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_259_80_40 : statsWU 259 80 40 = (369820, 55052750, 19192920, 9738554110) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_260_80_40 : statsWU 260 80 40 = (371501, 55489810, 19282300, 9852189710) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_261_80_40 : statsWU 261 80 40 = (373182, 55928551, 19371680, 9966701111) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_262_80_40 : statsWU 262 80 40 = (374863, 56368973, 19461060, 10082091675) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_263_80_40 : statsWU 263 80 40 = (376544, 56811076, 19550440, 10198364764) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_266_80_40 : statsWU 266 80 40 = (381587, 58147471, 19818580, 10552512801) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_267_80_40 : statsWU 267 80 40 = (383268, 58596298, 19907960, 10672349610) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_268_80_40 : statsWU 268 80 40 = (384949, 59046806, 19997340, 10793085754) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_269_80_40 : statsWU 269 80 40 = (386630, 59498995, 20086720, 10914724595) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_270_80_40 : statsWU 270 80 40 = (388311, 59952865, 20176100, 11037269495) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_271_80_40 : statsWU 271 80 40 = (389992, 60408416, 20265480, 11160723816) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_272_80_40 : statsWU 272 80 40 = (391673, 60865648, 20354860, 11285090920) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_273_80_40 : statsWU 273 80 40 = (393354, 61324561, 20444240, 11410374169) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)
theorem groupStats_274_80_40 : statsWU 274 80 40 = (395035, 61785155, 20533620, 11536576925) :=
  statsWU_of_cached (by decide) baseStats_80_40 plateStats_80_40 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q3 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_80_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData441
def tailRank_80_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData160
theorem rank_eq_80_41 : buildWUTables 80 41 = (baseRank_80_41, tailRank_80_41) := by decide +kernel
private theorem baseStats_80_41 : tailBase 80 41 = (67240, 3765440, 3104520, 228414280) := by decide +kernel
private theorem plateStats_80_41 : tailPlate 80 41 = (1681, 89380) := by decide +kernel
theorem groupStats_243_80_41 : statsWU 243 80 41 = (342924, 48288406, 17762840, 8036750054) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_244_80_41 : statsWU 244 80 41 = (344605, 48698570, 17852220, 8136830070) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_246_80_41 : statsWU 246 80 41 = (347967, 49523941, 18030980, 8339459491) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_256_80_41 : statsWU 256 80 41 = (364777, 53751656, 18924780, 9402868496) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_257_80_41 : statsWU 257 80 41 = (366458, 54183673, 19014160, 9513896865) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_259_80_41 : statsWU 259 80 41 = (369820, 55052750, 19192920, 9738554110) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_260_80_41 : statsWU 260 80 41 = (371501, 55489810, 19282300, 9852189710) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_261_80_41 : statsWU 261 80 41 = (373182, 55928551, 19371680, 9966701111) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_263_80_41 : statsWU 263 80 41 = (376544, 56811076, 19550440, 10198364764) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_264_80_41 : statsWU 264 80 41 = (378225, 57254860, 19639820, 10315523740) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_266_80_41 : statsWU 266 80 41 = (381587, 58147471, 19818580, 10552512801) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_267_80_41 : statsWU 267 80 41 = (383268, 58596298, 19907960, 10672349610) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_268_80_41 : statsWU 268 80 41 = (384949, 59046806, 19997340, 10793085754) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_269_80_41 : statsWU 269 80 41 = (386630, 59498995, 20086720, 10914724595) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_270_80_41 : statsWU 270 80 41 = (388311, 59952865, 20176100, 11037269495) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_271_80_41 : statsWU 271 80 41 = (389992, 60408416, 20265480, 11160723816) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_272_80_41 : statsWU 272 80 41 = (391673, 60865648, 20354860, 11285090920) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)
theorem groupStats_273_80_41 : statsWU 273 80 41 = (393354, 61324561, 20444240, 11410374169) :=
  statsWU_of_cached (by decide) baseStats_80_41 plateStats_80_41 (by decide +kernel)

def baseRank_80_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData441
def tailRank_80_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData160
theorem rank_eq_80_42 : buildWUTables 80 42 = (baseRank_80_42, tailRank_80_42) := by decide +kernel
private theorem baseStats_80_42 : tailBase 80 42 = (67240, 3765440, 3104520, 228414280) := by decide +kernel
private theorem plateStats_80_42 : tailPlate 80 42 = (1681, 89380) := by decide +kernel
theorem groupStats_243_80_42 : statsWU 243 80 42 = (342924, 48288406, 17762840, 8036750054) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_244_80_42 : statsWU 244 80 42 = (344605, 48698570, 17852220, 8136830070) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_246_80_42 : statsWU 246 80 42 = (347967, 49523941, 18030980, 8339459491) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_248_80_42 : statsWU 248 80 42 = (351329, 50356036, 18209740, 8545403844) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_255_80_42 : statsWU 255 80 42 = (363096, 53321320, 18835400, 9292702480) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_256_80_42 : statsWU 256 80 42 = (364777, 53751656, 18924780, 9402868496) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_257_80_42 : statsWU 257 80 42 = (366458, 54183673, 19014160, 9513896865) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_259_80_42 : statsWU 259 80 42 = (369820, 55052750, 19192920, 9738554110) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_260_80_42 : statsWU 260 80 42 = (371501, 55489810, 19282300, 9852189710) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_261_80_42 : statsWU 261 80 42 = (373182, 55928551, 19371680, 9966701111) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_263_80_42 : statsWU 263 80 42 = (376544, 56811076, 19550440, 10198364764) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_264_80_42 : statsWU 264 80 42 = (378225, 57254860, 19639820, 10315523740) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_266_80_42 : statsWU 266 80 42 = (381587, 58147471, 19818580, 10552512801) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_267_80_42 : statsWU 267 80 42 = (383268, 58596298, 19907960, 10672349610) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_268_80_42 : statsWU 268 80 42 = (384949, 59046806, 19997340, 10793085754) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_269_80_42 : statsWU 269 80 42 = (386630, 59498995, 20086720, 10914724595) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_270_80_42 : statsWU 270 80 42 = (388311, 59952865, 20176100, 11037269495) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_271_80_42 : statsWU 271 80 42 = (389992, 60408416, 20265480, 11160723816) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_272_80_42 : statsWU 272 80 42 = (391673, 60865648, 20354860, 11285090920) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)
theorem groupStats_273_80_42 : statsWU 273 80 42 = (393354, 61324561, 20444240, 11410374169) :=
  statsWU_of_cached (by decide) baseStats_80_42 plateStats_80_42 (by decide +kernel)

def baseRank_81_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData442
def tailRank_81_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData140
theorem rank_eq_81_37 : buildWUTables 81 37 = (baseRank_81_37, tailRank_81_37) := by decide +kernel
private theorem baseStats_81_37 : tailBase 81 37 = (69255, 3925590, 3221868, 241098600) := by decide +kernel
private theorem plateStats_81_37 : tailPlate 81 37 = (1710, 91751) := by decide +kernel
theorem groupStats_213_81_37 : statsWU 213 81 37 = (296685, 37357800, 15424751, 5490865290) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_219_81_37 : statsWU 219 81 37 = (306945, 39579090, 15975257, 5971804500) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_220_81_37 : statsWU 220 81 37 = (308655, 39955290, 16067008, 6054568500) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_226_81_37 : statsWU 226 81 37 = (318915, 42248400, 16617514, 6567108510) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_227_81_37 : statsWU 227 81 37 = (320625, 42636570, 16709265, 6655223100) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_228_81_37 : statsWU 228 81 37 = (322335, 43026450, 16801016, 6744115740) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_237_81_37 : statsWU 237 81 37 = (337725, 46612320, 17626775, 7579726050) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_238_81_37 : statsWU 238 81 37 = (339435, 47019300, 17718526, 7676587290) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_263_81_37 : statsWU 263 81 37 = (382185, 57749550, 20012301, 10372103040) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_264_81_37 : statsWU 264 81 37 = (383895, 58200990, 20104052, 10491283200) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_265_81_37 : statsWU 265 81 37 = (385605, 58654140, 20195803, 10611367950) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_266_81_37 : statsWU 266 81 37 = (387315, 59109000, 20287554, 10732360710) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_267_81_37 : statsWU 267 81 37 = (389025, 59565570, 20379305, 10854264900) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_268_81_37 : statsWU 268 81 37 = (390735, 60023850, 20471056, 10977083940) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_286_81_37 : statsWU 286 81 37 = (421515, 68565300, 22122574, 13348164810) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_287_81_37 : statsWU 287 81 37 = (423225, 69056070, 22214325, 13489015800) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_288_81_37 : statsWU 288 81 37 = (424935, 69548550, 22306076, 13630850040) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_289_81_37 : statsWU 289 81 37 = (426645, 70042740, 22397827, 13773670950) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_290_81_37 : statsWU 290 81 37 = (428355, 70538640, 22489578, 13917481950) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_291_81_37 : statsWU 291 81 37 = (430065, 71036250, 22581329, 14062286460) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_292_81_37 : statsWU 292 81 37 = (431775, 71535570, 22673080, 14208087900) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_293_81_37 : statsWU 293 81 37 = (433485, 72036600, 22764831, 14354889690) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem groupStats_294_81_37 : statsWU 294 81 37 = (435195, 72539340, 22856582, 14502695250) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)

def baseRank_81_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData443
def tailRank_81_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData148
theorem rank_eq_81_38 : buildWUTables 81 38 = (baseRank_81_38, tailRank_81_38) := by decide +kernel
private theorem baseStats_81_38 : tailBase 81 38 = (69498, 3940222, 3240926, 242013200) := by decide +kernel
private theorem plateStats_81_38 : tailPlate 81 38 = (1716, 92222) := by decide +kernel
theorem groupStats_212_81_38 : statsWU 212 81 38 = (296010, 37124230, 15414230, 5432346920) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_213_81_38 : statsWU 213 81 38 = (297726, 37489738, 15506452, 5510200124) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_222_81_38 : statsWU 222 81 38 = (313170, 40856530, 16336450, 6244263740) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_236_81_38 : statsWU 236 81 38 = (337194, 46370038, 17627558, 7510004216) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_237_81_38 : statsWU 237 81 38 = (338910, 46776730, 17719780, 7606390220) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_262_81_38 : statsWU 262 81 38 = (381810, 57501730, 20025330, 10289871020) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_263_81_38 : statsWU 263 81 38 = (383526, 57953038, 20117552, 10408565024) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_264_81_38 : statsWU 264 81 38 = (385242, 58406062, 20209774, 10528163360) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_265_81_38 : statsWU 265 81 38 = (386958, 58860802, 20301996, 10648669460) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_266_81_38 : statsWU 266 81 38 = (388674, 59317258, 20394218, 10770086756) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_267_81_38 : statsWU 267 81 38 = (390390, 59775430, 20486440, 10892418680) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_268_81_38 : statsWU 268 81 38 = (392106, 60235318, 20578662, 11015668664) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_269_81_38 : statsWU 269 81 38 = (393822, 60696922, 20670884, 11139840140) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_285_81_38 : statsWU 285 81 38 = (421278, 68315962, 22146436, 13254707180) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_286_81_38 : statsWU 286 81 38 = (422994, 68806738, 22238658, 13395069116) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_287_81_38 : statsWU 287 81 38 = (424710, 69299230, 22330880, 13536414320) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_288_81_38 : statsWU 288 81 38 = (426426, 69793438, 22423102, 13678746224) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_289_81_38 : statsWU 289 81 38 = (428142, 70289362, 22515324, 13822068260) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_290_81_38 : statsWU 290 81 38 = (429858, 70787002, 22607546, 13966383860) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_291_81_38 : statsWU 291 81 38 = (431574, 71286358, 22699768, 14111696456) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_292_81_38 : statsWU 292 81 38 = (433290, 71787430, 22791990, 14258009480) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_293_81_38 : statsWU 293 81 38 = (435006, 72290218, 22884212, 14405326364) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)
theorem groupStats_299_81_38 : statsWU 299 81 38 = (445302, 75342982, 23437544, 15310500920) :=
  statsWU_of_cached (by decide) baseStats_81_38 plateStats_81_38 (by decide +kernel)

def baseRank_81_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData444
def tailRank_81_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData155
theorem rank_eq_81_39 : buildWUTables 81 39 = (baseRank_81_39, tailRank_81_39) := by decide +kernel
private theorem baseStats_81_39 : tailBase 81 39 = (69660, 3949980, 3253800, 242623200) := by decide +kernel
private theorem plateStats_81_39 : tailPlate 81 39 = (1720, 92540) := by decide +kernel
theorem groupStats_212_81_39 : statsWU 212 81 39 = (296700, 37211340, 15469080, 5445055600) :=
  statsWU_of_cached (by decide) baseStats_81_39 plateStats_81_39 (by decide +kernel)
theorem groupStats_213_81_39 : statsWU 213 81 39 = (298420, 37577700, 15561620, 5523090280) :=
  statsWU_of_cached (by decide) baseStats_81_39 plateStats_81_39 (by decide +kernel)
theorem groupStats_214_81_39 : statsWU 214 81 39 = (300140, 37945780, 15654160, 5601859400) :=
  statsWU_of_cached (by decide) baseStats_81_39 plateStats_81_39 (by decide +kernel)
theorem groupStats_222_81_39 : statsWU 222 81 39 = (313900, 40952340, 16394480, 6258865000) :=
  statsWU_of_cached (by decide) baseStats_81_39 plateStats_81_39 (by decide +kernel)
theorem groupStats_236_81_39 : statsWU 236 81 39 = (337980, 46478700, 17690040, 7527555920) :=
  statsWU_of_cached (by decide) baseStats_81_39 plateStats_81_39 (by decide +kernel)
theorem groupStats_237_81_39 : statsWU 237 81 39 = (339700, 46886340, 17782580, 7624166600) :=
  statsWU_of_cached (by decide) baseStats_81_39 plateStats_81_39 (by decide +kernel)
theorem groupStats_262_81_39 : statsWU 262 81 39 = (382700, 57636340, 20096080, 10313902600) :=
  statsWU_of_cached (by decide) baseStats_81_39 plateStats_81_39 (by decide +kernel)
theorem groupStats_263_81_39 : statsWU 263 81 39 = (384420, 58088700, 20188620, 10432873280) :=
  statsWU_of_cached (by decide) baseStats_81_39 plateStats_81_39 (by decide +kernel)
theorem groupStats_264_81_39 : statsWU 264 81 39 = (386140, 58542780, 20281160, 10552750400) :=
  statsWU_of_cached (by decide) baseStats_81_39 plateStats_81_39 (by decide +kernel)
theorem groupStats_265_81_39 : statsWU 265 81 39 = (387860, 58998580, 20373700, 10673537400) :=
  statsWU_of_cached (by decide) baseStats_81_39 plateStats_81_39 (by decide +kernel)
theorem groupStats_266_81_39 : statsWU 266 81 39 = (389580, 59456100, 20466240, 10795237720) :=
  statsWU_of_cached (by decide) baseStats_81_39 plateStats_81_39 (by decide +kernel)
theorem groupStats_267_81_39 : statsWU 267 81 39 = (391300, 59915340, 20558780, 10917854800) :=
  statsWU_of_cached (by decide) baseStats_81_39 plateStats_81_39 (by decide +kernel)
theorem groupStats_280_81_39 : statsWU 280 81 39 = (413660, 66041980, 21761800, 12596867200) :=
  statsWU_of_cached (by decide) baseStats_81_39 plateStats_81_39 (by decide +kernel)
theorem groupStats_284_81_39 : statsWU 284 81 39 = (420540, 67985580, 22131960, 13145942800) :=
  statsWU_of_cached (by decide) baseStats_81_39 plateStats_81_39 (by decide +kernel)
theorem groupStats_285_81_39 : statsWU 285 81 39 = (422260, 68475780, 22224500, 13285649800) :=
  statsWU_of_cached (by decide) baseStats_81_39 plateStats_81_39 (by decide +kernel)
theorem groupStats_286_81_39 : statsWU 286 81 39 = (423980, 68967700, 22317040, 13426338920) :=
  statsWU_of_cached (by decide) baseStats_81_39 plateStats_81_39 (by decide +kernel)
theorem groupStats_287_81_39 : statsWU 287 81 39 = (425700, 69461340, 22409580, 13568013600) :=
  statsWU_of_cached (by decide) baseStats_81_39 plateStats_81_39 (by decide +kernel)
theorem groupStats_288_81_39 : statsWU 288 81 39 = (427420, 69956700, 22502120, 13710677280) :=
  statsWU_of_cached (by decide) baseStats_81_39 plateStats_81_39 (by decide +kernel)
theorem groupStats_289_81_39 : statsWU 289 81 39 = (429140, 70453780, 22594660, 13854333400) :=
  statsWU_of_cached (by decide) baseStats_81_39 plateStats_81_39 (by decide +kernel)
theorem groupStats_290_81_39 : statsWU 290 81 39 = (430860, 70952580, 22687200, 13998985400) :=
  statsWU_of_cached (by decide) baseStats_81_39 plateStats_81_39 (by decide +kernel)
theorem groupStats_291_81_39 : statsWU 291 81 39 = (432580, 71453100, 22779740, 14144636720) :=
  statsWU_of_cached (by decide) baseStats_81_39 plateStats_81_39 (by decide +kernel)
theorem groupStats_292_81_39 : statsWU 292 81 39 = (434300, 71955340, 22872280, 14291290800) :=
  statsWU_of_cached (by decide) baseStats_81_39 plateStats_81_39 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece3

section BundlePiece4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q4 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_81_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData445
def tailRank_81_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData161
theorem rank_eq_81_40 : buildWUTables 81 40 = (baseRank_81_40, tailRank_81_40) := by decide +kernel
private theorem baseStats_81_40 : tailBase 81 40 = (69741, 3954860, 3260320, 242928280) := by decide +kernel
private theorem plateStats_81_40 : tailPlate 81 40 = (1722, 92701) := by decide +kernel
theorem groupStats_236_81_40 : statsWU 236 81 40 = (338373, 46533032, 17721676, 7536331852) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_237_81_40 : statsWU 237 81 40 = (340095, 46941146, 17814377, 7633054870) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_243_81_40 : statsWU 243 81 40 = (350427, 49425992, 18370583, 8230690468) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_256_81_40 : statsWU 256 81 40 = (372813, 55022492, 19575696, 9630128872) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_257_81_40 : statsWU 257 81 40 = (374535, 55465046, 19668397, 9743865250) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_258_81_40 : statsWU 258 81 40 = (376257, 55909322, 19761098, 9858488458) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_259_81_40 : statsWU 259 81 40 = (377979, 56355320, 19853799, 9974001940) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_260_81_40 : statsWU 260 81 40 = (379701, 56803040, 19946500, 10090409140) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_261_81_40 : statsWU 261 81 40 = (381423, 57252482, 20039201, 10207713502) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_262_81_40 : statsWU 262 81 40 = (383145, 57703646, 20131902, 10325918470) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_263_81_40 : statsWU 263 81 40 = (384867, 58156532, 20224603, 10445027488) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_264_81_40 : statsWU 264 81 40 = (386589, 58611140, 20317304, 10565044000) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_265_81_40 : statsWU 265 81 40 = (388311, 59067470, 20410005, 10685971450) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_266_81_40 : statsWU 266 81 40 = (390033, 59525522, 20502706, 10807813282) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_267_81_40 : statsWU 267 81 40 = (391755, 59985296, 20595407, 10930572940) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_268_81_40 : statsWU 268 81 40 = (393477, 60446792, 20688108, 11054253868) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_269_81_40 : statsWU 269 81 40 = (395199, 60910010, 20780809, 11178859510) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_270_81_40 : statsWU 270 81 40 = (396921, 61374950, 20873510, 11304393310) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_277_81_40 : statsWU 277 81 40 = (408975, 64677746, 21522417, 12209407630) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_280_81_40 : statsWU 280 81 40 = (414141, 66119060, 21800520, 12611537680) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_281_81_40 : statsWU 281 81 40 = (415863, 66602942, 21893221, 12747508522) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_284_81_40 : statsWU 284 81 40 = (421029, 68064920, 22171324, 13161251740) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_285_81_40 : statsWU 285 81 40 = (422751, 68555690, 22264025, 13301121190) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_286_81_40 : statsWU 286 81 40 = (424473, 69048182, 22356726, 13441973902) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_287_81_40 : statsWU 287 81 40 = (426195, 69542396, 22449427, 13583813320) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_288_81_40 : statsWU 288 81 40 = (427917, 70038332, 22542128, 13726642888) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_289_81_40 : statsWU 289 81 40 = (429639, 70535990, 22634829, 13870466050) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_290_81_40 : statsWU 290 81 40 = (431361, 71035370, 22727530, 14015286250) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
theorem groupStats_291_81_40 : statsWU 291 81 40 = (433083, 71536472, 22820231, 14161106932) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)

def baseRank_81_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData445
def tailRank_81_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData161
theorem rank_eq_81_41 : buildWUTables 81 41 = (baseRank_81_41, tailRank_81_41) := by decide +kernel
private theorem baseStats_81_41 : tailBase 81 41 = (69741, 3954860, 3260320, 242928280) := by decide +kernel
private theorem plateStats_81_41 : tailPlate 81 41 = (1722, 92701) := by decide +kernel
theorem groupStats_236_81_41 : statsWU 236 81 41 = (338373, 46533032, 17721676, 7536331852) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_237_81_41 : statsWU 237 81 41 = (340095, 46941146, 17814377, 7633054870) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_242_81_41 : statsWU 242 81 41 = (348705, 49007546, 18277882, 8129008090) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_243_81_41 : statsWU 243 81 41 = (350427, 49425992, 18370583, 8230690468) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_256_81_41 : statsWU 256 81 41 = (372813, 55022492, 19575696, 9630128872) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_257_81_41 : statsWU 257 81 41 = (374535, 55465046, 19668397, 9743865250) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_258_81_41 : statsWU 258 81 41 = (376257, 55909322, 19761098, 9858488458) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_259_81_41 : statsWU 259 81 41 = (377979, 56355320, 19853799, 9974001940) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_261_81_41 : statsWU 261 81 41 = (381423, 57252482, 20039201, 10207713502) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_262_81_41 : statsWU 262 81 41 = (383145, 57703646, 20131902, 10325918470) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_263_81_41 : statsWU 263 81 41 = (384867, 58156532, 20224603, 10445027488) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_264_81_41 : statsWU 264 81 41 = (386589, 58611140, 20317304, 10565044000) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_265_81_41 : statsWU 265 81 41 = (388311, 59067470, 20410005, 10685971450) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_266_81_41 : statsWU 266 81 41 = (390033, 59525522, 20502706, 10807813282) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_267_81_41 : statsWU 267 81 41 = (391755, 59985296, 20595407, 10930572940) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_268_81_41 : statsWU 268 81 41 = (393477, 60446792, 20688108, 11054253868) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_269_81_41 : statsWU 269 81 41 = (395199, 60910010, 20780809, 11178859510) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_276_81_41 : statsWU 276 81 41 = (407253, 64200752, 21429716, 12077280292) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_280_81_41 : statsWU 280 81 41 = (414141, 66119060, 21800520, 12611537680) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_281_81_41 : statsWU 281 81 41 = (415863, 66602942, 21893221, 12747508522) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_284_81_41 : statsWU 284 81 41 = (421029, 68064920, 22171324, 13161251740) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_285_81_41 : statsWU 285 81 41 = (422751, 68555690, 22264025, 13301121190) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_286_81_41 : statsWU 286 81 41 = (424473, 69048182, 22356726, 13441973902) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_287_81_41 : statsWU 287 81 41 = (426195, 69542396, 22449427, 13583813320) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_288_81_41 : statsWU 288 81 41 = (427917, 70038332, 22542128, 13726642888) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_289_81_41 : statsWU 289 81 41 = (429639, 70535990, 22634829, 13870466050) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)
theorem groupStats_290_81_41 : statsWU 290 81 41 = (431361, 71035370, 22727530, 14015286250) :=
  statsWU_of_cached (by decide) baseStats_81_41 plateStats_81_41 (by decide +kernel)

def baseRank_81_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData445
def tailRank_81_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData161
theorem rank_eq_81_42 : buildWUTables 81 42 = (baseRank_81_42, tailRank_81_42) := by decide +kernel
private theorem baseStats_81_42 : tailBase 81 42 = (69741, 3954860, 3260320, 242928280) := by decide +kernel
private theorem plateStats_81_42 : tailPlate 81 42 = (1722, 92701) := by decide +kernel
theorem groupStats_236_81_42 : statsWU 236 81 42 = (338373, 46533032, 17721676, 7536331852) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_242_81_42 : statsWU 242 81 42 = (348705, 49007546, 18277882, 8129008090) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_256_81_42 : statsWU 256 81 42 = (372813, 55022492, 19575696, 9630128872) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_257_81_42 : statsWU 257 81 42 = (374535, 55465046, 19668397, 9743865250) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_258_81_42 : statsWU 258 81 42 = (376257, 55909322, 19761098, 9858488458) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_259_81_42 : statsWU 259 81 42 = (377979, 56355320, 19853799, 9974001940) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_261_81_42 : statsWU 261 81 42 = (381423, 57252482, 20039201, 10207713502) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_262_81_42 : statsWU 262 81 42 = (383145, 57703646, 20131902, 10325918470) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_263_81_42 : statsWU 263 81 42 = (384867, 58156532, 20224603, 10445027488) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_264_81_42 : statsWU 264 81 42 = (386589, 58611140, 20317304, 10565044000) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_265_81_42 : statsWU 265 81 42 = (388311, 59067470, 20410005, 10685971450) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_266_81_42 : statsWU 266 81 42 = (390033, 59525522, 20502706, 10807813282) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_267_81_42 : statsWU 267 81 42 = (391755, 59985296, 20595407, 10930572940) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_268_81_42 : statsWU 268 81 42 = (393477, 60446792, 20688108, 11054253868) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_276_81_42 : statsWU 276 81 42 = (407253, 64200752, 21429716, 12077280292) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_280_81_42 : statsWU 280 81 42 = (414141, 66119060, 21800520, 12611537680) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_281_81_42 : statsWU 281 81 42 = (415863, 66602942, 21893221, 12747508522) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_284_81_42 : statsWU 284 81 42 = (421029, 68064920, 22171324, 13161251740) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_285_81_42 : statsWU 285 81 42 = (422751, 68555690, 22264025, 13301121190) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_286_81_42 : statsWU 286 81 42 = (424473, 69048182, 22356726, 13441973902) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_287_81_42 : statsWU 287 81 42 = (426195, 69542396, 22449427, 13583813320) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_288_81_42 : statsWU 288 81 42 = (427917, 70038332, 22542128, 13726642888) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_289_81_42 : statsWU 289 81 42 = (429639, 70535990, 22634829, 13870466050) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)

def baseRank_82_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData446
def tailRank_82_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData141
theorem rank_eq_82_37 : buildWUTables 82 37 = (baseRank_82_37, tailRank_82_37) := by decide +kernel
private theorem baseStats_82_37 : tailBase 82 37 = (71668, 4112607, 3371265, 255719727) := by decide +kernel
private theorem plateStats_82_37 : tailPlate 82 37 = (1748, 94867) := by decide +kernel
theorem groupStats_227_82_37 : statsWU 227 82 37 = (326876, 43542243, 17221847, 6800911699) :=
  statsWU_of_cached (by decide) baseStats_82_37 plateStats_82_37 (by decide +kernel)
theorem groupStats_234_82_37 : statsWU 234 82 37 = (339112, 46368759, 17885916, 7453885839) :=
  statsWU_of_cached (by decide) baseStats_82_37 plateStats_82_37 (by decide +kernel)
theorem groupStats_235_82_37 : statsWU 235 82 37 = (340860, 46779539, 17980783, 7550419139) :=
  statsWU_of_cached (by decide) baseStats_82_37 plateStats_82_37 (by decide +kernel)
theorem groupStats_239_82_37 : statsWU 239 82 37 = (347852, 48440139, 18360251, 7944820379) :=
  statsWU_of_cached (by decide) baseStats_82_37 plateStats_82_37 (by decide +kernel)

def baseRank_82_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData447
def tailRank_82_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData149
theorem rank_eq_82_38 : buildWUTables 82 38 = (baseRank_82_38, tailRank_82_38) := by decide +kernel
private theorem baseStats_82_38 : tailBase 82 38 = (71955, 4130100, 3393910, 256826700) := by decide +kernel
private theorem plateStats_82_38 : tailPlate 82 38 = (1755, 95420) := by decide +kernel
theorem groupStats_233_82_38 : statsWU 233 82 38 = (338715, 46144800, 17897750, 7387721640) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_234_82_38 : statsWU 234 82 38 = (340470, 46555470, 17993170, 7483818420) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_235_82_38 : statsWU 235 82 38 = (342225, 46967895, 18088590, 7580738295) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_236_82_38 : statsWU 236 82 38 = (343980, 47382075, 18184010, 7678484775) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_257_82_38 : statsWU 257 82 38 = (380835, 56485260, 20187830, 9928322820) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_258_82_38 : statsWU 258 82 38 = (382590, 56938050, 20283250, 10045142640) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_259_82_38 : statsWU 259 82 38 = (384345, 57392595, 20378670, 10162869795) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_260_82_38 : statsWU 260 82 38 = (386100, 57848895, 20474090, 10281507795) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_261_82_38 : statsWU 261 82 38 = (387855, 58306950, 20569510, 10401060150) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_262_82_38 : statsWU 262 82 38 = (389610, 58766760, 20664930, 10521530370) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_280_82_38 : statsWU 280 82 38 = (421200, 67343445, 22382490, 12850950645) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_283_82_38 : statsWU 283 82 38 = (426465, 68828175, 22668750, 13269648015) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_284_82_38 : statsWU 284 82 38 = (428220, 69326595, 22764170, 13411199295) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_285_82_38 : statsWU 285 82 38 = (429975, 69826770, 22859590, 13553749170) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_286_82_38 : statsWU 286 82 38 = (431730, 70328700, 22955010, 13697301150) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_287_82_38 : statsWU 287 82 38 = (433485, 70832385, 23050430, 13841858745) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_288_82_38 : statsWU 288 82 38 = (435240, 71337825, 23145850, 13987425465) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_289_82_38 : statsWU 289 82 38 = (436995, 71845020, 23241270, 14134004820) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_290_82_38 : statsWU 290 82 38 = (438750, 72353970, 23336690, 14281600320) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)
theorem groupStats_291_82_38 : statsWU 291 82 38 = (440505, 72864675, 23432110, 14430215475) :=
  statsWU_of_cached (by decide) baseStats_82_38 plateStats_82_38 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece4

section BundlePiece5

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q5 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_82_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData448
def tailRank_82_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData156
theorem rank_eq_82_39 : buildWUTables 82 39 = (baseRank_82_39, tailRank_82_39) := by decide +kernel
private theorem baseStats_82_39 : tailBase 82 39 = (72160, 4142600, 3410300, 257617800) := by decide +kernel
private theorem plateStats_82_39 : tailPlate 82 39 = (1760, 95820) := by decide +kernel
theorem groupStats_233_82_39 : statsWU 233 82 39 = (339680, 46277000, 17974940, 7408828680) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_234_82_39 : statsWU 234 82 39 = (341440, 46688840, 18070760, 7505199240) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_235_82_39 : statsWU 235 82 39 = (343200, 47102440, 18166580, 7602395240) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_238_82_39 : statsWU 238 82 39 = (348480, 48353800, 18454040, 7898971080) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_248_82_39 : statsWU 248 82 39 = (366080, 52639400, 19412240, 8942659880) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_257_82_39 : statsWU 257 82 39 = (381920, 56646920, 20274620, 9956668040) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_258_82_39 : statsWU 258 82 39 = (383680, 57101000, 20370440, 10073820680) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_259_82_39 : statsWU 259 82 39 = (385440, 57556840, 20466260, 10191883240) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_260_82_39 : statsWU 260 82 39 = (387200, 58014440, 20562080, 10310859240) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_261_82_39 : statsWU 261 82 39 = (388960, 58473800, 20657900, 10430752200) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_262_82_39 : statsWU 262 82 39 = (390720, 58934920, 20753720, 10551565640) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_283_82_39 : statsWU 283 82 39 = (427680, 69025000, 22765940, 13307512680) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_284_82_39 : statsWU 284 82 39 = (429440, 69524840, 22861760, 13449467240) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_285_82_39 : statsWU 285 82 39 = (431200, 70026440, 22957580, 13592423240) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_286_82_39 : statsWU 286 82 39 = (432960, 70529800, 23053400, 13736384200) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_287_82_39 : statsWU 287 82 39 = (434720, 71034920, 23149220, 13881353640) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_288_82_39 : statsWU 288 82 39 = (436480, 71541800, 23245040, 14027335080) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_289_82_39 : statsWU 289 82 39 = (438240, 72050440, 23340860, 14174332040) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_290_82_39 : statsWU 290 82 39 = (440000, 72560840, 23436680, 14322348040) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)
theorem groupStats_291_82_39 : statsWU 291 82 39 = (441760, 73073000, 23532500, 14471386600) :=
  statsWU_of_cached (by decide) baseStats_82_39 plateStats_82_39 (by decide +kernel)

def baseRank_82_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData449
def tailRank_82_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData162
theorem rank_eq_82_40 : buildWUTables 82 40 = (baseRank_82_40, tailRank_82_40) := by decide +kernel
private theorem baseStats_82_40 : tailBase 82 40 = (72283, 4150102, 3420261, 258092622) := by decide +kernel
private theorem plateStats_82_40 : tailPlate 82 40 = (1763, 96063) := by decide +kernel
theorem groupStats_232_82_40 : statsWU 232 82 40 = (338496, 45945543, 17925774, 7325781559) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_233_82_40 : statsWU 233 82 40 = (340259, 46356322, 18021837, 7421493066) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_234_82_40 : statsWU 234 82 40 = (342022, 46768864, 18117900, 7518027894) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_235_82_40 : statsWU 235 82 40 = (343785, 47183169, 18213963, 7615389569) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_236_82_40 : statsWU 236 82 40 = (345548, 47599237, 18310026, 7713581617) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_237_82_40 : statsWU 237 82 40 = (347311, 48017068, 18406089, 7812607564) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_247_82_40 : statsWU 247 82 40 = (364941, 52292343, 19366719, 8849507199) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_249_82_40 : statsWU 249 82 40 = (368467, 53168554, 19558845, 9067246514) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_250_82_40 : statsWU 250 82 40 = (370230, 53609304, 19654908, 9177434014) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_256_82_40 : statsWU 256 82 40 = (380808, 56290827, 20231286, 9857230947) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_257_82_40 : statsWU 257 82 40 = (382571, 56743918, 20327349, 9973675334) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_258_82_40 : statsWU 258 82 40 = (384334, 57198772, 20423412, 10091027666) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_259_82_40 : statsWU 259 82 40 = (386097, 57655389, 20519475, 10209291469) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_260_82_40 : statsWU 260 82 40 = (387860, 58113769, 20615538, 10328470269) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_261_82_40 : statsWU 261 82 40 = (389623, 58573912, 20711601, 10448567592) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_262_82_40 : statsWU 262 82 40 = (391386, 59035818, 20807664, 10569586964) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_263_82_40 : statsWU 263 82 40 = (393149, 59499487, 20903727, 10691531911) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_264_82_40 : statsWU 264 82 40 = (394912, 59964919, 20999790, 10814405959) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_265_82_40 : statsWU 265 82 40 = (396675, 60432114, 21095853, 10938212634) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_269_82_40 : statsWU 269 82 40 = (403727, 62318524, 21480105, 11442836124) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_270_82_40 : statsWU 270 82 40 = (405490, 62794534, 21576168, 11571358824) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_271_82_40 : statsWU 271 82 40 = (407253, 63272307, 21672231, 11700835307) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_272_82_40 : statsWU 272 82 40 = (409016, 63751843, 21768294, 11831269099) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_273_82_40 : statsWU 273 82 40 = (410779, 64233142, 21864357, 11962663726) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_274_82_40 : statsWU 274 82 40 = (412542, 64716204, 21960420, 12095022714) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_282_82_40 : statsWU 282 82 40 = (426646, 68644168, 22728924, 13189034734) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_283_82_40 : statsWU 283 82 40 = (428409, 69143097, 22824987, 13330231641) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_284_82_40 : statsWU 284 82 40 = (430172, 69643789, 22921050, 13472428169) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_285_82_40 : statsWU 285 82 40 = (431935, 70146244, 23017113, 13615627844) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_286_82_40 : statsWU 286 82 40 = (433698, 70650462, 23113176, 13759834192) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_287_82_40 : statsWU 287 82 40 = (435461, 71156443, 23209239, 13905050739) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_288_82_40 : statsWU 288 82 40 = (437224, 71664187, 23305302, 14051281011) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_289_82_40 : statsWU 289 82 40 = (438987, 72173694, 23401365, 14198528534) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)
theorem groupStats_290_82_40 : statsWU 290 82 40 = (440750, 72684964, 23497428, 14346796834) :=
  statsWU_of_cached (by decide) baseStats_82_40 plateStats_82_40 (by decide +kernel)

def baseRank_82_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData450
def tailRank_82_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData170
theorem rank_eq_82_41 : buildWUTables 82 41 = (baseRank_82_41, tailRank_82_41) := by decide +kernel
private theorem baseStats_82_41 : tailBase 82 41 = (72324, 4152603, 3423623, 258250923) := by decide +kernel
private theorem plateStats_82_41 : tailPlate 82 41 = (1764, 96145) := by decide +kernel
theorem groupStats_233_82_41 : statsWU 233 82 41 = (340452, 46382763, 18037663, 7425714555) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_234_82_41 : statsWU 234 82 41 = (342216, 46795539, 18133808, 7522304139) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_235_82_41 : statsWU 235 82 41 = (343980, 47210079, 18229953, 7619721039) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_236_82_41 : statsWU 236 82 41 = (345744, 47626383, 18326098, 7717968783) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_249_82_41 : statsWU 249 82 41 = (368676, 53198859, 19575983, 9072401499) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_251_82_41 : statsWU 251 82 41 = (372204, 54082623, 19768273, 9293785263) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_256_82_41 : statsWU 256 82 41 = (381024, 56322903, 20248998, 9862834023) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_257_82_41 : statsWU 257 82 41 = (382788, 56776251, 20345143, 9979344459) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_258_82_41 : statsWU 258 82 41 = (384552, 57231363, 20441288, 10096763355) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_259_82_41 : statsWU 259 82 41 = (386316, 57688239, 20537433, 10215094239) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_260_82_41 : statsWU 260 82 41 = (388080, 58146879, 20633578, 10334340639) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_261_82_41 : statsWU 261 82 41 = (389844, 58607283, 20729723, 10454506083) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_262_82_41 : statsWU 262 82 41 = (391608, 59069451, 20825868, 10575594099) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_263_82_41 : statsWU 263 82 41 = (393372, 59533383, 20922013, 10697608215) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_264_82_41 : statsWU 264 82 41 = (395136, 59999079, 21018158, 10820551959) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_265_82_41 : statsWU 265 82 41 = (396900, 60466539, 21114303, 10944428859) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_270_82_41 : statsWU 270 82 41 = (405720, 62830299, 21595028, 11577934179) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_271_82_41 : statsWU 271 82 41 = (407484, 63308343, 21691173, 11707484103) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_272_82_41 : statsWU 272 82 41 = (409248, 63788151, 21787318, 11837991879) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_273_82_41 : statsWU 273 82 41 = (411012, 64269723, 21883463, 11969461035) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_282_82_41 : statsWU 282 82 41 = (426888, 68683251, 22748768, 13196527659) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_283_82_41 : statsWU 283 82 41 = (428652, 69182463, 22844913, 13337804655) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_284_82_41 : statsWU 284 82 41 = (430416, 69683439, 22941058, 13480081839) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_285_82_41 : statsWU 285 82 41 = (432180, 70186179, 23037203, 13623362739) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_286_82_41 : statsWU 286 82 41 = (433944, 70690683, 23133348, 13767650883) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_287_82_41 : statsWU 287 82 41 = (435708, 71196951, 23229493, 13912949799) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_288_82_41 : statsWU 288 82 41 = (437472, 71704983, 23325638, 14059263015) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_289_82_41 : statsWU 289 82 41 = (439236, 72214779, 23421783, 14206594059) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)
theorem groupStats_290_82_41 : statsWU 290 82 41 = (441000, 72726339, 23517928, 14354946459) :=
  statsWU_of_cached (by decide) baseStats_82_41 plateStats_82_41 (by decide +kernel)

def baseRank_82_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData450
def tailRank_82_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData170
theorem rank_eq_82_42 : buildWUTables 82 42 = (baseRank_82_42, tailRank_82_42) := by decide +kernel
private theorem baseStats_82_42 : tailBase 82 42 = (72324, 4152603, 3423623, 258250923) := by decide +kernel
private theorem plateStats_82_42 : tailPlate 82 42 = (1764, 96145) := by decide +kernel
theorem groupStats_233_82_42 : statsWU 233 82 42 = (340452, 46382763, 18037663, 7425714555) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_237_82_42 : statsWU 237 82 42 = (347508, 48044451, 18422243, 7817050899) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_249_82_42 : statsWU 249 82 42 = (368676, 53198859, 19575983, 9072401499) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_251_82_42 : statsWU 251 82 42 = (372204, 54082623, 19768273, 9293785263) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_256_82_42 : statsWU 256 82 42 = (381024, 56322903, 20248998, 9862834023) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_257_82_42 : statsWU 257 82 42 = (382788, 56776251, 20345143, 9979344459) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_258_82_42 : statsWU 258 82 42 = (384552, 57231363, 20441288, 10096763355) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_259_82_42 : statsWU 259 82 42 = (386316, 57688239, 20537433, 10215094239) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_260_82_42 : statsWU 260 82 42 = (388080, 58146879, 20633578, 10334340639) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_261_82_42 : statsWU 261 82 42 = (389844, 58607283, 20729723, 10454506083) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_262_82_42 : statsWU 262 82 42 = (391608, 59069451, 20825868, 10575594099) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_263_82_42 : statsWU 263 82 42 = (393372, 59533383, 20922013, 10697608215) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_264_82_42 : statsWU 264 82 42 = (395136, 59999079, 21018158, 10820551959) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_265_82_42 : statsWU 265 82 42 = (396900, 60466539, 21114303, 10944428859) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_266_82_42 : statsWU 266 82 42 = (398664, 60935763, 21210448, 11069242443) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_270_82_42 : statsWU 270 82 42 = (405720, 62830299, 21595028, 11577934179) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_271_82_42 : statsWU 271 82 42 = (407484, 63308343, 21691173, 11707484103) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_272_82_42 : statsWU 272 82 42 = (409248, 63788151, 21787318, 11837991879) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_277_82_42 : statsWU 277 82 42 = (418068, 66213651, 22268043, 12505022019) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_282_82_42 : statsWU 282 82 42 = (426888, 68683251, 22748768, 13196527659) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_283_82_42 : statsWU 283 82 42 = (428652, 69182463, 22844913, 13337804655) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_284_82_42 : statsWU 284 82 42 = (430416, 69683439, 22941058, 13480081839) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_285_82_42 : statsWU 285 82 42 = (432180, 70186179, 23037203, 13623362739) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_286_82_42 : statsWU 286 82 42 = (433944, 70690683, 23133348, 13767650883) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_287_82_42 : statsWU 287 82 42 = (435708, 71196951, 23229493, 13912949799) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_288_82_42 : statsWU 288 82 42 = (437472, 71704983, 23325638, 14059263015) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_289_82_42 : statsWU 289 82 42 = (439236, 72214779, 23421783, 14206594059) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)
theorem groupStats_290_82_42 : statsWU 290 82 42 = (441000, 72726339, 23517928, 14354946459) :=
  statsWU_of_cached (by decide) baseStats_82_42 plateStats_82_42 (by decide +kernel)

def baseRank_82_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData450
def tailRank_82_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData170
theorem rank_eq_82_43 : buildWUTables 82 43 = (baseRank_82_43, tailRank_82_43) := by decide +kernel
private theorem baseStats_82_43 : tailBase 82 43 = (72324, 4152603, 3423623, 258250923) := by decide +kernel
private theorem plateStats_82_43 : tailPlate 82 43 = (1764, 96145) := by decide +kernel
theorem groupStats_233_82_43 : statsWU 233 82 43 = (340452, 46382763, 18037663, 7425714555) :=
  statsWU_of_cached (by decide) baseStats_82_43 plateStats_82_43 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece5

section BundlePiece6

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q6 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_83_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData451
def tailRank_83_37 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData142
theorem rank_eq_83_37 : buildWUTables 83 37 = (baseRank_83_37, tailRank_83_37) := by decide +kernel
private theorem baseStats_83_37 : tailBase 83 37 = (74119, 4305153, 3524481, 270972813) := by decide +kernel
private theorem plateStats_83_37 : tailPlate 83 37 = (1786, 98021) := by decide +kernel
theorem groupStats_230_83_37 : statsWU 230 83 37 = (338447, 45672485, 18031589, 7227424953) :=
  statsWU_of_cached (by decide) baseStats_83_37 plateStats_83_37 (by decide +kernel)
theorem groupStats_292_83_37 : statsWU 292 83 37 = (449179, 74628903, 24108891, 14834990183) :=
  statsWU_of_cached (by decide) baseStats_83_37 plateStats_83_37 (by decide +kernel)
theorem groupStats_293_83_37 : statsWU 293 83 37 = (450965, 75152201, 24206912, 14988316497) :=
  statsWU_of_cached (by decide) baseStats_83_37 plateStats_83_37 (by decide +kernel)

def baseRank_83_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData452
def tailRank_83_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData150
theorem rank_eq_83_38 : buildWUTables 83 38 = (baseRank_83_38, tailRank_83_38) := by decide +kernel
private theorem baseStats_83_38 : tailBase 83 38 = (74451, 4325633, 3550833, 272284649) := by decide +kernel
private theorem plateStats_83_38 : tailPlate 83 38 = (1794, 98657) := by decide +kernel
theorem groupStats_223_83_38 : statsWU 223 83 38 = (327405, 43027595, 17461470, 6612745295) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_232_83_38 : statsWU 232 83 38 = (343551, 46708883, 18349383, 7452186599) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_233_83_38 : statsWU 233 83 38 = (345345, 47126885, 18448040, 7549581065) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_234_83_38 : statsWU 234 83 38 = (347139, 47546681, 18546697, 7647813329) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_249_83_38 : statsWU 249 83 38 = (374049, 54058901, 20026552, 9224272889) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_256_83_38 : statsWU 256 83 38 = (386607, 57236075, 20717151, 10028148143) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_257_83_38 : statsWU 257 83 38 = (388401, 57697133, 20815808, 10146640049) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_258_83_38 : statsWU 258 83 38 = (390195, 58159985, 20914465, 10266055865) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_279_83_38 : statsWU 279 83 38 = (427869, 68294291, 22986262, 12993565559) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_280_83_38 : statsWU 280 83 38 = (429663, 68796611, 23084919, 13134215159) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_281_83_38 : statsWU 281 83 38 = (431457, 69300725, 23183576, 13275871193) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_282_83_38 : statsWU 282 83 38 = (433251, 69806633, 23282233, 13418537249) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_283_83_38 : statsWU 283 83 38 = (435045, 70314335, 23380890, 13562216915) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_284_83_38 : statsWU 284 83 38 = (436839, 70823831, 23479547, 13706913779) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
theorem groupStats_285_83_38 : statsWU 285 83 38 = (438633, 71335121, 23578204, 13852631429) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)

def baseRank_83_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData453
def tailRank_83_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData157
theorem rank_eq_83_39 : buildWUTables 83 39 = (baseRank_83_39, tailRank_83_39) := by decide +kernel
private theorem baseStats_83_39 : tailBase 83 39 = (74700, 4341000, 3570860, 273269100) := by decide +kernel
private theorem plateStats_83_39 : tailPlate 83 39 = (1800, 99140) := by decide +kernel
theorem groupStats_231_83_39 : statsWU 231 83 39 = (342900, 46448400, 18342720, 7380300900) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_232_83_39 : statsWU 232 83 39 = (344700, 46866000, 18441860, 7477184100) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_233_83_39 : statsWU 233 83 39 = (346500, 47285400, 18541000, 7574904300) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_234_83_39 : statsWU 234 83 39 = (348300, 47706600, 18640140, 7673465100) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_239_83_39 : statsWU 239 83 39 = (357300, 49839600, 19135840, 8179004100) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_246_83_39 : statsWU 246 83 39 = (369900, 52901400, 19829820, 8923071900) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_248_83_39 : statsWU 248 83 39 = (373500, 53792400, 20028100, 9143595300) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_250_83_39 : statsWU 250 83 39 = (377100, 54690600, 20226380, 9367697100) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_256_83_39 : statsWU 256 83 39 = (387900, 57428400, 20821220, 10061760900) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_257_83_39 : statsWU 257 83 39 = (389700, 57891000, 20920360, 10180649100) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_258_83_39 : statsWU 258 83 39 = (391500, 58355400, 21019500, 10300464300) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_278_83_39 : statsWU 278 83 39 = (427500, 68021400, 23002300, 12896982300) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_279_83_39 : statsWU 279 83 39 = (429300, 68523600, 23101440, 13037096100) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_280_83_39 : statsWU 280 83 39 = (431100, 69027600, 23200580, 13178216100) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_281_83_39 : statsWU 281 83 39 = (432900, 69533400, 23299720, 13320345900) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_282_83_39 : statsWU 282 83 39 = (434700, 70041000, 23398860, 13463489100) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_283_83_39 : statsWU 283 83 39 = (436500, 70550400, 23498000, 13607649300) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)
theorem groupStats_284_83_39 : statsWU 284 83 39 = (438300, 71061600, 23597140, 13752830100) :=
  statsWU_of_cached (by decide) baseStats_83_39 plateStats_83_39 (by decide +kernel)

def baseRank_83_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData454
def tailRank_83_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData163
theorem rank_eq_83_40 : buildWUTables 83 40 = (baseRank_83_40, tailRank_83_40) := by decide +kernel
private theorem baseStats_83_40 : tailBase 83 40 = (74866, 4351248, 3584384, 273925674) := by decide +kernel
private theorem plateStats_83_40 : tailPlate 83 40 = (1804, 99466) := by decide +kernel
theorem groupStats_231_83_40 : statsWU 231 83 40 = (343662, 46552220, 18404818, 7396750878) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)
theorem groupStats_232_83_40 : statsWU 232 83 40 = (345466, 46970748, 18504284, 7493849374) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)
theorem groupStats_233_83_40 : statsWU 233 83 40 = (347270, 47391080, 18603750, 7591786730) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)
theorem groupStats_234_83_40 : statsWU 234 83 40 = (349074, 47813216, 18703216, 7690566554) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)
theorem groupStats_246_83_40 : statsWU 246 83 40 = (370722, 53019560, 19896808, 8942950258) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)
theorem groupStats_248_83_40 : statsWU 248 83 40 = (374330, 53912540, 20095740, 9163963710) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)
theorem groupStats_255_83_40 : statsWU 255 83 40 = (386958, 57094796, 20792002, 9965942734) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)
theorem groupStats_256_83_40 : statsWU 256 83 40 = (388762, 57556620, 20891468, 10084169678) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)
theorem groupStats_257_83_40 : statsWU 257 83 40 = (390566, 58020248, 20990934, 10203322074) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)
theorem groupStats_277_83_40 : statsWU 277 83 40 = (426646, 67671648, 22980254, 12786271234) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)
theorem groupStats_278_83_40 : statsWU 278 83 40 = (428450, 68173160, 23079720, 12925691570) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)
theorem groupStats_279_83_40 : statsWU 279 83 40 = (430254, 68676476, 23179186, 13066116734) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)
theorem groupStats_280_83_40 : statsWU 280 83 40 = (432058, 69181596, 23278652, 13207550334) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)
theorem groupStats_281_83_40 : statsWU 281 83 40 = (433862, 69688520, 23378118, 13349995978) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)
theorem groupStats_282_83_40 : statsWU 282 83 40 = (435666, 70197248, 23477584, 13493457274) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)
theorem groupStats_283_83_40 : statsWU 283 83 40 = (437470, 70707780, 23577050, 13637937830) :=
  statsWU_of_cached (by decide) baseStats_83_40 plateStats_83_40 (by decide +kernel)

def baseRank_83_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData455
def tailRank_83_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData171
theorem rank_eq_83_41 : buildWUTables 83 41 = (baseRank_83_41, tailRank_83_41) := by decide +kernel
private theorem baseStats_83_41 : tailBase 83 41 = (74949, 4356373, 3591231, 274254043) := by decide +kernel
private theorem plateStats_83_41 : tailPlate 83 41 = (1806, 99631) := by decide +kernel
theorem groupStats_231_83_41 : statsWU 231 83 41 = (344043, 46604131, 18436250, 7404975949) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_232_83_41 : statsWU 232 83 41 = (345849, 47023123, 18535881, 7502182093) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_233_83_41 : statsWU 233 83 41 = (347655, 47443921, 18635512, 7600228027) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_234_83_41 : statsWU 234 83 41 = (349461, 47866525, 18735143, 7699117363) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_246_83_41 : statsWU 246 83 41 = (371133, 53078641, 19930715, 8952889519) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_248_83_41 : statsWU 248 83 41 = (374745, 53972611, 20129977, 9174147997) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_255_83_41 : statsWU 255 83 41 = (387387, 57158395, 20827394, 9977016133) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_256_83_41 : statsWU 256 83 41 = (389193, 57620731, 20927025, 10095374149) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_257_83_41 : statsWU 257 83 41 = (390999, 58084873, 21026656, 10214658643) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_264_83_41 : statsWU 264 83 41 = (403641, 61384435, 21724073, 11075894893) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_265_83_41 : statsWU 265 83 41 = (405447, 61863025, 21823704, 11202721243) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_266_83_41 : statsWU 266 83 41 = (407253, 62343421, 21923335, 11330506579) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_268_83_41 : statsWU 268 83 41 = (410865, 63309631, 22122597, 11588968657) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_271_83_41 : statsWU 271 83 41 = (416283, 64772491, 22421490, 11983944469) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_272_83_41 : statsWU 272 83 41 = (418089, 65263723, 22521121, 12117559573) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_278_83_41 : statsWU 278 83 41 = (428925, 68249041, 23118907, 12940046287) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_279_83_41 : statsWU 279 83 41 = (430731, 68752915, 23218538, 13080627133) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_280_83_41 : statsWU 280 83 41 = (432537, 69258595, 23318169, 13222217533) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_281_83_41 : statsWU 281 83 41 = (434343, 69766081, 23417800, 13364821099) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_282_83_41 : statsWU 282 83 41 = (436149, 70275373, 23517431, 13508441443) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)
theorem groupStats_283_83_41 : statsWU 283 83 41 = (437955, 70786471, 23617062, 13653082177) :=
  statsWU_of_cached (by decide) baseStats_83_41 plateStats_83_41 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece6

section BundlePiece7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q7 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_83_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData455
def tailRank_83_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData171
theorem rank_eq_83_42 : buildWUTables 83 42 = (baseRank_83_42, tailRank_83_42) := by decide +kernel
private theorem baseStats_83_42 : tailBase 83 42 = (74949, 4356373, 3591231, 274254043) := by decide +kernel
private theorem plateStats_83_42 : tailPlate 83 42 = (1806, 99631) := by decide +kernel
theorem groupStats_238_83_42 : statsWU 238 83 42 = (356685, 49575001, 19133667, 8103180967) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_246_83_42 : statsWU 246 83 42 = (371133, 53078641, 19930715, 8952889519) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_248_83_42 : statsWU 248 83 42 = (374745, 53972611, 20129977, 9174147997) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_255_83_42 : statsWU 255 83 42 = (387387, 57158395, 20827394, 9977016133) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_256_83_42 : statsWU 256 83 42 = (389193, 57620731, 20927025, 10095374149) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_257_83_42 : statsWU 257 83 42 = (390999, 58084873, 21026656, 10214658643) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_264_83_42 : statsWU 264 83 42 = (403641, 61384435, 21724073, 11075894893) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_265_83_42 : statsWU 265 83 42 = (405447, 61863025, 21823704, 11202721243) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_266_83_42 : statsWU 266 83 42 = (407253, 62343421, 21923335, 11330506579) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_268_83_42 : statsWU 268 83 42 = (410865, 63309631, 22122597, 11588968657) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_270_83_42 : statsWU 270 83 42 = (414477, 64283065, 22321859, 11851310023) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_271_83_42 : statsWU 271 83 42 = (416283, 64772491, 22421490, 11983944469) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_272_83_42 : statsWU 272 83 42 = (418089, 65263723, 22521121, 12117559573) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_276_83_42 : statsWU 276 83 42 = (425313, 67246711, 22919645, 12661898809) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_277_83_42 : statsWU 277 83 42 = (427119, 67746973, 23019276, 12800471383) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_278_83_42 : statsWU 278 83 42 = (428925, 68249041, 23118907, 12940046287) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_279_83_42 : statsWU 279 83 42 = (430731, 68752915, 23218538, 13080627133) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_280_83_42 : statsWU 280 83 42 = (432537, 69258595, 23318169, 13222217533) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_281_83_42 : statsWU 281 83 42 = (434343, 69766081, 23417800, 13364821099) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_282_83_42 : statsWU 282 83 42 = (436149, 70275373, 23517431, 13508441443) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)
theorem groupStats_283_83_42 : statsWU 283 83 42 = (437955, 70786471, 23617062, 13653082177) :=
  statsWU_of_cached (by decide) baseStats_83_42 plateStats_83_42 (by decide +kernel)

def baseRank_84_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData456
def tailRank_84_38 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData151
theorem rank_eq_84_38 : buildWUTables 84 38 = (baseRank_84_38, tailRank_84_38) := by decide +kernel
private theorem baseStats_84_38 : tailBase 84 38 = (76986, 4526899, 3711734, 288404831) := by decide +kernel
private theorem plateStats_84_38 : tailPlate 84 38 = (1833, 101933) := by decide +kernel
theorem groupStats_221_84_38 : statsWU 221 84 38 = (329940, 43102384, 17778488, 6572583212) :=
  statsWU_of_cached (by decide) baseStats_84_38 plateStats_84_38 (by decide +kernel)
theorem groupStats_228_84_38 : statsWU 228 84 38 = (342771, 45989359, 18492019, 7222203911) :=
  statsWU_of_cached (by decide) baseStats_84_38 plateStats_84_38 (by decide +kernel)
theorem groupStats_267_84_38 : statsWU 267 84 38 = (414258, 63718135, 22467406, 11627995379) :=
  statsWU_of_cached (by decide) baseStats_84_38 plateStats_84_38 (by decide +kernel)
theorem groupStats_298_84_38 : statsWU 298 84 38 = (471081, 79799044, 25627329, 16183438466) :=
  statsWU_of_cached (by decide) baseStats_84_38 plateStats_84_38 (by decide +kernel)

def baseRank_84_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData457
def tailRank_84_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData158
theorem rank_eq_84_39 : buildWUTables 84 39 = (baseRank_84_39, tailRank_84_39) := by decide +kernel
private theorem baseStats_84_39 : tailBase 84 39 = (77280, 4545260, 3735520, 289595300) := by decide +kernel
private theorem plateStats_84_39 : tailPlate 84 39 = (1840, 102500) := by decide +kernel
theorem groupStats_232_84_39 : statsWU 232 84 39 = (351440, 47862540, 19008020, 7640921540) :=
  statsWU_of_cached (by decide) baseStats_84_39 plateStats_84_39 (by decide +kernel)
theorem groupStats_233_84_39 : statsWU 233 84 39 = (353280, 48291260, 19110520, 7740813300) :=
  statsWU_of_cached (by decide) baseStats_84_39 plateStats_84_39 (by decide +kernel)
theorem groupStats_274_84_39 : statsWU 274 84 39 = (428720, 67453020, 23313020, 12618461940) :=
  statsWU_of_cached (by decide) baseStats_84_39 plateStats_84_39 (by decide +kernel)
theorem groupStats_275_84_39 : statsWU 275 84 39 = (430560, 67959020, 23415520, 12757611940) :=
  statsWU_of_cached (by decide) baseStats_84_39 plateStats_84_39 (by decide +kernel)
theorem groupStats_276_84_39 : statsWU 276 84 39 = (432400, 68466860, 23518020, 12897775780) :=
  statsWU_of_cached (by decide) baseStats_84_39 plateStats_84_39 (by decide +kernel)
theorem groupStats_277_84_39 : statsWU 277 84 39 = (434240, 68976540, 23620520, 13038957140) :=
  statsWU_of_cached (by decide) baseStats_84_39 plateStats_84_39 (by decide +kernel)
theorem groupStats_283_84_39 : statsWU 283 84 39 = (445280, 72073260, 24235520, 13907619300) :=
  statsWU_of_cached (by decide) baseStats_84_39 plateStats_84_39 (by decide +kernel)
theorem groupStats_291_84_39 : statsWU 291 84 39 = (460000, 76305260, 25055520, 15124396580) :=
  statsWU_of_cached (by decide) baseStats_84_39 plateStats_84_39 (by decide +kernel)
theorem groupStats_292_84_39 : statsWU 292 84 39 = (461840, 76842540, 25158020, 15281282340) :=
  statsWU_of_cached (by decide) baseStats_84_39 plateStats_84_39 (by decide +kernel)
theorem groupStats_293_84_39 : statsWU 293 84 39 = (463680, 77381660, 25260520, 15439244500) :=
  statsWU_of_cached (by decide) baseStats_84_39 plateStats_84_39 (by decide +kernel)
theorem groupStats_294_84_39 : statsWU 294 84 39 = (465520, 77922620, 25363020, 15598286740) :=
  statsWU_of_cached (by decide) baseStats_84_39 plateStats_84_39 (by decide +kernel)
theorem groupStats_297_84_39 : statsWU 297 84 39 = (471040, 79556540, 25670520, 16081930740) :=
  statsWU_of_cached (by decide) baseStats_84_39 plateStats_84_39 (by decide +kernel)
theorem groupStats_298_84_39 : statsWU 298 84 39 = (472880, 80104860, 25773020, 16245330100) :=
  statsWU_of_cached (by decide) baseStats_84_39 plateStats_84_39 (by decide +kernel)

def baseRank_84_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData458
def tailRank_84_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData164
theorem rank_eq_84_40 : buildWUTables 84 40 = (baseRank_84_40, tailRank_84_40) := by decide +kernel
private theorem baseStats_84_40 : tailBase 84 40 = (77490, 4558380, 3752730, 290446050) := by decide +kernel
private theorem plateStats_84_40 : tailPlate 84 40 = (1845, 102910) := by decide +kernel
theorem groupStats_226_84_40 : statsWU 226 84 40 = (341325, 45452805, 18468860, 7078656765) :=
  statsWU_of_cached (by decide) baseStats_84_40 plateStats_84_40 (by decide +kernel)
theorem groupStats_232_84_40 : statsWU 232 84 40 = (352395, 47993370, 19086320, 7661748720) :=
  statsWU_of_cached (by decide) baseStats_84_40 plateStats_84_40 (by decide +kernel)
theorem groupStats_233_84_40 : statsWU 233 84 40 = (354240, 48423255, 19189230, 7761911925) :=
  statsWU_of_cached (by decide) baseStats_84_40 plateStats_84_40 (by decide +kernel)
theorem groupStats_250_84_40 : statsWU 250 84 40 = (385605, 56013585, 20938700, 9599524545) :=
  statsWU_of_cached (by decide) baseStats_84_40 plateStats_84_40 (by decide +kernel)
theorem groupStats_255_84_40 : statsWU 255 84 40 = (394830, 58347510, 21453250, 10190026020) :=
  statsWU_of_cached (by decide) baseStats_84_40 plateStats_84_40 (by decide +kernel)
theorem groupStats_273_84_40 : statsWU 273 84 40 = (428040, 67131555, 23305630, 12514299825) :=
  statsWU_of_cached (by decide) baseStats_84_40 plateStats_84_40 (by decide +kernel)
theorem groupStats_274_84_40 : statsWU 274 84 40 = (429885, 67637085, 23408540, 12652815045) :=
  statsWU_of_cached (by decide) baseStats_84_40 plateStats_84_40 (by decide +kernel)
theorem groupStats_275_84_40 : statsWU 275 84 40 = (431730, 68144460, 23511450, 12792343170) :=
  statsWU_of_cached (by decide) baseStats_84_40 plateStats_84_40 (by decide +kernel)
theorem groupStats_276_84_40 : statsWU 276 84 40 = (433575, 68653680, 23614360, 12932887890) :=
  statsWU_of_cached (by decide) baseStats_84_40 plateStats_84_40 (by decide +kernel)
theorem groupStats_277_84_40 : statsWU 277 84 40 = (435420, 69164745, 23717270, 13074452895) :=
  statsWU_of_cached (by decide) baseStats_84_40 plateStats_84_40 (by decide +kernel)
theorem groupStats_280_84_40 : statsWU 280 84 40 = (440955, 70709010, 24026000, 13505306520) :=
  statsWU_of_cached (by decide) baseStats_84_40 plateStats_84_40 (by decide +kernel)
theorem groupStats_281_84_40 : statsWU 281 84 40 = (442800, 71227455, 24128910, 13650989565) :=
  statsWU_of_cached (by decide) baseStats_84_40 plateStats_84_40 (by decide +kernel)
theorem groupStats_282_84_40 : statsWU 282 84 40 = (444645, 71747745, 24231820, 13797711345) :=
  statsWU_of_cached (by decide) baseStats_84_40 plateStats_84_40 (by decide +kernel)
theorem groupStats_283_84_40 : statsWU 283 84 40 = (446490, 72269880, 24334730, 13945475550) :=
  statsWU_of_cached (by decide) baseStats_84_40 plateStats_84_40 (by decide +kernel)
theorem groupStats_284_84_40 : statsWU 284 84 40 = (448335, 72793860, 24437640, 14094285870) :=
  statsWU_of_cached (by decide) baseStats_84_40 plateStats_84_40 (by decide +kernel)
theorem groupStats_285_84_40 : statsWU 285 84 40 = (450180, 73319685, 24540550, 14244145995) :=
  statsWU_of_cached (by decide) baseStats_84_40 plateStats_84_40 (by decide +kernel)
theorem groupStats_286_84_40 : statsWU 286 84 40 = (452025, 73847355, 24643460, 14395059615) :=
  statsWU_of_cached (by decide) baseStats_84_40 plateStats_84_40 (by decide +kernel)
theorem groupStats_290_84_40 : statsWU 290 84 40 = (459405, 75976485, 25055100, 15009322845) :=
  statsWU_of_cached (by decide) baseStats_84_40 plateStats_84_40 (by decide +kernel)
theorem groupStats_291_84_40 : statsWU 291 84 40 = (461250, 76513380, 25158010, 15165559290) :=
  statsWU_of_cached (by decide) baseStats_84_40 plateStats_84_40 (by decide +kernel)
theorem groupStats_292_84_40 : statsWU 292 84 40 = (463095, 77052120, 25260920, 15322871370) :=
  statsWU_of_cached (by decide) baseStats_84_40 plateStats_84_40 (by decide +kernel)
theorem groupStats_293_84_40 : statsWU 293 84 40 = (464940, 77592705, 25363830, 15481262775) :=
  statsWU_of_cached (by decide) baseStats_84_40 plateStats_84_40 (by decide +kernel)
theorem groupStats_294_84_40 : statsWU 294 84 40 = (466785, 78135135, 25466740, 15640737195) :=
  statsWU_of_cached (by decide) baseStats_84_40 plateStats_84_40 (by decide +kernel)

def baseRank_84_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData459
def tailRank_84_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData172
theorem rank_eq_84_41 : buildWUTables 84 41 = (baseRank_84_41, tailRank_84_41) := by decide +kernel
private theorem baseStats_84_41 : tailBase 84 41 = (77616, 4566254, 3763186, 290956666) := by decide +kernel
private theorem plateStats_84_41 : tailPlate 84 41 = (1848, 103159) := by decide +kernel
theorem groupStats_232_84_41 : statsWU 232 84 41 = (352968, 48071870, 19133877, 7674245194) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_246_84_41 : statsWU 246 84 41 = (378840, 54268214, 20578103, 9158690002) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_259_84_41 : statsWU 259 84 41 = (402864, 60346286, 21919170, 10696778554) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_267_84_41 : statsWU 267 84 41 = (417648, 64241870, 22744442, 11723342554) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_268_84_41 : statsWU 268 84 41 = (419496, 64737134, 22847601, 11856073306) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_270_84_41 : statsWU 270 84 41 = (423192, 65733206, 23053919, 12124515634) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_271_84_41 : statsWU 271 84 41 = (425040, 66234014, 23157078, 12260234602) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_273_84_41 : statsWU 273 84 41 = (428736, 67241174, 23363396, 12534686626) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_274_84_41 : statsWU 274 84 41 = (430584, 67747526, 23466555, 12673427074) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_275_84_41 : statsWU 275 84 41 = (432432, 68255726, 23569714, 12813182074) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_276_84_41 : statsWU 276 84 41 = (434280, 68765774, 23672873, 12953955322) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_277_84_41 : statsWU 277 84 41 = (436128, 69277670, 23776032, 13095750514) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_280_84_41 : statsWU 280 84 41 = (441672, 70824446, 24085509, 13527304714) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_281_84_41 : statsWU 281 84 41 = (443520, 71343734, 24188668, 13673224642) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_282_84_41 : statsWU 282 84 41 = (445368, 71864870, 24291827, 13820184994) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_283_84_41 : statsWU 283 84 41 = (447216, 72387854, 24394986, 13968189466) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_284_84_41 : statsWU 284 84 41 = (449064, 72912686, 24498145, 14117241754) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_285_84_41 : statsWU 285 84 41 = (450912, 73439366, 24601304, 14267345554) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_286_84_41 : statsWU 286 84 41 = (452760, 73967894, 24704463, 14418504562) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_289_84_41 : statsWU 289 84 41 = (458304, 75564566, 25013940, 14878349794) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_290_84_41 : statsWU 290 84 41 = (460152, 76100486, 25117099, 15033766594) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_291_84_41 : statsWU 291 84 41 = (462000, 76638254, 25220258, 15190257082) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_292_84_41 : statsWU 292 84 41 = (463848, 77177870, 25323417, 15347824954) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem groupStats_293_84_41 : statsWU 293 84 41 = (465696, 77719334, 25426576, 15506473906) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece7

section BundlePiece8

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q8 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_84_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData460
def tailRank_84_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData180
theorem rank_eq_84_42 : buildWUTables 84 42 = (baseRank_84_42, tailRank_84_42) := by decide +kernel
private theorem baseStats_84_42 : tailBase 84 42 = (77658, 4568879, 3766714, 291126899) := by decide +kernel
private theorem plateStats_84_42 : tailPlate 84 42 = (1849, 103243) := by decide +kernel
theorem groupStats_233_84_42 : statsWU 233 84 42 = (355008, 48528854, 19253164, 7778791074) :=
  statsWU_of_cached (by decide) baseStats_84_42 plateStats_84_42 (by decide +kernel)
theorem groupStats_238_84_42 : statsWU 238 84 42 = (364253, 50710674, 19769379, 8293719084) :=
  statsWU_of_cached (by decide) baseStats_84_42 plateStats_84_42 (by decide +kernel)
theorem groupStats_246_84_42 : statsWU 246 84 42 = (379045, 54297734, 20595323, 9163658792) :=
  statsWU_of_cached (by decide) baseStats_84_42 plateStats_84_42 (by decide +kernel)
theorem groupStats_267_84_42 : statsWU 267 84 42 = (417874, 64276787, 22763426, 11729699143) :=
  statsWU_of_cached (by decide) baseStats_84_42 plateStats_84_42 (by decide +kernel)
theorem groupStats_268_84_42 : statsWU 268 84 42 = (419723, 64772319, 22866669, 11862501719) :=
  statsWU_of_cached (by decide) baseStats_84_42 plateStats_84_42 (by decide +kernel)
theorem groupStats_270_84_42 : statsWU 270 84 42 = (423421, 65768930, 23073155, 12131089308) :=
  statsWU_of_cached (by decide) baseStats_84_42 plateStats_84_42 (by decide +kernel)
theorem groupStats_271_84_42 : statsWU 271 84 42 = (425270, 66270009, 23176398, 12266881717) :=
  statsWU_of_cached (by decide) baseStats_84_42 plateStats_84_42 (by decide +kernel)
theorem groupStats_273_84_42 : statsWU 273 84 42 = (428968, 67277714, 23382884, 12541482254) :=
  statsWU_of_cached (by decide) baseStats_84_42 plateStats_84_42 (by decide +kernel)
theorem groupStats_274_84_42 : statsWU 274 84 42 = (430817, 67784340, 23486127, 12680297778) :=
  statsWU_of_cached (by decide) baseStats_84_42 plateStats_84_42 (by decide +kernel)
theorem groupStats_275_84_42 : statsWU 275 84 42 = (432666, 68292815, 23589370, 12820128403) :=
  statsWU_of_cached (by decide) baseStats_84_42 plateStats_84_42 (by decide +kernel)
theorem groupStats_276_84_42 : statsWU 276 84 42 = (434515, 68803139, 23692613, 12960977827) :=
  statsWU_of_cached (by decide) baseStats_84_42 plateStats_84_42 (by decide +kernel)
theorem groupStats_277_84_42 : statsWU 277 84 42 = (436364, 69315312, 23795856, 13102849748) :=
  statsWU_of_cached (by decide) baseStats_84_42 plateStats_84_42 (by decide +kernel)
theorem groupStats_279_84_42 : statsWU 279 84 42 = (440062, 70345205, 24002342, 13389675873) :=
  statsWU_of_cached (by decide) baseStats_84_42 plateStats_84_42 (by decide +kernel)
theorem groupStats_280_84_42 : statsWU 280 84 42 = (441911, 70862925, 24105585, 13534637473) :=
  statsWU_of_cached (by decide) baseStats_84_42 plateStats_84_42 (by decide +kernel)
theorem groupStats_281_84_42 : statsWU 281 84 42 = (443760, 71382494, 24208828, 13680636362) :=
  statsWU_of_cached (by decide) baseStats_84_42 plateStats_84_42 (by decide +kernel)
theorem groupStats_282_84_42 : statsWU 282 84 42 = (445609, 71903912, 24312071, 13827676238) :=
  statsWU_of_cached (by decide) baseStats_84_42 plateStats_84_42 (by decide +kernel)
theorem groupStats_283_84_42 : statsWU 283 84 42 = (447458, 72427179, 24415314, 13975760799) :=
  statsWU_of_cached (by decide) baseStats_84_42 plateStats_84_42 (by decide +kernel)
theorem groupStats_284_84_42 : statsWU 284 84 42 = (449307, 72952295, 24518557, 14124893743) :=
  statsWU_of_cached (by decide) baseStats_84_42 plateStats_84_42 (by decide +kernel)
theorem groupStats_285_84_42 : statsWU 285 84 42 = (451156, 73479260, 24621800, 14275078768) :=
  statsWU_of_cached (by decide) baseStats_84_42 plateStats_84_42 (by decide +kernel)
theorem groupStats_289_84_42 : statsWU 289 84 42 = (458552, 75605610, 25034772, 14886413638) :=
  statsWU_of_cached (by decide) baseStats_84_42 plateStats_84_42 (by decide +kernel)
theorem groupStats_290_84_42 : statsWU 290 84 42 = (460401, 76141820, 25138015, 15041914538) :=
  statsWU_of_cached (by decide) baseStats_84_42 plateStats_84_42 (by decide +kernel)
theorem groupStats_291_84_42 : statsWU 291 84 42 = (462250, 76679879, 25241258, 15198489707) :=
  statsWU_of_cached (by decide) baseStats_84_42 plateStats_84_42 (by decide +kernel)
theorem groupStats_292_84_42 : statsWU 292 84 42 = (464099, 77219787, 25344501, 15356142843) :=
  statsWU_of_cached (by decide) baseStats_84_42 plateStats_84_42 (by decide +kernel)

def baseRank_84_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData460
def tailRank_84_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData180
theorem rank_eq_84_43 : buildWUTables 84 43 = (baseRank_84_43, tailRank_84_43) := by decide +kernel
private theorem baseStats_84_43 : tailBase 84 43 = (77658, 4568879, 3766714, 291126899) := by decide +kernel
private theorem plateStats_84_43 : tailPlate 84 43 = (1849, 103243) := by decide +kernel
theorem groupStats_238_84_43 : statsWU 238 84 43 = (364253, 50710674, 19769379, 8293719084) :=
  statsWU_of_cached (by decide) baseStats_84_43 plateStats_84_43 (by decide +kernel)
theorem groupStats_280_84_43 : statsWU 280 84 43 = (441911, 70862925, 24105585, 13534637473) :=
  statsWU_of_cached (by decide) baseStats_84_43 plateStats_84_43 (by decide +kernel)
theorem groupStats_281_84_43 : statsWU 281 84 43 = (443760, 71382494, 24208828, 13680636362) :=
  statsWU_of_cached (by decide) baseStats_84_43 plateStats_84_43 (by decide +kernel)
theorem groupStats_282_84_43 : statsWU 282 84 43 = (445609, 71903912, 24312071, 13827676238) :=
  statsWU_of_cached (by decide) baseStats_84_43 plateStats_84_43 (by decide +kernel)
theorem groupStats_283_84_43 : statsWU 283 84 43 = (447458, 72427179, 24415314, 13975760799) :=
  statsWU_of_cached (by decide) baseStats_84_43 plateStats_84_43 (by decide +kernel)
theorem groupStats_284_84_43 : statsWU 284 84 43 = (449307, 72952295, 24518557, 14124893743) :=
  statsWU_of_cached (by decide) baseStats_84_43 plateStats_84_43 (by decide +kernel)
theorem groupStats_285_84_43 : statsWU 285 84 43 = (451156, 73479260, 24621800, 14275078768) :=
  statsWU_of_cached (by decide) baseStats_84_43 plateStats_84_43 (by decide +kernel)

def baseRank_84_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData460
def tailRank_84_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData180
theorem rank_eq_84_44 : buildWUTables 84 44 = (baseRank_84_44, tailRank_84_44) := by decide +kernel
private theorem baseStats_84_44 : tailBase 84 44 = (77658, 4568879, 3766714, 291126899) := by decide +kernel
private theorem plateStats_84_44 : tailPlate 84 44 = (1849, 103243) := by decide +kernel
theorem groupStats_280_84_44 : statsWU 280 84 44 = (441911, 70862925, 24105585, 13534637473) :=
  statsWU_of_cached (by decide) baseStats_84_44 plateStats_84_44 (by decide +kernel)
theorem groupStats_281_84_44 : statsWU 281 84 44 = (443760, 71382494, 24208828, 13680636362) :=
  statsWU_of_cached (by decide) baseStats_84_44 plateStats_84_44 (by decide +kernel)
theorem groupStats_282_84_44 : statsWU 282 84 44 = (445609, 71903912, 24312071, 13827676238) :=
  statsWU_of_cached (by decide) baseStats_84_44 plateStats_84_44 (by decide +kernel)
theorem groupStats_283_84_44 : statsWU 283 84 44 = (447458, 72427179, 24415314, 13975760799) :=
  statsWU_of_cached (by decide) baseStats_84_44 plateStats_84_44 (by decide +kernel)
theorem groupStats_284_84_44 : statsWU 284 84 44 = (449307, 72952295, 24518557, 14124893743) :=
  statsWU_of_cached (by decide) baseStats_84_44 plateStats_84_44 (by decide +kernel)
theorem groupStats_285_84_44 : statsWU 285 84 44 = (451156, 73479260, 24621800, 14275078768) :=
  statsWU_of_cached (by decide) baseStats_84_44 plateStats_84_44 (by decide +kernel)

def baseRank_84_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData460
def tailRank_84_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData180
theorem rank_eq_84_45 : buildWUTables 84 45 = (baseRank_84_45, tailRank_84_45) := by decide +kernel
private theorem baseStats_84_45 : tailBase 84 45 = (77658, 4568879, 3766714, 291126899) := by decide +kernel
private theorem plateStats_84_45 : tailPlate 84 45 = (1849, 103243) := by decide +kernel
theorem groupStats_280_84_45 : statsWU 280 84 45 = (441911, 70862925, 24105585, 13534637473) :=
  statsWU_of_cached (by decide) baseStats_84_45 plateStats_84_45 (by decide +kernel)
theorem groupStats_281_84_45 : statsWU 281 84 45 = (443760, 71382494, 24208828, 13680636362) :=
  statsWU_of_cached (by decide) baseStats_84_45 plateStats_84_45 (by decide +kernel)
theorem groupStats_282_84_45 : statsWU 282 84 45 = (445609, 71903912, 24312071, 13827676238) :=
  statsWU_of_cached (by decide) baseStats_84_45 plateStats_84_45 (by decide +kernel)
theorem groupStats_283_84_45 : statsWU 283 84 45 = (447458, 72427179, 24415314, 13975760799) :=
  statsWU_of_cached (by decide) baseStats_84_45 plateStats_84_45 (by decide +kernel)
theorem groupStats_284_84_45 : statsWU 284 84 45 = (449307, 72952295, 24518557, 14124893743) :=
  statsWU_of_cached (by decide) baseStats_84_45 plateStats_84_45 (by decide +kernel)
theorem groupStats_285_84_45 : statsWU 285 84 45 = (451156, 73479260, 24621800, 14275078768) :=
  statsWU_of_cached (by decide) baseStats_84_45 plateStats_84_45 (by decide +kernel)

def baseRank_84_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData460
def tailRank_84_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData180
theorem rank_eq_84_46 : buildWUTables 84 46 = (baseRank_84_46, tailRank_84_46) := by decide +kernel
private theorem baseStats_84_46 : tailBase 84 46 = (77658, 4568879, 3766714, 291126899) := by decide +kernel
private theorem plateStats_84_46 : tailPlate 84 46 = (1849, 103243) := by decide +kernel
theorem groupStats_280_84_46 : statsWU 280 84 46 = (441911, 70862925, 24105585, 13534637473) :=
  statsWU_of_cached (by decide) baseStats_84_46 plateStats_84_46 (by decide +kernel)
theorem groupStats_281_84_46 : statsWU 281 84 46 = (443760, 71382494, 24208828, 13680636362) :=
  statsWU_of_cached (by decide) baseStats_84_46 plateStats_84_46 (by decide +kernel)
theorem groupStats_282_84_46 : statsWU 282 84 46 = (445609, 71903912, 24312071, 13827676238) :=
  statsWU_of_cached (by decide) baseStats_84_46 plateStats_84_46 (by decide +kernel)
theorem groupStats_283_84_46 : statsWU 283 84 46 = (447458, 72427179, 24415314, 13975760799) :=
  statsWU_of_cached (by decide) baseStats_84_46 plateStats_84_46 (by decide +kernel)
theorem groupStats_284_84_46 : statsWU 284 84 46 = (449307, 72952295, 24518557, 14124893743) :=
  statsWU_of_cached (by decide) baseStats_84_46 plateStats_84_46 (by decide +kernel)
theorem groupStats_285_84_46 : statsWU 285 84 46 = (451156, 73479260, 24621800, 14275078768) :=
  statsWU_of_cached (by decide) baseStats_84_46 plateStats_84_46 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece8

section BundlePiece9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q9 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_85_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData461
def tailRank_85_39 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData159
theorem rank_eq_85_39 : buildWUTables 85 39 = (baseRank_85_39, tailRank_85_39) := by decide +kernel
private theorem baseStats_85_39 : tailBase 85 39 = (79900, 4755460, 3904320, 306614840) := by decide +kernel
private theorem plateStats_85_39 : tailPlate 85 39 = (1880, 105900) := by decide +kernel
theorem groupStats_270_85_39 : statsWU 270 85 39 = (429580, 66823660, 23601720, 12331818640) :=
  statsWU_of_cached (by decide) baseStats_85_39 plateStats_85_39 (by decide +kernel)
theorem groupStats_271_85_39 : statsWU 271 85 39 = (431460, 67333140, 23707620, 12469887720) :=
  statsWU_of_cached (by decide) baseStats_85_39 plateStats_85_39 (by decide +kernel)
theorem groupStats_272_85_39 : statsWU 272 85 39 = (433340, 67844500, 23813520, 12608977640) :=
  statsWU_of_cached (by decide) baseStats_85_39 plateStats_85_39 (by decide +kernel)
theorem groupStats_284_85_39 : statsWU 284 85 39 = (455900, 74127460, 25084320, 14359050840) :=
  statsWU_of_cached (by decide) baseStats_85_39 plateStats_85_39 (by decide +kernel)
theorem groupStats_285_85_39 : statsWU 285 85 39 = (457780, 74663260, 25190220, 14511753840) :=
  statsWU_of_cached (by decide) baseStats_85_39 plateStats_85_39 (by decide +kernel)
theorem groupStats_286_85_39 : statsWU 286 85 39 = (459660, 75200940, 25296120, 14665530320) :=
  statsWU_of_cached (by decide) baseStats_85_39 plateStats_85_39 (by decide +kernel)
theorem groupStats_287_85_39 : statsWU 287 85 39 = (461540, 75740500, 25402020, 14820384040) :=
  statsWU_of_cached (by decide) baseStats_85_39 plateStats_85_39 (by decide +kernel)
theorem groupStats_288_85_39 : statsWU 288 85 39 = (463420, 76281940, 25507920, 14976318760) :=
  statsWU_of_cached (by decide) baseStats_85_39 plateStats_85_39 (by decide +kernel)

def baseRank_85_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData462
def tailRank_85_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData165
theorem rank_eq_85_40 : buildWUTables 85 40 = (baseRank_85_40, tailRank_85_40) := by decide +kernel
private theorem baseStats_85_40 : tailBase 85 40 = (80155, 4771580, 3925340, 307672610) := by decide +kernel
private theorem plateStats_85_40 : tailPlate 85 40 = (1886, 106395) := by decide +kernel
theorem groupStats_252_85_40 : statsWU 252 85 40 = (397003, 58160468, 21799700, 10048900330) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_269_85_40 : statsWU 269 85 40 = (429065, 66528650, 23608415, 12233765320) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_270_85_40 : statsWU 270 85 40 = (430951, 67037870, 23714810, 12371254720) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_271_85_40 : statsWU 271 85 40 = (432837, 67548976, 23821205, 12509764446) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_276_85_40 : statsWU 276 85 40 = (442267, 70132796, 24353180, 13217749986) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_277_85_40 : statsWU 277 85 40 = (444153, 70655218, 24459575, 13362460880) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_278_85_40 : statsWU 278 85 40 = (446039, 71179526, 24565970, 13508218504) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_279_85_40 : statsWU 279 85 40 = (447925, 71705720, 24672365, 13655026630) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_280_85_40 : statsWU 280 85 40 = (449811, 72233800, 24778760, 13802889030) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_281_85_40 : statsWU 281 85 40 = (451697, 72763766, 24885155, 13951809476) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_282_85_40 : statsWU 282 85 40 = (453583, 73295618, 24991550, 14101791740) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_284_85_40 : statsWU 284 85 40 = (457355, 74364980, 25204340, 14404956810) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_285_85_40 : statsWU 285 85 40 = (459241, 74902490, 25310735, 14558147160) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_286_85_40 : statsWU 286 85 40 = (461127, 75441886, 25417130, 14712414416) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_287_85_40 : statsWU 287 85 40 = (463013, 75983168, 25523525, 14867762350) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)
theorem groupStats_299_85_40 : statsWU 299 85 40 = (485645, 82625660, 26800265, 16817603450) :=
  statsWU_of_cached (by decide) baseStats_85_40 plateStats_85_40 (by decide +kernel)

def baseRank_85_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData463
def tailRank_85_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData173
theorem rank_eq_85_41 : buildWUTables 85 41 = (baseRank_85_41, tailRank_85_41) := by decide +kernel
private theorem baseStats_85_41 : tailBase 85 41 = (80325, 4782330, 3939530, 308378070) := by decide +kernel
private theorem plateStats_85_41 : tailPlate 85 41 = (1890, 106729) := by decide +kernel
theorem groupStats_251_85_41 : statsWU 251 85 41 = (395955, 57808170, 21763273, 9950243310) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_252_85_41 : statsWU 252 85 41 = (397845, 58284450, 21870002, 10070265870) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_269_85_41 : statsWU 269 85 41 = (429975, 66670380, 23684395, 12259764720) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_270_85_41 : statsWU 270 85 41 = (431865, 67180680, 23791124, 12397545720) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_271_85_41 : statsWU 271 85 41 = (433755, 67692870, 23897853, 12536349210) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_275_85_41 : statsWU 275 85 41 = (441315, 69760530, 24324769, 13101863670) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_276_85_41 : statsWU 276 85 41 = (443205, 70282170, 24431498, 13245836310) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_277_85_41 : statsWU 277 85 41 = (445095, 70805700, 24538227, 13390854120) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_278_85_41 : statsWU 278 85 41 = (446985, 71331120, 24644956, 13536920880) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_279_85_41 : statsWU 279 85 41 = (448875, 71858430, 24751685, 13684040370) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_280_85_41 : statsWU 280 85 41 = (450765, 72387630, 24858414, 13832216370) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_281_85_41 : statsWU 281 85 41 = (452655, 72918720, 24965143, 13981452660) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_283_85_41 : statsWU 283 85 41 = (456435, 73986570, 25178601, 14283121230) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_284_85_41 : statsWU 284 85 41 = (458325, 74523330, 25285330, 14435561070) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_285_85_41 : statsWU 285 85 41 = (460215, 75061980, 25392059, 14589076320) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_286_85_41 : statsWU 286 85 41 = (462105, 75602520, 25498788, 14743670760) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)
theorem groupStats_287_85_41 : statsWU 287 85 41 = (463995, 76144950, 25605517, 14899348170) :=
  statsWU_of_cached (by decide) baseStats_85_41 plateStats_85_41 (by decide +kernel)

def baseRank_85_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData464
def tailRank_85_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData181
theorem rank_eq_85_42 : buildWUTables 85 42 = (baseRank_85_42, tailRank_85_42) := by decide +kernel
private theorem baseStats_85_42 : tailBase 85 42 = (80410, 4787706, 3946712, 308730884) := by decide +kernel
private theorem plateStats_85_42 : tailPlate 85 42 = (1892, 106898) := by decide +kernel
theorem groupStats_251_85_42 : statsWU 251 85 42 = (396374, 57869658, 21798678, 9960799156) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem groupStats_252_85_42 : statsWU 252 85 42 = (398266, 58346442, 21905576, 10080948724) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem groupStats_268_85_42 : statsWU 268 85 42 = (428538, 66232298, 23615944, 12135857492) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem groupStats_269_85_42 : statsWU 269 85 42 = (430430, 66741246, 23722842, 12272764504) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem groupStats_270_85_42 : statsWU 270 85 42 = (432322, 67252086, 23829740, 12410691304) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem groupStats_271_85_42 : statsWU 271 85 42 = (434214, 67764818, 23936638, 12549641676) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem groupStats_272_85_42 : statsWU 272 85 42 = (436106, 68279442, 24043536, 12689619404) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem groupStats_275_85_42 : statsWU 275 85 42 = (441782, 69834666, 24364230, 13115754564) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem groupStats_276_85_42 : statsWU 276 85 42 = (443674, 70356858, 24471128, 13259879556) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem groupStats_277_85_42 : statsWU 277 85 42 = (445566, 70880942, 24578026, 13405050824) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem groupStats_278_85_42 : statsWU 278 85 42 = (447458, 71406918, 24684924, 13551272152) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem groupStats_279_85_42 : statsWU 279 85 42 = (449350, 71934786, 24791822, 13698547324) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem groupStats_280_85_42 : statsWU 280 85 42 = (451242, 72464546, 24898720, 13846880124) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem groupStats_282_85_42 : statsWU 282 85 42 = (455026, 73529742, 25112516, 14146733744) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem groupStats_283_85_42 : statsWU 283 85 42 = (456918, 74065178, 25219414, 14298262132) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem groupStats_284_85_42 : statsWU 284 85 42 = (458810, 74602506, 25326312, 14450863284) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem groupStats_285_85_42 : statsWU 285 85 42 = (460702, 75141726, 25433210, 14604540984) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem groupStats_286_85_42 : statsWU 286 85 42 = (462594, 75682838, 25540108, 14759299016) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)

def baseRank_85_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData464
def tailRank_85_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData181
theorem rank_eq_85_43 : buildWUTables 85 43 = (baseRank_85_43, tailRank_85_43) := by decide +kernel
private theorem baseStats_85_43 : tailBase 85 43 = (80410, 4787706, 3946712, 308730884) := by decide +kernel
private theorem plateStats_85_43 : tailPlate 85 43 = (1892, 106898) := by decide +kernel
theorem groupStats_275_85_43 : statsWU 275 85 43 = (441782, 69834666, 24364230, 13115754564) :=
  statsWU_of_cached (by decide) baseStats_85_43 plateStats_85_43 (by decide +kernel)
theorem groupStats_276_85_43 : statsWU 276 85 43 = (443674, 70356858, 24471128, 13259879556) :=
  statsWU_of_cached (by decide) baseStats_85_43 plateStats_85_43 (by decide +kernel)
theorem groupStats_277_85_43 : statsWU 277 85 43 = (445566, 70880942, 24578026, 13405050824) :=
  statsWU_of_cached (by decide) baseStats_85_43 plateStats_85_43 (by decide +kernel)
theorem groupStats_278_85_43 : statsWU 278 85 43 = (447458, 71406918, 24684924, 13551272152) :=
  statsWU_of_cached (by decide) baseStats_85_43 plateStats_85_43 (by decide +kernel)
theorem groupStats_279_85_43 : statsWU 279 85 43 = (449350, 71934786, 24791822, 13698547324) :=
  statsWU_of_cached (by decide) baseStats_85_43 plateStats_85_43 (by decide +kernel)
theorem groupStats_280_85_43 : statsWU 280 85 43 = (451242, 72464546, 24898720, 13846880124) :=
  statsWU_of_cached (by decide) baseStats_85_43 plateStats_85_43 (by decide +kernel)
theorem groupStats_282_85_43 : statsWU 282 85 43 = (455026, 73529742, 25112516, 14146733744) :=
  statsWU_of_cached (by decide) baseStats_85_43 plateStats_85_43 (by decide +kernel)
theorem groupStats_283_85_43 : statsWU 283 85 43 = (456918, 74065178, 25219414, 14298262132) :=
  statsWU_of_cached (by decide) baseStats_85_43 plateStats_85_43 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece9

section BundlePiece10

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q10 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_85_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData464
def tailRank_85_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData181
theorem rank_eq_85_44 : buildWUTables 85 44 = (baseRank_85_44, tailRank_85_44) := by decide +kernel
private theorem baseStats_85_44 : tailBase 85 44 = (80410, 4787706, 3946712, 308730884) := by decide +kernel
private theorem plateStats_85_44 : tailPlate 85 44 = (1892, 106898) := by decide +kernel
theorem groupStats_275_85_44 : statsWU 275 85 44 = (441782, 69834666, 24364230, 13115754564) :=
  statsWU_of_cached (by decide) baseStats_85_44 plateStats_85_44 (by decide +kernel)
theorem groupStats_276_85_44 : statsWU 276 85 44 = (443674, 70356858, 24471128, 13259879556) :=
  statsWU_of_cached (by decide) baseStats_85_44 plateStats_85_44 (by decide +kernel)
theorem groupStats_277_85_44 : statsWU 277 85 44 = (445566, 70880942, 24578026, 13405050824) :=
  statsWU_of_cached (by decide) baseStats_85_44 plateStats_85_44 (by decide +kernel)
theorem groupStats_278_85_44 : statsWU 278 85 44 = (447458, 71406918, 24684924, 13551272152) :=
  statsWU_of_cached (by decide) baseStats_85_44 plateStats_85_44 (by decide +kernel)
theorem groupStats_279_85_44 : statsWU 279 85 44 = (449350, 71934786, 24791822, 13698547324) :=
  statsWU_of_cached (by decide) baseStats_85_44 plateStats_85_44 (by decide +kernel)
theorem groupStats_280_85_44 : statsWU 280 85 44 = (451242, 72464546, 24898720, 13846880124) :=
  statsWU_of_cached (by decide) baseStats_85_44 plateStats_85_44 (by decide +kernel)
theorem groupStats_283_85_44 : statsWU 283 85 44 = (456918, 74065178, 25219414, 14298262132) :=
  statsWU_of_cached (by decide) baseStats_85_44 plateStats_85_44 (by decide +kernel)

def baseRank_85_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData464
def tailRank_85_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData181
theorem rank_eq_85_45 : buildWUTables 85 45 = (baseRank_85_45, tailRank_85_45) := by decide +kernel
private theorem baseStats_85_45 : tailBase 85 45 = (80410, 4787706, 3946712, 308730884) := by decide +kernel
private theorem plateStats_85_45 : tailPlate 85 45 = (1892, 106898) := by decide +kernel
theorem groupStats_275_85_45 : statsWU 275 85 45 = (441782, 69834666, 24364230, 13115754564) :=
  statsWU_of_cached (by decide) baseStats_85_45 plateStats_85_45 (by decide +kernel)
theorem groupStats_276_85_45 : statsWU 276 85 45 = (443674, 70356858, 24471128, 13259879556) :=
  statsWU_of_cached (by decide) baseStats_85_45 plateStats_85_45 (by decide +kernel)
theorem groupStats_277_85_45 : statsWU 277 85 45 = (445566, 70880942, 24578026, 13405050824) :=
  statsWU_of_cached (by decide) baseStats_85_45 plateStats_85_45 (by decide +kernel)
theorem groupStats_278_85_45 : statsWU 278 85 45 = (447458, 71406918, 24684924, 13551272152) :=
  statsWU_of_cached (by decide) baseStats_85_45 plateStats_85_45 (by decide +kernel)
theorem groupStats_279_85_45 : statsWU 279 85 45 = (449350, 71934786, 24791822, 13698547324) :=
  statsWU_of_cached (by decide) baseStats_85_45 plateStats_85_45 (by decide +kernel)
theorem groupStats_280_85_45 : statsWU 280 85 45 = (451242, 72464546, 24898720, 13846880124) :=
  statsWU_of_cached (by decide) baseStats_85_45 plateStats_85_45 (by decide +kernel)
theorem groupStats_283_85_45 : statsWU 283 85 45 = (456918, 74065178, 25219414, 14298262132) :=
  statsWU_of_cached (by decide) baseStats_85_45 plateStats_85_45 (by decide +kernel)

def baseRank_85_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData464
def tailRank_85_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData181
theorem rank_eq_85_46 : buildWUTables 85 46 = (baseRank_85_46, tailRank_85_46) := by decide +kernel
private theorem baseStats_85_46 : tailBase 85 46 = (80410, 4787706, 3946712, 308730884) := by decide +kernel
private theorem plateStats_85_46 : tailPlate 85 46 = (1892, 106898) := by decide +kernel
theorem groupStats_275_85_46 : statsWU 275 85 46 = (441782, 69834666, 24364230, 13115754564) :=
  statsWU_of_cached (by decide) baseStats_85_46 plateStats_85_46 (by decide +kernel)
theorem groupStats_276_85_46 : statsWU 276 85 46 = (443674, 70356858, 24471128, 13259879556) :=
  statsWU_of_cached (by decide) baseStats_85_46 plateStats_85_46 (by decide +kernel)
theorem groupStats_277_85_46 : statsWU 277 85 46 = (445566, 70880942, 24578026, 13405050824) :=
  statsWU_of_cached (by decide) baseStats_85_46 plateStats_85_46 (by decide +kernel)
theorem groupStats_278_85_46 : statsWU 278 85 46 = (447458, 71406918, 24684924, 13551272152) :=
  statsWU_of_cached (by decide) baseStats_85_46 plateStats_85_46 (by decide +kernel)
theorem groupStats_279_85_46 : statsWU 279 85 46 = (449350, 71934786, 24791822, 13698547324) :=
  statsWU_of_cached (by decide) baseStats_85_46 plateStats_85_46 (by decide +kernel)
theorem groupStats_280_85_46 : statsWU 280 85 46 = (451242, 72464546, 24898720, 13846880124) :=
  statsWU_of_cached (by decide) baseStats_85_46 plateStats_85_46 (by decide +kernel)
theorem groupStats_283_85_46 : statsWU 283 85 46 = (456918, 74065178, 25219414, 14298262132) :=
  statsWU_of_cached (by decide) baseStats_85_46 plateStats_85_46 (by decide +kernel)

def baseRank_85_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData464
def tailRank_85_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData181
theorem rank_eq_85_47 : buildWUTables 85 47 = (baseRank_85_47, tailRank_85_47) := by decide +kernel
private theorem baseStats_85_47 : tailBase 85 47 = (80410, 4787706, 3946712, 308730884) := by decide +kernel
private theorem plateStats_85_47 : tailPlate 85 47 = (1892, 106898) := by decide +kernel
theorem groupStats_283_85_47 : statsWU 283 85 47 = (456918, 74065178, 25219414, 14298262132) :=
  statsWU_of_cached (by decide) baseStats_85_47 plateStats_85_47 (by decide +kernel)

def baseRank_86_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData465
def tailRank_86_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData166
theorem rank_eq_86_40 : buildWUTables 86 40 = (baseRank_86_40, tailRank_86_40) := by decide +kernel
private theorem baseStats_86_40 : tailBase 86 40 = (82861, 4990930, 4102255, 325624460) := by decide +kernel
private theorem plateStats_86_40 : tailPlate 86 40 = (1927, 109921) := by decide +kernel
theorem groupStats_265_86_40 : statsWU 265 86 40 = (429721, 65864860, 23888035, 11945492270) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_266_86_40 : statsWU 266 86 40 = (431648, 66377442, 23997956, 12081839082) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_271_86_40 : statsWU 271 86 40 = (441283, 68969257, 24547561, 12779056587) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_272_86_40 : statsWU 272 86 40 = (443210, 69493401, 24657482, 12921623755) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_273_86_40 : statsWU 273 86 40 = (445137, 70019472, 24767403, 13065241138) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_274_86_40 : statsWU 274 86 40 = (447064, 70547470, 24877324, 13209912590) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_275_86_40 : statsWU 275 86 40 = (448991, 71077395, 24987245, 13355641965) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_276_86_40 : statsWU 276 86 40 = (450918, 71609247, 25097166, 13502433117) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_277_86_40 : statsWU 277 86 40 = (452845, 72143026, 25207087, 13650289900) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_279_86_40 : statsWU 279 86 40 = (456699, 73216365, 25426929, 13949215775) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_280_86_40 : statsWU 280 86 40 = (458626, 73755925, 25536850, 14100292575) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)
theorem groupStats_292_86_40 : statsWU 292 86 40 = (481750, 80380951, 26855902, 15998638085) :=
  statsWU_of_cached (by decide) baseStats_86_40 plateStats_86_40 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece10

section BundlePiece11

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q11 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_86_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData466
def tailRank_86_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData174
theorem rank_eq_86_41 : buildWUTables 86 41 = (baseRank_86_41, tailRank_86_41) := by decide +kernel
private theorem baseStats_86_41 : tailBase 86 41 = (83076, 5004685, 4120305, 326537785) := by decide +kernel
private theorem plateStats_86_41 : tailPlate 86 41 = (1932, 110341) := by decide +kernel
theorem groupStats_264_86_41 : statsWU 264 86 41 = (428904, 65524585, 23871344, 11840881045) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_265_86_41 : statsWU 265 86 41 = (430836, 66036565, 23981685, 11976555745) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_271_86_41 : statsWU 271 86 41 = (442428, 69149017, 24643731, 12812282917) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_272_86_41 : statsWU 272 86 41 = (444360, 69674521, 24754072, 12955220005) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_273_86_41 : statsWU 273 86 41 = (446292, 70201957, 24864413, 13099210033) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_274_86_41 : statsWU 274 86 41 = (448224, 70731325, 24974754, 13244256865) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_275_86_41 : statsWU 275 86 41 = (450156, 71262625, 25085095, 13390364365) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_276_86_41 : statsWU 276 86 41 = (452088, 71795857, 25195436, 13537536397) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_279_86_41 : statsWU 279 86 41 = (457884, 73407145, 25526459, 13985478325) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_280_86_41 : statsWU 280 86 41 = (459816, 73948105, 25636800, 14136947125) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_290_86_41 : statsWU 290 86 41 = (479136, 79463965, 26740210, 15711884545) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_291_86_41 : statsWU 291 86 41 = (481068, 80026177, 26850551, 15875488237) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)

def baseRank_86_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData467
def tailRank_86_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData182
theorem rank_eq_86_42 : buildWUTables 86 42 = (baseRank_86_42, tailRank_86_42) := by decide +kernel
private theorem baseStats_86_42 : tailBase 86 42 = (83205, 5012940, 4131268, 327085950) := by decide +kernel
private theorem plateStats_86_42 : tailPlate 86 42 = (1935, 110596) := by decide +kernel
theorem groupStats_264_86_42 : statsWU 264 86 42 = (429570, 65626815, 23927952, 11859308625) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_265_86_42 : statsWU 265 86 42 = (431505, 66139590, 24038548, 11995194000) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_270_86_42 : statsWU 270 86 42 = (441180, 68732490, 24591528, 12690110550) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_271_86_42 : statsWU 271 86 42 = (443115, 69256875, 24702124, 12832218885) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_272_86_42 : statsWU 272 86 42 = (445050, 69783195, 24812720, 12975377925) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_273_86_42 : statsWU 273 86 42 = (446985, 70311450, 24923316, 13119591540) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_274_86_42 : statsWU 274 86 42 = (448920, 70841640, 25033912, 13264863600) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_275_86_42 : statsWU 275 86 42 = (450855, 71373765, 25144508, 13411197975) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_276_86_42 : statsWU 276 86 42 = (452790, 71907825, 25255104, 13558598535) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_277_86_42 : statsWU 277 86 42 = (454725, 72443820, 25365700, 13707069150) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_278_86_42 : statsWU 278 86 42 = (456660, 72981750, 25476296, 13856613690) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_279_86_42 : statsWU 279 86 42 = (458595, 73521615, 25586892, 14007236025) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_290_86_42 : statsWU 290 86 42 = (479880, 79587840, 26803448, 15736323000) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem groupStats_291_86_42 : statsWU 291 86 42 = (481815, 80150925, 26914044, 15900180735) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)

def baseRank_86_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData468
def tailRank_86_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData190
theorem rank_eq_86_43 : buildWUTables 86 43 = (baseRank_86_43, tailRank_86_43) := by decide +kernel
private theorem baseStats_86_43 : tailBase 86 43 = (83248, 5015692, 4134966, 327268700) := by decide +kernel
private theorem plateStats_86_43 : tailPlate 86 43 = (1936, 110682) := by decide +kernel
theorem groupStats_270_86_43 : statsWU 270 86 43 = (441408, 68768172, 24611136, 12696682460) :=
  statsWU_of_cached (by decide) baseStats_86_43 plateStats_86_43 (by decide +kernel)
theorem groupStats_271_86_43 : statsWU 271 86 43 = (443344, 69292828, 24721818, 12838864236) :=
  statsWU_of_cached (by decide) baseStats_86_43 plateStats_86_43 (by decide +kernel)
theorem groupStats_272_86_43 : statsWU 272 86 43 = (445280, 69819420, 24832500, 12982097260) :=
  statsWU_of_cached (by decide) baseStats_86_43 plateStats_86_43 (by decide +kernel)
theorem groupStats_273_86_43 : statsWU 273 86 43 = (447216, 70347948, 24943182, 13126385404) :=
  statsWU_of_cached (by decide) baseStats_86_43 plateStats_86_43 (by decide +kernel)
theorem groupStats_274_86_43 : statsWU 274 86 43 = (449152, 70878412, 25053864, 13271732540) :=
  statsWU_of_cached (by decide) baseStats_86_43 plateStats_86_43 (by decide +kernel)
theorem groupStats_275_86_43 : statsWU 275 86 43 = (451088, 71410812, 25164546, 13418142540) :=
  statsWU_of_cached (by decide) baseStats_86_43 plateStats_86_43 (by decide +kernel)
theorem groupStats_276_86_43 : statsWU 276 86 43 = (453024, 71945148, 25275228, 13565619276) :=
  statsWU_of_cached (by decide) baseStats_86_43 plateStats_86_43 (by decide +kernel)
theorem groupStats_277_86_43 : statsWU 277 86 43 = (454960, 72481420, 25385910, 13714166620) :=
  statsWU_of_cached (by decide) baseStats_86_43 plateStats_86_43 (by decide +kernel)
theorem groupStats_278_86_43 : statsWU 278 86 43 = (456896, 73019628, 25496592, 13863788444) :=
  statsWU_of_cached (by decide) baseStats_86_43 plateStats_86_43 (by decide +kernel)

def baseRank_86_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData468
def tailRank_86_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData190
theorem rank_eq_86_44 : buildWUTables 86 44 = (baseRank_86_44, tailRank_86_44) := by decide +kernel
private theorem baseStats_86_44 : tailBase 86 44 = (83248, 5015692, 4134966, 327268700) := by decide +kernel
private theorem plateStats_86_44 : tailPlate 86 44 = (1936, 110682) := by decide +kernel
theorem groupStats_270_86_44 : statsWU 270 86 44 = (441408, 68768172, 24611136, 12696682460) :=
  statsWU_of_cached (by decide) baseStats_86_44 plateStats_86_44 (by decide +kernel)
theorem groupStats_271_86_44 : statsWU 271 86 44 = (443344, 69292828, 24721818, 12838864236) :=
  statsWU_of_cached (by decide) baseStats_86_44 plateStats_86_44 (by decide +kernel)
theorem groupStats_272_86_44 : statsWU 272 86 44 = (445280, 69819420, 24832500, 12982097260) :=
  statsWU_of_cached (by decide) baseStats_86_44 plateStats_86_44 (by decide +kernel)
theorem groupStats_273_86_44 : statsWU 273 86 44 = (447216, 70347948, 24943182, 13126385404) :=
  statsWU_of_cached (by decide) baseStats_86_44 plateStats_86_44 (by decide +kernel)
theorem groupStats_274_86_44 : statsWU 274 86 44 = (449152, 70878412, 25053864, 13271732540) :=
  statsWU_of_cached (by decide) baseStats_86_44 plateStats_86_44 (by decide +kernel)
theorem groupStats_275_86_44 : statsWU 275 86 44 = (451088, 71410812, 25164546, 13418142540) :=
  statsWU_of_cached (by decide) baseStats_86_44 plateStats_86_44 (by decide +kernel)
theorem groupStats_276_86_44 : statsWU 276 86 44 = (453024, 71945148, 25275228, 13565619276) :=
  statsWU_of_cached (by decide) baseStats_86_44 plateStats_86_44 (by decide +kernel)
theorem groupStats_277_86_44 : statsWU 277 86 44 = (454960, 72481420, 25385910, 13714166620) :=
  statsWU_of_cached (by decide) baseStats_86_44 plateStats_86_44 (by decide +kernel)
theorem groupStats_278_86_44 : statsWU 278 86 44 = (456896, 73019628, 25496592, 13863788444) :=
  statsWU_of_cached (by decide) baseStats_86_44 plateStats_86_44 (by decide +kernel)

def baseRank_86_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData468
def tailRank_86_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData190
theorem rank_eq_86_45 : buildWUTables 86 45 = (baseRank_86_45, tailRank_86_45) := by decide +kernel
private theorem baseStats_86_45 : tailBase 86 45 = (83248, 5015692, 4134966, 327268700) := by decide +kernel
private theorem plateStats_86_45 : tailPlate 86 45 = (1936, 110682) := by decide +kernel
theorem groupStats_270_86_45 : statsWU 270 86 45 = (441408, 68768172, 24611136, 12696682460) :=
  statsWU_of_cached (by decide) baseStats_86_45 plateStats_86_45 (by decide +kernel)
theorem groupStats_271_86_45 : statsWU 271 86 45 = (443344, 69292828, 24721818, 12838864236) :=
  statsWU_of_cached (by decide) baseStats_86_45 plateStats_86_45 (by decide +kernel)
theorem groupStats_272_86_45 : statsWU 272 86 45 = (445280, 69819420, 24832500, 12982097260) :=
  statsWU_of_cached (by decide) baseStats_86_45 plateStats_86_45 (by decide +kernel)
theorem groupStats_273_86_45 : statsWU 273 86 45 = (447216, 70347948, 24943182, 13126385404) :=
  statsWU_of_cached (by decide) baseStats_86_45 plateStats_86_45 (by decide +kernel)
theorem groupStats_274_86_45 : statsWU 274 86 45 = (449152, 70878412, 25053864, 13271732540) :=
  statsWU_of_cached (by decide) baseStats_86_45 plateStats_86_45 (by decide +kernel)
theorem groupStats_275_86_45 : statsWU 275 86 45 = (451088, 71410812, 25164546, 13418142540) :=
  statsWU_of_cached (by decide) baseStats_86_45 plateStats_86_45 (by decide +kernel)
theorem groupStats_276_86_45 : statsWU 276 86 45 = (453024, 71945148, 25275228, 13565619276) :=
  statsWU_of_cached (by decide) baseStats_86_45 plateStats_86_45 (by decide +kernel)
theorem groupStats_277_86_45 : statsWU 277 86 45 = (454960, 72481420, 25385910, 13714166620) :=
  statsWU_of_cached (by decide) baseStats_86_45 plateStats_86_45 (by decide +kernel)
theorem groupStats_278_86_45 : statsWU 278 86 45 = (456896, 73019628, 25496592, 13863788444) :=
  statsWU_of_cached (by decide) baseStats_86_45 plateStats_86_45 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece11

section BundlePiece12

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q12 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_86_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData468
def tailRank_86_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData190
theorem rank_eq_86_46 : buildWUTables 86 46 = (baseRank_86_46, tailRank_86_46) := by decide +kernel
private theorem baseStats_86_46 : tailBase 86 46 = (83248, 5015692, 4134966, 327268700) := by decide +kernel
private theorem plateStats_86_46 : tailPlate 86 46 = (1936, 110682) := by decide +kernel
theorem groupStats_270_86_46 : statsWU 270 86 46 = (441408, 68768172, 24611136, 12696682460) :=
  statsWU_of_cached (by decide) baseStats_86_46 plateStats_86_46 (by decide +kernel)
theorem groupStats_271_86_46 : statsWU 271 86 46 = (443344, 69292828, 24721818, 12838864236) :=
  statsWU_of_cached (by decide) baseStats_86_46 plateStats_86_46 (by decide +kernel)
theorem groupStats_272_86_46 : statsWU 272 86 46 = (445280, 69819420, 24832500, 12982097260) :=
  statsWU_of_cached (by decide) baseStats_86_46 plateStats_86_46 (by decide +kernel)
theorem groupStats_273_86_46 : statsWU 273 86 46 = (447216, 70347948, 24943182, 13126385404) :=
  statsWU_of_cached (by decide) baseStats_86_46 plateStats_86_46 (by decide +kernel)
theorem groupStats_274_86_46 : statsWU 274 86 46 = (449152, 70878412, 25053864, 13271732540) :=
  statsWU_of_cached (by decide) baseStats_86_46 plateStats_86_46 (by decide +kernel)
theorem groupStats_275_86_46 : statsWU 275 86 46 = (451088, 71410812, 25164546, 13418142540) :=
  statsWU_of_cached (by decide) baseStats_86_46 plateStats_86_46 (by decide +kernel)
theorem groupStats_276_86_46 : statsWU 276 86 46 = (453024, 71945148, 25275228, 13565619276) :=
  statsWU_of_cached (by decide) baseStats_86_46 plateStats_86_46 (by decide +kernel)
theorem groupStats_277_86_46 : statsWU 277 86 46 = (454960, 72481420, 25385910, 13714166620) :=
  statsWU_of_cached (by decide) baseStats_86_46 plateStats_86_46 (by decide +kernel)
theorem groupStats_278_86_46 : statsWU 278 86 46 = (456896, 73019628, 25496592, 13863788444) :=
  statsWU_of_cached (by decide) baseStats_86_46 plateStats_86_46 (by decide +kernel)

def baseRank_86_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData468
def tailRank_86_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData190
theorem rank_eq_86_47 : buildWUTables 86 47 = (baseRank_86_47, tailRank_86_47) := by decide +kernel
private theorem baseStats_86_47 : tailBase 86 47 = (83248, 5015692, 4134966, 327268700) := by decide +kernel
private theorem plateStats_86_47 : tailPlate 86 47 = (1936, 110682) := by decide +kernel
theorem groupStats_275_86_47 : statsWU 275 86 47 = (451088, 71410812, 25164546, 13418142540) :=
  statsWU_of_cached (by decide) baseStats_86_47 plateStats_86_47 (by decide +kernel)
theorem groupStats_276_86_47 : statsWU 276 86 47 = (453024, 71945148, 25275228, 13565619276) :=
  statsWU_of_cached (by decide) baseStats_86_47 plateStats_86_47 (by decide +kernel)
theorem groupStats_277_86_47 : statsWU 277 86 47 = (454960, 72481420, 25385910, 13714166620) :=
  statsWU_of_cached (by decide) baseStats_86_47 plateStats_86_47 (by decide +kernel)
theorem groupStats_278_86_47 : statsWU 278 86 47 = (456896, 73019628, 25496592, 13863788444) :=
  statsWU_of_cached (by decide) baseStats_86_47 plateStats_86_47 (by decide +kernel)

def baseRank_87_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData469
def tailRank_87_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData167
theorem rank_eq_87_40 : buildWUTables 87 40 = (baseRank_87_40, tailRank_87_40) := by decide +kernel
private theorem baseStats_87_40 : tailBase 87 40 = (85608, 5216512, 4283516, 344320952) := by decide +kernel
private theorem plateStats_87_40 : tailPlate 87 40 = (1968, 113488) := by decide +kernel
theorem groupStats_260_87_40 : statsWU 260 87 40 = (428040, 64628464, 24030428, 11516222024) :=
  statsWU_of_cached (by decide) baseStats_87_40 plateStats_87_40 (by decide +kernel)
theorem groupStats_261_87_40 : statsWU 261 87 40 = (430008, 65142112, 24143916, 11650284152) :=
  statsWU_of_cached (by decide) baseStats_87_40 plateStats_87_40 (by decide +kernel)
theorem groupStats_262_87_40 : statsWU 262 87 40 = (431976, 65657728, 24257404, 11785375544) :=
  statsWU_of_cached (by decide) baseStats_87_40 plateStats_87_40 (by decide +kernel)

def baseRank_87_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData470
def tailRank_87_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData175
theorem rank_eq_87_41 : buildWUTables 87 41 = (baseRank_87_41, tailRank_87_41) := by decide +kernel
private theorem baseStats_87_41 : tailBase 87 41 = (85869, 5233403, 4305553, 345455593) := by decide +kernel
private theorem plateStats_87_41 : tailPlate 87 41 = (1974, 113995) := by decide +kernel
theorem groupStats_260_87_41 : statsWU 260 87 41 = (429345, 64826489, 24140683, 11551417339) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_261_87_41 : statsWU 261 87 41 = (431319, 65341703, 24254678, 11685888193) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_266_87_41 : statsWU 266 87 41 = (441189, 67947383, 24824653, 12373807453) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_267_87_41 : statsWU 267 87 41 = (443163, 68474441, 24938648, 12514531939) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_268_87_41 : statsWU 268 87 41 = (445137, 69003473, 25052643, 12656312515) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_269_87_41 : statsWU 269 87 41 = (447111, 69534479, 25166638, 12799153129) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_270_87_41 : statsWU 270 87 41 = (449085, 70067459, 25280633, 12943057729) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_271_87_41 : statsWU 271 87 41 = (451059, 70602413, 25394628, 13088030263) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_273_87_41 : statsWU 273 87 41 = (455007, 71678243, 25622618, 13381194925) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)
theorem groupStats_274_87_41 : statsWU 274 87 41 = (456981, 72219119, 25736613, 13529394949) :=
  statsWU_of_cached (by decide) baseStats_87_41 plateStats_87_41 (by decide +kernel)

def baseRank_87_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData471
def tailRank_87_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData183
theorem rank_eq_87_42 : buildWUTables 87 42 = (baseRank_87_42, tailRank_87_42) := by decide +kernel
private theorem baseStats_87_42 : tailBase 87 42 = (86043, 5244667, 4320425, 346212307) := by decide +kernel
private theorem plateStats_87_42 : tailPlate 87 42 = (1978, 114337) := by decide +kernel
theorem groupStats_259_87_42 : statsWU 259 87 42 = (428237, 64444229, 24100726, 11441168369) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_260_87_42 : statsWU 260 87 42 = (430215, 64958509, 24215063, 11574881169) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_266_87_42 : statsWU 266 87 42 = (442083, 68085727, 24901085, 12398937727) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_267_87_42 : statsWU 267 87 42 = (444061, 68613853, 25015422, 12539947369) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_268_87_42 : statsWU 268 87 42 = (446039, 69143957, 25129759, 12682015241) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_269_87_42 : statsWU 269 87 42 = (448017, 69676039, 25244096, 12825145299) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_270_87_42 : statsWU 270 87 42 = (449995, 70210099, 25358433, 12969341499) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_271_87_42 : statsWU 271 87 42 = (451973, 70746137, 25472770, 13114607797) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_273_87_42 : statsWU 273 87 42 = (455929, 71824147, 25701444, 13408366511) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_274_87_42 : statsWU 274 87 42 = (457907, 72366119, 25815781, 13556866839) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece12

section BundlePiece13

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q13 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_87_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData472
def tailRank_87_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData191
theorem rank_eq_87_43 : buildWUTables 87 43 = (baseRank_87_43, tailRank_87_43) := by decide +kernel
private theorem baseStats_87_43 : tailBase 87 43 = (86130, 5250300, 4327950, 346590750) := by decide +kernel
private theorem plateStats_87_43 : tailPlate 87 43 = (1980, 114510) := by decide +kernel
theorem groupStats_266_87_43 : statsWU 266 87 43 = (442530, 68154900, 24939750, 12411502950) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_267_87_43 : statsWU 267 87 43 = (444510, 68683560, 25054260, 12552655170) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_268_87_43 : statsWU 268 87 43 = (446490, 69214200, 25168770, 12694866690) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_269_87_43 : statsWU 269 87 43 = (448470, 69746820, 25283280, 12838141470) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_270_87_43 : statsWU 270 87 43 = (450450, 70281420, 25397790, 12982483470) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
theorem groupStats_273_87_43 : statsWU 273 87 43 = (456390, 71897100, 25741320, 13421952390) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)

def baseRank_87_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData472
def tailRank_87_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData191
theorem rank_eq_87_44 : buildWUTables 87 44 = (baseRank_87_44, tailRank_87_44) := by decide +kernel
private theorem baseStats_87_44 : tailBase 87 44 = (86130, 5250300, 4327950, 346590750) := by decide +kernel
private theorem plateStats_87_44 : tailPlate 87 44 = (1980, 114510) := by decide +kernel
theorem groupStats_266_87_44 : statsWU 266 87 44 = (442530, 68154900, 24939750, 12411502950) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_267_87_44 : statsWU 267 87 44 = (444510, 68683560, 25054260, 12552655170) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_268_87_44 : statsWU 268 87 44 = (446490, 69214200, 25168770, 12694866690) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_269_87_44 : statsWU 269 87 44 = (448470, 69746820, 25283280, 12838141470) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_270_87_44 : statsWU 270 87 44 = (450450, 70281420, 25397790, 12982483470) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_273_87_44 : statsWU 273 87 44 = (456390, 71897100, 25741320, 13421952390) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)

def baseRank_87_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData472
def tailRank_87_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData191
theorem rank_eq_87_45 : buildWUTables 87 45 = (baseRank_87_45, tailRank_87_45) := by decide +kernel
private theorem baseStats_87_45 : tailBase 87 45 = (86130, 5250300, 4327950, 346590750) := by decide +kernel
private theorem plateStats_87_45 : tailPlate 87 45 = (1980, 114510) := by decide +kernel
theorem groupStats_266_87_45 : statsWU 266 87 45 = (442530, 68154900, 24939750, 12411502950) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_267_87_45 : statsWU 267 87 45 = (444510, 68683560, 25054260, 12552655170) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_268_87_45 : statsWU 268 87 45 = (446490, 69214200, 25168770, 12694866690) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_269_87_45 : statsWU 269 87 45 = (448470, 69746820, 25283280, 12838141470) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_270_87_45 : statsWU 270 87 45 = (450450, 70281420, 25397790, 12982483470) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)
theorem groupStats_273_87_45 : statsWU 273 87 45 = (456390, 71897100, 25741320, 13421952390) :=
  statsWU_of_cached (by decide) baseStats_87_45 plateStats_87_45 (by decide +kernel)

def baseRank_87_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData472
def tailRank_87_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData191
theorem rank_eq_87_46 : buildWUTables 87 46 = (baseRank_87_46, tailRank_87_46) := by decide +kernel
private theorem baseStats_87_46 : tailBase 87 46 = (86130, 5250300, 4327950, 346590750) := by decide +kernel
private theorem plateStats_87_46 : tailPlate 87 46 = (1980, 114510) := by decide +kernel
theorem groupStats_266_87_46 : statsWU 266 87 46 = (442530, 68154900, 24939750, 12411502950) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_267_87_46 : statsWU 267 87 46 = (444510, 68683560, 25054260, 12552655170) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_268_87_46 : statsWU 268 87 46 = (446490, 69214200, 25168770, 12694866690) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_269_87_46 : statsWU 269 87 46 = (448470, 69746820, 25283280, 12838141470) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_270_87_46 : statsWU 270 87 46 = (450450, 70281420, 25397790, 12982483470) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)
theorem groupStats_273_87_46 : statsWU 273 87 46 = (456390, 71897100, 25741320, 13421952390) :=
  statsWU_of_cached (by decide) baseStats_87_46 plateStats_87_46 (by decide +kernel)

def baseRank_87_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData472
def tailRank_87_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData191
theorem rank_eq_87_47 : buildWUTables 87 47 = (baseRank_87_47, tailRank_87_47) := by decide +kernel
private theorem baseStats_87_47 : tailBase 87 47 = (86130, 5250300, 4327950, 346590750) := by decide +kernel
private theorem plateStats_87_47 : tailPlate 87 47 = (1980, 114510) := by decide +kernel
theorem groupStats_273_87_47 : statsWU 273 87 47 = (456390, 71897100, 25741320, 13421952390) :=
  statsWU_of_cached (by decide) baseStats_87_47 plateStats_87_47 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece13

section BundlePiece14

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q14 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_88_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData473
def tailRank_88_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData168
theorem rank_eq_88_40 : buildWUTables 88 40 = (baseRank_88_40, tailRank_88_40) := by decide +kernel
private theorem baseStats_88_40 : tailBase 88 40 = (88396, 5448408, 4469164, 363781684) := by decide +kernel
private theorem plateStats_88_40 : tailPlate 88 40 = (2009, 117096) := by decide +kernel
theorem groupStats_239_88_40 : statsWU 239 88 40 = (393764, 55376076, 22267756, 9114865144) :=
  statsWU_of_cached (by decide) baseStats_88_40 plateStats_88_40 (by decide +kernel)

def baseRank_88_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData474
def tailRank_88_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData176
theorem rank_eq_88_41 : buildWUTables 88 41 = (baseRank_88_41, tailRank_88_41) := by decide +kernel
private theorem baseStats_88_41 : tailBase 88 41 = (88704, 5468568, 4495316, 365151528) := by decide +kernel
private theorem plateStats_88_41 : tailPlate 88 41 = (2016, 117691) := by decide +kernel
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
theorem groupStats_267_88_41 : statsWU 267 88 41 = (451584, 69879768, 25679696, 12777885288) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_291_88_41 : statsWU 291 88 41 = (499968, 83403096, 28504280, 16559973864) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_292_88_41 : statsWU 292 88 41 = (501984, 83991768, 28621971, 16731866088) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_293_88_41 : statsWU 293 88 41 = (504000, 84582456, 28739662, 16904937672) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_318_88_41 : statsWU 318 88 41 = (554400, 100004856, 31681937, 21626812872) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)
theorem groupStats_319_88_41 : statsWU 319 88 41 = (556416, 100647960, 31799628, 21831963048) :=
  statsWU_of_cached (by decide) baseStats_88_41 plateStats_88_41 (by decide +kernel)

def baseRank_88_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData475
def tailRank_88_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData184
theorem rank_eq_88_42 : buildWUTables 88 42 = (baseRank_88_42, tailRank_88_42) := by decide +kernel
private theorem baseStats_88_42 : tailBase 88 42 = (88924, 5482973, 4514226, 366130423) := by decide +kernel
private theorem plateStats_88_42 : tailPlate 88 42 = (2021, 118121) := by decide +kernel
theorem groupStats_262_88_42 : statsWU 262 88 42 = (442599, 67376098, 25185401, 12100005898) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_263_88_42 : statsWU 263 88 42 = (444620, 67907621, 25303522, 12239796447) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_264_88_42 : statsWU 264 88 42 = (446641, 68441165, 25421643, 12380652063) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_265_88_42 : statsWU 265 88 42 = (448662, 68976730, 25539764, 12522576788) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_266_88_42 : statsWU 266 88 42 = (450683, 69514316, 25657885, 12665574664) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_269_88_42 : statsWU 269 88 42 = (456746, 71139200, 26012248, 13101047618) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_290_88_42 : statsWU 290 88 42 = (499187, 83022680, 28492789, 16429978188) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_291_88_42 : statsWU 291 88 42 = (501208, 83610791, 28610910, 16601118489) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_292_88_42 : statsWU 292 88 42 = (503229, 84200923, 28729031, 16773437033) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_317_88_42 : statsWU 317 88 42 = (553754, 99611048, 31682056, 21476152458) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_318_88_42 : statsWU 318 88 42 = (555775, 100253726, 31800177, 21680524062) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_319_88_42 : statsWU 319 88 42 = (557796, 100898425, 31918298, 21886183043) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)
theorem groupStats_320_88_42 : statsWU 320 88 42 = (559817, 101545145, 32036419, 22093133443) :=
  statsWU_of_cached (by decide) baseStats_88_42 plateStats_88_42 (by decide +kernel)

def baseRank_88_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData476
def tailRank_88_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData192
theorem rank_eq_88_43 : buildWUTables 88 43 = (baseRank_88_43, tailRank_88_43) := by decide +kernel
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
theorem groupStats_266_88_43 : statsWU 266 88 43 = (451352, 69618010, 25716086, 12684419638) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_268_88_43 : statsWU 268 88 43 = (455400, 70700850, 25952850, 12974080350) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_269_88_43 : statsWU 269 88 43 = (457424, 71245306, 26071232, 13120539014) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_284_88_43 : statsWU 284 88 43 = (487784, 79655026, 27846962, 15450598174) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_289_88_43 : statsWU 289 88 43 = (497904, 82559466, 28438872, 16284192694) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_290_88_43 : statsWU 290 88 43 = (499928, 83146426, 28557254, 16454411094) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_291_88_43 : statsWU 291 88 43 = (501952, 83735410, 28675636, 16625805438) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_292_88_43 : statsWU 292 88 43 = (503976, 84326418, 28794018, 16798379774) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_317_88_43 : statsWU 317 88 43 = (554576, 99759418, 31753568, 21508075974) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_318_88_43 : statsWU 318 88 43 = (556600, 100403050, 31871950, 21712750950) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_319_88_43 : statsWU 319 88 43 = (558624, 101048706, 31990332, 21918715214) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
theorem groupStats_320_88_43 : statsWU 320 88 43 = (560648, 101696386, 32108714, 22125972814) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)

def baseRank_88_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData477
def tailRank_88_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData198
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
theorem groupStats_265_88_44 : statsWU 265 88 44 = (449550, 69113925, 25617240, 12547420425) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_268_88_44 : statsWU 268 88 44 = (455625, 70735950, 25972650, 12980505150) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_269_88_44 : statsWU 269 88 44 = (457650, 71280675, 26091120, 13127036175) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_289_88_44 : statsWU 289 88 44 = (498150, 82600425, 28460520, 16292252925) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_290_88_44 : statsWU 290 88 44 = (500175, 83187675, 28578990, 16462555425) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_291_88_44 : statsWU 291 88 44 = (502200, 83776950, 28697460, 16634034450) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_317_88_44 : statsWU 317 88 44 = (554850, 99808875, 31777680, 21518717175) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_318_88_44 : statsWU 318 88 44 = (556875, 100452825, 31896150, 21723493275) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_319_88_44 : statsWU 319 88 44 = (558900, 101098800, 32014620, 21929559300) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)
theorem groupStats_320_88_44 : statsWU 320 88 44 = (560925, 101746800, 32133090, 22136919300) :=
  statsWU_of_cached (by decide) baseStats_88_44 plateStats_88_44 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece14

section BundlePiece15

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q15 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_88_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData477
def tailRank_88_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData198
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
theorem groupStats_265_88_45 : statsWU 265 88 45 = (449550, 69113925, 25617240, 12547420425) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_268_88_45 : statsWU 268 88 45 = (455625, 70735950, 25972650, 12980505150) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_269_88_45 : statsWU 269 88 45 = (457650, 71280675, 26091120, 13127036175) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_289_88_45 : statsWU 289 88 45 = (498150, 82600425, 28460520, 16292252925) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_290_88_45 : statsWU 290 88 45 = (500175, 83187675, 28578990, 16462555425) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_291_88_45 : statsWU 291 88 45 = (502200, 83776950, 28697460, 16634034450) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_317_88_45 : statsWU 317 88 45 = (554850, 99808875, 31777680, 21518717175) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_318_88_45 : statsWU 318 88 45 = (556875, 100452825, 31896150, 21723493275) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_319_88_45 : statsWU 319 88 45 = (558900, 101098800, 32014620, 21929559300) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_320_88_45 : statsWU 320 88 45 = (560925, 101746800, 32133090, 22136919300) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)

def baseRank_88_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData477
def tailRank_88_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData198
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
theorem groupStats_265_88_46 : statsWU 265 88 46 = (449550, 69113925, 25617240, 12547420425) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_268_88_46 : statsWU 268 88 46 = (455625, 70735950, 25972650, 12980505150) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_269_88_46 : statsWU 269 88 46 = (457650, 71280675, 26091120, 13127036175) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_289_88_46 : statsWU 289 88 46 = (498150, 82600425, 28460520, 16292252925) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_290_88_46 : statsWU 290 88 46 = (500175, 83187675, 28578990, 16462555425) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_291_88_46 : statsWU 291 88 46 = (502200, 83776950, 28697460, 16634034450) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_317_88_46 : statsWU 317 88 46 = (554850, 99808875, 31777680, 21518717175) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_318_88_46 : statsWU 318 88 46 = (556875, 100452825, 31896150, 21723493275) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_319_88_46 : statsWU 319 88 46 = (558900, 101098800, 32014620, 21929559300) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)
theorem groupStats_320_88_46 : statsWU 320 88 46 = (560925, 101746800, 32133090, 22136919300) :=
  statsWU_of_cached (by decide) baseStats_88_46 plateStats_88_46 (by decide +kernel)

def baseRank_88_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData477
def tailRank_88_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData198
theorem rank_eq_88_47 : buildWUTables 88 47 = (baseRank_88_47, tailRank_88_47) := by decide +kernel
private theorem baseStats_88_47 : tailBase 88 47 = (89100, 5494500, 4529580, 366913800) := by decide +kernel
private theorem plateStats_88_47 : tailPlate 88 47 = (2025, 118470) := by decide +kernel
theorem groupStats_268_88_47 : statsWU 268 88 47 = (455625, 70735950, 25972650, 12980505150) :=
  statsWU_of_cached (by decide) baseStats_88_47 plateStats_88_47 (by decide +kernel)
theorem groupStats_269_88_47 : statsWU 269 88 47 = (457650, 71280675, 26091120, 13127036175) :=
  statsWU_of_cached (by decide) baseStats_88_47 plateStats_88_47 (by decide +kernel)

def baseRank_89_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData478
def tailRank_89_40 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData169
theorem rank_eq_89_40 : buildWUTables 89 40 = (baseRank_89_40, tailRank_89_40) := by decide +kernel
private theorem baseStats_89_40 : tailBase 89 40 = (91225, 5686700, 4659240, 384026500) := by decide +kernel
private theorem plateStats_89_40 : tailPlate 89 40 = (2050, 120745) := by decide +kernel
theorem groupStats_306_89_40 : statsWU 306 89 40 = (538125, 93949450, 30981650, 19585755350) :=
  statsWU_of_cached (by decide) baseStats_89_40 plateStats_89_40 (by decide +kernel)
theorem groupStats_315_89_40 : statsWU 315 89 40 = (556575, 99687400, 32068355, 21370380800) :=
  statsWU_of_cached (by decide) baseStats_89_40 plateStats_89_40 (by decide +kernel)
theorem groupStats_316_89_40 : statsWU 316 89 40 = (558625, 100335200, 32189100, 21575085600) :=
  statsWU_of_cached (by decide) baseStats_89_40 plateStats_89_40 (by decide +kernel)
theorem groupStats_317_89_40 : statsWU 317 89 40 = (560675, 100985050, 32309845, 21781088050) :=
  statsWU_of_cached (by decide) baseStats_89_40 plateStats_89_40 (by decide +kernel)
theorem groupStats_318_89_40 : statsWU 318 89 40 = (562725, 101636950, 32430590, 21988392250) :=
  statsWU_of_cached (by decide) baseStats_89_40 plateStats_89_40 (by decide +kernel)
theorem groupStats_320_89_40 : statsWU 320 89 40 = (566825, 102946900, 32672080, 22406922300) :=
  statsWU_of_cached (by decide) baseStats_89_40 plateStats_89_40 (by decide +kernel)

def baseRank_89_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData479
def tailRank_89_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData177
theorem rank_eq_89_41 : buildWUTables 89 41 = (baseRank_89_41, tailRank_89_41) := by decide +kernel
private theorem baseStats_89_41 : tailBase 89 41 = (91581, 5710264, 4689636, 385645876) := by decide +kernel
private theorem plateStats_89_41 : tailPlate 89 41 = (2058, 121429) := by decide +kernel
theorem groupStats_235_89_41 : statsWU 235 89 41 = (394107, 54719476, 22539699, 8869886704) :=
  statsWU_of_cached (by decide) baseStats_89_41 plateStats_89_41 (by decide +kernel)
theorem groupStats_236_89_41 : statsWU 236 89 41 = (396165, 55205164, 22661128, 8984509072) :=
  statsWU_of_cached (by decide) baseStats_89_41 plateStats_89_41 (by decide +kernel)
theorem groupStats_237_89_41 : statsWU 237 89 41 = (398223, 55692910, 22782557, 9100104874) :=
  statsWU_of_cached (by decide) baseStats_89_41 plateStats_89_41 (by decide +kernel)
theorem groupStats_315_89_41 : statsWU 315 89 41 = (558747, 100077796, 32254019, 21453898144) :=
  statsWU_of_cached (by decide) baseStats_89_41 plateStats_89_41 (by decide +kernel)
theorem groupStats_316_89_41 : statsWU 316 89 41 = (560805, 100728124, 32375448, 21659401792) :=
  statsWU_of_cached (by decide) baseStats_89_41 plateStats_89_41 (by decide +kernel)
theorem groupStats_317_89_41 : statsWU 317 89 41 = (562863, 101380510, 32496877, 21866208154) :=
  statsWU_of_cached (by decide) baseStats_89_41 plateStats_89_41 (by decide +kernel)
theorem groupStats_318_89_41 : statsWU 318 89 41 = (564921, 102034954, 32618306, 22074321346) :=
  statsWU_of_cached (by decide) baseStats_89_41 plateStats_89_41 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece15

section BundlePiece16

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q16 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_89_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData480
def tailRank_89_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData185
theorem rank_eq_89_42 : buildWUTables 89 42 = (baseRank_89_42, tailRank_89_42) := by decide +kernel
private theorem baseStats_89_42 : tailBase 89 42 = (91848, 5727944, 4712714, 386861024) := by decide +kernel
private theorem plateStats_89_42 : tailPlate 89 42 = (2064, 121948) := by decide +kernel
theorem groupStats_260_89_42 : statsWU 260 89 42 = (446856, 67676840, 25687770, 12072126848) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)
theorem groupStats_261_89_42 : statsWU 261 89 42 = (448920, 68215544, 25809718, 12212728592) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)
theorem groupStats_264_89_42 : statsWU 264 89 42 = (455112, 69844040, 26175562, 12641027168) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)
theorem groupStats_265_89_42 : statsWU 265 89 42 = (457176, 70391000, 26297510, 12785971568) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)
theorem groupStats_285_89_42 : statsWU 285 89 42 = (498456, 81763640, 28736470, 15920506448) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)
theorem groupStats_286_89_42 : statsWU 286 89 42 = (500520, 82353944, 28858418, 16089333392) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)
theorem groupStats_287_89_42 : statsWU 287 89 42 = (502584, 82946312, 28980366, 16259343008) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)
theorem groupStats_288_89_42 : statsWU 288 89 42 = (504648, 83540744, 29102314, 16430539424) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)
theorem groupStats_291_89_42 : statsWU 291 89 42 = (510840, 85336424, 29468158, 16951290752) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)
theorem groupStats_314_89_42 : statsWU 314 89 42 = (558312, 99720440, 32272962, 21311736368) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)
theorem groupStats_315_89_42 : statsWU 315 89 42 = (560376, 100370600, 32394910, 21516536768) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)
theorem groupStats_316_89_42 : statsWU 316 89 42 = (562440, 101022824, 32516858, 21722639552) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)
theorem groupStats_317_89_42 : statsWU 317 89 42 = (564504, 101677112, 32638806, 21930048848) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)
theorem groupStats_318_89_42 : statsWU 318 89 42 = (566568, 102333464, 32760754, 22138768784) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)

def baseRank_89_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData481
def tailRank_89_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData193
theorem rank_eq_89_43 : buildWUTables 89 43 = (baseRank_89_43, tailRank_89_43) := by decide +kernel
private theorem baseStats_89_43 : tailBase 89 43 = (92026, 5739734, 4728284, 387671416) := by decide +kernel
private theorem plateStats_89_43 : tailPlate 89 43 = (2068, 122298) := by decide +kernel
theorem groupStats_260_89_43 : statsWU 260 89 43 = (447722, 67808686, 25763540, 12095583104) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)
theorem groupStats_261_89_43 : statsWU 261 89 43 = (449790, 68348434, 25885838, 12236457332) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)
theorem groupStats_264_89_43 : statsWU 264 89 43 = (455994, 69980086, 26252732, 12665585944) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)
theorem groupStats_265_89_43 : statsWU 265 89 43 = (458062, 70528106, 26375030, 12810811244) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)
theorem groupStats_284_89_43 : statsWU 284 89 43 = (497354, 81333406, 28698692, 15783447504) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)
theorem groupStats_285_89_43 : statsWU 285 89 43 = (499422, 81922786, 28820990, 15951420804) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)
theorem groupStats_286_89_43 : statsWU 286 89 43 = (501490, 82514234, 28943288, 16120574932) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)
theorem groupStats_287_89_43 : statsWU 287 89 43 = (503558, 83107750, 29065586, 16290914024) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)
theorem groupStats_290_89_43 : statsWU 290 89 43 = (509762, 84900706, 29432480, 16809082444) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)
theorem groupStats_314_89_43 : statsWU 314 89 43 = (559394, 99914386, 32367632, 21353098844) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)
theorem groupStats_315_89_43 : statsWU 315 89 43 = (561462, 100565806, 32489930, 21558296144) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)
theorem groupStats_316_89_43 : statsWU 316 89 43 = (563530, 101219294, 32612228, 21764798352) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)
theorem groupStats_317_89_43 : statsWU 317 89 43 = (565598, 101874850, 32734526, 21972609604) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)
theorem groupStats_318_89_43 : statsWU 318 89 43 = (567666, 102532474, 32856824, 22181734036) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)
theorem groupStats_342_89_43 : statsWU 342 89 43 = (617298, 118935850, 35791976, 27605428004) :=
  statsWU_of_cached (by decide) baseStats_89_43 plateStats_89_43 (by decide +kernel)

def baseRank_89_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData482
def tailRank_89_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData199
theorem rank_eq_89_44 : buildWUTables 89 44 = (baseRank_89_44, tailRank_89_44) := by decide +kernel
private theorem baseStats_89_44 : tailBase 89 44 = (92115, 5745630, 4736160, 388076700) := by decide +kernel
private theorem plateStats_89_44 : tailPlate 89 44 = (2070, 122475) := by decide +kernel
theorem groupStats_260_89_44 : statsWU 260 89 44 = (448155, 67874610, 25801860, 12107311320) :=
  statsWU_of_cached (by decide) baseStats_89_44 plateStats_89_44 (by decide +kernel)
theorem groupStats_263_89_44 : statsWU 263 89 44 = (454365, 69501630, 26169285, 12533594700) :=
  statsWU_of_cached (by decide) baseStats_89_44 plateStats_89_44 (by decide +kernel)
theorem groupStats_264_89_44 : statsWU 264 89 44 = (456435, 70048110, 26291760, 12677865420) :=
  statsWU_of_cached (by decide) baseStats_89_44 plateStats_89_44 (by decide +kernel)
theorem groupStats_284_89_44 : statsWU 284 89 44 = (497835, 81412410, 28741260, 15798742320) :=
  statsWU_of_cached (by decide) baseStats_89_44 plateStats_89_44 (by decide +kernel)
theorem groupStats_285_89_44 : statsWU 285 89 44 = (499905, 82002360, 28863735, 15966878070) :=
  statsWU_of_cached (by decide) baseStats_89_44 plateStats_89_44 (by decide +kernel)
theorem groupStats_286_89_44 : statsWU 286 89 44 = (501975, 82594380, 28986210, 16136195790) :=
  statsWU_of_cached (by decide) baseStats_89_44 plateStats_89_44 (by decide +kernel)
theorem groupStats_287_89_44 : statsWU 287 89 44 = (504045, 83188470, 29108685, 16306699620) :=
  statsWU_of_cached (by decide) baseStats_89_44 plateStats_89_44 (by decide +kernel)
theorem groupStats_314_89_44 : statsWU 314 89 44 = (559935, 100011360, 32415510, 21373780170) :=
  statsWU_of_cached (by decide) baseStats_89_44 plateStats_89_44 (by decide +kernel)
theorem groupStats_315_89_44 : statsWU 315 89 44 = (562005, 100663410, 32537985, 21579175920) :=
  statsWU_of_cached (by decide) baseStats_89_44 plateStats_89_44 (by decide +kernel)
theorem groupStats_316_89_44 : statsWU 316 89 44 = (564075, 101317530, 32660460, 21785877840) :=
  statsWU_of_cached (by decide) baseStats_89_44 plateStats_89_44 (by decide +kernel)
theorem groupStats_317_89_44 : statsWU 317 89 44 = (566145, 101973720, 32782935, 21993890070) :=
  statsWU_of_cached (by decide) baseStats_89_44 plateStats_89_44 (by decide +kernel)
theorem groupStats_318_89_44 : statsWU 318 89 44 = (568215, 102631980, 32905410, 22203216750) :=
  statsWU_of_cached (by decide) baseStats_89_44 plateStats_89_44 (by decide +kernel)

def baseRank_89_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData482
def tailRank_89_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData199
theorem rank_eq_89_45 : buildWUTables 89 45 = (baseRank_89_45, tailRank_89_45) := by decide +kernel
private theorem baseStats_89_45 : tailBase 89 45 = (92115, 5745630, 4736160, 388076700) := by decide +kernel
private theorem plateStats_89_45 : tailPlate 89 45 = (2070, 122475) := by decide +kernel
theorem groupStats_260_89_45 : statsWU 260 89 45 = (448155, 67874610, 25801860, 12107311320) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_263_89_45 : statsWU 263 89 45 = (454365, 69501630, 26169285, 12533594700) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_264_89_45 : statsWU 264 89 45 = (456435, 70048110, 26291760, 12677865420) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_284_89_45 : statsWU 284 89 45 = (497835, 81412410, 28741260, 15798742320) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_285_89_45 : statsWU 285 89 45 = (499905, 82002360, 28863735, 15966878070) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_286_89_45 : statsWU 286 89 45 = (501975, 82594380, 28986210, 16136195790) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_289_89_45 : statsWU 289 89 45 = (508185, 84382860, 29353635, 16651282170) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_292_89_45 : statsWU 292 89 45 = (514395, 86189970, 29721060, 17177155320) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_314_89_45 : statsWU 314 89 45 = (559935, 100011360, 32415510, 21373780170) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_315_89_45 : statsWU 315 89 45 = (562005, 100663410, 32537985, 21579175920) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_316_89_45 : statsWU 316 89 45 = (564075, 101317530, 32660460, 21785877840) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_317_89_45 : statsWU 317 89 45 = (566145, 101973720, 32782935, 21993890070) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)
theorem groupStats_318_89_45 : statsWU 318 89 45 = (568215, 102631980, 32905410, 22203216750) :=
  statsWU_of_cached (by decide) baseStats_89_45 plateStats_89_45 (by decide +kernel)

def baseRank_89_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData482
def tailRank_89_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData199
theorem rank_eq_89_46 : buildWUTables 89 46 = (baseRank_89_46, tailRank_89_46) := by decide +kernel
private theorem baseStats_89_46 : tailBase 89 46 = (92115, 5745630, 4736160, 388076700) := by decide +kernel
private theorem plateStats_89_46 : tailPlate 89 46 = (2070, 122475) := by decide +kernel
theorem groupStats_260_89_46 : statsWU 260 89 46 = (448155, 67874610, 25801860, 12107311320) :=
  statsWU_of_cached (by decide) baseStats_89_46 plateStats_89_46 (by decide +kernel)
theorem groupStats_263_89_46 : statsWU 263 89 46 = (454365, 69501630, 26169285, 12533594700) :=
  statsWU_of_cached (by decide) baseStats_89_46 plateStats_89_46 (by decide +kernel)
theorem groupStats_264_89_46 : statsWU 264 89 46 = (456435, 70048110, 26291760, 12677865420) :=
  statsWU_of_cached (by decide) baseStats_89_46 plateStats_89_46 (by decide +kernel)
theorem groupStats_284_89_46 : statsWU 284 89 46 = (497835, 81412410, 28741260, 15798742320) :=
  statsWU_of_cached (by decide) baseStats_89_46 plateStats_89_46 (by decide +kernel)
theorem groupStats_285_89_46 : statsWU 285 89 46 = (499905, 82002360, 28863735, 15966878070) :=
  statsWU_of_cached (by decide) baseStats_89_46 plateStats_89_46 (by decide +kernel)
theorem groupStats_286_89_46 : statsWU 286 89 46 = (501975, 82594380, 28986210, 16136195790) :=
  statsWU_of_cached (by decide) baseStats_89_46 plateStats_89_46 (by decide +kernel)
theorem groupStats_289_89_46 : statsWU 289 89 46 = (508185, 84382860, 29353635, 16651282170) :=
  statsWU_of_cached (by decide) baseStats_89_46 plateStats_89_46 (by decide +kernel)
theorem groupStats_292_89_46 : statsWU 292 89 46 = (514395, 86189970, 29721060, 17177155320) :=
  statsWU_of_cached (by decide) baseStats_89_46 plateStats_89_46 (by decide +kernel)
theorem groupStats_314_89_46 : statsWU 314 89 46 = (559935, 100011360, 32415510, 21373780170) :=
  statsWU_of_cached (by decide) baseStats_89_46 plateStats_89_46 (by decide +kernel)
theorem groupStats_315_89_46 : statsWU 315 89 46 = (562005, 100663410, 32537985, 21579175920) :=
  statsWU_of_cached (by decide) baseStats_89_46 plateStats_89_46 (by decide +kernel)
theorem groupStats_316_89_46 : statsWU 316 89 46 = (564075, 101317530, 32660460, 21785877840) :=
  statsWU_of_cached (by decide) baseStats_89_46 plateStats_89_46 (by decide +kernel)
theorem groupStats_317_89_46 : statsWU 317 89 46 = (566145, 101973720, 32782935, 21993890070) :=
  statsWU_of_cached (by decide) baseStats_89_46 plateStats_89_46 (by decide +kernel)
theorem groupStats_318_89_46 : statsWU 318 89 46 = (568215, 102631980, 32905410, 22203216750) :=
  statsWU_of_cached (by decide) baseStats_89_46 plateStats_89_46 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece16

section BundlePiece17

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q17 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_89_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData482
def tailRank_89_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData199
theorem rank_eq_89_47 : buildWUTables 89 47 = (baseRank_89_47, tailRank_89_47) := by decide +kernel
private theorem baseStats_89_47 : tailBase 89 47 = (92115, 5745630, 4736160, 388076700) := by decide +kernel
private theorem plateStats_89_47 : tailPlate 89 47 = (2070, 122475) := by decide +kernel
theorem groupStats_263_89_47 : statsWU 263 89 47 = (454365, 69501630, 26169285, 12533594700) :=
  statsWU_of_cached (by decide) baseStats_89_47 plateStats_89_47 (by decide +kernel)
theorem groupStats_264_89_47 : statsWU 264 89 47 = (456435, 70048110, 26291760, 12677865420) :=
  statsWU_of_cached (by decide) baseStats_89_47 plateStats_89_47 (by decide +kernel)
theorem groupStats_292_89_47 : statsWU 292 89 47 = (514395, 86189970, 29721060, 17177155320) :=
  statsWU_of_cached (by decide) baseStats_89_47 plateStats_89_47 (by decide +kernel)

def baseRank_90_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData483
def tailRank_90_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData178
theorem rank_eq_90_41 : buildWUTables 90 41 = (baseRank_90_41, tailRank_90_41) := by decide +kernel
private theorem baseStats_90_41 : tailBase 90 41 = (94500, 5958575, 4888555, 406959175) := by decide +kernel
private theorem plateStats_90_41 : tailPlate 90 41 = (2100, 125209) := by decide +kernel
theorem groupStats_314_90_41 : statsWU 314 90 41 = (567000, 101403575, 33060580, 21680169175) :=
  statsWU_of_cached (by decide) baseStats_90_41 plateStats_90_41 (by decide +kernel)

def baseRank_90_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData484
def tailRank_90_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData186
theorem rank_eq_90_42 : buildWUTables 90 42 = (baseRank_90_42, tailRank_90_42) := by decide +kernel
private theorem baseStats_90_42 : tailBase 90 42 = (94815, 5979666, 4915932, 408425094) := by decide +kernel
private theorem plateStats_90_42 : tailPlate 90 42 = (2107, 125818) := by decide +kernel
theorem groupStats_280_90_42 : statsWU 280 90 42 = (497252, 80430511, 28947170, 15405239899) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_281_90_42 : statsWU 281 90 42 = (499359, 81022578, 29072988, 15571610726) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_282_90_42 : statsWU 282 90 42 = (501466, 81616752, 29198806, 15739167794) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_283_90_42 : statsWU 283 90 42 = (503573, 82213033, 29324624, 15907915317) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)

def baseRank_90_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData485
def tailRank_90_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData194
theorem rank_eq_90_43 : buildWUTables 90 43 = (baseRank_90_43, tailRank_90_43) := by decide +kernel
private theorem baseStats_90_43 : tailBase 90 43 = (95040, 5994736, 4935722, 409472624) := by decide +kernel
private theorem plateStats_90_43 : tailPlate 90 43 = (2112, 126258) := by decide +kernel
theorem groupStats_280_90_43 : statsWU 280 90 43 = (498432, 80622256, 29051000, 15441875504) :=
  statsWU_of_cached (by decide) baseStats_90_43 plateStats_90_43 (by decide +kernel)
theorem groupStats_281_90_43 : statsWU 281 90 43 = (500544, 81215728, 29177258, 15608641136) :=
  statsWU_of_cached (by decide) baseStats_90_43 plateStats_90_43 (by decide +kernel)
theorem groupStats_282_90_43 : statsWU 282 90 43 = (502656, 81811312, 29303516, 15776595824) :=
  statsWU_of_cached (by decide) baseStats_90_43 plateStats_90_43 (by decide +kernel)
theorem groupStats_288_90_43 : statsWU 288 90 43 = (515328, 85429168, 30061064, 16809530672) :=
  statsWU_of_cached (by decide) baseStats_90_43 plateStats_90_43 (by decide +kernel)
theorem groupStats_313_90_43 : statsWU 313 90 43 = (568128, 101321968, 33217514, 21596009072) :=
  statsWU_of_cached (by decide) baseStats_90_43 plateStats_90_43 (by decide +kernel)

def baseRank_90_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData486
def tailRank_90_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData200
theorem rank_eq_90_44 : buildWUTables 90 44 = (baseRank_90_44, tailRank_90_44) := by decide +kernel
private theorem baseStats_90_44 : tailBase 90 44 = (95175, 6003780, 4947735, 410101320) := by decide +kernel
private theorem plateStats_90_44 : tailPlate 90 44 = (2115, 126525) := by decide +kernel
theorem groupStats_259_90_44 : statsWU 259 90 44 = (454725, 68745255, 26456985, 12224374995) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_263_90_44 : statsWU 263 90 44 = (463185, 70957545, 26963085, 12802899405) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_264_90_44 : statsWU 264 90 44 = (465300, 71515905, 27089610, 12950306445) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_279_90_44 : statsWU 279 90 44 = (497025, 80145105, 28987485, 15298041045) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_280_90_44 : statsWU 280 90 44 = (499140, 80737305, 29114010, 15463857045) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_281_90_44 : statsWU 281 90 44 = (501255, 81331620, 29240535, 15630859560) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_282_90_44 : statsWU 282 90 44 = (503370, 81928050, 29367060, 15799052820) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece17

section BundlePiece18

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q18 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_90_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData487
def tailRank_90_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData208
theorem rank_eq_90_45 : buildWUTables 90 45 = (baseRank_90_45, tailRank_90_45) := by decide +kernel
private theorem baseStats_90_45 : tailBase 90 45 = (95220, 6006795, 4951785, 410310915) := by decide +kernel
private theorem plateStats_90_45 : tailPlate 90 45 = (2116, 126615) := by decide +kernel
theorem groupStats_237_90_45 : statsWU 237 90 45 = (408388, 57209763, 23690805, 9353606075) :=
  statsWU_of_cached (by decide) baseStats_90_45 plateStats_90_45 (by decide +kernel)
theorem groupStats_263_90_45 : statsWU 263 90 45 = (463404, 70991271, 26982795, 12808968479) :=
  statsWU_of_cached (by decide) baseStats_90_45 plateStats_90_45 (by decide +kernel)
theorem groupStats_264_90_45 : statsWU 264 90 45 = (465520, 71549895, 27109410, 12956445215) :=
  statsWU_of_cached (by decide) baseStats_90_45 plateStats_90_45 (by decide +kernel)
theorem groupStats_279_90_45 : statsWU 279 90 45 = (497260, 80183175, 29008635, 15305289855) :=
  statsWU_of_cached (by decide) baseStats_90_45 plateStats_90_45 (by decide +kernel)
theorem groupStats_280_90_45 : statsWU 280 90 45 = (499376, 80775655, 29135250, 15471184255) :=
  statsWU_of_cached (by decide) baseStats_90_45 plateStats_90_45 (by decide +kernel)
theorem groupStats_281_90_45 : statsWU 281 90 45 = (501492, 81370251, 29261865, 15638265731) :=
  statsWU_of_cached (by decide) baseStats_90_45 plateStats_90_45 (by decide +kernel)
theorem groupStats_282_90_45 : statsWU 282 90 45 = (503608, 81966963, 29388480, 15806538515) :=
  statsWU_of_cached (by decide) baseStats_90_45 plateStats_90_45 (by decide +kernel)
theorem groupStats_287_90_45 : statsWU 287 90 45 = (514188, 84982263, 30021555, 16665920175) :=
  statsWU_of_cached (by decide) baseStats_90_45 plateStats_90_45 (by decide +kernel)

def baseRank_90_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData487
def tailRank_90_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData208
theorem rank_eq_90_46 : buildWUTables 90 46 = (baseRank_90_46, tailRank_90_46) := by decide +kernel
private theorem baseStats_90_46 : tailBase 90 46 = (95220, 6006795, 4951785, 410310915) := by decide +kernel
private theorem plateStats_90_46 : tailPlate 90 46 = (2116, 126615) := by decide +kernel
theorem groupStats_237_90_46 : statsWU 237 90 46 = (408388, 57209763, 23690805, 9353606075) :=
  statsWU_of_cached (by decide) baseStats_90_46 plateStats_90_46 (by decide +kernel)
theorem groupStats_263_90_46 : statsWU 263 90 46 = (463404, 70991271, 26982795, 12808968479) :=
  statsWU_of_cached (by decide) baseStats_90_46 plateStats_90_46 (by decide +kernel)
theorem groupStats_279_90_46 : statsWU 279 90 46 = (497260, 80183175, 29008635, 15305289855) :=
  statsWU_of_cached (by decide) baseStats_90_46 plateStats_90_46 (by decide +kernel)
theorem groupStats_280_90_46 : statsWU 280 90 46 = (499376, 80775655, 29135250, 15471184255) :=
  statsWU_of_cached (by decide) baseStats_90_46 plateStats_90_46 (by decide +kernel)
theorem groupStats_281_90_46 : statsWU 281 90 46 = (501492, 81370251, 29261865, 15638265731) :=
  statsWU_of_cached (by decide) baseStats_90_46 plateStats_90_46 (by decide +kernel)
theorem groupStats_282_90_46 : statsWU 282 90 46 = (503608, 81966963, 29388480, 15806538515) :=
  statsWU_of_cached (by decide) baseStats_90_46 plateStats_90_46 (by decide +kernel)
theorem groupStats_287_90_46 : statsWU 287 90 46 = (514188, 84982263, 30021555, 16665920175) :=
  statsWU_of_cached (by decide) baseStats_90_46 plateStats_90_46 (by decide +kernel)

def baseRank_90_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData487
def tailRank_90_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData208
theorem rank_eq_90_47 : buildWUTables 90 47 = (baseRank_90_47, tailRank_90_47) := by decide +kernel
private theorem baseStats_90_47 : tailBase 90 47 = (95220, 6006795, 4951785, 410310915) := by decide +kernel
private theorem plateStats_90_47 : tailPlate 90 47 = (2116, 126615) := by decide +kernel
theorem groupStats_287_90_47 : statsWU 287 90 47 = (514188, 84982263, 30021555, 16665920175) :=
  statsWU_of_cached (by decide) baseStats_90_47 plateStats_90_47 (by decide +kernel)

def baseRank_91_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData488
def tailRank_91_41 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData179
theorem rank_eq_91_41 : buildWUTables 91 41 = (baseRank_91_41, tailRank_91_41) := by decide +kernel
private theorem baseStats_91_41 : tailBase 91 41 = (97461, 6213585, 5092115, 429112215) := by decide +kernel
private theorem plateStats_91_41 : tailPlate 91 41 = (2142, 129031) := by decide +kernel
theorem groupStats_247_91_41 : statsWU 247 91 41 = (433755, 63047271, 25349982, 10724753025) :=
  statsWU_of_cached (by decide) baseStats_91_41 plateStats_91_41 (by decide +kernel)
theorem groupStats_249_91_41 : statsWU 249 91 41 = (438039, 64111845, 25608044, 10989300735) :=
  statsWU_of_cached (by decide) baseStats_91_41 plateStats_91_41 (by decide +kernel)
theorem groupStats_255_91_41 : statsWU 255 91 41 = (450891, 67356975, 26382230, 11808733545) :=
  statsWU_of_cached (by decide) baseStats_91_41 plateStats_91_41 (by decide +kernel)

def baseRank_91_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData489
def tailRank_91_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData187
theorem rank_eq_91_42 : buildWUTables 91 42 = (baseRank_91_42, tailRank_91_42) := by decide +kernel
private theorem baseStats_91_42 : tailBase 91 42 = (97825, 6238225, 5123923, 430843875) := by decide +kernel
private theorem plateStats_91_42 : tailPlate 91 42 = (2150, 129731) := by decide +kernel
theorem groupStats_249_91_42 : statsWU 249 91 42 = (439675, 64352725, 25751152, 11030472875) :=
  statsWU_of_cached (by decide) baseStats_91_42 plateStats_91_42 (by decide +kernel)
theorem groupStats_274_91_42 : statsWU 274 91 42 = (493425, 78435225, 28994427, 14722882875) :=
  statsWU_of_cached (by decide) baseStats_91_42 plateStats_91_42 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece18

section BundlePiece19

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q19 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_91_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData490
def tailRank_91_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData195
theorem rank_eq_91_43 : buildWUTables 91 43 = (baseRank_91_43, tailRank_91_43) := by decide +kernel
private theorem baseStats_91_43 : tailBase 91 43 = (98098, 6256712, 5148066, 432143250) := by decide +kernel
private theorem plateStats_91_43 : tailPlate 91 43 = (2156, 130262) := by decide +kernel
theorem groupStats_246_91_43 : statsWU 246 91 43 = (434434, 62929328, 25468938, 10663540426) :=
  statsWU_of_cached (by decide) baseStats_91_43 plateStats_91_43 (by decide +kernel)
theorem groupStats_248_91_43 : statsWU 248 91 43 = (438746, 63996548, 25729462, 10927678454) :=
  statsWU_of_cached (by decide) baseStats_91_43 plateStats_91_43 (by decide +kernel)
theorem groupStats_261_91_43 : statsWU 261 91 43 = (466774, 71143688, 27422868, 12750591546) :=
  statsWU_of_cached (by decide) baseStats_91_43 plateStats_91_43 (by decide +kernel)
theorem groupStats_274_91_43 : statsWU 274 91 43 = (494802, 78655192, 29116274, 14764067010) :=
  statsWU_of_cached (by decide) baseStats_91_43 plateStats_91_43 (by decide +kernel)
theorem groupStats_276_91_43 : statsWU 276 91 43 = (499114, 79843148, 29376798, 15091349966) :=
  statsWU_of_cached (by decide) baseStats_91_43 plateStats_91_43 (by decide +kernel)
theorem groupStats_277_91_43 : statsWU 277 91 43 = (501270, 80440360, 29507060, 15256777690) :=
  statsWU_of_cached (by decide) baseStats_91_43 plateStats_91_43 (by decide +kernel)
theorem groupStats_278_91_43 : statsWU 278 91 43 = (503426, 81039728, 29637322, 15423401994) :=
  statsWU_of_cached (by decide) baseStats_91_43 plateStats_91_43 (by decide +kernel)
theorem groupStats_283_91_43 : statsWU 283 91 43 = (514206, 84068908, 30288632, 16274623134) :=
  statsWU_of_cached (by decide) baseStats_91_43 plateStats_91_43 (by decide +kernel)
theorem groupStats_288_91_43 : statsWU 288 91 43 = (524986, 87151988, 30939942, 17156405574) :=
  statsWU_of_cached (by decide) baseStats_91_43 plateStats_91_43 (by decide +kernel)

def baseRank_91_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData491
def tailRank_91_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData201
theorem rank_eq_91_44 : buildWUTables 91 44 = (baseRank_91_44, tailRank_91_44) := by decide +kernel
private theorem baseStats_91_44 : tailBase 91 44 = (98280, 6269040, 5164350, 433009800) := by decide +kernel
private theorem plateStats_91_44 : tailPlate 91 44 = (2160, 130620) := by decide +kernel
theorem groupStats_246_91_44 : statsWU 246 91 44 = (435240, 63046800, 25541070, 10683389160) :=
  statsWU_of_cached (by decide) baseStats_91_44 plateStats_91_44 (by decide +kernel)
theorem groupStats_248_91_44 : statsWU 248 91 44 = (439560, 64116000, 25802310, 10948017240) :=
  statsWU_of_cached (by decide) baseStats_91_44 plateStats_91_44 (by decide +kernel)
theorem groupStats_259_91_44 : statsWU 259 91 44 = (463320, 70151040, 27239130, 12481155000) :=
  statsWU_of_cached (by decide) baseStats_91_44 plateStats_91_44 (by decide +kernel)
theorem groupStats_261_91_44 : statsWU 261 91 44 = (467640, 71276400, 27500370, 12774312360) :=
  statsWU_of_cached (by decide) baseStats_91_44 plateStats_91_44 (by decide +kernel)
theorem groupStats_275_91_44 : statsWU 275 91 44 = (497880, 79395840, 29329050, 14954873400) :=
  statsWU_of_cached (by decide) baseStats_91_44 plateStats_91_44 (by decide +kernel)
theorem groupStats_276_91_44 : statsWU 276 91 44 = (500040, 79992000, 29459670, 15119413560) :=
  statsWU_of_cached (by decide) baseStats_91_44 plateStats_91_44 (by decide +kernel)
theorem groupStats_277_91_44 : statsWU 277 91 44 = (502200, 80590320, 29590290, 15285148200) :=
  statsWU_of_cached (by decide) baseStats_91_44 plateStats_91_44 (by decide +kernel)
theorem groupStats_282_91_44 : statsWU 282 91 44 = (513000, 83614320, 30243390, 16131889800) :=
  statsWU_of_cached (by decide) baseStats_91_44 plateStats_91_44 (by decide +kernel)
theorem groupStats_283_91_44 : statsWU 283 91 44 = (515160, 84225600, 30374010, 16304882040) :=
  statsWU_of_cached (by decide) baseStats_91_44 plateStats_91_44 (by decide +kernel)
theorem groupStats_289_91_44 : statsWU 289 91 44 = (528120, 87938640, 31157730, 17368705800) :=
  statsWU_of_cached (by decide) baseStats_91_44 plateStats_91_44 (by decide +kernel)

def baseRank_91_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData492
def tailRank_91_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData209
theorem rank_eq_91_45 : buildWUTables 91 45 = (baseRank_91_45, tailRank_91_45) := by decide +kernel
private theorem baseStats_91_45 : tailBase 91 45 = (98371, 6275205, 5172585, 433443165) := by decide +kernel
private theorem plateStats_91_45 : tailPlate 91 45 = (2162, 130801) := by decide +kernel
theorem groupStats_246_91_45 : statsWU 246 91 45 = (435643, 63105537, 25577541, 10693313617) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_248_91_45 : statsWU 248 91 45 = (439967, 64175727, 25839143, 10958186723) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_261_91_45 : statsWU 261 91 45 = (468073, 71342757, 27539556, 12786172857) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_275_91_45 : statsWU 275 91 45 = (498341, 79469715, 29370770, 14968752935) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_276_91_45 : statsWU 276 91 45 = (500503, 80066427, 29501571, 15133445447) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_277_91_45 : statsWU 277 91 45 = (502665, 80665301, 29632372, 15299333545) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_282_91_45 : statsWU 282 91 45 = (513475, 83692101, 30286377, 16146859165) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_283_91_45 : statsWU 283 91 45 = (515637, 84303947, 30417178, 16320011583) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_287_91_45 : statsWU 287 91 45 = (524285, 86772951, 30940382, 17024923035) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)

def baseRank_91_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData492
def tailRank_91_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData209
theorem rank_eq_91_46 : buildWUTables 91 46 = (baseRank_91_46, tailRank_91_46) := by decide +kernel
private theorem baseStats_91_46 : tailBase 91 46 = (98371, 6275205, 5172585, 433443165) := by decide +kernel
private theorem plateStats_91_46 : tailPlate 91 46 = (2162, 130801) := by decide +kernel
theorem groupStats_261_91_46 : statsWU 261 91 46 = (468073, 71342757, 27539556, 12786172857) :=
  statsWU_of_cached (by decide) baseStats_91_46 plateStats_91_46 (by decide +kernel)
theorem groupStats_275_91_46 : statsWU 275 91 46 = (498341, 79469715, 29370770, 14968752935) :=
  statsWU_of_cached (by decide) baseStats_91_46 plateStats_91_46 (by decide +kernel)
theorem groupStats_276_91_46 : statsWU 276 91 46 = (500503, 80066427, 29501571, 15133445447) :=
  statsWU_of_cached (by decide) baseStats_91_46 plateStats_91_46 (by decide +kernel)
theorem groupStats_277_91_46 : statsWU 277 91 46 = (502665, 80665301, 29632372, 15299333545) :=
  statsWU_of_cached (by decide) baseStats_91_46 plateStats_91_46 (by decide +kernel)
theorem groupStats_282_91_46 : statsWU 282 91 46 = (513475, 83692101, 30286377, 16146859165) :=
  statsWU_of_cached (by decide) baseStats_91_46 plateStats_91_46 (by decide +kernel)
theorem groupStats_287_91_46 : statsWU 287 91 46 = (524285, 86772951, 30940382, 17024923035) :=
  statsWU_of_cached (by decide) baseStats_91_46 plateStats_91_46 (by decide +kernel)

def baseRank_91_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData492
def tailRank_91_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData209
theorem rank_eq_91_47 : buildWUTables 91 47 = (baseRank_91_47, tailRank_91_47) := by decide +kernel
private theorem baseStats_91_47 : tailBase 91 47 = (98371, 6275205, 5172585, 433443165) := by decide +kernel
private theorem plateStats_91_47 : tailPlate 91 47 = (2162, 130801) := by decide +kernel
theorem groupStats_282_91_47 : statsWU 282 91 47 = (513475, 83692101, 30286377, 16146859165) :=
  statsWU_of_cached (by decide) baseStats_91_47 plateStats_91_47 (by decide +kernel)
theorem groupStats_304_91_47 : statsWU 304 91 47 = (561039, 97652135, 33163999, 20246043595) :=
  statsWU_of_cached (by decide) baseStats_91_47 plateStats_91_47 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece19

section BundlePiece20

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q20 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_91_48 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData492
def tailRank_91_48 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData209
theorem rank_eq_91_48 : buildWUTables 91 48 = (baseRank_91_48, tailRank_91_48) := by decide +kernel
private theorem baseStats_91_48 : tailBase 91 48 = (98371, 6275205, 5172585, 433443165) := by decide +kernel
private theorem plateStats_91_48 : tailPlate 91 48 = (2162, 130801) := by decide +kernel
theorem groupStats_304_91_48 : statsWU 304 91 48 = (561039, 97652135, 33163999, 20246043595) :=
  statsWU_of_cached (by decide) baseStats_91_48 plateStats_91_48 (by decide +kernel)

def baseRank_91_49 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData492
def tailRank_91_49 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData209
theorem rank_eq_91_49 : buildWUTables 91 49 = (baseRank_91_49, tailRank_91_49) := by decide +kernel
private theorem baseStats_91_49 : tailBase 91 49 = (98371, 6275205, 5172585, 433443165) := by decide +kernel
private theorem plateStats_91_49 : tailPlate 91 49 = (2162, 130801) := by decide +kernel
theorem groupStats_304_91_49 : statsWU 304 91 49 = (561039, 97652135, 33163999, 20246043595) :=
  statsWU_of_cached (by decide) baseStats_91_49 plateStats_91_49 (by decide +kernel)

def baseRank_92_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData493
def tailRank_92_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData188
theorem rank_eq_92_42 : buildWUTables 92 42 = (baseRank_92_42, tailRank_92_42) := by decide +kernel
private theorem baseStats_92_42 : tailBase 92 42 = (100878, 6503707, 5336730, 454138867) := by decide +kernel
private theorem plateStats_92_42 : tailPlate 92 42 = (2193, 133687) := by decide +kernel
theorem groupStats_326_92_42 : statsWU 326 92 42 = (616233, 114212902, 36753175, 25337024332) :=
  statsWU_of_cached (by decide) baseStats_92_42 plateStats_92_42 (by decide +kernel)

def baseRank_92_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData494
def tailRank_92_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData196
theorem rank_eq_92_43 : buildWUTables 92 43 = (baseRank_92_43, tailRank_92_43) := by decide +kernel
private theorem baseStats_92_43 : tailBase 92 43 = (101200, 6525750, 5365360, 455705250) := by decide +kernel
private theorem plateStats_92_43 : tailPlate 92 43 = (2200, 134310) := by decide +kernel
theorem groupStats_271_92_43 : statsWU 271 92 43 = (497200, 78399750, 29541160, 14570003250) :=
  statsWU_of_cached (by decide) baseStats_92_43 plateStats_92_43 (by decide +kernel)
theorem groupStats_272_92_43 : statsWU 272 92 43 = (499400, 78998150, 29675470, 14732768050) :=
  statsWU_of_cached (by decide) baseStats_92_43 plateStats_92_43 (by decide +kernel)
theorem groupStats_273_92_43 : statsWU 273 92 43 = (501600, 79598750, 29809780, 14896731850) :=
  statsWU_of_cached (by decide) baseStats_92_43 plateStats_92_43 (by decide +kernel)
theorem groupStats_274_92_43 : statsWU 274 92 43 = (503800, 80201550, 29944090, 15061899050) :=
  statsWU_of_cached (by decide) baseStats_92_43 plateStats_92_43 (by decide +kernel)
theorem groupStats_287_92_43 : statsWU 287 92 43 = (532400, 88238150, 31690120, 17320584050) :=
  statsWU_of_cached (by decide) baseStats_92_43 plateStats_92_43 (by decide +kernel)
theorem groupStats_288_92_43 : statsWU 288 92 43 = (534600, 88871750, 31824430, 17503060850) :=
  statsWU_of_cached (by decide) baseStats_92_43 plateStats_92_43 (by decide +kernel)
theorem groupStats_300_92_43 : statsWU 300 92 43 = (561000, 96646550, 33436150, 19793054050) :=
  statsWU_of_cached (by decide) baseStats_92_43 plateStats_92_43 (by decide +kernel)

def baseRank_92_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData495
def tailRank_92_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData202
theorem rank_eq_92_44 : buildWUTables 92 44 = (baseRank_92_44, tailRank_92_44) := by decide +kernel
private theorem baseStats_92_44 : tailBase 92 44 = (101430, 6541500, 5386050, 456824550) := by decide +kernel
private theorem plateStats_92_44 : tailPlate 92 44 = (2205, 134760) := by decide +kernel
theorem groupStats_270_92_44 : statsWU 270 92 44 = (496125, 77981295, 29508090, 14441263095) :=
  statsWU_of_cached (by decide) baseStats_92_44 plateStats_92_44 (by decide +kernel)
theorem groupStats_271_92_44 : statsWU 271 92 44 = (498330, 78578850, 29642850, 14603200500) :=
  statsWU_of_cached (by decide) baseStats_92_44 plateStats_92_44 (by decide +kernel)
theorem groupStats_272_92_44 : statsWU 272 92 44 = (500535, 79178610, 29777610, 14766335220) :=
  statsWU_of_cached (by decide) baseStats_92_44 plateStats_92_44 (by decide +kernel)
theorem groupStats_273_92_44 : statsWU 273 92 44 = (502740, 79780575, 29912370, 14930671665) :=
  statsWU_of_cached (by decide) baseStats_92_44 plateStats_92_44 (by decide +kernel)
theorem groupStats_278_92_44 : statsWU 278 92 44 = (513765, 82823475, 30586170, 15770534115) :=
  statsWU_of_cached (by decide) baseStats_92_44 plateStats_92_44 (by decide +kernel)
theorem groupStats_279_92_44 : statsWU 279 92 44 = (515970, 83438670, 30720930, 15942173520) :=
  statsWU_of_cached (by decide) baseStats_92_44 plateStats_92_44 (by decide +kernel)
theorem groupStats_286_92_44 : statsWU 286 92 44 = (531405, 87806775, 31664250, 17178408975) :=
  statsWU_of_cached (by decide) baseStats_92_44 plateStats_92_44 (by decide +kernel)
theorem groupStats_287_92_44 : statsWU 287 92 44 = (533610, 88439610, 31799010, 17360032620) :=
  statsWU_of_cached (by decide) baseStats_92_44 plateStats_92_44 (by decide +kernel)
theorem groupStats_346_92_44 : statsWU 346 92 44 = (663705, 129679725, 39749850, 30470876625) :=
  statsWU_of_cached (by decide) baseStats_92_44 plateStats_92_44 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece20

section BundlePiece21

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q21 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_92_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData496
def tailRank_92_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData210
theorem rank_eq_92_45 : buildWUTables 92 45 = (baseRank_92_45, tailRank_92_45) := by decide +kernel
private theorem baseStats_92_45 : tailBase 92 45 = (101568, 6550952, 5398606, 457496312) := by decide +kernel
private theorem plateStats_92_45 : tailPlate 92 45 = (2208, 135033) := by decide +kernel
theorem groupStats_260_92_45 : statsWU 260 92 45 = (474720, 72225704, 28219183, 12904354424) :=
  statsWU_of_cached (by decide) baseStats_92_45 plateStats_92_45 (by decide +kernel)
theorem groupStats_261_92_45 : statsWU 261 92 45 = (476928, 72801992, 28354216, 13054765592) :=
  statsWU_of_cached (by decide) baseStats_92_45 plateStats_92_45 (by decide +kernel)
theorem groupStats_270_92_45 : statsWU 270 92 45 = (496800, 78087944, 29569513, 14460961304) :=
  statsWU_of_cached (by decide) baseStats_92_45 plateStats_92_45 (by decide +kernel)
theorem groupStats_271_92_45 : statsWU 271 92 45 = (499008, 78686312, 29704546, 14623119032) :=
  statsWU_of_cached (by decide) baseStats_92_45 plateStats_92_45 (by decide +kernel)
theorem groupStats_272_92_45 : statsWU 272 92 45 = (501216, 79286888, 29839579, 14786475704) :=
  statsWU_of_cached (by decide) baseStats_92_45 plateStats_92_45 (by decide +kernel)
theorem groupStats_277_92_45 : statsWU 277 92 45 = (512256, 82322888, 30514744, 15621397784) :=
  statsWU_of_cached (by decide) baseStats_92_45 plateStats_92_45 (by decide +kernel)
theorem groupStats_278_92_45 : statsWU 278 92 45 = (514464, 82936712, 30649777, 15792040856) :=
  statsWU_of_cached (by decide) baseStats_92_45 plateStats_92_45 (by decide +kernel)
theorem groupStats_286_92_45 : statsWU 286 92 45 = (532128, 87926792, 31730041, 17201831192) :=
  statsWU_of_cached (by decide) baseStats_92_45 plateStats_92_45 (by decide +kernel)
theorem groupStats_287_92_45 : statsWU 287 92 45 = (534336, 88560488, 31865074, 17383701944) :=
  statsWU_of_cached (by decide) baseStats_92_45 plateStats_92_45 (by decide +kernel)

def baseRank_92_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData497
def tailRank_92_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData217
theorem rank_eq_92_46 : buildWUTables 92 46 = (baseRank_92_46, tailRank_92_46) := by decide +kernel
private theorem baseStats_92_46 : tailBase 92 46 = (101614, 6554103, 5402838, 457720263) := by decide +kernel
private theorem plateStats_92_46 : tailPlate 92 46 = (2209, 135125) := by decide +kernel
theorem groupStats_260_92_46 : statsWU 260 92 46 = (474935, 72258599, 28238963, 12910215539) :=
  statsWU_of_cached (by decide) baseStats_92_46 plateStats_92_46 (by decide +kernel)
theorem groupStats_270_92_46 : statsWU 270 92 46 = (497025, 78123494, 29590213, 14467527404) :=
  statsWU_of_cached (by decide) baseStats_92_46 plateStats_92_46 (by decide +kernel)
theorem groupStats_271_92_46 : statsWU 271 92 46 = (499234, 78722133, 29725338, 14629758573) :=
  statsWU_of_cached (by decide) baseStats_92_46 plateStats_92_46 (by decide +kernel)
theorem groupStats_276_92_46 : statsWU 276 92 46 = (510279, 81748463, 30400963, 15458995083) :=
  statsWU_of_cached (by decide) baseStats_92_46 plateStats_92_46 (by decide +kernel)
theorem groupStats_277_92_46 : statsWU 277 92 46 = (512488, 82360356, 30536088, 15628489444) :=
  statsWU_of_cached (by decide) baseStats_92_46 plateStats_92_46 (by decide +kernel)
theorem groupStats_278_92_46 : statsWU 278 92 46 = (514697, 82974458, 30671213, 15799209800) :=
  statsWU_of_cached (by decide) baseStats_92_46 plateStats_92_46 (by decide +kernel)
theorem groupStats_284_92_46 : statsWU 284 92 46 = (527951, 86705459, 31481963, 16849525239) :=
  statsWU_of_cached (by decide) baseStats_92_46 plateStats_92_46 (by decide +kernel)
theorem groupStats_286_92_46 : statsWU 286 92 46 = (532369, 87966798, 31752213, 17209638628) :=
  statsWU_of_cached (by decide) baseStats_92_46 plateStats_92_46 (by decide +kernel)
theorem groupStats_287_92_46 : statsWU 287 92 46 = (534578, 88600781, 31887338, 17391591749) :=
  statsWU_of_cached (by decide) baseStats_92_46 plateStats_92_46 (by decide +kernel)

def baseRank_92_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData497
def tailRank_92_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData217
theorem rank_eq_92_47 : buildWUTables 92 47 = (baseRank_92_47, tailRank_92_47) := by decide +kernel
private theorem baseStats_92_47 : tailBase 92 47 = (101614, 6554103, 5402838, 457720263) := by decide +kernel
private theorem plateStats_92_47 : tailPlate 92 47 = (2209, 135125) := by decide +kernel
theorem groupStats_277_92_47 : statsWU 277 92 47 = (512488, 82360356, 30536088, 15628489444) :=
  statsWU_of_cached (by decide) baseStats_92_47 plateStats_92_47 (by decide +kernel)
theorem groupStats_278_92_47 : statsWU 278 92 47 = (514697, 82974458, 30671213, 15799209800) :=
  statsWU_of_cached (by decide) baseStats_92_47 plateStats_92_47 (by decide +kernel)

def baseRank_93_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData498
def tailRank_93_42 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData189
theorem rank_eq_93_42 : buildWUTables 93 42 = (baseRank_93_42, tailRank_93_42) := by decide +kernel
private theorem baseStats_93_42 : tailBase 93 42 = (103974, 6776198, 5554396, 478331828) := by decide +kernel
private theorem plateStats_93_42 : tailPlate 93 42 = (2236, 137686) := by decide +kernel
theorem groupStats_233_93_42 : statsWU 233 93 42 = (419250, 58166186, 24968122, 9377207112) :=
  statsWU_of_cached (by decide) baseStats_93_42 plateStats_93_42 (by decide +kernel)
theorem groupStats_326_93_42 : statsWU 326 93 42 = (627198, 116391626, 37772920, 25830191504) :=
  statsWU_of_cached (by decide) baseStats_93_42 plateStats_93_42 (by decide +kernel)
theorem groupStats_328_93_42 : statsWU 328 93 42 = (631670, 117856206, 38048292, 26309842572) :=
  statsWU_of_cached (by decide) baseStats_93_42 plateStats_93_42 (by decide +kernel)

def baseRank_93_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData499
def tailRank_93_43 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData197
theorem rank_eq_93_43 : buildWUTables 93 43 = (baseRank_93_43, tailRank_93_43) := by decide +kernel
private theorem baseStats_93_43 : tailBase 93 43 = (104346, 6801938, 5587648, 480180844) := by decide +kernel
private theorem plateStats_93_43 : tailPlate 93 43 = (2244, 138402) := by decide +kernel
theorem groupStats_300_93_43 : statsWU 300 93 43 = (571098, 98518706, 34375264, 20185283404) :=
  statsWU_of_cached (by decide) baseStats_93_43 plateStats_93_43 (by decide +kernel)
theorem groupStats_325_93_43 : statsWU 325 93 43 = (627198, 116078006, 37835314, 25684261504) :=
  statsWU_of_cached (by decide) baseStats_93_43 plateStats_93_43 (by decide +kernel)
theorem groupStats_326_93_43 : statsWU 326 93 43 = (629442, 116809550, 37973716, 25922744848) :=
  statsWU_of_cached (by decide) baseStats_93_43 plateStats_93_43 (by decide +kernel)
theorem groupStats_327_93_43 : statsWU 327 93 43 = (631686, 117543338, 38112118, 26162693524) :=
  statsWU_of_cached (by decide) baseStats_93_43 plateStats_93_43 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece21

section BundlePiece22

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q22 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_93_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData500
def tailRank_93_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData203
theorem rank_eq_93_44 : buildWUTables 93 44 = (baseRank_93_44, tailRank_93_44) := by decide +kernel
private theorem baseStats_93_44 : tailBase 93 44 = (104625, 6821250, 5612880, 481568250) := by decide +kernel
private theorem plateStats_93_44 : tailPlate 93 44 = (2250, 138945) := by decide +kernel
theorem groupStats_266_93_44 : statsWU 266 93 44 = (496125, 77095500, 29789310, 14083518000) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_267_93_44 : statsWU 267 93 44 = (498375, 77696250, 29928255, 14243918250) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_268_93_44 : statsWU 268 93 44 = (500625, 78299250, 30067200, 14405522250) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_274_93_44 : statsWU 274 93 44 = (514125, 81964500, 30900870, 15400677000) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_282_93_44 : statsWU 282 93 44 = (532125, 86977500, 32012430, 16796892000) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_283_93_44 : statsWU 283 93 44 = (534375, 87614250, 32151375, 16977092250) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_284_93_44 : statsWU 284 93 44 = (536625, 88253250, 32290320, 17158568250) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_287_93_44 : statsWU 287 93 44 = (543375, 90183750, 32707155, 17710695750) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_290_93_44 : statsWU 290 93 44 = (550125, 92134500, 33123990, 18274467000) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_325_93_44 : statsWU 325 93 44 = (628875, 116389500, 37987065, 25753039500) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)
theorem groupStats_326_93_44 : statsWU 326 93 44 = (631125, 117123000, 38126010, 25992160500) :=
  statsWU_of_cached (by decide) baseStats_93_44 plateStats_93_44 (by decide +kernel)

def baseRank_93_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData501
def tailRank_93_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData211
theorem rank_eq_93_45 : buildWUTables 93 45 = (baseRank_93_45, tailRank_93_45) := by decide +kernel
private theorem baseStats_93_45 : tailBase 93 45 = (104811, 6834128, 5629894, 482493494) := by decide +kernel
private theorem plateStats_93_45 : tailPlate 93 45 = (2254, 139311) := by decide +kernel
theorem groupStats_243_93_45 : statsWU 243 93 45 = (445165, 64013600, 26665855, 10735317390) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_249_93_45 : statsWU 249 93 45 = (458689, 67347266, 27501721, 11557105504) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_265_93_45 : statsWU 265 93 45 = (494753, 76633746, 29730697, 13949140464) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_266_93_45 : statsWU 266 93 45 = (497007, 77233310, 29870008, 14108624488) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_267_93_45 : statsWU 267 93 45 = (499261, 77835128, 30009319, 14269309894) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_274_93_45 : statsWU 274 93 45 = (515039, 82110966, 30984496, 15428125104) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_281_93_45 : statsWU 281 93 45 = (530817, 86497250, 31959673, 16647575168) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_282_93_45 : statsWU 282 93 45 = (533071, 87132878, 32098984, 16826822264) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_283_93_45 : statsWU 283 93 45 = (535325, 87770760, 32238295, 17007342870) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_287_93_45 : statsWU 287 93 45 = (544341, 90344828, 32795539, 17742250554) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_288_93_45 : statsWU 288 93 45 = (546595, 90993980, 32934850, 17929206330) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)

def baseRank_93_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData502
def tailRank_93_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData218
theorem rank_eq_93_46 : buildWUTables 93 46 = (baseRank_93_46, tailRank_93_46) := by decide +kernel
private theorem baseStats_93_46 : tailBase 93 46 = (104904, 6840568, 5638496, 482956208) := by decide +kernel
private theorem plateStats_93_46 : tailPlate 93 46 = (2256, 139496) := by decide +kernel
theorem groupStats_265_93_46 : statsWU 265 93 46 = (495192, 76702120, 29771304, 13961552288) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_266_93_46 : statsWU 266 93 46 = (497448, 77302216, 29910800, 14121177824) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_267_93_46 : statsWU 267 93 46 = (499704, 77904568, 30050296, 14282005808) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_281_93_46 : statsWU 281 93 46 = (531288, 86574376, 32003240, 16662381344) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_282_93_46 : statsWU 282 93 46 = (533544, 87210568, 32142736, 16841787488) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_283_93_46 : statsWU 283 93 46 = (535800, 87849016, 32282232, 17022468272) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_287_93_46 : statsWU 287 93 46 = (544824, 90425368, 32840216, 17758028048) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_288_93_46 : statsWU 288 93 46 = (547080, 91075096, 32979712, 17945149712) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)
theorem groupStats_289_93_46 : statsWU 289 93 46 = (549336, 91727080, 33119208, 18133573088) :=
  statsWU_of_cached (by decide) baseStats_93_46 plateStats_93_46 (by decide +kernel)

def baseRank_93_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData502
def tailRank_93_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData218
theorem rank_eq_93_47 : buildWUTables 93 47 = (baseRank_93_47, tailRank_93_47) := by decide +kernel
private theorem baseStats_93_47 : tailBase 93 47 = (104904, 6840568, 5638496, 482956208) := by decide +kernel
private theorem plateStats_93_47 : tailPlate 93 47 = (2256, 139496) := by decide +kernel
theorem groupStats_265_93_47 : statsWU 265 93 47 = (495192, 76702120, 29771304, 13961552288) :=
  statsWU_of_cached (by decide) baseStats_93_47 plateStats_93_47 (by decide +kernel)
theorem groupStats_266_93_47 : statsWU 266 93 47 = (497448, 77302216, 29910800, 14121177824) :=
  statsWU_of_cached (by decide) baseStats_93_47 plateStats_93_47 (by decide +kernel)
theorem groupStats_267_93_47 : statsWU 267 93 47 = (499704, 77904568, 30050296, 14282005808) :=
  statsWU_of_cached (by decide) baseStats_93_47 plateStats_93_47 (by decide +kernel)
theorem groupStats_273_93_47 : statsWU 273 93 47 = (513240, 81566056, 30887272, 15272477792) :=
  statsWU_of_cached (by decide) baseStats_93_47 plateStats_93_47 (by decide +kernel)
theorem groupStats_289_93_47 : statsWU 289 93 47 = (549336, 91727080, 33119208, 18133573088) :=
  statsWU_of_cached (by decide) baseStats_93_47 plateStats_93_47 (by decide +kernel)

def baseRank_94_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData503
def tailRank_94_44 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData204
theorem rank_eq_94_44 : buildWUTables 94 44 = (baseRank_94_44, tailRank_94_44) := by decide +kernel
private theorem baseStats_94_44 : tailBase 94 44 = (107865, 7108380, 5844885, 507263850) := by decide +kernel
private theorem plateStats_94_44 : tailPlate 94 44 = (2295, 143175) := by decide +kernel
theorem groupStats_264_94_44 : statsWU 264 94 44 = (500310, 77356035, 30327810, 14037851745) :=
  statsWU_of_cached (by decide) baseStats_94_44 plateStats_94_44 (by decide +kernel)
theorem groupStats_265_94_44 : statsWU 265 94 44 = (502605, 77964210, 30470985, 14199018120) :=
  statsWU_of_cached (by decide) baseStats_94_44 plateStats_94_44 (by decide +kernel)
theorem groupStats_278_94_44 : statsWU 278 94 44 = (532440, 86079330, 32332260, 16406748450) :=
  statsWU_of_cached (by decide) baseStats_94_44 plateStats_94_44 (by decide +kernel)
theorem groupStats_279_94_44 : statsWU 279 94 44 = (534735, 86719635, 32475435, 16585393545) :=
  statsWU_of_cached (by decide) baseStats_94_44 plateStats_94_44 (by decide +kernel)
theorem groupStats_280_94_44 : statsWU 280 94 44 = (537030, 87362235, 32618610, 16765321545) :=
  statsWU_of_cached (by decide) baseStats_94_44 plateStats_94_44 (by decide +kernel)
theorem groupStats_281_94_44 : statsWU 281 94 44 = (539325, 88007130, 32761785, 16946537040) :=
  statsWU_of_cached (by decide) baseStats_94_44 plateStats_94_44 (by decide +kernel)
theorem groupStats_287_94_44 : statsWU 287 94 44 = (553095, 91924695, 33620835, 18061124445) :=
  statsWU_of_cached (by decide) baseStats_94_44 plateStats_94_44 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece22

section BundlePiece23

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.ClosingRegularCache7045

open BTree renaming node → n, leaf → l
private abbrev q23 (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

def baseRank_94_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData504
def tailRank_94_45 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData212
theorem rank_eq_94_45 : buildWUTables 94 45 = (baseRank_94_45, tailRank_94_45) := by decide +kernel
private theorem baseStats_94_45 : tailBase 94 45 = (108100, 7124825, 5866495, 508458125) := by decide +kernel
private theorem plateStats_94_45 : tailPlate 94 45 = (2300, 143635) := by decide +kernel
theorem groupStats_265_94_45 : statsWU 265 94 45 = (503700, 78135025, 30571715, 14230041925) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_269_94_45 : statsWU 269 94 45 = (512900, 80596025, 31146255, 14888370925) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_270_94_45 : statsWU 270 94 45 = (515200, 81217025, 31289890, 15056040925) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_271_94_45 : statsWU 271 94 45 = (517500, 81840325, 31433525, 15224955225) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_277_94_45 : statsWU 277 94 45 = (531300, 85628425, 32295335, 16264828925) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_278_94_45 : statsWU 278 94 45 = (533600, 86267825, 32438970, 16442582125) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_279_94_45 : statsWU 279 94 45 = (535900, 86909525, 32582605, 16621616425) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_280_94_45 : statsWU 280 94 45 = (538200, 87553525, 32726240, 16801936425) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_281_94_45 : statsWU 281 94 45 = (540500, 88199825, 32869875, 16983546725) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_285_94_45 : statsWU 285 94 45 = (549700, 90808025, 33444415, 17722982925) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_287_94_45 : statsWU 287 94 45 = (554300, 92125925, 33731685, 18100562425) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)

def baseRank_94_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData505
def tailRank_94_46 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData219
theorem rank_eq_94_46 : buildWUTables 94 46 = (baseRank_94_46, tailRank_94_46) := by decide +kernel
private theorem baseStats_94_46 : tailBase 94 46 = (108241, 7134694, 5879606, 509174876) := by decide +kernel
private theorem plateStats_94_46 : tailPlate 94 46 = (2303, 143914) := by decide +kernel
theorem groupStats_264_94_46 : statsWU 264 94 46 = (502054, 77627221, 30488900, 14086928219) :=
  statsWU_of_cached (by decide) baseStats_94_46 plateStats_94_46 (by decide +kernel)
theorem groupStats_265_94_46 : statsWU 265 94 46 = (504357, 78237516, 30632814, 14248656394) :=
  statsWU_of_cached (by decide) baseStats_94_46 plateStats_94_46 (by decide +kernel)
theorem groupStats_269_94_46 : statsWU 269 94 46 = (513569, 80701726, 31208470, 14907844084) :=
  statsWU_of_cached (by decide) baseStats_94_46 plateStats_94_46 (by decide +kernel)
theorem groupStats_277_94_46 : statsWU 277 94 46 = (531993, 85740690, 32359782, 16286097464) :=
  statsWU_of_cached (by decide) baseStats_94_46 plateStats_94_46 (by decide +kernel)
theorem groupStats_278_94_46 : statsWU 278 94 46 = (534296, 86380924, 32503696, 16464082516) :=
  statsWU_of_cached (by decide) baseStats_94_46 plateStats_94_46 (by decide +kernel)
theorem groupStats_279_94_46 : statsWU 279 94 46 = (536599, 87023461, 32647610, 16643350339) :=
  statsWU_of_cached (by decide) baseStats_94_46 plateStats_94_46 (by decide +kernel)
theorem groupStats_280_94_46 : statsWU 280 94 46 = (538902, 87668301, 32791524, 16823905539) :=
  statsWU_of_cached (by decide) baseStats_94_46 plateStats_94_46 (by decide +kernel)

def baseRank_94_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData506
def tailRank_94_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData224
theorem rank_eq_94_47 : buildWUTables 94 47 = (baseRank_94_47, tailRank_94_47) := by decide +kernel
private theorem baseStats_94_47 : tailBase 94 47 = (108288, 7137984, 5884024, 509413824) := by decide +kernel
private theorem plateStats_94_47 : tailPlate 94 47 = (2304, 144008) := by decide +kernel
theorem groupStats_264_94_47 : statsWU 264 94 47 = (502272, 77661120, 30509392, 14093062848) :=
  statsWU_of_cached (by decide) baseStats_94_47 plateStats_94_47 (by decide +kernel)
theorem groupStats_268_94_47 : statsWU 268 94 47 = (511488, 80117184, 31085424, 14747615424) :=
  statsWU_of_cached (by decide) baseStats_94_47 plateStats_94_47 (by decide +kernel)
theorem groupStats_269_94_47 : statsWU 269 94 47 = (513792, 80736960, 31229432, 14914335168) :=
  statsWU_of_cached (by decide) baseStats_94_47 plateStats_94_47 (by decide +kernel)
theorem groupStats_284_94_47 : statsWU 284 94 47 = (548352, 90310080, 33389552, 17566734528) :=
  statsWU_of_cached (by decide) baseStats_94_47 plateStats_94_47 (by decide +kernel)
theorem groupStats_318_94_47 : statsWU 318 94 47 = (626688, 113928384, 38285824, 24695193024) :=
  statsWU_of_cached (by decide) baseStats_94_47 plateStats_94_47 (by decide +kernel)

def baseRank_94_48 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData506
def tailRank_94_48 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData224
theorem rank_eq_94_48 : buildWUTables 94 48 = (baseRank_94_48, tailRank_94_48) := by decide +kernel
private theorem baseStats_94_48 : tailBase 94 48 = (108288, 7137984, 5884024, 509413824) := by decide +kernel
private theorem plateStats_94_48 : tailPlate 94 48 = (2304, 144008) := by decide +kernel
theorem groupStats_316_94_48 : statsWU 316 94 48 = (622080, 112465344, 37997808, 24230676672) :=
  statsWU_of_cached (by decide) baseStats_94_48 plateStats_94_48 (by decide +kernel)
theorem groupStats_317_94_48 : statsWU 317 94 48 = (624384, 113195712, 38141816, 24462203328) :=
  statsWU_of_cached (by decide) baseStats_94_48 plateStats_94_48 (by decide +kernel)
theorem groupStats_318_94_48 : statsWU 318 94 48 = (626688, 113928384, 38285824, 24695193024) :=
  statsWU_of_cached (by decide) baseStats_94_48 plateStats_94_48 (by decide +kernel)

def baseRank_94_49 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData506
def tailRank_94_49 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData224
theorem rank_eq_94_49 : buildWUTables 94 49 = (baseRank_94_49, tailRank_94_49) := by decide +kernel
private theorem baseStats_94_49 : tailBase 94 49 = (108288, 7137984, 5884024, 509413824) := by decide +kernel
private theorem plateStats_94_49 : tailPlate 94 49 = (2304, 144008) := by decide +kernel
theorem groupStats_316_94_49 : statsWU 316 94 49 = (622080, 112465344, 37997808, 24230676672) :=
  statsWU_of_cached (by decide) baseStats_94_49 plateStats_94_49 (by decide +kernel)
theorem groupStats_317_94_49 : statsWU 317 94 49 = (624384, 113195712, 38141816, 24462203328) :=
  statsWU_of_cached (by decide) baseStats_94_49 plateStats_94_49 (by decide +kernel)
theorem groupStats_318_94_49 : statsWU 318 94 49 = (626688, 113928384, 38285824, 24695193024) :=
  statsWU_of_cached (by decide) baseStats_94_49 plateStats_94_49 (by decide +kernel)


end Koala7000.Anchor25QCert.ClosingRegularCache7045

end BundlePiece23
