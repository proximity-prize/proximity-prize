import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle006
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

private theorem baseStats_94_46 : tailBase 94 46 = (108241, 7134694, 5879606, 509174876) := by decide +kernel
private theorem plateStats_94_46 : tailPlate 94 46 = (2303, 143914) := by decide +kernel
theorem groupStats_281_94_46 : statsWU 281 94 46 = (541205, 88315444, 32935438, 17005752722) :=
  statsWU_of_cached (by decide) baseStats_94_46 plateStats_94_46 (by decide +kernel)

private theorem baseStats_95_46 : tailBase 95 46 = (111625, 7436575, 6126215, 536400425) := by decide +kernel
private theorem plateStats_95_46 : tailPlate 95 46 = (2350, 148379) := by decide +kernel
theorem groupStats_295_95_46 : statsWU 295 95 46 = (583975, 99544825, 35950394, 20087754175) :=
  statsWU_of_cached (by decide) baseStats_95_46 plateStats_95_46 (by decide +kernel)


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

private theorem baseStats_96_45 : tailBase 96 45 = (114816, 7729150, 6355820, 563384770) := by decide +kernel
private theorem plateStats_96_45 : tailPlate 96 45 = (2392, 152421) := by decide +kernel
theorem groupStats_291_96_45 : statsWU 291 96 45 = (583648, 98448142, 36230336, 19618358162) :=
  statsWU_of_cached (by decide) baseStats_96_45 plateStats_96_45 (by decide +kernel)

private theorem baseStats_96_46 : tailBase 96 46 = (115056, 7746305, 6378370, 564657295) := by decide +kernel
private theorem plateStats_96_46 : tailPlate 96 46 = (2397, 152891) := by decide +kernel
theorem groupStats_291_96_46 : statsWU 291 96 46 = (584868, 98654927, 36345006, 19659461317) :=
  statsWU_of_cached (by decide) baseStats_96_46 plateStats_96_46 (by decide +kernel)
theorem groupStats_293_96_46 : statsWU 293 96 46 = (589662, 100057172, 36650788, 20069619178) :=
  statsWU_of_cached (by decide) baseStats_96_46 plateStats_96_46 (by decide +kernel)

def baseRank_96_48 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData141
def tailRank_96_48 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData40
theorem rank_eq_96_48 : buildWUTables 96 48 = (baseRank_96_48, tailRank_96_48) := by decide +kernel
private theorem baseStats_96_48 : tailBase 96 48 = (115248, 7760032, 6396656, 565675600) := by decide +kernel
private theorem plateStats_96_48 : tailPlate 96 48 = (2401, 153272) := by decide +kernel
theorem groupStats_282_96_48 : statsWU 282 96 48 = (564235, 92618575, 35058520, 17912288345) :=
  statsWU_of_cached (by decide) baseStats_96_48 plateStats_96_48 (by decide +kernel)
theorem groupStats_283_96_48 : statsWU 283 96 48 = (566636, 93298058, 35211792, 18104582034) :=
  statsWU_of_cached (by decide) baseStats_96_48 plateStats_96_48 (by decide +kernel)
theorem groupStats_284_96_48 : statsWU 284 96 48 = (569037, 93979942, 35365064, 18298237090) :=
  statsWU_of_cached (by decide) baseStats_96_48 plateStats_96_48 (by decide +kernel)
theorem groupStats_285_96_48 : statsWU 285 96 48 = (571438, 94664227, 35518336, 18493258315) :=
  statsWU_of_cached (by decide) baseStats_96_48 plateStats_96_48 (by decide +kernel)
theorem groupStats_286_96_48 : statsWU 286 96 48 = (573839, 95350913, 35671608, 18689650511) :=
  statsWU_of_cached (by decide) baseStats_96_48 plateStats_96_48 (by decide +kernel)
theorem groupStats_287_96_48 : statsWU 287 96 48 = (576240, 96040000, 35824880, 18887418480) :=
  statsWU_of_cached (by decide) baseStats_96_48 plateStats_96_48 (by decide +kernel)
theorem groupStats_290_96_48 : statsWU 290 96 48 = (583443, 98121667, 36284696, 19489025045) :=
  statsWU_of_cached (by decide) baseStats_96_48 plateStats_96_48 (by decide +kernel)
theorem groupStats_291_96_48 : statsWU 291 96 48 = (585844, 98820358, 36437968, 19692344126) :=
  statsWU_of_cached (by decide) baseStats_96_48 plateStats_96_48 (by decide +kernel)
theorem groupStats_292_96_48 : statsWU 292 96 48 = (588245, 99521450, 36591240, 19897062990) :=
  statsWU_of_cached (by decide) baseStats_96_48 plateStats_96_48 (by decide +kernel)
theorem groupStats_293_96_48 : statsWU 293 96 48 = (590646, 100224943, 36744512, 20103186439) :=
  statsWU_of_cached (by decide) baseStats_96_48 plateStats_96_48 (by decide +kernel)
theorem groupStats_294_96_48 : statsWU 294 96 48 = (593047, 100930837, 36897784, 20310719275) :=
  statsWU_of_cached (by decide) baseStats_96_48 plateStats_96_48 (by decide +kernel)
theorem groupStats_295_96_48 : statsWU 295 96 48 = (595448, 101639132, 37051056, 20519666300) :=
  statsWU_of_cached (by decide) baseStats_96_48 plateStats_96_48 (by decide +kernel)
theorem groupStats_296_96_48 : statsWU 296 96 48 = (597849, 102349828, 37204328, 20730032316) :=
  statsWU_of_cached (by decide) baseStats_96_48 plateStats_96_48 (by decide +kernel)
theorem groupStats_297_96_48 : statsWU 297 96 48 = (600250, 103062925, 37357600, 20941822125) :=
  statsWU_of_cached (by decide) baseStats_96_48 plateStats_96_48 (by decide +kernel)
theorem groupStats_298_96_48 : statsWU 298 96 48 = (602651, 103778423, 37510872, 21155040529) :=
  statsWU_of_cached (by decide) baseStats_96_48 plateStats_96_48 (by decide +kernel)
theorem groupStats_299_96_48 : statsWU 299 96 48 = (605052, 104496322, 37664144, 21369692330) :=
  statsWU_of_cached (by decide) baseStats_96_48 plateStats_96_48 (by decide +kernel)
theorem groupStats_300_96_48 : statsWU 300 96 48 = (607453, 105216622, 37817416, 21585782330) :=
  statsWU_of_cached (by decide) baseStats_96_48 plateStats_96_48 (by decide +kernel)
theorem groupStats_301_96_48 : statsWU 301 96 48 = (609854, 105939323, 37970688, 21803315331) :=
  statsWU_of_cached (by decide) baseStats_96_48 plateStats_96_48 (by decide +kernel)
theorem groupStats_302_96_48 : statsWU 302 96 48 = (612255, 106664425, 38123960, 22022296135) :=
  statsWU_of_cached (by decide) baseStats_96_48 plateStats_96_48 (by decide +kernel)
theorem groupStats_303_96_48 : statsWU 303 96 48 = (614656, 107391928, 38277232, 22242729544) :=
  statsWU_of_cached (by decide) baseStats_96_48 plateStats_96_48 (by decide +kernel)
theorem groupStats_304_96_48 : statsWU 304 96 48 = (617057, 108121832, 38430504, 22464620360) :=
  statsWU_of_cached (by decide) baseStats_96_48 plateStats_96_48 (by decide +kernel)
theorem groupStats_305_96_48 : statsWU 305 96 48 = (619458, 108854137, 38583776, 22687973385) :=
  statsWU_of_cached (by decide) baseStats_96_48 plateStats_96_48 (by decide +kernel)
theorem groupStats_306_96_48 : statsWU 306 96 48 = (621859, 109588843, 38737048, 22912793421) :=
  statsWU_of_cached (by decide) baseStats_96_48 plateStats_96_48 (by decide +kernel)
theorem groupStats_307_96_48 : statsWU 307 96 48 = (624260, 110325950, 38890320, 23139085270) :=
  statsWU_of_cached (by decide) baseStats_96_48 plateStats_96_48 (by decide +kernel)
theorem groupStats_308_96_48 : statsWU 308 96 48 = (626661, 111065458, 39043592, 23366853734) :=
  statsWU_of_cached (by decide) baseStats_96_48 plateStats_96_48 (by decide +kernel)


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

def baseRank_96_49 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData141
def tailRank_96_49 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData40
theorem rank_eq_96_49 : buildWUTables 96 49 = (baseRank_96_49, tailRank_96_49) := by decide +kernel
private theorem baseStats_96_49 : tailBase 96 49 = (115248, 7760032, 6396656, 565675600) := by decide +kernel
private theorem plateStats_96_49 : tailPlate 96 49 = (2401, 153272) := by decide +kernel
theorem groupStats_282_96_49 : statsWU 282 96 49 = (564235, 92618575, 35058520, 17912288345) :=
  statsWU_of_cached (by decide) baseStats_96_49 plateStats_96_49 (by decide +kernel)
theorem groupStats_283_96_49 : statsWU 283 96 49 = (566636, 93298058, 35211792, 18104582034) :=
  statsWU_of_cached (by decide) baseStats_96_49 plateStats_96_49 (by decide +kernel)
theorem groupStats_284_96_49 : statsWU 284 96 49 = (569037, 93979942, 35365064, 18298237090) :=
  statsWU_of_cached (by decide) baseStats_96_49 plateStats_96_49 (by decide +kernel)
theorem groupStats_285_96_49 : statsWU 285 96 49 = (571438, 94664227, 35518336, 18493258315) :=
  statsWU_of_cached (by decide) baseStats_96_49 plateStats_96_49 (by decide +kernel)
theorem groupStats_286_96_49 : statsWU 286 96 49 = (573839, 95350913, 35671608, 18689650511) :=
  statsWU_of_cached (by decide) baseStats_96_49 plateStats_96_49 (by decide +kernel)
theorem groupStats_287_96_49 : statsWU 287 96 49 = (576240, 96040000, 35824880, 18887418480) :=
  statsWU_of_cached (by decide) baseStats_96_49 plateStats_96_49 (by decide +kernel)
theorem groupStats_290_96_49 : statsWU 290 96 49 = (583443, 98121667, 36284696, 19489025045) :=
  statsWU_of_cached (by decide) baseStats_96_49 plateStats_96_49 (by decide +kernel)
theorem groupStats_291_96_49 : statsWU 291 96 49 = (585844, 98820358, 36437968, 19692344126) :=
  statsWU_of_cached (by decide) baseStats_96_49 plateStats_96_49 (by decide +kernel)
theorem groupStats_292_96_49 : statsWU 292 96 49 = (588245, 99521450, 36591240, 19897062990) :=
  statsWU_of_cached (by decide) baseStats_96_49 plateStats_96_49 (by decide +kernel)
theorem groupStats_293_96_49 : statsWU 293 96 49 = (590646, 100224943, 36744512, 20103186439) :=
  statsWU_of_cached (by decide) baseStats_96_49 plateStats_96_49 (by decide +kernel)
theorem groupStats_294_96_49 : statsWU 294 96 49 = (593047, 100930837, 36897784, 20310719275) :=
  statsWU_of_cached (by decide) baseStats_96_49 plateStats_96_49 (by decide +kernel)
theorem groupStats_295_96_49 : statsWU 295 96 49 = (595448, 101639132, 37051056, 20519666300) :=
  statsWU_of_cached (by decide) baseStats_96_49 plateStats_96_49 (by decide +kernel)
theorem groupStats_296_96_49 : statsWU 296 96 49 = (597849, 102349828, 37204328, 20730032316) :=
  statsWU_of_cached (by decide) baseStats_96_49 plateStats_96_49 (by decide +kernel)
theorem groupStats_297_96_49 : statsWU 297 96 49 = (600250, 103062925, 37357600, 20941822125) :=
  statsWU_of_cached (by decide) baseStats_96_49 plateStats_96_49 (by decide +kernel)
theorem groupStats_298_96_49 : statsWU 298 96 49 = (602651, 103778423, 37510872, 21155040529) :=
  statsWU_of_cached (by decide) baseStats_96_49 plateStats_96_49 (by decide +kernel)
theorem groupStats_299_96_49 : statsWU 299 96 49 = (605052, 104496322, 37664144, 21369692330) :=
  statsWU_of_cached (by decide) baseStats_96_49 plateStats_96_49 (by decide +kernel)
theorem groupStats_300_96_49 : statsWU 300 96 49 = (607453, 105216622, 37817416, 21585782330) :=
  statsWU_of_cached (by decide) baseStats_96_49 plateStats_96_49 (by decide +kernel)
theorem groupStats_301_96_49 : statsWU 301 96 49 = (609854, 105939323, 37970688, 21803315331) :=
  statsWU_of_cached (by decide) baseStats_96_49 plateStats_96_49 (by decide +kernel)
theorem groupStats_302_96_49 : statsWU 302 96 49 = (612255, 106664425, 38123960, 22022296135) :=
  statsWU_of_cached (by decide) baseStats_96_49 plateStats_96_49 (by decide +kernel)
theorem groupStats_303_96_49 : statsWU 303 96 49 = (614656, 107391928, 38277232, 22242729544) :=
  statsWU_of_cached (by decide) baseStats_96_49 plateStats_96_49 (by decide +kernel)
theorem groupStats_304_96_49 : statsWU 304 96 49 = (617057, 108121832, 38430504, 22464620360) :=
  statsWU_of_cached (by decide) baseStats_96_49 plateStats_96_49 (by decide +kernel)
theorem groupStats_305_96_49 : statsWU 305 96 49 = (619458, 108854137, 38583776, 22687973385) :=
  statsWU_of_cached (by decide) baseStats_96_49 plateStats_96_49 (by decide +kernel)
theorem groupStats_306_96_49 : statsWU 306 96 49 = (621859, 109588843, 38737048, 22912793421) :=
  statsWU_of_cached (by decide) baseStats_96_49 plateStats_96_49 (by decide +kernel)
theorem groupStats_307_96_49 : statsWU 307 96 49 = (624260, 110325950, 38890320, 23139085270) :=
  statsWU_of_cached (by decide) baseStats_96_49 plateStats_96_49 (by decide +kernel)

def baseRank_96_50 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData141
def tailRank_96_50 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData40
theorem rank_eq_96_50 : buildWUTables 96 50 = (baseRank_96_50, tailRank_96_50) := by decide +kernel
private theorem baseStats_96_50 : tailBase 96 50 = (115248, 7760032, 6396656, 565675600) := by decide +kernel
private theorem plateStats_96_50 : tailPlate 96 50 = (2401, 153272) := by decide +kernel
theorem groupStats_282_96_50 : statsWU 282 96 50 = (564235, 92618575, 35058520, 17912288345) :=
  statsWU_of_cached (by decide) baseStats_96_50 plateStats_96_50 (by decide +kernel)
theorem groupStats_283_96_50 : statsWU 283 96 50 = (566636, 93298058, 35211792, 18104582034) :=
  statsWU_of_cached (by decide) baseStats_96_50 plateStats_96_50 (by decide +kernel)
theorem groupStats_284_96_50 : statsWU 284 96 50 = (569037, 93979942, 35365064, 18298237090) :=
  statsWU_of_cached (by decide) baseStats_96_50 plateStats_96_50 (by decide +kernel)
theorem groupStats_285_96_50 : statsWU 285 96 50 = (571438, 94664227, 35518336, 18493258315) :=
  statsWU_of_cached (by decide) baseStats_96_50 plateStats_96_50 (by decide +kernel)
theorem groupStats_286_96_50 : statsWU 286 96 50 = (573839, 95350913, 35671608, 18689650511) :=
  statsWU_of_cached (by decide) baseStats_96_50 plateStats_96_50 (by decide +kernel)
theorem groupStats_287_96_50 : statsWU 287 96 50 = (576240, 96040000, 35824880, 18887418480) :=
  statsWU_of_cached (by decide) baseStats_96_50 plateStats_96_50 (by decide +kernel)
theorem groupStats_290_96_50 : statsWU 290 96 50 = (583443, 98121667, 36284696, 19489025045) :=
  statsWU_of_cached (by decide) baseStats_96_50 plateStats_96_50 (by decide +kernel)
theorem groupStats_291_96_50 : statsWU 291 96 50 = (585844, 98820358, 36437968, 19692344126) :=
  statsWU_of_cached (by decide) baseStats_96_50 plateStats_96_50 (by decide +kernel)
theorem groupStats_292_96_50 : statsWU 292 96 50 = (588245, 99521450, 36591240, 19897062990) :=
  statsWU_of_cached (by decide) baseStats_96_50 plateStats_96_50 (by decide +kernel)
theorem groupStats_293_96_50 : statsWU 293 96 50 = (590646, 100224943, 36744512, 20103186439) :=
  statsWU_of_cached (by decide) baseStats_96_50 plateStats_96_50 (by decide +kernel)
theorem groupStats_294_96_50 : statsWU 294 96 50 = (593047, 100930837, 36897784, 20310719275) :=
  statsWU_of_cached (by decide) baseStats_96_50 plateStats_96_50 (by decide +kernel)
theorem groupStats_295_96_50 : statsWU 295 96 50 = (595448, 101639132, 37051056, 20519666300) :=
  statsWU_of_cached (by decide) baseStats_96_50 plateStats_96_50 (by decide +kernel)
theorem groupStats_296_96_50 : statsWU 296 96 50 = (597849, 102349828, 37204328, 20730032316) :=
  statsWU_of_cached (by decide) baseStats_96_50 plateStats_96_50 (by decide +kernel)
theorem groupStats_297_96_50 : statsWU 297 96 50 = (600250, 103062925, 37357600, 20941822125) :=
  statsWU_of_cached (by decide) baseStats_96_50 plateStats_96_50 (by decide +kernel)
theorem groupStats_298_96_50 : statsWU 298 96 50 = (602651, 103778423, 37510872, 21155040529) :=
  statsWU_of_cached (by decide) baseStats_96_50 plateStats_96_50 (by decide +kernel)
theorem groupStats_299_96_50 : statsWU 299 96 50 = (605052, 104496322, 37664144, 21369692330) :=
  statsWU_of_cached (by decide) baseStats_96_50 plateStats_96_50 (by decide +kernel)
theorem groupStats_300_96_50 : statsWU 300 96 50 = (607453, 105216622, 37817416, 21585782330) :=
  statsWU_of_cached (by decide) baseStats_96_50 plateStats_96_50 (by decide +kernel)
theorem groupStats_301_96_50 : statsWU 301 96 50 = (609854, 105939323, 37970688, 21803315331) :=
  statsWU_of_cached (by decide) baseStats_96_50 plateStats_96_50 (by decide +kernel)
theorem groupStats_302_96_50 : statsWU 302 96 50 = (612255, 106664425, 38123960, 22022296135) :=
  statsWU_of_cached (by decide) baseStats_96_50 plateStats_96_50 (by decide +kernel)
theorem groupStats_303_96_50 : statsWU 303 96 50 = (614656, 107391928, 38277232, 22242729544) :=
  statsWU_of_cached (by decide) baseStats_96_50 plateStats_96_50 (by decide +kernel)
theorem groupStats_304_96_50 : statsWU 304 96 50 = (617057, 108121832, 38430504, 22464620360) :=
  statsWU_of_cached (by decide) baseStats_96_50 plateStats_96_50 (by decide +kernel)
theorem groupStats_305_96_50 : statsWU 305 96 50 = (619458, 108854137, 38583776, 22687973385) :=
  statsWU_of_cached (by decide) baseStats_96_50 plateStats_96_50 (by decide +kernel)
theorem groupStats_306_96_50 : statsWU 306 96 50 = (621859, 109588843, 38737048, 22912793421) :=
  statsWU_of_cached (by decide) baseStats_96_50 plateStats_96_50 (by decide +kernel)
theorem groupStats_307_96_50 : statsWU 307 96 50 = (624260, 110325950, 38890320, 23139085270) :=
  statsWU_of_cached (by decide) baseStats_96_50 plateStats_96_50 (by decide +kernel)

def baseRank_96_51 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData141
def tailRank_96_51 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData40
theorem rank_eq_96_51 : buildWUTables 96 51 = (baseRank_96_51, tailRank_96_51) := by decide +kernel
private theorem baseStats_96_51 : tailBase 96 51 = (115248, 7760032, 6396656, 565675600) := by decide +kernel
private theorem plateStats_96_51 : tailPlate 96 51 = (2401, 153272) := by decide +kernel
theorem groupStats_282_96_51 : statsWU 282 96 51 = (564235, 92618575, 35058520, 17912288345) :=
  statsWU_of_cached (by decide) baseStats_96_51 plateStats_96_51 (by decide +kernel)
theorem groupStats_283_96_51 : statsWU 283 96 51 = (566636, 93298058, 35211792, 18104582034) :=
  statsWU_of_cached (by decide) baseStats_96_51 plateStats_96_51 (by decide +kernel)
theorem groupStats_284_96_51 : statsWU 284 96 51 = (569037, 93979942, 35365064, 18298237090) :=
  statsWU_of_cached (by decide) baseStats_96_51 plateStats_96_51 (by decide +kernel)
theorem groupStats_285_96_51 : statsWU 285 96 51 = (571438, 94664227, 35518336, 18493258315) :=
  statsWU_of_cached (by decide) baseStats_96_51 plateStats_96_51 (by decide +kernel)
theorem groupStats_286_96_51 : statsWU 286 96 51 = (573839, 95350913, 35671608, 18689650511) :=
  statsWU_of_cached (by decide) baseStats_96_51 plateStats_96_51 (by decide +kernel)
theorem groupStats_287_96_51 : statsWU 287 96 51 = (576240, 96040000, 35824880, 18887418480) :=
  statsWU_of_cached (by decide) baseStats_96_51 plateStats_96_51 (by decide +kernel)
theorem groupStats_290_96_51 : statsWU 290 96 51 = (583443, 98121667, 36284696, 19489025045) :=
  statsWU_of_cached (by decide) baseStats_96_51 plateStats_96_51 (by decide +kernel)
theorem groupStats_291_96_51 : statsWU 291 96 51 = (585844, 98820358, 36437968, 19692344126) :=
  statsWU_of_cached (by decide) baseStats_96_51 plateStats_96_51 (by decide +kernel)
theorem groupStats_292_96_51 : statsWU 292 96 51 = (588245, 99521450, 36591240, 19897062990) :=
  statsWU_of_cached (by decide) baseStats_96_51 plateStats_96_51 (by decide +kernel)
theorem groupStats_293_96_51 : statsWU 293 96 51 = (590646, 100224943, 36744512, 20103186439) :=
  statsWU_of_cached (by decide) baseStats_96_51 plateStats_96_51 (by decide +kernel)
theorem groupStats_294_96_51 : statsWU 294 96 51 = (593047, 100930837, 36897784, 20310719275) :=
  statsWU_of_cached (by decide) baseStats_96_51 plateStats_96_51 (by decide +kernel)
theorem groupStats_295_96_51 : statsWU 295 96 51 = (595448, 101639132, 37051056, 20519666300) :=
  statsWU_of_cached (by decide) baseStats_96_51 plateStats_96_51 (by decide +kernel)
theorem groupStats_296_96_51 : statsWU 296 96 51 = (597849, 102349828, 37204328, 20730032316) :=
  statsWU_of_cached (by decide) baseStats_96_51 plateStats_96_51 (by decide +kernel)
theorem groupStats_297_96_51 : statsWU 297 96 51 = (600250, 103062925, 37357600, 20941822125) :=
  statsWU_of_cached (by decide) baseStats_96_51 plateStats_96_51 (by decide +kernel)
theorem groupStats_298_96_51 : statsWU 298 96 51 = (602651, 103778423, 37510872, 21155040529) :=
  statsWU_of_cached (by decide) baseStats_96_51 plateStats_96_51 (by decide +kernel)
theorem groupStats_299_96_51 : statsWU 299 96 51 = (605052, 104496322, 37664144, 21369692330) :=
  statsWU_of_cached (by decide) baseStats_96_51 plateStats_96_51 (by decide +kernel)
theorem groupStats_300_96_51 : statsWU 300 96 51 = (607453, 105216622, 37817416, 21585782330) :=
  statsWU_of_cached (by decide) baseStats_96_51 plateStats_96_51 (by decide +kernel)
theorem groupStats_301_96_51 : statsWU 301 96 51 = (609854, 105939323, 37970688, 21803315331) :=
  statsWU_of_cached (by decide) baseStats_96_51 plateStats_96_51 (by decide +kernel)
theorem groupStats_302_96_51 : statsWU 302 96 51 = (612255, 106664425, 38123960, 22022296135) :=
  statsWU_of_cached (by decide) baseStats_96_51 plateStats_96_51 (by decide +kernel)
theorem groupStats_303_96_51 : statsWU 303 96 51 = (614656, 107391928, 38277232, 22242729544) :=
  statsWU_of_cached (by decide) baseStats_96_51 plateStats_96_51 (by decide +kernel)
theorem groupStats_304_96_51 : statsWU 304 96 51 = (617057, 108121832, 38430504, 22464620360) :=
  statsWU_of_cached (by decide) baseStats_96_51 plateStats_96_51 (by decide +kernel)
theorem groupStats_305_96_51 : statsWU 305 96 51 = (619458, 108854137, 38583776, 22687973385) :=
  statsWU_of_cached (by decide) baseStats_96_51 plateStats_96_51 (by decide +kernel)
theorem groupStats_306_96_51 : statsWU 306 96 51 = (621859, 109588843, 38737048, 22912793421) :=
  statsWU_of_cached (by decide) baseStats_96_51 plateStats_96_51 (by decide +kernel)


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

def baseRank_96_52 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData141
def tailRank_96_52 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData40
theorem rank_eq_96_52 : buildWUTables 96 52 = (baseRank_96_52, tailRank_96_52) := by decide +kernel
private theorem baseStats_96_52 : tailBase 96 52 = (115248, 7760032, 6396656, 565675600) := by decide +kernel
private theorem plateStats_96_52 : tailPlate 96 52 = (2401, 153272) := by decide +kernel
theorem groupStats_282_96_52 : statsWU 282 96 52 = (564235, 92618575, 35058520, 17912288345) :=
  statsWU_of_cached (by decide) baseStats_96_52 plateStats_96_52 (by decide +kernel)
theorem groupStats_283_96_52 : statsWU 283 96 52 = (566636, 93298058, 35211792, 18104582034) :=
  statsWU_of_cached (by decide) baseStats_96_52 plateStats_96_52 (by decide +kernel)
theorem groupStats_284_96_52 : statsWU 284 96 52 = (569037, 93979942, 35365064, 18298237090) :=
  statsWU_of_cached (by decide) baseStats_96_52 plateStats_96_52 (by decide +kernel)
theorem groupStats_285_96_52 : statsWU 285 96 52 = (571438, 94664227, 35518336, 18493258315) :=
  statsWU_of_cached (by decide) baseStats_96_52 plateStats_96_52 (by decide +kernel)
theorem groupStats_286_96_52 : statsWU 286 96 52 = (573839, 95350913, 35671608, 18689650511) :=
  statsWU_of_cached (by decide) baseStats_96_52 plateStats_96_52 (by decide +kernel)
theorem groupStats_287_96_52 : statsWU 287 96 52 = (576240, 96040000, 35824880, 18887418480) :=
  statsWU_of_cached (by decide) baseStats_96_52 plateStats_96_52 (by decide +kernel)
theorem groupStats_290_96_52 : statsWU 290 96 52 = (583443, 98121667, 36284696, 19489025045) :=
  statsWU_of_cached (by decide) baseStats_96_52 plateStats_96_52 (by decide +kernel)
theorem groupStats_291_96_52 : statsWU 291 96 52 = (585844, 98820358, 36437968, 19692344126) :=
  statsWU_of_cached (by decide) baseStats_96_52 plateStats_96_52 (by decide +kernel)
theorem groupStats_292_96_52 : statsWU 292 96 52 = (588245, 99521450, 36591240, 19897062990) :=
  statsWU_of_cached (by decide) baseStats_96_52 plateStats_96_52 (by decide +kernel)
theorem groupStats_293_96_52 : statsWU 293 96 52 = (590646, 100224943, 36744512, 20103186439) :=
  statsWU_of_cached (by decide) baseStats_96_52 plateStats_96_52 (by decide +kernel)
theorem groupStats_294_96_52 : statsWU 294 96 52 = (593047, 100930837, 36897784, 20310719275) :=
  statsWU_of_cached (by decide) baseStats_96_52 plateStats_96_52 (by decide +kernel)
theorem groupStats_295_96_52 : statsWU 295 96 52 = (595448, 101639132, 37051056, 20519666300) :=
  statsWU_of_cached (by decide) baseStats_96_52 plateStats_96_52 (by decide +kernel)
theorem groupStats_296_96_52 : statsWU 296 96 52 = (597849, 102349828, 37204328, 20730032316) :=
  statsWU_of_cached (by decide) baseStats_96_52 plateStats_96_52 (by decide +kernel)
theorem groupStats_297_96_52 : statsWU 297 96 52 = (600250, 103062925, 37357600, 20941822125) :=
  statsWU_of_cached (by decide) baseStats_96_52 plateStats_96_52 (by decide +kernel)
theorem groupStats_298_96_52 : statsWU 298 96 52 = (602651, 103778423, 37510872, 21155040529) :=
  statsWU_of_cached (by decide) baseStats_96_52 plateStats_96_52 (by decide +kernel)
theorem groupStats_299_96_52 : statsWU 299 96 52 = (605052, 104496322, 37664144, 21369692330) :=
  statsWU_of_cached (by decide) baseStats_96_52 plateStats_96_52 (by decide +kernel)
theorem groupStats_300_96_52 : statsWU 300 96 52 = (607453, 105216622, 37817416, 21585782330) :=
  statsWU_of_cached (by decide) baseStats_96_52 plateStats_96_52 (by decide +kernel)
theorem groupStats_301_96_52 : statsWU 301 96 52 = (609854, 105939323, 37970688, 21803315331) :=
  statsWU_of_cached (by decide) baseStats_96_52 plateStats_96_52 (by decide +kernel)
theorem groupStats_302_96_52 : statsWU 302 96 52 = (612255, 106664425, 38123960, 22022296135) :=
  statsWU_of_cached (by decide) baseStats_96_52 plateStats_96_52 (by decide +kernel)
theorem groupStats_303_96_52 : statsWU 303 96 52 = (614656, 107391928, 38277232, 22242729544) :=
  statsWU_of_cached (by decide) baseStats_96_52 plateStats_96_52 (by decide +kernel)
theorem groupStats_304_96_52 : statsWU 304 96 52 = (617057, 108121832, 38430504, 22464620360) :=
  statsWU_of_cached (by decide) baseStats_96_52 plateStats_96_52 (by decide +kernel)
theorem groupStats_305_96_52 : statsWU 305 96 52 = (619458, 108854137, 38583776, 22687973385) :=
  statsWU_of_cached (by decide) baseStats_96_52 plateStats_96_52 (by decide +kernel)
theorem groupStats_306_96_52 : statsWU 306 96 52 = (621859, 109588843, 38737048, 22912793421) :=
  statsWU_of_cached (by decide) baseStats_96_52 plateStats_96_52 (by decide +kernel)

def baseRank_96_53 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData141
def tailRank_96_53 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData40
theorem rank_eq_96_53 : buildWUTables 96 53 = (baseRank_96_53, tailRank_96_53) := by decide +kernel
private theorem baseStats_96_53 : tailBase 96 53 = (115248, 7760032, 6396656, 565675600) := by decide +kernel
private theorem plateStats_96_53 : tailPlate 96 53 = (2401, 153272) := by decide +kernel
theorem groupStats_282_96_53 : statsWU 282 96 53 = (564235, 92618575, 35058520, 17912288345) :=
  statsWU_of_cached (by decide) baseStats_96_53 plateStats_96_53 (by decide +kernel)
theorem groupStats_283_96_53 : statsWU 283 96 53 = (566636, 93298058, 35211792, 18104582034) :=
  statsWU_of_cached (by decide) baseStats_96_53 plateStats_96_53 (by decide +kernel)
theorem groupStats_284_96_53 : statsWU 284 96 53 = (569037, 93979942, 35365064, 18298237090) :=
  statsWU_of_cached (by decide) baseStats_96_53 plateStats_96_53 (by decide +kernel)
theorem groupStats_285_96_53 : statsWU 285 96 53 = (571438, 94664227, 35518336, 18493258315) :=
  statsWU_of_cached (by decide) baseStats_96_53 plateStats_96_53 (by decide +kernel)
theorem groupStats_286_96_53 : statsWU 286 96 53 = (573839, 95350913, 35671608, 18689650511) :=
  statsWU_of_cached (by decide) baseStats_96_53 plateStats_96_53 (by decide +kernel)
theorem groupStats_287_96_53 : statsWU 287 96 53 = (576240, 96040000, 35824880, 18887418480) :=
  statsWU_of_cached (by decide) baseStats_96_53 plateStats_96_53 (by decide +kernel)
theorem groupStats_290_96_53 : statsWU 290 96 53 = (583443, 98121667, 36284696, 19489025045) :=
  statsWU_of_cached (by decide) baseStats_96_53 plateStats_96_53 (by decide +kernel)
theorem groupStats_291_96_53 : statsWU 291 96 53 = (585844, 98820358, 36437968, 19692344126) :=
  statsWU_of_cached (by decide) baseStats_96_53 plateStats_96_53 (by decide +kernel)
theorem groupStats_292_96_53 : statsWU 292 96 53 = (588245, 99521450, 36591240, 19897062990) :=
  statsWU_of_cached (by decide) baseStats_96_53 plateStats_96_53 (by decide +kernel)
theorem groupStats_293_96_53 : statsWU 293 96 53 = (590646, 100224943, 36744512, 20103186439) :=
  statsWU_of_cached (by decide) baseStats_96_53 plateStats_96_53 (by decide +kernel)
theorem groupStats_294_96_53 : statsWU 294 96 53 = (593047, 100930837, 36897784, 20310719275) :=
  statsWU_of_cached (by decide) baseStats_96_53 plateStats_96_53 (by decide +kernel)
theorem groupStats_295_96_53 : statsWU 295 96 53 = (595448, 101639132, 37051056, 20519666300) :=
  statsWU_of_cached (by decide) baseStats_96_53 plateStats_96_53 (by decide +kernel)
theorem groupStats_296_96_53 : statsWU 296 96 53 = (597849, 102349828, 37204328, 20730032316) :=
  statsWU_of_cached (by decide) baseStats_96_53 plateStats_96_53 (by decide +kernel)
theorem groupStats_297_96_53 : statsWU 297 96 53 = (600250, 103062925, 37357600, 20941822125) :=
  statsWU_of_cached (by decide) baseStats_96_53 plateStats_96_53 (by decide +kernel)
theorem groupStats_298_96_53 : statsWU 298 96 53 = (602651, 103778423, 37510872, 21155040529) :=
  statsWU_of_cached (by decide) baseStats_96_53 plateStats_96_53 (by decide +kernel)
theorem groupStats_299_96_53 : statsWU 299 96 53 = (605052, 104496322, 37664144, 21369692330) :=
  statsWU_of_cached (by decide) baseStats_96_53 plateStats_96_53 (by decide +kernel)
theorem groupStats_300_96_53 : statsWU 300 96 53 = (607453, 105216622, 37817416, 21585782330) :=
  statsWU_of_cached (by decide) baseStats_96_53 plateStats_96_53 (by decide +kernel)
theorem groupStats_301_96_53 : statsWU 301 96 53 = (609854, 105939323, 37970688, 21803315331) :=
  statsWU_of_cached (by decide) baseStats_96_53 plateStats_96_53 (by decide +kernel)
theorem groupStats_302_96_53 : statsWU 302 96 53 = (612255, 106664425, 38123960, 22022296135) :=
  statsWU_of_cached (by decide) baseStats_96_53 plateStats_96_53 (by decide +kernel)
theorem groupStats_303_96_53 : statsWU 303 96 53 = (614656, 107391928, 38277232, 22242729544) :=
  statsWU_of_cached (by decide) baseStats_96_53 plateStats_96_53 (by decide +kernel)
theorem groupStats_304_96_53 : statsWU 304 96 53 = (617057, 108121832, 38430504, 22464620360) :=
  statsWU_of_cached (by decide) baseStats_96_53 plateStats_96_53 (by decide +kernel)
theorem groupStats_305_96_53 : statsWU 305 96 53 = (619458, 108854137, 38583776, 22687973385) :=
  statsWU_of_cached (by decide) baseStats_96_53 plateStats_96_53 (by decide +kernel)
theorem groupStats_306_96_53 : statsWU 306 96 53 = (621859, 109588843, 38737048, 22912793421) :=
  statsWU_of_cached (by decide) baseStats_96_53 plateStats_96_53 (by decide +kernel)

def baseRank_97_45 : BTree Nat := (n (n (n (n (n (n (n (n (q3 0 2437 4918 7449) (q3 12407 17456 22597 30157)) (n (q3 37848 45674 55905 66307) (q3 76882 89847 103019 116400))) (n (n (q3 132153 148146 164381 182967) (q3 201823 220951 242406 264158)) (n (q3 286209 310560 335232 360227) (q3 387492 415099 443050 473238)))) (n (n (n (q3 503786 534696 567807 601293) (q3 635156 671181 707593 744394)) (n (q3 783315 822632 862347 904137) (q3 946329 988925 1033548 1078577))) (n (n (q3 1124014 1171430 1219254 1267491) (q3 1317656 1368233 1419224 1472095)) (n (q3 1525377 1579078 1634605 1690547) (q3 1746906 1805043 1863592 1922563))))) (n (n (n (n (q3 1983257 2044367 2105897 2169102) (q3 2232720 2296763 2362426 2428506)) (n (q3 2495009 2563084 2631573 2700490) (q3 2770924 2841776 2913054 2985801))) (n (n (q3 3058963 3132556 3207563 3282989) (q3 3358844 3436065 3513702 3591773)) (n (q3 3671155 3750957 3831191 3912688) (q3 3994602 4076953 4160512 4244492)))) (n (n (n (q3 4328907 4414482 4500475 4586908) (q3 4674446 4762406 4850804 4940259)) (n (q3 5030133 5120450 5211769 5303511) (q3 5395694 5488831 5582388 5676391))) (n (n (q3 5771293 5866619 5962389 6059010) (q3 6156052 6253543 6351830 6450542)) (n (q3 6549701 6649608 6749937 6850718) (q3 6952192 7054092 7156442 7259437)))))) (n (n (n (n (n (q3 7362855 7466728 7571191 7676081) (q3 7781424 7887309 7993618 8100385)) (n (q3 8207639 8315321 8423459 8532036) (q3 8641039 8750450 8860299 8970526))) (n (n (q3 9081160 9192185 9303587 9415349) (q3 9527502 9639985 9752828 9866016)) (n (q3 9979534 10093367 10207501 10321922) (q3 10436616 10551570 10666771 10782206)))) (n (n (n (q3 10897863 11013730 11129795 11246047) (q3 11362475 11479068 11595816 11712709)) (n (q3 11829737 11946891 12064162 12181541) (q3 12299020 12416591 12534246 12651978))) (n (n (q3 12769780 12887645 13005567 13123540) (q3 13241558 13359616 13477709 13595832)) (n (q3 13713981 13832152 13950341 14068545) (q3 14186761 14304986 14423218 14541455))))) (n (n (n (n (q3 14659695 14777937 14896180 15014423) (q3 15132666 15250909 15369152 15487395)) (n (q3 15605638 15723881 15842124 15960367) (q3 16078610 16196853 16315096 16433339))) (n (n (q3 16551582 16669825 16788068 16906311) (q3 17024554 17142797 17261040 17379283)) (n (q3 17497526 17615769 17734012 17852255) (q3 17970498 18088741 18206984 18325227)))) (n (n (n (q3 18443470 18561713 18679956 18798199) (q3 18916442 19034685 19152928 19271171)) (n (q3 19389414 19507657 19625900 19744143) (q3 19862386 19980629 20098872 20217115))) (n (n (q3 20335358 20453601 20571844 20690087) (q3 20808330 20926573 21044816 21163059)) (n (q3 21281302 21399545 21517788 21636031) (q3 21754274 21872517 21990760 22109003))))))) (n (n (n (n (n (n (q3 22227246 22345489 22463732 22581975) (q3 22700218 22818461 22936704 23054947)) (n (q3 23173190 23291433 23409676 23527919) (q3 23646162 23764405 23882648 24000891))) (n (n (q3 24119134 24237377 24355620 24473863) (q3 24592106 24710349 24828592 24946835)) (n (q3 25065078 25183321 25301564 25419807) (q3 25538050 25656293 25774536 25892779)))) (n (n (n (q3 26011022 26129265 26247508 26365751) (q3 26483994 26602237 26720480 26838723)) (n (q3 26956966 27075209 27193452 27311695) (q3 27429938 27548181 27666424 27784667))) (n (n (q3 27902910 28021153 28139396 28257639) (q3 28375882 28494125 28612368 28730611)) (n (q3 28848854 28967097 29085340 29203583) (q3 29321826 29440069 29558312 29676555))))) (n (n (n (n (q3 29794798 29913041 30031284 30149527) (q3 30267770 30386013 30504256 30622499)) (n (q3 30740742 30858985 30977228 31095471) (q3 31213714 31331957 31450200 31568443))) (n (n (q3 31686686 31804929 31923172 32041415) (q3 32159658 32277901 32396144 32514387)) (n (q3 32632630 32750873 32869116 32987359) (q3 33105602 33223845 33342088 33460331)))) (n (n (n (q3 33578574 33696817 33815060 33933303) (q3 34051546 34169789 34288032 34406275)) (n (q3 34524518 34642761 34761004 34879247) (q3 34997490 35115733 35233976 35352219))) (n (n (q3 35470462 35588705 35706948 35825191) (q3 35943434 36061677 36179920 36298163)) (n (q3 36416406 36534649 36652892 36771135) (q3 36889378 37007621 37125864 37244107)))))) (n (n (n (n (n (q3 37362350 37480593 37598836 37717079) (q3 37835322 37953565 38071808 38190051)) (n (q3 38308294 38426537 38544780 38663023) (q3 38781266 38899509 39017752 39135995))) (n (n (q3 39254238 39372481 39490724 39608967) (q3 39727210 39845453 39963696 40081939)) (n (q3 40200182 40318425 40436668 40554911) (q3 40673154 40791397 40909640 41027883)))) (n (n (n (q3 41146126 41264369 41382612 41500855) (q3 41619098 41737341 41855584 41973827)) (n (q3 42092070 42210313 42328556 42446799) (q3 42565042 42683285 42801528 42919771))) (n (n (q3 43038014 43156257 43274500 43392743) (q3 43510986 43629229 43747472 43865715)) (n (q3 43983958 44102201 44220444 44338687) (q3 44456930 44575173 44693416 44811659))))) (n (n (n (n (q3 44929902 45048145 45166388 45284631) (q3 45402874 45521117 45639360 45757603)) (n (q3 45875846 45994089 46112332 46230575) (q3 46348818 46467061 46585304 46703547))) (n (n (q3 46821790 46940033 47058276 47176519) (q3 47294762 47413005 47531248 47649491)) (n (q3 47767734 47885977 48004220 48122463) (q3 48240706 48358949 48477192 48595435)))) (n (n (n (q3 48713678 48831921 48950164 49068407) (q3 49186650 49304893 49423136 49541379)) (n (q3 49659622 49777865 49896108 50014351) (q3 50132594 50250837 50369080 50487323))) (n (n (q3 50605566 50723809 50842052 50960295) (q3 51078538 51196781 51315024 51433267)) (n (q3 51551510 51669753 51787996 51906239) (q3 52024482 52142725 52260968 52379211)))))))) (n (n (n (n (n (n (n (q3 52497454 52615697 52733940 52852183) (q3 52970426 53088669 53206912 53325155)) (n (q3 53443398 53561641 53679884 53798127) (q3 53916370 54034613 54152856 54271099))) (n (n (q3 54389342 54507585 54625828 54744071) (q3 54862314 54980557 55098800 55217043)) (n (q3 55335286 55453529 55571772 55690015) (q3 55808258 55926501 56044744 56162987)))) (n (n (n (q3 56281230 56399473 56517716 56635959) (q3 56754202 56872445 56990688 57108931)) (n (q3 57227174 57345417 57463660 57581903) (q3 57700146 57818389 57936632 58054875))) (n (n (q3 58173118 58291361 58409604 58527847) (q3 58646090 58764333 58882576 59000819)) (n (q3 59119062 59237305 59355548 59473791) (q3 59592034 59710277 59828520 59946763))))) (n (n (n (n (q3 60065006 60183249 60301492 60419735) (q3 60537978 60656221 60774464 60892707)) (n (q3 61010950 61129193 61247436 61365679) (q3 61483922 61602165 61720408 61838651))) (n (n (q3 61956894 62075137 62193380 62311623) (q3 62429866 62548109 62666352 62784595)) (n (q3 62902838 63021081 63139324 63257567) (q3 63375810 63494053 63612296 63730539)))) (n (n (n (q3 63848782 63967025 64085268 64203511) (q3 64321754 64439997 64558240 64676483)) (n (q3 64794726 64912969 65031212 65149455) (q3 65267698 65385941 65504184 65622427))) (n (n (q3 65740670 65858913 65977156 66095399) (q3 66213642 66331885 66450128 66568371)) (n (q3 66686614 66804857 66923100 67041343) (q3 67159586 67277829 67396072 67514315)))))) (n (n (n (n (n (q3 67632558 67750801 67869044 67987287) (q3 68105530 68223773 68342016 68460259)) (n (q3 68578502 68696745 68814988 68933231) (q3 69051474 69169717 69287960 69406203))) (n (n (q3 69524446 69642689 69760932 69879175) (q3 69997418 70115661 70233904 70352147)) (n (q3 70470390 70588633 70706876 70825119) (q3 70943362 71061605 71179848 71298091)))) (n (n (n (q3 71416334 71534577 71652820 71771063) (q3 71889306 72007549 72125792 72244035)) (n (q3 72362278 72480521 72598764 72717007) (q3 72835250 72953493 73071736 73189979))) (n (n (q3 73308222 73426465 73544708 73662951) (q3 73781194 73899437 74017680 74135923)) (n (q3 74254166 74372409 74490652 74608895) (q3 74727138 74845381 74963624 75081867))))) (n (n (n (n (q3 75200110 75318353 75436596 75554839) (q3 75673082 75791325 75909568 76027811)) (n (q3 76146054 76264297 76382540 76500783) (q3 76619026 76737269 76855512 76973755))) (n (n (q3 77091998 77210241 77328484 77446727) (q3 77564970 77683213 77801456 77919699)) (n (q3 78037942 78156185 78274428 78392671) (q3 78510914 78629157 78747400 78865643)))) (n (n (n (q3 78983886 79102129 79220372 79338615) (q3 79456858 79575101 79693344 79811587)) (n (q3 79929830 80048073 80166316 80284559) (q3 80402802 80521045 80639288 80757531))) (n (n (q3 80875774 80994017 81112260 81230503) (q3 81348746 81466989 81585232 81703475)) (n (q3 81821718 81939961 82058204 82176447) (q3 82294690 82412933 82531176 82649419))))))) (n (n (n (n (n (n (q3 82767662 82885905 83004148 83122391) (q3 83240634 83358877 83477120 83595363)) (n (q3 83713606 83831849 83950092 84068335) (q3 84186578 84304821 84423064 84541307))) (n (n (q3 84659550 84777793 84896036 85014279) (q3 85132522 85250765 85369008 85487251)) (n (q3 85605494 85723737 85841980 85960223) (q3 86078466 86196709 86314952 86433195)))) (n (n (n (q3 86551438 86669681 86787924 86906167) (q3 87024410 87142653 87260896 87379139)) (n (q3 87497382 87615625 87733868 87852111) (q3 87970354 88088597 88206840 88325083))) (n (n (q3 88443326 88561569 88679812 88798055) (q3 88916298 89034541 89152784 89271027)) (n (q3 89389270 89507513 89625756 89743999) (q3 89862242 89980485 90098728 90216971))))) (n (n (n (n (q3 90335214 90453457 90571700 90689943) (q3 90808186 90926429 91044672 91162915)) (n (q3 91281158 91399401 91517644 91635887) (q3 91754130 91872373 91990616 92108859))) (n (n (q3 92227102 92345345 92463588 92581831) (q3 92700074 92818317 92936560 93054803)) (n (q3 93173046 93291289 93409532 93527775) (q3 93646018 93764261 93882504 94000747)))) (n (n (n (q3 94118990 94237233 94355476 94473719) (q3 94591962 94710205 94828448 94946691)) (n (q3 95064934 95183177 95301420 95419663) (q3 95537906 95656149 95774392 95892635))) (n (n (q3 96010878 96129121 96247364 96365607) (q3 96483850 96602093 96720336 96838579)) (n (q3 96956822 97075065 97193308 97311551) (q3 97429794 97548037 97666280 97784523)))))) (n (n (n (n (n (q3 97902766 98021009 98139252 98257495) (q3 98375738 98493981 98612224 98730467)) (n (q3 98848710 98966953 99085196 99203439) (q3 99321682 99439925 99558168 99676411))) (n (n (q3 99794654 99912897 100031140 100149383) (q3 100267626 100385869 100504112 100622355)) (n (q3 100740598 100858841 100977084 101095327) (q3 101213570 101331813 101450056 101568299)))) (n (n (n (q3 101686542 101804785 101923028 102041271) (q3 102159514 102277757 102396000 102514243)) (n (q3 102632486 102750729 102868972 102987215) (q3 103105458 103223701 103341944 103460187))) (n (n (q3 103578430 103696673 103814916 103933159) (q3 104051402 104169645 104287888 104406131)) (n (q3 104524374 104642617 104760860 104879103) (q3 104997346 105115589 105233832 105352075))))) (n (n (n (n (q3 105470318 105588561 105706804 105825047) (q3 105943290 106061533 106179776 106298019)) (n (q3 106416262 106534505 106652748 106770991) (q3 106889234 107007477 107125720 107243963))) (n (n (q3 107362206 107480449 107598692 107716935) (q3 107835178 107953421 108071664 108189907)) (n (q3 108308150 108426393 108544636 108662879) (q3 108781122 108899365 109017608 109135851)))) (n (n (n (q3 109254094 109372337 109490580 109608823) (q3 109727066 109845309 109963552 110081795)) (n (q3 110200038 110318281 110436524 110554767) (q3 110673010 110791253 110909496 111027739))) (n (n (q3 111145982 111264225 111382468 111500711) (q3 111618954 111737197 111855440 111973683)) (n (q3 112091926 112210169 112328412 112446655) (q3 112564898 112683141 112801384 112919627)))))))))
def tailRank_97_45 : BTree Nat := (n (n (n (n (n (n (n (n (q3 0 1 4 10) (q3 21 39 66 105)) (n (q3 159 231 325 445) (q3 595 780 1005 1275))) (n (n (q3 1596 1974 2415 2926) (q3 3514 4186 4950 5814)) (n (q3 6786 7875 9090 10440) (q3 11935 13585 15400 17391)))) (n (n (n (q3 19569 21945 24531 27339) (q3 30381 33670 37219 41041)) (n (q3 45150 49560 54285 59340) (q3 64740 70500 76636 83163))) (n (n (q3 90097 97453 105248 113496) (q3 122215 131419 141126 151350)) (n (q3 162110 173419 185297 197757) (q3 210819 224496 238808 253768))))) (n (n (n (n (q3 269396 285705 302715 320439) (q3 338897 358102 378074 398826)) (n (q3 420378 442743 465941 489985) (q3 514895 540684 567372 594972))) (n (n (q3 623504 652981 683423 714843) (q3 747261 780690 815150 850654)) (n (q3 887222 924867 963609 1003461) (q3 1044443 1086568 1129856 1174320)))) (n (n (n (q3 1219980 1266849 1314947 1364287) (q3 1414889 1466766 1519938 1574418)) (n (q3 1630226 1687375 1745885 1805769) (q3 1867047 1929732 1993844 2059396))) (n (n (q3 2126408 2194893 2264871 2336355) (q3 2409365 2483914 2560022 2637702)) (n (q3 2716974 2797851 2880353 2964493) (q3 3050291 3137760 3226920 3317784)))))) (n (n (n (n (n (q3 3410372 3504697 3600779 3698631) (q3 3798273 3899718 4002986 4108090)) (n (q3 4215050 4323879 4434597 4547217) (q3 4661758 4778234 4896663 5017059))) (n (n (q3 5139440 5263820 5390216 5518643) (q3 5649117 5781653 5916267 6052974)) (n (q3 6191789 6332727 6475802 6621028) (q3 6768419 6917988 7069748 7223712)))) (n (n (n (q3 7379892 7538300 7698948 7861847) (q3 8027008 8194442 8364159 8536169)) (n (q3 8710482 8887107 9066053 9247329) (q3 9430943 9616903 9805217 9995892))) (n (n (q3 10188935 10384353 10582152 10782338) (q3 10984917 11189894 11397274 11607062)) (n (q3 11819262 12033878 12250914 12470373) (q3 12692258 12916572 13143317 13372495))))) (n (n (n (n (q3 13604108 13838157 14074643 14313567) (q3 14554929 14798729 15044967 15293643)) (n (q3 15544757 15798309 16054299 16312727) (q3 16573593 16836897 17102639 17370819))) (n (n (q3 17641437 17914493 18189987 18467919) (q3 18748289 19031097 19316343 19604027)) (n (q3 19894149 20186709 20481707 20779143) (q3 21079017 21381329 21686079 21993267)))) (n (n (n (q3 22302893 22614957 22929459 23246399) (q3 23565777 23887593 24211847 24538539)) (n (q3 24867669 25199237 25533243 25869687) (q3 26208569 26549889 26893647 27239843))) (n (n (q3 27588477 27939549 28293059 28649007) (q3 29007393 29368217 29731479 30097179)) (n (q3 30465317 30835893 31208907 31584359) (q3 31962249 32342577 32725343 33110547))))))) (n (n (n (n (n (n (q3 33498189 33888269 34280787 34675743) (q3 35073137 35472969 35875239 36279947)) (n (q3 36687093 37096677 37508699 37923159) (q3 38340057 38759393 39181167 39605379))) (n (n (q3 40032029 40461117 40892643 41326607) (q3 41763009 42201849 42643127 43086843)) (n (q3 43532997 43981589 44432619 44886087) (q3 45341993 45800337 46261119 46724339)))) (n (n (n (q3 47189997 47658093 48128627 48601599) (q3 49077009 49554857 50035143 50517867)) (n (q3 51003029 51490629 51980667 52473143) (q3 52968057 53465409 53965199 54467427))) (n (n (q3 54972093 55479197 55988739 56500719) (q3 57015137 57531993 58051287 58573019)) (n (q3 59097189 59623797 60152843 60684327) (q3 61218249 61754609 62293407 62834643))))) (n (n (n (n (q3 63378317 63924429 64472979 65023967) (q3 65577393 66133257 66691559 67252299)) (n (q3 67815477 68381093 68949147 69519639) (q3 70092569 70667937 71245743 71825987))) (n (n (q3 72408669 72993789 73581347 74171343) (q3 74763777 75358649 75955959 76555707)) (n (q3 77157893 77762517 78369579 78979079) (q3 79591017 80205393 80822207 81441459)))) (n (n (n (q3 82063149 82687277 83313843 83942847) (q3 84574289 85208169 85844487 86483243)) (n (q3 87124437 87768069 88414139 89062647) (q3 89713593 90366977 91022799 91681059))) (n (n (q3 92341757 93004893 93670467 94338479) (q3 95008929 95681817 96357143 97034907)) (n (q3 97715109 98397749 99082827 99770343) (q3 100460297 101152689 101847519 102544787)))))) (n (n (n (n (n (q3 103244493 103946637 104651219 105358239) (q3 106067697 106779593 107493927 108210699)) (n (q3 108929909 109651557 110375643 111102167) (q3 111831129 112562529 113296367 114032643))) (n (n (q3 114771357 115512509 116256099 117002127) (q3 117750593 118501497 119254839 120010619)) (n (q3 120768837 121529493 122292587 123058119) (q3 123826089 124596497 125369343 126144627)))) (n (n (n (q3 126922349 127702509 128485107 129270143) (q3 130057617 130847529 131639879 132434667)) (n (q3 133231893 134031557 134833659 135638199) (q3 136445177 137254593 138066447 138880739))) (n (n (q3 139697469 140516637 141338243 142162287) (q3 142988769 143817689 144649047 145482843)) (n (q3 146319077 147157749 147998859 148842407) (q3 149688393 150536817 151387679 152240979))))) (n (n (n (n (q3 153096717 153954893 154815507 155678559) (q3 156544049 157411977 158282343 159155147)) (n (q3 160030389 160908069 161788187 162670743) (q3 163555737 164443169 165333039 166225347))) (n (n (q3 167120093 168017277 168916899 169818959) (q3 170723457 171630393 172539767 173451579)) (n (q3 174365829 175282517 176201643 177123207) (q3 178047209 178973649 179902527 180833843)))) (n (n (n (q3 181767597 182703789 183642419 184583487) (q3 185526993 186472937 187421319 188372139)) (n (q3 189325397 190281093 191239227 192199799) (q3 193162809 194128257 195096143 196066467))) (n (n (q3 197039229 198014429 198992067 199972143) (q3 200954657 201939609 202926999 203916827)) (n (q3 204909093 205903797 206900939 207900519) (q3 208902537 209906993 210913887 211923219)))))))) (n (n (n (n (n (n (n (q3 212934989 213949197 214965843 215984927) (q3 217006449 218030409 219056807 220085643)) (n (q3 221116917 222150629 223186779 224225367) (q3 225266393 226309857 227355759 228404099))) (n (n (q3 229454877 230508093 231563747 232621839) (q3 233682369 234745337 235810743 236878587)) (n (q3 237948869 239021589 240096747 241174343) (q3 242254377 243336849 244421759 245509107)))) (n (n (n (q3 246598893 247691117 248785779 249882879) (q3 250982417 252084393 253188807 254295659)) (n (q3 255404949 256516677 257630843 258747447) (q3 259866489 260987969 262111887 263238243))) (n (n (q3 264367037 265498269 266631939 267768047) (q3 268906593 270047577 271190999 272336859)) (n (q3 273485157 274635893 275789067 276944679) (q3 278102729 279263217 280426143 281591507))))) (n (n (n (n (q3 282759309 283929549 285102227 286277343) (q3 287454897 288634889 289817319 291002187)) (n (q3 292189493 293379237 294571419 295766039) (q3 296963097 298162593 299364527 300568899))) (n (n (q3 301775709 302984957 304196643 305410767) (q3 306627329 307846329 309067767 310291643)) (n (q3 311517957 312746709 313977899 315211527) (q3 316447593 317686097 318927039 320170419)))) (n (n (n (q3 321416237 322664493 323915187 325168319) (q3 326423889 327681897 328942343 330205227)) (n (q3 331470549 332738309 334008507 335281143) (q3 336556217 337833729 339113679 340396067))) (n (n (q3 341680893 342968157 344257859 345549999) (q3 346844577 348141593 349441047 350742939)) (n (q3 352047269 353354037 354663243 355974887) (q3 357288969 358605489 359924447 361245843)))))) (n (n (n (n (n (q3 362569677 363895949 365224659 366555807) (q3 367889393 369225417 370563879 371904779)) (n (q3 373248117 374593893 375942107 377292759) (q3 378645849 380001377 381359343 382719747))) (n (n (q3 384082589 385447869 386815587 388185743) (q3 389558337 390933369 392310839 393690747)) (n (q3 395073093 396457877 397845099 399234759) (q3 400626857 402021393 403418367 404817779)))) (n (n (n (q3 406219629 407623917 409030643 410439807) (q3 411851409 413265449 414681927 416100843)) (n (q3 417522197 418945989 420372219 421800887) (q3 423231993 424665537 426101519 427539939))) (n (n (q3 428980797 430424093 431869827 433317999) (q3 434768609 436221657 437677143 439135067)) (n (q3 440595429 442058229 443523467 444991143) (q3 446461257 447933809 449408799 450886227))))) (n (n (n (n (q3 452366093 453848397 455333139 456820319) (q3 458309937 459801993 461296487 462793419)) (n (q3 464292789 465794597 467298843 468805527) (q3 470314649 471826209 473340207 474856643))) (n (n (q3 476375517 477896829 479420579 480946767) (q3 482475393 484006457 485539959 487075899)) (n (q3 488614277 490155093 491698347 493244039) (q3 494792169 496342737 497895743 499451187)))) (n (n (n (q3 501009069 502569389 504132147 505697343) (q3 507264977 508835049 510407559 511982507)) (n (q3 513559893 515139717 516721979 518306679) (q3 519893817 521483393 523075407 524669859))) (n (n (q3 526266749 527866077 529467843 531072047) (q3 532678689 534287769 535899287 537513243)) (n (q3 539129637 540748469 542369739 543993447) (q3 545619593 547248177 548879199 550512659))))))) (n (n (n (n (n (n (q3 552148557 553786893 555427667 557070879) (q3 558716529 560364617 562015143 563668107)) (n (q3 565323509 566981349 568641627 570304343) (q3 571969497 573637089 575307119 576979587))) (n (n (q3 578654493 580331837 582011619 583693839) (q3 585378497 587065593 588755127 590447099)) (n (q3 592141509 593838357 595537643 597239367) (q3 598943529 600650129 602359167 604070643)))) (n (n (n (q3 605784557 607500909 609219699 610940927) (q3 612664593 614390697 616119239 617850219)) (n (q3 619583637 621319493 623057787 624798519) (q3 626541689 628287297 630035343 631785827))) (n (n (q3 633538749 635294109 637051907 638812143) (q3 640574817 642339929 644107479 645877467)) (n (q3 647649893 649424757 651202059 652981799) (q3 654763977 656548593 658335647 660125139))))) (n (n (n (n (q3 661917069 663711437 665508243 667307487) (q3 669109169 670913289 672719847 674528843)) (n (q3 676340277 678154149 679970459 681789207) (q3 683610393 685434017 687260079 689088579))) (n (n (q3 690919517 692752893 694588707 696426959) (q3 698267649 700110777 701956343 703804347)) (n (q3 705654789 707507669 709362987 711220743) (q3 713080937 714943569 716808639 718676147)))) (n (n (n (q3 720546093 722418477 724293299 726170559) (q3 728050257 729932393 731816967 733703979)) (n (q3 735593429 737485317 739379643 741276407) (q3 743175609 745077249 746981327 748887843))) (n (n (q3 750796797 752708189 754622019 756538287) (q3 758456993 760378137 762301719 764227739)) (n (q3 766156197 768087093 770020427 771956199) (q3 773894409 775835057 777778143 779723667)))))) (n (n (n (n (n (q3 781671629 783622029 785574867 787530143) (q3 789487857 791448009 793410599 795375627)) (n (q3 797343093 799312997 801285339 803260119) (q3 805237337 807216993 809199087 811183619))) (n (n (q3 813170589 815159997 817151843 819146127) (q3 821142849 823142009 825143607 827147643)) (n (q3 829154117 831163029 833174379 835188167) (q3 837204393 839223057 841244159 843267699)))) (n (n (n (q3 845293677 847322093 849352947 851386239) (q3 853421969 855460137 857500743 859543787)) (n (q3 861589269 863637189 865687547 867740343) (q3 869795577 871853249 873913359 875975907))) (n (n (q3 878040893 880108317 882178179 884250479) (q3 886325217 888402393 890482007 892564059)) (n (q3 894648549 896735477 898824843 900916647) (q3 903010889 905107569 907206687 909308243))))) (n (n (n (n (q3 911412237 913518669 915627539 917738847) (q3 919852593 921968777 924087399 926208459)) (n (q3 928331957 930457893 932586267 934717079) (q3 936850329 938986017 941124143 943264707))) (n (n (q3 945407709 947553149 949701027 951851343) (q3 954004097 956159289 958316919 960476987)) (n (q3 962639493 964804437 966971819 969141639) (q3 971313897 973488593 975665727 977845299)))) (n (n (n (q3 980027309 982211757 984398643 986587967) (q3 988779729 990973929 993170567 995369643)) (n (q3 997571157 999775109 1001981499 1004190327) (q3 1006401593 1008615297 1010831439 1013050019))) (n (n (q3 1015271037 1017494493 1019720387 1021948719) (q3 1024179489 1026412697 1028648343 1030886427)) (n (q3 1033126949 1035369909 1037615307 1039863143) (q3 1042113417 1044366129 1046621279 1048878867)))))))))
theorem rank_eq_97_45 : buildWUTables 97 45 = (baseRank_97_45, tailRank_97_45) := by decide +kernel
private theorem baseStats_97_45 : tailBase 97 45 = (118243, 8042962, 6608636, 592394992) := by decide +kernel
private theorem plateStats_97_45 : tailPlate 97 45 = (2438, 156883) := by decide +kernel
theorem groupStats_294_97_45 : statsWU 294 97 45 = (600967, 102415504, 37671470, 20619246034) :=
  statsWU_of_cached (by decide) baseStats_97_45 plateStats_97_45 (by decide +kernel)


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

private theorem baseStats_97_48 : tailBase 97 48 = (118825, 8085000, 6664000, 595546000) := by decide +kernel
private theorem plateStats_97_48 : tailPlate 97 48 = (2450, 158025) := by decide +kernel
theorem groupStats_282_97_48 : statsWU 282 97 48 = (574525, 94440150, 36056650, 18273592050) :=
  statsWU_of_cached (by decide) baseStats_97_48 plateStats_97_48 (by decide +kernel)
theorem groupStats_283_97_48 : statsWU 283 97 48 = (576975, 95133500, 36214675, 18469810100) :=
  statsWU_of_cached (by decide) baseStats_97_48 plateStats_97_48 (by decide +kernel)
theorem groupStats_284_97_48 : statsWU 284 97 48 = (579425, 95829300, 36372700, 18667417300) :=
  statsWU_of_cached (by decide) baseStats_97_48 plateStats_97_48 (by decide +kernel)
theorem groupStats_288_97_48 : statsWU 288 97 48 = (589225, 98637000, 37004800, 19471835600) :=
  statsWU_of_cached (by decide) baseStats_97_48 plateStats_97_48 (by decide +kernel)
theorem groupStats_289_97_48 : statsWU 289 97 48 = (591675, 99345050, 37162825, 19676462050) :=
  statsWU_of_cached (by decide) baseStats_97_48 plateStats_97_48 (by decide +kernel)
theorem groupStats_290_97_48 : statsWU 290 97 48 = (594125, 100055550, 37320850, 19882507050) :=
  statsWU_of_cached (by decide) baseStats_97_48 plateStats_97_48 (by decide +kernel)
theorem groupStats_291_97_48 : statsWU 291 97 48 = (596575, 100768500, 37478875, 20089975500) :=
  statsWU_of_cached (by decide) baseStats_97_48 plateStats_97_48 (by decide +kernel)
theorem groupStats_292_97_48 : statsWU 292 97 48 = (599025, 101483900, 37636900, 20298872300) :=
  statsWU_of_cached (by decide) baseStats_97_48 plateStats_97_48 (by decide +kernel)
theorem groupStats_293_97_48 : statsWU 293 97 48 = (601475, 102201750, 37794925, 20509202350) :=
  statsWU_of_cached (by decide) baseStats_97_48 plateStats_97_48 (by decide +kernel)
theorem groupStats_294_97_48 : statsWU 294 97 48 = (603925, 102922050, 37952950, 20720970550) :=
  statsWU_of_cached (by decide) baseStats_97_48 plateStats_97_48 (by decide +kernel)
theorem groupStats_295_97_48 : statsWU 295 97 48 = (606375, 103644800, 38110975, 20934181800) :=
  statsWU_of_cached (by decide) baseStats_97_48 plateStats_97_48 (by decide +kernel)
theorem groupStats_296_97_48 : statsWU 296 97 48 = (608825, 104370000, 38269000, 21148841000) :=
  statsWU_of_cached (by decide) baseStats_97_48 plateStats_97_48 (by decide +kernel)
theorem groupStats_297_97_48 : statsWU 297 97 48 = (611275, 105097650, 38427025, 21364953050) :=
  statsWU_of_cached (by decide) baseStats_97_48 plateStats_97_48 (by decide +kernel)
theorem groupStats_298_97_48 : statsWU 298 97 48 = (613725, 105827750, 38585050, 21582522850) :=
  statsWU_of_cached (by decide) baseStats_97_48 plateStats_97_48 (by decide +kernel)
theorem groupStats_299_97_48 : statsWU 299 97 48 = (616175, 106560300, 38743075, 21801555300) :=
  statsWU_of_cached (by decide) baseStats_97_48 plateStats_97_48 (by decide +kernel)
theorem groupStats_300_97_48 : statsWU 300 97 48 = (618625, 107295300, 38901100, 22022055300) :=
  statsWU_of_cached (by decide) baseStats_97_48 plateStats_97_48 (by decide +kernel)
theorem groupStats_301_97_48 : statsWU 301 97 48 = (621075, 108032750, 39059125, 22244027750) :=
  statsWU_of_cached (by decide) baseStats_97_48 plateStats_97_48 (by decide +kernel)
theorem groupStats_302_97_48 : statsWU 302 97 48 = (623525, 108772650, 39217150, 22467477550) :=
  statsWU_of_cached (by decide) baseStats_97_48 plateStats_97_48 (by decide +kernel)
theorem groupStats_303_97_48 : statsWU 303 97 48 = (625975, 109515000, 39375175, 22692409600) :=
  statsWU_of_cached (by decide) baseStats_97_48 plateStats_97_48 (by decide +kernel)

def baseRank_97_49 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData142
def tailRank_97_49 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData41
theorem rank_eq_97_49 : buildWUTables 97 49 = (baseRank_97_49, tailRank_97_49) := by decide +kernel
private theorem baseStats_97_49 : tailBase 97 49 = (118825, 8085000, 6664000, 595546000) := by decide +kernel
private theorem plateStats_97_49 : tailPlate 97 49 = (2450, 158025) := by decide +kernel
theorem groupStats_282_97_49 : statsWU 282 97 49 = (574525, 94440150, 36056650, 18273592050) :=
  statsWU_of_cached (by decide) baseStats_97_49 plateStats_97_49 (by decide +kernel)
theorem groupStats_283_97_49 : statsWU 283 97 49 = (576975, 95133500, 36214675, 18469810100) :=
  statsWU_of_cached (by decide) baseStats_97_49 plateStats_97_49 (by decide +kernel)
theorem groupStats_284_97_49 : statsWU 284 97 49 = (579425, 95829300, 36372700, 18667417300) :=
  statsWU_of_cached (by decide) baseStats_97_49 plateStats_97_49 (by decide +kernel)
theorem groupStats_289_97_49 : statsWU 289 97 49 = (591675, 99345050, 37162825, 19676462050) :=
  statsWU_of_cached (by decide) baseStats_97_49 plateStats_97_49 (by decide +kernel)
theorem groupStats_290_97_49 : statsWU 290 97 49 = (594125, 100055550, 37320850, 19882507050) :=
  statsWU_of_cached (by decide) baseStats_97_49 plateStats_97_49 (by decide +kernel)
theorem groupStats_291_97_49 : statsWU 291 97 49 = (596575, 100768500, 37478875, 20089975500) :=
  statsWU_of_cached (by decide) baseStats_97_49 plateStats_97_49 (by decide +kernel)
theorem groupStats_292_97_49 : statsWU 292 97 49 = (599025, 101483900, 37636900, 20298872300) :=
  statsWU_of_cached (by decide) baseStats_97_49 plateStats_97_49 (by decide +kernel)
theorem groupStats_293_97_49 : statsWU 293 97 49 = (601475, 102201750, 37794925, 20509202350) :=
  statsWU_of_cached (by decide) baseStats_97_49 plateStats_97_49 (by decide +kernel)
theorem groupStats_294_97_49 : statsWU 294 97 49 = (603925, 102922050, 37952950, 20720970550) :=
  statsWU_of_cached (by decide) baseStats_97_49 plateStats_97_49 (by decide +kernel)
theorem groupStats_295_97_49 : statsWU 295 97 49 = (606375, 103644800, 38110975, 20934181800) :=
  statsWU_of_cached (by decide) baseStats_97_49 plateStats_97_49 (by decide +kernel)
theorem groupStats_296_97_49 : statsWU 296 97 49 = (608825, 104370000, 38269000, 21148841000) :=
  statsWU_of_cached (by decide) baseStats_97_49 plateStats_97_49 (by decide +kernel)
theorem groupStats_297_97_49 : statsWU 297 97 49 = (611275, 105097650, 38427025, 21364953050) :=
  statsWU_of_cached (by decide) baseStats_97_49 plateStats_97_49 (by decide +kernel)
theorem groupStats_298_97_49 : statsWU 298 97 49 = (613725, 105827750, 38585050, 21582522850) :=
  statsWU_of_cached (by decide) baseStats_97_49 plateStats_97_49 (by decide +kernel)
theorem groupStats_299_97_49 : statsWU 299 97 49 = (616175, 106560300, 38743075, 21801555300) :=
  statsWU_of_cached (by decide) baseStats_97_49 plateStats_97_49 (by decide +kernel)
theorem groupStats_300_97_49 : statsWU 300 97 49 = (618625, 107295300, 38901100, 22022055300) :=
  statsWU_of_cached (by decide) baseStats_97_49 plateStats_97_49 (by decide +kernel)
theorem groupStats_301_97_49 : statsWU 301 97 49 = (621075, 108032750, 39059125, 22244027750) :=
  statsWU_of_cached (by decide) baseStats_97_49 plateStats_97_49 (by decide +kernel)
theorem groupStats_302_97_49 : statsWU 302 97 49 = (623525, 108772650, 39217150, 22467477550) :=
  statsWU_of_cached (by decide) baseStats_97_49 plateStats_97_49 (by decide +kernel)
theorem groupStats_303_97_49 : statsWU 303 97 49 = (625975, 109515000, 39375175, 22692409600) :=
  statsWU_of_cached (by decide) baseStats_97_49 plateStats_97_49 (by decide +kernel)

def baseRank_97_50 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData142
def tailRank_97_50 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData41
theorem rank_eq_97_50 : buildWUTables 97 50 = (baseRank_97_50, tailRank_97_50) := by decide +kernel
private theorem baseStats_97_50 : tailBase 97 50 = (118825, 8085000, 6664000, 595546000) := by decide +kernel
private theorem plateStats_97_50 : tailPlate 97 50 = (2450, 158025) := by decide +kernel
theorem groupStats_282_97_50 : statsWU 282 97 50 = (574525, 94440150, 36056650, 18273592050) :=
  statsWU_of_cached (by decide) baseStats_97_50 plateStats_97_50 (by decide +kernel)
theorem groupStats_283_97_50 : statsWU 283 97 50 = (576975, 95133500, 36214675, 18469810100) :=
  statsWU_of_cached (by decide) baseStats_97_50 plateStats_97_50 (by decide +kernel)
theorem groupStats_284_97_50 : statsWU 284 97 50 = (579425, 95829300, 36372700, 18667417300) :=
  statsWU_of_cached (by decide) baseStats_97_50 plateStats_97_50 (by decide +kernel)
theorem groupStats_289_97_50 : statsWU 289 97 50 = (591675, 99345050, 37162825, 19676462050) :=
  statsWU_of_cached (by decide) baseStats_97_50 plateStats_97_50 (by decide +kernel)
theorem groupStats_290_97_50 : statsWU 290 97 50 = (594125, 100055550, 37320850, 19882507050) :=
  statsWU_of_cached (by decide) baseStats_97_50 plateStats_97_50 (by decide +kernel)
theorem groupStats_291_97_50 : statsWU 291 97 50 = (596575, 100768500, 37478875, 20089975500) :=
  statsWU_of_cached (by decide) baseStats_97_50 plateStats_97_50 (by decide +kernel)
theorem groupStats_292_97_50 : statsWU 292 97 50 = (599025, 101483900, 37636900, 20298872300) :=
  statsWU_of_cached (by decide) baseStats_97_50 plateStats_97_50 (by decide +kernel)
theorem groupStats_293_97_50 : statsWU 293 97 50 = (601475, 102201750, 37794925, 20509202350) :=
  statsWU_of_cached (by decide) baseStats_97_50 plateStats_97_50 (by decide +kernel)
theorem groupStats_294_97_50 : statsWU 294 97 50 = (603925, 102922050, 37952950, 20720970550) :=
  statsWU_of_cached (by decide) baseStats_97_50 plateStats_97_50 (by decide +kernel)
theorem groupStats_295_97_50 : statsWU 295 97 50 = (606375, 103644800, 38110975, 20934181800) :=
  statsWU_of_cached (by decide) baseStats_97_50 plateStats_97_50 (by decide +kernel)
theorem groupStats_296_97_50 : statsWU 296 97 50 = (608825, 104370000, 38269000, 21148841000) :=
  statsWU_of_cached (by decide) baseStats_97_50 plateStats_97_50 (by decide +kernel)
theorem groupStats_297_97_50 : statsWU 297 97 50 = (611275, 105097650, 38427025, 21364953050) :=
  statsWU_of_cached (by decide) baseStats_97_50 plateStats_97_50 (by decide +kernel)
theorem groupStats_298_97_50 : statsWU 298 97 50 = (613725, 105827750, 38585050, 21582522850) :=
  statsWU_of_cached (by decide) baseStats_97_50 plateStats_97_50 (by decide +kernel)
theorem groupStats_299_97_50 : statsWU 299 97 50 = (616175, 106560300, 38743075, 21801555300) :=
  statsWU_of_cached (by decide) baseStats_97_50 plateStats_97_50 (by decide +kernel)
theorem groupStats_300_97_50 : statsWU 300 97 50 = (618625, 107295300, 38901100, 22022055300) :=
  statsWU_of_cached (by decide) baseStats_97_50 plateStats_97_50 (by decide +kernel)
theorem groupStats_301_97_50 : statsWU 301 97 50 = (621075, 108032750, 39059125, 22244027750) :=
  statsWU_of_cached (by decide) baseStats_97_50 plateStats_97_50 (by decide +kernel)
theorem groupStats_302_97_50 : statsWU 302 97 50 = (623525, 108772650, 39217150, 22467477550) :=
  statsWU_of_cached (by decide) baseStats_97_50 plateStats_97_50 (by decide +kernel)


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

def baseRank_97_51 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData142
def tailRank_97_51 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData41
theorem rank_eq_97_51 : buildWUTables 97 51 = (baseRank_97_51, tailRank_97_51) := by decide +kernel
private theorem baseStats_97_51 : tailBase 97 51 = (118825, 8085000, 6664000, 595546000) := by decide +kernel
private theorem plateStats_97_51 : tailPlate 97 51 = (2450, 158025) := by decide +kernel
theorem groupStats_282_97_51 : statsWU 282 97 51 = (574525, 94440150, 36056650, 18273592050) :=
  statsWU_of_cached (by decide) baseStats_97_51 plateStats_97_51 (by decide +kernel)
theorem groupStats_283_97_51 : statsWU 283 97 51 = (576975, 95133500, 36214675, 18469810100) :=
  statsWU_of_cached (by decide) baseStats_97_51 plateStats_97_51 (by decide +kernel)
theorem groupStats_284_97_51 : statsWU 284 97 51 = (579425, 95829300, 36372700, 18667417300) :=
  statsWU_of_cached (by decide) baseStats_97_51 plateStats_97_51 (by decide +kernel)
theorem groupStats_289_97_51 : statsWU 289 97 51 = (591675, 99345050, 37162825, 19676462050) :=
  statsWU_of_cached (by decide) baseStats_97_51 plateStats_97_51 (by decide +kernel)
theorem groupStats_290_97_51 : statsWU 290 97 51 = (594125, 100055550, 37320850, 19882507050) :=
  statsWU_of_cached (by decide) baseStats_97_51 plateStats_97_51 (by decide +kernel)
theorem groupStats_291_97_51 : statsWU 291 97 51 = (596575, 100768500, 37478875, 20089975500) :=
  statsWU_of_cached (by decide) baseStats_97_51 plateStats_97_51 (by decide +kernel)
theorem groupStats_292_97_51 : statsWU 292 97 51 = (599025, 101483900, 37636900, 20298872300) :=
  statsWU_of_cached (by decide) baseStats_97_51 plateStats_97_51 (by decide +kernel)
theorem groupStats_293_97_51 : statsWU 293 97 51 = (601475, 102201750, 37794925, 20509202350) :=
  statsWU_of_cached (by decide) baseStats_97_51 plateStats_97_51 (by decide +kernel)
theorem groupStats_294_97_51 : statsWU 294 97 51 = (603925, 102922050, 37952950, 20720970550) :=
  statsWU_of_cached (by decide) baseStats_97_51 plateStats_97_51 (by decide +kernel)
theorem groupStats_295_97_51 : statsWU 295 97 51 = (606375, 103644800, 38110975, 20934181800) :=
  statsWU_of_cached (by decide) baseStats_97_51 plateStats_97_51 (by decide +kernel)
theorem groupStats_296_97_51 : statsWU 296 97 51 = (608825, 104370000, 38269000, 21148841000) :=
  statsWU_of_cached (by decide) baseStats_97_51 plateStats_97_51 (by decide +kernel)
theorem groupStats_297_97_51 : statsWU 297 97 51 = (611275, 105097650, 38427025, 21364953050) :=
  statsWU_of_cached (by decide) baseStats_97_51 plateStats_97_51 (by decide +kernel)
theorem groupStats_298_97_51 : statsWU 298 97 51 = (613725, 105827750, 38585050, 21582522850) :=
  statsWU_of_cached (by decide) baseStats_97_51 plateStats_97_51 (by decide +kernel)
theorem groupStats_299_97_51 : statsWU 299 97 51 = (616175, 106560300, 38743075, 21801555300) :=
  statsWU_of_cached (by decide) baseStats_97_51 plateStats_97_51 (by decide +kernel)
theorem groupStats_300_97_51 : statsWU 300 97 51 = (618625, 107295300, 38901100, 22022055300) :=
  statsWU_of_cached (by decide) baseStats_97_51 plateStats_97_51 (by decide +kernel)
theorem groupStats_301_97_51 : statsWU 301 97 51 = (621075, 108032750, 39059125, 22244027750) :=
  statsWU_of_cached (by decide) baseStats_97_51 plateStats_97_51 (by decide +kernel)
theorem groupStats_302_97_51 : statsWU 302 97 51 = (623525, 108772650, 39217150, 22467477550) :=
  statsWU_of_cached (by decide) baseStats_97_51 plateStats_97_51 (by decide +kernel)

def baseRank_97_52 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData142
def tailRank_97_52 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData41
theorem rank_eq_97_52 : buildWUTables 97 52 = (baseRank_97_52, tailRank_97_52) := by decide +kernel
private theorem baseStats_97_52 : tailBase 97 52 = (118825, 8085000, 6664000, 595546000) := by decide +kernel
private theorem plateStats_97_52 : tailPlate 97 52 = (2450, 158025) := by decide +kernel
theorem groupStats_282_97_52 : statsWU 282 97 52 = (574525, 94440150, 36056650, 18273592050) :=
  statsWU_of_cached (by decide) baseStats_97_52 plateStats_97_52 (by decide +kernel)
theorem groupStats_283_97_52 : statsWU 283 97 52 = (576975, 95133500, 36214675, 18469810100) :=
  statsWU_of_cached (by decide) baseStats_97_52 plateStats_97_52 (by decide +kernel)
theorem groupStats_284_97_52 : statsWU 284 97 52 = (579425, 95829300, 36372700, 18667417300) :=
  statsWU_of_cached (by decide) baseStats_97_52 plateStats_97_52 (by decide +kernel)
theorem groupStats_289_97_52 : statsWU 289 97 52 = (591675, 99345050, 37162825, 19676462050) :=
  statsWU_of_cached (by decide) baseStats_97_52 plateStats_97_52 (by decide +kernel)
theorem groupStats_290_97_52 : statsWU 290 97 52 = (594125, 100055550, 37320850, 19882507050) :=
  statsWU_of_cached (by decide) baseStats_97_52 plateStats_97_52 (by decide +kernel)
theorem groupStats_291_97_52 : statsWU 291 97 52 = (596575, 100768500, 37478875, 20089975500) :=
  statsWU_of_cached (by decide) baseStats_97_52 plateStats_97_52 (by decide +kernel)
theorem groupStats_292_97_52 : statsWU 292 97 52 = (599025, 101483900, 37636900, 20298872300) :=
  statsWU_of_cached (by decide) baseStats_97_52 plateStats_97_52 (by decide +kernel)
theorem groupStats_293_97_52 : statsWU 293 97 52 = (601475, 102201750, 37794925, 20509202350) :=
  statsWU_of_cached (by decide) baseStats_97_52 plateStats_97_52 (by decide +kernel)
theorem groupStats_294_97_52 : statsWU 294 97 52 = (603925, 102922050, 37952950, 20720970550) :=
  statsWU_of_cached (by decide) baseStats_97_52 plateStats_97_52 (by decide +kernel)
theorem groupStats_295_97_52 : statsWU 295 97 52 = (606375, 103644800, 38110975, 20934181800) :=
  statsWU_of_cached (by decide) baseStats_97_52 plateStats_97_52 (by decide +kernel)
theorem groupStats_296_97_52 : statsWU 296 97 52 = (608825, 104370000, 38269000, 21148841000) :=
  statsWU_of_cached (by decide) baseStats_97_52 plateStats_97_52 (by decide +kernel)
theorem groupStats_297_97_52 : statsWU 297 97 52 = (611275, 105097650, 38427025, 21364953050) :=
  statsWU_of_cached (by decide) baseStats_97_52 plateStats_97_52 (by decide +kernel)
theorem groupStats_298_97_52 : statsWU 298 97 52 = (613725, 105827750, 38585050, 21582522850) :=
  statsWU_of_cached (by decide) baseStats_97_52 plateStats_97_52 (by decide +kernel)
theorem groupStats_299_97_52 : statsWU 299 97 52 = (616175, 106560300, 38743075, 21801555300) :=
  statsWU_of_cached (by decide) baseStats_97_52 plateStats_97_52 (by decide +kernel)
theorem groupStats_300_97_52 : statsWU 300 97 52 = (618625, 107295300, 38901100, 22022055300) :=
  statsWU_of_cached (by decide) baseStats_97_52 plateStats_97_52 (by decide +kernel)
theorem groupStats_301_97_52 : statsWU 301 97 52 = (621075, 108032750, 39059125, 22244027750) :=
  statsWU_of_cached (by decide) baseStats_97_52 plateStats_97_52 (by decide +kernel)
theorem groupStats_302_97_52 : statsWU 302 97 52 = (623525, 108772650, 39217150, 22467477550) :=
  statsWU_of_cached (by decide) baseStats_97_52 plateStats_97_52 (by decide +kernel)

def baseRank_97_53 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData142
def tailRank_97_53 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData41
theorem rank_eq_97_53 : buildWUTables 97 53 = (baseRank_97_53, tailRank_97_53) := by decide +kernel
private theorem baseStats_97_53 : tailBase 97 53 = (118825, 8085000, 6664000, 595546000) := by decide +kernel
private theorem plateStats_97_53 : tailPlate 97 53 = (2450, 158025) := by decide +kernel
theorem groupStats_282_97_53 : statsWU 282 97 53 = (574525, 94440150, 36056650, 18273592050) :=
  statsWU_of_cached (by decide) baseStats_97_53 plateStats_97_53 (by decide +kernel)
theorem groupStats_283_97_53 : statsWU 283 97 53 = (576975, 95133500, 36214675, 18469810100) :=
  statsWU_of_cached (by decide) baseStats_97_53 plateStats_97_53 (by decide +kernel)
theorem groupStats_284_97_53 : statsWU 284 97 53 = (579425, 95829300, 36372700, 18667417300) :=
  statsWU_of_cached (by decide) baseStats_97_53 plateStats_97_53 (by decide +kernel)
theorem groupStats_289_97_53 : statsWU 289 97 53 = (591675, 99345050, 37162825, 19676462050) :=
  statsWU_of_cached (by decide) baseStats_97_53 plateStats_97_53 (by decide +kernel)
theorem groupStats_290_97_53 : statsWU 290 97 53 = (594125, 100055550, 37320850, 19882507050) :=
  statsWU_of_cached (by decide) baseStats_97_53 plateStats_97_53 (by decide +kernel)
theorem groupStats_291_97_53 : statsWU 291 97 53 = (596575, 100768500, 37478875, 20089975500) :=
  statsWU_of_cached (by decide) baseStats_97_53 plateStats_97_53 (by decide +kernel)
theorem groupStats_292_97_53 : statsWU 292 97 53 = (599025, 101483900, 37636900, 20298872300) :=
  statsWU_of_cached (by decide) baseStats_97_53 plateStats_97_53 (by decide +kernel)
theorem groupStats_293_97_53 : statsWU 293 97 53 = (601475, 102201750, 37794925, 20509202350) :=
  statsWU_of_cached (by decide) baseStats_97_53 plateStats_97_53 (by decide +kernel)
theorem groupStats_294_97_53 : statsWU 294 97 53 = (603925, 102922050, 37952950, 20720970550) :=
  statsWU_of_cached (by decide) baseStats_97_53 plateStats_97_53 (by decide +kernel)
theorem groupStats_295_97_53 : statsWU 295 97 53 = (606375, 103644800, 38110975, 20934181800) :=
  statsWU_of_cached (by decide) baseStats_97_53 plateStats_97_53 (by decide +kernel)
theorem groupStats_296_97_53 : statsWU 296 97 53 = (608825, 104370000, 38269000, 21148841000) :=
  statsWU_of_cached (by decide) baseStats_97_53 plateStats_97_53 (by decide +kernel)
theorem groupStats_297_97_53 : statsWU 297 97 53 = (611275, 105097650, 38427025, 21364953050) :=
  statsWU_of_cached (by decide) baseStats_97_53 plateStats_97_53 (by decide +kernel)
theorem groupStats_298_97_53 : statsWU 298 97 53 = (613725, 105827750, 38585050, 21582522850) :=
  statsWU_of_cached (by decide) baseStats_97_53 plateStats_97_53 (by decide +kernel)
theorem groupStats_299_97_53 : statsWU 299 97 53 = (616175, 106560300, 38743075, 21801555300) :=
  statsWU_of_cached (by decide) baseStats_97_53 plateStats_97_53 (by decide +kernel)
theorem groupStats_300_97_53 : statsWU 300 97 53 = (618625, 107295300, 38901100, 22022055300) :=
  statsWU_of_cached (by decide) baseStats_97_53 plateStats_97_53 (by decide +kernel)
theorem groupStats_301_97_53 : statsWU 301 97 53 = (621075, 108032750, 39059125, 22244027750) :=
  statsWU_of_cached (by decide) baseStats_97_53 plateStats_97_53 (by decide +kernel)
theorem groupStats_302_97_53 : statsWU 302 97 53 = (623525, 108772650, 39217150, 22467477550) :=
  statsWU_of_cached (by decide) baseStats_97_53 plateStats_97_53 (by decide +kernel)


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

def baseRank_98_49 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData143
def tailRank_98_49 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData43
theorem rank_eq_98_49 : buildWUTables 98 49 = (baseRank_98_49, tailRank_98_49) := by decide +kernel
private theorem baseStats_98_49 : tailBase 98 49 = (122500, 8421875, 6942075, 626801875) := by decide +kernel
private theorem plateStats_98_49 : tailPlate 98 49 = (2500, 162925) := by decide +kernel
theorem groupStats_282_98_49 : statsWU 282 98 49 = (585000, 96296875, 37083200, 18642101875) :=
  statsWU_of_cached (by decide) baseStats_98_49 plateStats_98_49 (by decide +kernel)
theorem groupStats_287_98_49 : statsWU 287 98 49 = (597500, 99859375, 37897825, 19657439375) :=
  statsWU_of_cached (by decide) baseStats_98_49 plateStats_98_49 (by decide +kernel)
theorem groupStats_288_98_49 : statsWU 288 98 49 = (600000, 100579375, 38060750, 19864799375) :=
  statsWU_of_cached (by decide) baseStats_98_49 plateStats_98_49 (by decide +kernel)
theorem groupStats_289_98_49 : statsWU 289 98 49 = (602500, 101301875, 38223675, 20073601875) :=
  statsWU_of_cached (by decide) baseStats_98_49 plateStats_98_49 (by decide +kernel)
theorem groupStats_290_98_49 : statsWU 290 98 49 = (605000, 102026875, 38386600, 20283851875) :=
  statsWU_of_cached (by decide) baseStats_98_49 plateStats_98_49 (by decide +kernel)
theorem groupStats_291_98_49 : statsWU 291 98 49 = (607500, 102754375, 38549525, 20495554375) :=
  statsWU_of_cached (by decide) baseStats_98_49 plateStats_98_49 (by decide +kernel)
theorem groupStats_292_98_49 : statsWU 292 98 49 = (610000, 103484375, 38712450, 20708714375) :=
  statsWU_of_cached (by decide) baseStats_98_49 plateStats_98_49 (by decide +kernel)
theorem groupStats_293_98_49 : statsWU 293 98 49 = (612500, 104216875, 38875375, 20923336875) :=
  statsWU_of_cached (by decide) baseStats_98_49 plateStats_98_49 (by decide +kernel)
theorem groupStats_294_98_49 : statsWU 294 98 49 = (615000, 104951875, 39038300, 21139426875) :=
  statsWU_of_cached (by decide) baseStats_98_49 plateStats_98_49 (by decide +kernel)
theorem groupStats_295_98_49 : statsWU 295 98 49 = (617500, 105689375, 39201225, 21356989375) :=
  statsWU_of_cached (by decide) baseStats_98_49 plateStats_98_49 (by decide +kernel)
theorem groupStats_296_98_49 : statsWU 296 98 49 = (620000, 106429375, 39364150, 21576029375) :=
  statsWU_of_cached (by decide) baseStats_98_49 plateStats_98_49 (by decide +kernel)
theorem groupStats_297_98_49 : statsWU 297 98 49 = (622500, 107171875, 39527075, 21796551875) :=
  statsWU_of_cached (by decide) baseStats_98_49 plateStats_98_49 (by decide +kernel)
theorem groupStats_298_98_49 : statsWU 298 98 49 = (625000, 107916875, 39690000, 22018561875) :=
  statsWU_of_cached (by decide) baseStats_98_49 plateStats_98_49 (by decide +kernel)
theorem groupStats_314_98_49 : statsWU 314 98 49 = (665000, 120176875, 42296800, 25777101875) :=
  statsWU_of_cached (by decide) baseStats_98_49 plateStats_98_49 (by decide +kernel)
theorem groupStats_315_98_49 : statsWU 315 98 49 = (667500, 120964375, 42459725, 26025164375) :=
  statsWU_of_cached (by decide) baseStats_98_49 plateStats_98_49 (by decide +kernel)
theorem groupStats_316_98_49 : statsWU 316 98 49 = (670000, 121754375, 42622650, 26274804375) :=
  statsWU_of_cached (by decide) baseStats_98_49 plateStats_98_49 (by decide +kernel)
theorem groupStats_317_98_49 : statsWU 317 98 49 = (672500, 122546875, 42785575, 26526026875) :=
  statsWU_of_cached (by decide) baseStats_98_49 plateStats_98_49 (by decide +kernel)

def baseRank_98_50 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData143
def tailRank_98_50 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData43
theorem rank_eq_98_50 : buildWUTables 98 50 = (baseRank_98_50, tailRank_98_50) := by decide +kernel
private theorem baseStats_98_50 : tailBase 98 50 = (122500, 8421875, 6942075, 626801875) := by decide +kernel
private theorem plateStats_98_50 : tailPlate 98 50 = (2500, 162925) := by decide +kernel
theorem groupStats_282_98_50 : statsWU 282 98 50 = (585000, 96296875, 37083200, 18642101875) :=
  statsWU_of_cached (by decide) baseStats_98_50 plateStats_98_50 (by decide +kernel)
theorem groupStats_287_98_50 : statsWU 287 98 50 = (597500, 99859375, 37897825, 19657439375) :=
  statsWU_of_cached (by decide) baseStats_98_50 plateStats_98_50 (by decide +kernel)
theorem groupStats_288_98_50 : statsWU 288 98 50 = (600000, 100579375, 38060750, 19864799375) :=
  statsWU_of_cached (by decide) baseStats_98_50 plateStats_98_50 (by decide +kernel)
theorem groupStats_289_98_50 : statsWU 289 98 50 = (602500, 101301875, 38223675, 20073601875) :=
  statsWU_of_cached (by decide) baseStats_98_50 plateStats_98_50 (by decide +kernel)
theorem groupStats_290_98_50 : statsWU 290 98 50 = (605000, 102026875, 38386600, 20283851875) :=
  statsWU_of_cached (by decide) baseStats_98_50 plateStats_98_50 (by decide +kernel)
theorem groupStats_291_98_50 : statsWU 291 98 50 = (607500, 102754375, 38549525, 20495554375) :=
  statsWU_of_cached (by decide) baseStats_98_50 plateStats_98_50 (by decide +kernel)
theorem groupStats_292_98_50 : statsWU 292 98 50 = (610000, 103484375, 38712450, 20708714375) :=
  statsWU_of_cached (by decide) baseStats_98_50 plateStats_98_50 (by decide +kernel)
theorem groupStats_293_98_50 : statsWU 293 98 50 = (612500, 104216875, 38875375, 20923336875) :=
  statsWU_of_cached (by decide) baseStats_98_50 plateStats_98_50 (by decide +kernel)
theorem groupStats_294_98_50 : statsWU 294 98 50 = (615000, 104951875, 39038300, 21139426875) :=
  statsWU_of_cached (by decide) baseStats_98_50 plateStats_98_50 (by decide +kernel)
theorem groupStats_295_98_50 : statsWU 295 98 50 = (617500, 105689375, 39201225, 21356989375) :=
  statsWU_of_cached (by decide) baseStats_98_50 plateStats_98_50 (by decide +kernel)
theorem groupStats_296_98_50 : statsWU 296 98 50 = (620000, 106429375, 39364150, 21576029375) :=
  statsWU_of_cached (by decide) baseStats_98_50 plateStats_98_50 (by decide +kernel)
theorem groupStats_297_98_50 : statsWU 297 98 50 = (622500, 107171875, 39527075, 21796551875) :=
  statsWU_of_cached (by decide) baseStats_98_50 plateStats_98_50 (by decide +kernel)
theorem groupStats_314_98_50 : statsWU 314 98 50 = (665000, 120176875, 42296800, 25777101875) :=
  statsWU_of_cached (by decide) baseStats_98_50 plateStats_98_50 (by decide +kernel)
theorem groupStats_315_98_50 : statsWU 315 98 50 = (667500, 120964375, 42459725, 26025164375) :=
  statsWU_of_cached (by decide) baseStats_98_50 plateStats_98_50 (by decide +kernel)
theorem groupStats_316_98_50 : statsWU 316 98 50 = (670000, 121754375, 42622650, 26274804375) :=
  statsWU_of_cached (by decide) baseStats_98_50 plateStats_98_50 (by decide +kernel)

def baseRank_98_51 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData143
def tailRank_98_51 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData43
theorem rank_eq_98_51 : buildWUTables 98 51 = (baseRank_98_51, tailRank_98_51) := by decide +kernel
private theorem baseStats_98_51 : tailBase 98 51 = (122500, 8421875, 6942075, 626801875) := by decide +kernel
private theorem plateStats_98_51 : tailPlate 98 51 = (2500, 162925) := by decide +kernel
theorem groupStats_282_98_51 : statsWU 282 98 51 = (585000, 96296875, 37083200, 18642101875) :=
  statsWU_of_cached (by decide) baseStats_98_51 plateStats_98_51 (by decide +kernel)
theorem groupStats_287_98_51 : statsWU 287 98 51 = (597500, 99859375, 37897825, 19657439375) :=
  statsWU_of_cached (by decide) baseStats_98_51 plateStats_98_51 (by decide +kernel)
theorem groupStats_288_98_51 : statsWU 288 98 51 = (600000, 100579375, 38060750, 19864799375) :=
  statsWU_of_cached (by decide) baseStats_98_51 plateStats_98_51 (by decide +kernel)
theorem groupStats_289_98_51 : statsWU 289 98 51 = (602500, 101301875, 38223675, 20073601875) :=
  statsWU_of_cached (by decide) baseStats_98_51 plateStats_98_51 (by decide +kernel)
theorem groupStats_290_98_51 : statsWU 290 98 51 = (605000, 102026875, 38386600, 20283851875) :=
  statsWU_of_cached (by decide) baseStats_98_51 plateStats_98_51 (by decide +kernel)
theorem groupStats_291_98_51 : statsWU 291 98 51 = (607500, 102754375, 38549525, 20495554375) :=
  statsWU_of_cached (by decide) baseStats_98_51 plateStats_98_51 (by decide +kernel)
theorem groupStats_292_98_51 : statsWU 292 98 51 = (610000, 103484375, 38712450, 20708714375) :=
  statsWU_of_cached (by decide) baseStats_98_51 plateStats_98_51 (by decide +kernel)
theorem groupStats_293_98_51 : statsWU 293 98 51 = (612500, 104216875, 38875375, 20923336875) :=
  statsWU_of_cached (by decide) baseStats_98_51 plateStats_98_51 (by decide +kernel)
theorem groupStats_294_98_51 : statsWU 294 98 51 = (615000, 104951875, 39038300, 21139426875) :=
  statsWU_of_cached (by decide) baseStats_98_51 plateStats_98_51 (by decide +kernel)
theorem groupStats_295_98_51 : statsWU 295 98 51 = (617500, 105689375, 39201225, 21356989375) :=
  statsWU_of_cached (by decide) baseStats_98_51 plateStats_98_51 (by decide +kernel)
theorem groupStats_296_98_51 : statsWU 296 98 51 = (620000, 106429375, 39364150, 21576029375) :=
  statsWU_of_cached (by decide) baseStats_98_51 plateStats_98_51 (by decide +kernel)
theorem groupStats_297_98_51 : statsWU 297 98 51 = (622500, 107171875, 39527075, 21796551875) :=
  statsWU_of_cached (by decide) baseStats_98_51 plateStats_98_51 (by decide +kernel)
theorem groupStats_314_98_51 : statsWU 314 98 51 = (665000, 120176875, 42296800, 25777101875) :=
  statsWU_of_cached (by decide) baseStats_98_51 plateStats_98_51 (by decide +kernel)
theorem groupStats_315_98_51 : statsWU 315 98 51 = (667500, 120964375, 42459725, 26025164375) :=
  statsWU_of_cached (by decide) baseStats_98_51 plateStats_98_51 (by decide +kernel)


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

def baseRank_98_52 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData143
def tailRank_98_52 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData43
theorem rank_eq_98_52 : buildWUTables 98 52 = (baseRank_98_52, tailRank_98_52) := by decide +kernel
private theorem baseStats_98_52 : tailBase 98 52 = (122500, 8421875, 6942075, 626801875) := by decide +kernel
private theorem plateStats_98_52 : tailPlate 98 52 = (2500, 162925) := by decide +kernel
theorem groupStats_282_98_52 : statsWU 282 98 52 = (585000, 96296875, 37083200, 18642101875) :=
  statsWU_of_cached (by decide) baseStats_98_52 plateStats_98_52 (by decide +kernel)
theorem groupStats_287_98_52 : statsWU 287 98 52 = (597500, 99859375, 37897825, 19657439375) :=
  statsWU_of_cached (by decide) baseStats_98_52 plateStats_98_52 (by decide +kernel)
theorem groupStats_288_98_52 : statsWU 288 98 52 = (600000, 100579375, 38060750, 19864799375) :=
  statsWU_of_cached (by decide) baseStats_98_52 plateStats_98_52 (by decide +kernel)
theorem groupStats_289_98_52 : statsWU 289 98 52 = (602500, 101301875, 38223675, 20073601875) :=
  statsWU_of_cached (by decide) baseStats_98_52 plateStats_98_52 (by decide +kernel)
theorem groupStats_290_98_52 : statsWU 290 98 52 = (605000, 102026875, 38386600, 20283851875) :=
  statsWU_of_cached (by decide) baseStats_98_52 plateStats_98_52 (by decide +kernel)
theorem groupStats_291_98_52 : statsWU 291 98 52 = (607500, 102754375, 38549525, 20495554375) :=
  statsWU_of_cached (by decide) baseStats_98_52 plateStats_98_52 (by decide +kernel)
theorem groupStats_292_98_52 : statsWU 292 98 52 = (610000, 103484375, 38712450, 20708714375) :=
  statsWU_of_cached (by decide) baseStats_98_52 plateStats_98_52 (by decide +kernel)
theorem groupStats_293_98_52 : statsWU 293 98 52 = (612500, 104216875, 38875375, 20923336875) :=
  statsWU_of_cached (by decide) baseStats_98_52 plateStats_98_52 (by decide +kernel)
theorem groupStats_294_98_52 : statsWU 294 98 52 = (615000, 104951875, 39038300, 21139426875) :=
  statsWU_of_cached (by decide) baseStats_98_52 plateStats_98_52 (by decide +kernel)
theorem groupStats_295_98_52 : statsWU 295 98 52 = (617500, 105689375, 39201225, 21356989375) :=
  statsWU_of_cached (by decide) baseStats_98_52 plateStats_98_52 (by decide +kernel)
theorem groupStats_296_98_52 : statsWU 296 98 52 = (620000, 106429375, 39364150, 21576029375) :=
  statsWU_of_cached (by decide) baseStats_98_52 plateStats_98_52 (by decide +kernel)
theorem groupStats_314_98_52 : statsWU 314 98 52 = (665000, 120176875, 42296800, 25777101875) :=
  statsWU_of_cached (by decide) baseStats_98_52 plateStats_98_52 (by decide +kernel)

def baseRank_98_53 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData143
def tailRank_98_53 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData43
theorem rank_eq_98_53 : buildWUTables 98 53 = (baseRank_98_53, tailRank_98_53) := by decide +kernel
private theorem baseStats_98_53 : tailBase 98 53 = (122500, 8421875, 6942075, 626801875) := by decide +kernel
private theorem plateStats_98_53 : tailPlate 98 53 = (2500, 162925) := by decide +kernel
theorem groupStats_282_98_53 : statsWU 282 98 53 = (585000, 96296875, 37083200, 18642101875) :=
  statsWU_of_cached (by decide) baseStats_98_53 plateStats_98_53 (by decide +kernel)
theorem groupStats_287_98_53 : statsWU 287 98 53 = (597500, 99859375, 37897825, 19657439375) :=
  statsWU_of_cached (by decide) baseStats_98_53 plateStats_98_53 (by decide +kernel)
theorem groupStats_288_98_53 : statsWU 288 98 53 = (600000, 100579375, 38060750, 19864799375) :=
  statsWU_of_cached (by decide) baseStats_98_53 plateStats_98_53 (by decide +kernel)
theorem groupStats_289_98_53 : statsWU 289 98 53 = (602500, 101301875, 38223675, 20073601875) :=
  statsWU_of_cached (by decide) baseStats_98_53 plateStats_98_53 (by decide +kernel)
theorem groupStats_290_98_53 : statsWU 290 98 53 = (605000, 102026875, 38386600, 20283851875) :=
  statsWU_of_cached (by decide) baseStats_98_53 plateStats_98_53 (by decide +kernel)
theorem groupStats_291_98_53 : statsWU 291 98 53 = (607500, 102754375, 38549525, 20495554375) :=
  statsWU_of_cached (by decide) baseStats_98_53 plateStats_98_53 (by decide +kernel)
theorem groupStats_292_98_53 : statsWU 292 98 53 = (610000, 103484375, 38712450, 20708714375) :=
  statsWU_of_cached (by decide) baseStats_98_53 plateStats_98_53 (by decide +kernel)
theorem groupStats_293_98_53 : statsWU 293 98 53 = (612500, 104216875, 38875375, 20923336875) :=
  statsWU_of_cached (by decide) baseStats_98_53 plateStats_98_53 (by decide +kernel)
theorem groupStats_294_98_53 : statsWU 294 98 53 = (615000, 104951875, 39038300, 21139426875) :=
  statsWU_of_cached (by decide) baseStats_98_53 plateStats_98_53 (by decide +kernel)
theorem groupStats_295_98_53 : statsWU 295 98 53 = (617500, 105689375, 39201225, 21356989375) :=
  statsWU_of_cached (by decide) baseStats_98_53 plateStats_98_53 (by decide +kernel)
theorem groupStats_296_98_53 : statsWU 296 98 53 = (620000, 106429375, 39364150, 21576029375) :=
  statsWU_of_cached (by decide) baseStats_98_53 plateStats_98_53 (by decide +kernel)

def baseRank_99_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData144
def tailRank_99_47 : BTree Nat := Koala7000.Anchor25QCert.PackedRankData7040.rankData39
theorem rank_eq_99_47 : buildWUTables 99 47 = (baseRank_99_47, tailRank_99_47) := by decide +kernel
private theorem baseStats_99_47 : tailBase 99 47 = (125928, 8745424, 7197224, 657539624) := by decide +kernel
private theorem plateStats_99_47 : tailPlate 99 47 = (2544, 167288) := by decide +kernel
theorem groupStats_306_99_47 : statsWU 306 99 47 = (655080, 115898704, 41993128, 24263804072) :=
  statsWU_of_cached (by decide) baseStats_99_47 plateStats_99_47 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularTail7040

end BundlePiece7
