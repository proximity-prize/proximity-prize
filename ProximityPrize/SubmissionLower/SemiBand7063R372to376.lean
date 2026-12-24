import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan372to376
theorem fp : FracPrice 372 48121 1116 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3980,1310,2925,⟨1431297536,6603199305600,2437793776800,70530502451161728⟩,14421141912660⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 69688895484338232
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,79236,585815,585815⟩
def g1 : Grid := ⟨6412,2110,4713,⟨5974898688,44407313972736,16392882834240,763966220142537984⟩,97010380791144⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 754863291912846960
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,6975,1823403,1832231⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 372 376 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 6412 2110 1950 79236 34358759411133511080 := approveClipFast 6412 2110 1950 79236 0 4067 4308 34358759411133511080 (by decide +kernel)
theorem e1 : Band.Earn 6412 2110 1950 6975 1844691126735632976 := approveClipFast 6412 2110 1950 6975 0 2674 4308 1844691126735632976 (by decide +kernel)
theorem e2 : Band.Earn 6412 2110 1383 79236 59791551663362335560 := approveClipFast 6412 2110 1383 79236 38 2366 4875 59791551663362335560 (by decide +kernel)
theorem e3 : Band.Earn 6412 2110 1383 6975 3398242411729546992 := approveClipFast 6412 2110 1383 6975 38 2366 4875 3398242411729546992 (by decide +kernel)
def r0 : Suite := ⟨⟨6412,2110,79236,6975,44,1853,880,1440,1950,1383,2110,4⟩,1821,1853,1445,9,8,0,2634,808320,15144668,351228,13217736,306539,7109,⟨2363,6,1069,109,21,61,11,115,25,2002400980061,700,225⟩,⟨101857,6,1069,190,849,500,48,1800,200,100,2937,578⟩,6489,2110,2840,251⟩
theorem ts0 : SoundFracSemi r0 376 48121 1116 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 372 376 48121 1116 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 372 376 g1 g1 g1loss 34358759411133511080 1844691126735632976 59791551663362335560 3398242411729546992 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 372 376 48121 1116 465864) 15 165550070689160893 := ⟨r0,413,973,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨340,112⟩) 376 221391602995099030 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 372 376 48121 1116 465864) := schedule (strip auxSeed0 empty ⟨340,112⟩) 376 221391602995099030 1513560793234116 [⟨15,100000000,165550070689160893⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 372 376 48121 1116 465864) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
def g2 : Grid := ⟨6072,1998,4463,⟨5074000000,35711587500000,13182113358000,581818099712001600⟩,78012678619140⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 574886647934352192
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e4 : Band.Earn 6072 1998 1855 79236 27302753705555368584 := approveClipFast 6072 1998 1855 79236 0 3877 4071 27302753705555368584 (by decide +kernel)
theorem e5 : Band.Earn 6072 1998 1855 6975 1514349487022826024 := approveClipFast 6072 1998 1855 6975 0 2902 4071 1514349487022826024 (by decide +kernel)
theorem e6 : Band.Earn 6072 1998 1310 79236 48168455305575628008 := approveClipFast 6072 1998 1310 79236 35 2242 4616 48168455305575628008 (by decide +kernel)
theorem e7 : Band.Earn 6072 1998 1310 6975 2819574875272148496 := approveClipFast 6072 1998 1310 6975 35 2242 4616 2819574875272148496 (by decide +kernel)
def r1 : Suite := ⟨⟨6072,1998,79236,6975,44,1765,866,1352,1855,1310,1998,4⟩,1733,1765,1358,9,8,0,2515,658845,13279573,307973,11632667,269779,6256,⟨2288,6,1012,103,22,59,11,112,24,2002400930059,667,213⟩,⟨98636,6,1012,185,874,500,48,1800,200,100,2907,568⟩,6109,1998,2872,253⟩
theorem ts1 : SoundFracSemi r1 376 48121 1116 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 372 376 48121 1116 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 372 376 g2 g2 g2loss 27302753705555368584 1514349487022826024 48168455305575628008 2819574875272148496 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 372 376 48121 1116 465864) 17 159724199005787771 := ⟨r1,413,899,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨6072,1998,79236,6975,44,1765,838,1352,1855,1310,1998,4⟩,1733,1765,1357,9,8,0,2272,696725,13708427,317919,11994965,278181,6451,⟨2216,6,1012,103,21,58,11,113,24,2002400930058,668,213⟩,⟨95550,6,1012,183,841,500,48,1800,200,100,2895,564⟩,6113,1998,2827,249⟩
theorem ts2 : SoundFracSemi r2 376 48121 1116 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 372 376 48121 1116 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 372 376 g2 g2 g2loss 27302753705555368584 1514349487022826024 48168455305575628008 2819574875272148496 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 372 376 48121 1116 465864) 16 154877325970541320 := ⟨r2,413,927,t2,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 376 221391602995099030 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 372 376 48121 1116 465864) := schedule (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 376 221391602995099030 6556083519089338 [⟨17,5560970,159724199005787771⟩,⟨16,100000000,154877325970541320⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 372 376 48121 1116 465864) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
def g3 : Grid := ⟨5562,1830,4088,⟨3899932288,25142525740696,9279864847120,375250323315278880⟩,54922673882952⟩
theorem g3ok : Ready g3 := Ready.ok _ (by decide +kernel)
def g3loss : ℤ := 370780124302165896
theorem g3lossok : GoodLoss g3 g3loss := checkLossFull_ok _ _ g3ok (by decide +kernel)
theorem e8 : Band.Earn 5562 1830 1712 79236 18825573384207050688 := approveClipFast 5562 1830 1712 79236 0 3590 3716 18825573384207050688 (by decide +kernel)
theorem e9 : Band.Earn 5562 1830 1712 6975 1059667491511886616 := approveClipFast 5562 1830 1712 6975 0 3244 3716 1059667491511886616 (by decide +kernel)
theorem e10 : Band.Earn 5562 1830 1200 79236 34005620271093095448 := approveClipFast 5562 1830 1200 79236 32 2054 4228 34005620271093095448 (by decide +kernel)
theorem e11 : Band.Earn 5562 1830 1200 6975 2077220349538483896 := approveClipFast 5562 1830 1200 6975 32 2054 4228 2077220349538483896 (by decide +kernel)
def r3 : Suite := ⟨⟨5562,1830,79236,6975,44,1630,817,1224,1712,1200,1830,4⟩,1598,1630,1230,9,8,0,1912,499750,10827929,251116,9550634,221493,5136,⟨2156,6,927,94,23,56,11,110,23,2002500850056,617,195⟩,⟨92960,6,927,178,888,500,48,1800,200,100,2865,554⟩,5562,1830,2914,255⟩
theorem ts3 : SoundFracSemi r3 376 48121 1116 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 372 376 48121 1116 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 372 376 g3 g3 g3loss 18825573384207050688 1059667491511886616 34005620271093095448 2077220349538483896 g3ok g3ok g3lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1662,548⟩) 372 376 48121 1116 465864) 19 149672212850516641 := ⟨r3,406,813,t3,by decide +kernel⟩
def r4 : Suite := ⟨⟨5562,1830,79236,6975,44,1630,775,1217,1712,1200,1830,4⟩,1598,1630,1223,9,8,0,2062,539520,11623697,269571,10217151,236951,5495,⟨2009,6,927,94,21,53,11,106,23,2002300860053,619,195⟩,⟨86596,6,927,173,826,500,48,1800,200,100,2835,544⟩,5562,1830,2812,246⟩
theorem ts4 : SoundFracSemi r4 376 48121 1116 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 372 376 48121 1116 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 372 376 g3 g3 g3loss 18825573384207050688 1059667491511886616 34005620271093095448 2077220349538483896 g3ok g3ok g3lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1662,548⟩) 372 376 48121 1116 465864) 18 139822279680107794 := ⟨r4,413,855,t4,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨850,280⟩ ⟨1662,548⟩) 376 221391602995099030 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1662,548⟩) 372 376 48121 1116 465864) := schedule (strip auxSeed0 ⟨850,280⟩ ⟨1662,548⟩) 376 221391602995099030 26849207647792777 [⟨19,5003968,149672212850516641⟩,⟨18,100000000,139822279680107794⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1662,548⟩) 372 376 48121 1116 465864) (by decide +kernel) ⟨leaf0_2_0,leaf0_2_1,trivial⟩
def g4 : Grid := ⟨4750,1562,3491,⟨2427750280,13365559966838,4930732704216,170401708697782320⟩,29198837036604⟩
theorem g4ok : Ready g4 := Ready.ok _ (by decide +kernel)
def g4loss : ℤ := 168373317990291384
theorem g4lossok : GoodLoss g4 g4loss := checkLossFull_ok _ _ g4ok (by decide +kernel)
theorem e12 : Band.Earn 4750 1562 1476 79236 9739058208533884512 := approveClipFast 4750 1562 1476 79236 0 3108 3160 9739058208533884512 (by decide +kernel)
theorem e13 : Band.Earn 4750 1562 1476 6975 575572052799721224 := approveClipFast 4750 1562 1476 6975 0 3108 3160 575572052799721224 (by decide +kernel)
theorem e14 : Band.Earn 4750 1562 1025 79236 18154669213945807560 := approveClipFast 4750 1562 1025 79236 27 1755 3611 18154669213945807560 (by decide +kernel)
theorem e15 : Band.Earn 4750 1562 1025 6975 1182073305531164112 := approveClipFast 4750 1562 1025 6975 27 1755 3611 1182073305531164112 (by decide +kernel)
def r5 : Suite := ⟨⟨4750,1562,79236,6975,44,1409,681,1045,1476,1025,1562,4⟩,1377,1409,1051,8,7,0,1464,381751,7382045,171200,6629287,153743,3565,⟨1968,6,792,90,22,52,11,105,23,2002500800052,582,187⟩,⟨84846,6,792,170,849,500,48,1800,200,100,2817,538⟩,5269,1694,3013,260⟩
theorem ts5 : SoundFracSemi r5 376 48121 1116 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 372 376 48121 1116 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 372 376 g4 g4 g4loss 9739058208533884512 575572052799721224 18154669213945807560 1182073305531164112 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_3_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1662,548⟩ ⟨2432,800⟩) 372 376 48121 1116 465864) 21 144069501864821031 := ⟨r5,364,728,t5,by decide +kernel⟩
def r6 : Suite := ⟨⟨4750,1562,79236,6975,44,1409,672,996,1476,1025,1562,4⟩,1377,1409,1003,9,8,0,1428,323992,8580703,198999,7613034,176557,4094,⟨1693,6,792,81,21,59,10,104,22,2002300730059,539,169⟩,⟨72994,6,792,157,808,500,48,1800,200,100,2739,512⟩,4750,1562,2794,242⟩
theorem ts6 : SoundFracSemi r6 376 48121 1116 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 372 376 48121 1116 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 372 376 g4 g4 g4loss 9739058208533884512 575572052799721224 18154669213945807560 1182073305531164112 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_3_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1662,548⟩ ⟨2432,800⟩) 372 376 48121 1116 465864) 18 117561938657620782 := ⟨r6,413,826,t6,by decide +kernel⟩
theorem sched0_3 : Schedule (strip auxSeed0 ⟨1662,548⟩ ⟨2432,800⟩) 376 221391602995099030 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1662,548⟩ ⟨2432,800⟩) 372 376 48121 1116 465864) := schedule (strip auxSeed0 ⟨1662,548⟩ ⟨2432,800⟩) 376 221391602995099030 44768308780304925 [⟨21,13710624,144069501864821031⟩,⟨18,100000000,117561938657620782⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1662,548⟩ ⟨2432,800⟩) 372 376 48121 1116 465864) (by decide +kernel) ⟨leaf0_3_0,leaf0_3_1,trivial⟩
theorem e16 : Band.Earn 3980 1310 1246 79236 4719159638559831168 := approveClipFast 3980 1310 1246 79236 0 2631 2638 4719159638559831168 (by decide +kernel)
theorem e17 : Band.Earn 3980 1310 1246 6975 301608018077491584 := approveClipFast 3980 1310 1246 6975 0 2631 2638 301608018077491584 (by decide +kernel)
theorem e18 : Band.Earn 3980 1310 859 79236 9004494143233179000 := approveClipFast 3980 1310 859 79236 23 1470 3025 9004494143233179000 (by decide +kernel)
theorem e19 : Band.Earn 3980 1310 859 6975 620489394923402232 := approveClipFast 3980 1310 859 6975 23 1470 3025 620489394923402232 (by decide +kernel)
def r7 : Suite := ⟨⟨3980,1310,79236,6975,44,1191,592,892,1246,859,1310,4⟩,1159,1191,898,6,6,0,1034,268766,4071205,94417,3787691,87842,2037,⟨2103,6,664,97,21,55,11,108,23,2002400870055,627,201⟩,⟨90652,6,664,174,945,500,48,1800,200,100,2841,546⟩,5995,1922,3401,287⟩
theorem ts7 : SoundFracSemi r7 376 48121 1116 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 372 376 48121 1116 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 372 376 g0 g0 g0loss 4719159638559831168 301608018077491584 9004494143233179000 620489394923402232 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_4_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2432,800⟩ ⟨5707,1878⟩) 372 376 48121 1116 465864) 24 188877949084811244 := ⟨r7,299,599,t7,by decide +kernel⟩
def r8 : Suite := ⟨⟨3980,1310,79236,6975,44,1191,569,778,1246,859,1310,4⟩,1159,1191,788,9,8,0,1021,163573,6044293,140176,5431481,125964,2921,⟨1417,6,664,68,21,59,10,104,22,2002400600059,461,143⟩,⟨61060,6,664,143,760,500,48,1800,200,100,2655,484⟩,3980,1310,2791,239⟩
theorem ts8 : SoundFracSemi r8 376 48121 1116 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 372 376 48121 1116 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 372 376 g0 g0 g0loss 4719159638559831168 301608018077491584 9004494143233179000 620489394923402232 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_4_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2432,800⟩ ⟨5707,1878⟩) 372 376 48121 1116 465864) 18 98442673300228564 := ⟨r8,413,826,t8,by decide +kernel⟩
theorem sched0_4 : Schedule (strip auxSeed0 ⟨2432,800⟩ ⟨5707,1878⟩) 376 221391602995099030 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2432,800⟩ ⟨5707,1878⟩) 372 376 48121 1116 465864) := schedule (strip auxSeed0 ⟨2432,800⟩ ⟨5707,1878⟩) 376 221391602995099030 103068147545563262 [⟨24,24368365,188877949084811244⟩,⟨18,100000000,98442673300228564⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2432,800⟩ ⟨5707,1878⟩) 372 376 48121 1116 465864) (by decide +kernel) ⟨leaf0_4_0,leaf0_4_1,trivial⟩
theorem leaf0_5_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5707,1878⟩ (finish auxSeed0)) 372 376 48121 1116 465864) 24 188877949084811244 := ⟨r7,299,599,t7,by decide +kernel⟩
theorem leaf0_5_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5707,1878⟩ (finish auxSeed0)) 372 376 48121 1116 465864) 18 98442673300228564 := ⟨r8,413,826,t8,by decide +kernel⟩
theorem sched0_5 : Schedule (strip auxSeed0 ⟨5707,1878⟩ (finish auxSeed0)) 376 221391602995099030 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5707,1878⟩ (finish auxSeed0)) 372 376 48121 1116 465864) := schedule (strip auxSeed0 ⟨5707,1878⟩ (finish auxSeed0)) 376 221391602995099030 118687890455555345 [⟨24,24368365,188877949084811244⟩,⟨18,100000000,98442673300228564⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5707,1878⟩ (finish auxSeed0)) 372 376 48121 1116 465864) (by decide +kernel) ⟨leaf0_5_0,leaf0_5_1,trivial⟩
theorem f0 : windowSemantic d0 372 376 48121 1116 465864 221391602995099030 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨340,112⟩ sched0_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,280⟩ sched0_1 (WindowCoverSemantic.more ⟨850,280⟩ ⟨1662,548⟩ sched0_2 (WindowCoverSemantic.more ⟨1662,548⟩ ⟨2432,800⟩ sched0_3 (WindowCoverSemantic.more ⟨2432,800⟩ ⟨5707,1878⟩ sched0_4 (WindowCoverSemantic.last ⟨5707,1878⟩ sched0_5)))))⟩
def g5 : Grid := ⟨6309,2076,4637,⟨5691234712,41619274010744,15362987593808,704516639937045408⟩,90907916326200⟩
theorem g5ok : Ready g5 := Ready.ok _ (by decide +kernel)
def g5loss : ℤ := 696123601802222880
theorem g5lossok : GoodLoss g5 g5loss := checkLossFull_ok _ _ g5ok (by decide +kernel)
def auxSeed1 : Seed := ⟨g5,6975,1801795,1810577⟩
theorem auxSeed1s : SafePlus auxSeed1 g5loss 372 376 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 6309 2076 1921 79236 32101393211704005984 := approveClipFast 6309 2076 1921 79236 0 4009 4236 32101393211704005984 (by decide +kernel)
theorem e21 : Band.Earn 6309 2076 1921 6975 1743866838835508664 := approveClipFast 6309 2076 1921 6975 0 2743 4236 1743866838835508664 (by decide +kernel)
theorem e22 : Band.Earn 6309 2076 1361 79236 56064393633923265744 := approveClipFast 6309 2076 1361 79236 37 2329 4796 56064393633923265744 (by decide +kernel)
theorem e23 : Band.Earn 6309 2076 1361 6975 3215185972197091416 := approveClipFast 6309 2076 1361 6975 37 2329 4796 3215185972197091416 (by decide +kernel)
def r9 : Suite := ⟨⟨6309,2076,79236,6975,44,1827,868,1473,1921,1361,2076,4⟩,1795,1827,1478,8,7,0,2909,893154,12429834,288266,11011570,255375,5922,⟨2742,6,1052,119,23,61,12,123,26,2002501080061,768,245⟩,⟨118208,6,1052,206,894,500,48,1800,200,100,3033,610⟩,7445,2376,3085,271⟩
theorem ts9 : SoundFracSemi r9 376 48121 1116 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 372 376 48121 1116 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 372 376 g5 g5 g5loss 32101393211704005984 1743866838835508664 56064393633923265744 3215185972197091416 g5ok g5ok g5lossok fp e20 e21 e22 e23 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 372 376 48121 1116 399312) 15 210626234408144484 := ⟨r9,354,959,t9,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨340,112⟩) 376 236946790338374492 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 372 376 48121 1116 399312) := schedule (strip auxSeed1 empty ⟨340,112⟩) 376 236946790338374492 1489033297891201 [⟨15,100000000,210626234408144484⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 372 376 48121 1116 399312) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def g6 : Grid := ⟨5969,1964,4387,⟨4819849532,33347155186060,12308736503944,534093989495604240⟩,72837490133220⟩
theorem g6ok : Ready g6 := Ready.ok _ (by decide +kernel)
def g6loss : ℤ := 527731267267518816
theorem g6lossok : GoodLoss g6 g6loss := checkLossFull_ok _ _ g6ok (by decide +kernel)
theorem e24 : Band.Earn 5969 1964 1827 79236 25357625277374193120 := approveClipFast 5969 1964 1827 79236 0 3821 3999 25357625277374193120 (by decide +kernel)
theorem e25 : Band.Earn 5969 1964 1827 6975 1415529848430226656 := approveClipFast 5969 1964 1827 6975 0 2971 3999 1415529848430226656 (by decide +kernel)
theorem e26 : Band.Earn 5969 1964 1288 79236 44993355533349282360 := approveClipFast 5969 1964 1288 79236 35 2204 4538 44993355533349282360 (by decide +kernel)
theorem e27 : Band.Earn 5969 1964 1288 6975 2656871499966897024 := approveClipFast 5969 1964 1288 6975 35 2204 4538 2656871499966897024 (by decide +kernel)
def r10 : Suite := ⟨⟨5969,1964,79236,6975,44,1738,826,1384,1827,1288,1964,4⟩,1706,1738,1389,8,7,0,2523,774137,11214601,260083,9961908,231031,5357,⟨2573,6,995,112,23,66,11,119,26,2002501010065,722,231⟩,⟨110944,6,995,199,875,500,48,1800,200,100,2991,596⟩,6875,2200,3073,269⟩
theorem ts10 : SoundFracSemi r10 376 48121 1116 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t10 : PreparedSemantic r10 372 376 48121 1116 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r10 372 376 g6 g6 g6loss 25357625277374193120 1415529848430226656 44993355533349282360 2656871499966897024 g6ok g6ok g6lossok fp e24 e25 e26 e27 (by decide +kernel) P hm
  exact ts10.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 372 376 48121 1116 399312) 16 194032585509767928 := ⟨r10,354,912,t10,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 376 236946790338374492 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 372 376 48121 1116 399312) := schedule (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 376 236946790338374492 7654625524638792 [⟨16,100000000,194032585509767928⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 372 376 48121 1116 399312) (by decide +kernel) ⟨leaf1_1_0,trivial⟩
def g7 : Grid := ⟨5459,1796,4012,⟨3687012962,23329476724734,8610210053028,341752719276050904⟩,50954444670960⟩
theorem g7ok : Ready g7 := Ready.ok _ (by decide +kernel)
def g7loss : ℤ := 337681689861780504
theorem g7lossok : GoodLoss g7 g7loss := checkLossFull_ok _ _ g7ok (by decide +kernel)
theorem e28 : Band.Earn 5459 1796 1683 79236 17386340843109867480 := approveClipFast 5459 1796 1683 79236 0 3531 3645 17386340843109867480 (by decide +kernel)
theorem e29 : Band.Earn 5459 1796 1683 6975 976598879996195064 := approveClipFast 5459 1796 1683 6975 0 3313 3645 976598879996195064 (by decide +kernel)
theorem e30 : Band.Earn 5459 1796 1178 79236 31562608527464603616 := approveClipFast 5459 1796 1178 79236 32 2016 4150 31562608527464603616 (by decide +kernel)
theorem e31 : Band.Earn 5459 1796 1178 6975 1944144088015332888 := approveClipFast 5459 1796 1178 6975 32 2016 4150 1944144088015332888 (by decide +kernel)
def r11 : Suite := ⟨⟨5459,1796,79236,6975,44,1603,809,1249,1683,1178,1796,4⟩,1571,1603,1255,8,7,0,2107,551194,8942436,207388,7999343,185517,4302,⟨2468,6,910,103,24,64,11,117,25,2002600940064,678,213⟩,⟨106410,6,910,192,912,500,48,1800,200,100,2949,582⟩,6358,1998,3147,273⟩
theorem ts11 : SoundFracSemi r11 376 48121 1116 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t11 : PreparedSemantic r11 372 376 48121 1116 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r11 372 376 g7 g7 g7loss 17386340843109867480 976598879996195064 31562608527464603616 1944144088015332888 g7ok g7ok g7lossok fp e28 e29 e30 e31 (by decide +kernel) P hm
  exact ts11.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1559,514⟩) 372 376 48121 1116 399312) 19 185399939591393448 := ⟨r11,354,794,t11,by decide +kernel⟩
def r12 : Suite := ⟨⟨5459,1796,79236,6975,44,1603,763,1249,1683,1178,1796,4⟩,1571,1603,1254,8,7,0,1987,608689,9482249,219907,8462766,196264,4551,⟨2328,6,910,103,22,60,11,114,24,2002500930060,669,213⟩,⟨100352,6,910,187,873,500,48,1800,200,100,2919,572⟩,6246,1990,3056,266⟩
theorem ts12 : SoundFracSemi r12 376 48121 1116 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t12 : PreparedSemantic r12 372 376 48121 1116 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r12 372 376 g7 g7 g7loss 17386340843109867480 976598879996195064 31562608527464603616 1944144088015332888 g7ok g7ok g7lossok fp e28 e29 e30 e31 (by decide +kernel) P hm
  exact ts12.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1559,514⟩) 372 376 48121 1116 399312) 17 173870680790458653 := ⟨r12,354,840,t12,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨850,280⟩ ⟨1559,514⟩) 376 236946790338374492 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1559,514⟩) 372 376 48121 1116 399312) := schedule (strip auxSeed1 ⟨850,280⟩ ⟨1559,514⟩) 376 236946790338374492 22719827249668987 [⟨19,10030284,185399939591393448⟩,⟨17,100000000,173870680790458653⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1559,514⟩) 372 376 48121 1116 399312) (by decide +kernel) ⟨leaf1_2_0,leaf1_2_1,trivial⟩
def r13 : Suite := ⟨⟨4750,1562,79236,6975,44,1409,700,1055,1476,1025,1562,4⟩,1377,1409,1061,8,7,0,1442,375898,6964341,161513,6278974,145619,3377,⟨2086,6,792,90,23,55,11,107,23,2002600800055,587,187⟩,⟨89935,6,792,175,875,500,48,1800,200,100,2847,548⟩,5341,1702,3102,267⟩
theorem ts13 : SoundFracSemi r13 376 48121 1116 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t13 : PreparedSemantic r13 372 376 48121 1116 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r13 372 376 g4 g4 g4loss 9739058208533884512 575572052799721224 18154669213945807560 1182073305531164112 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts13.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_3_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1559,514⟩ ⟨2329,766⟩) 372 376 48121 1116 399312) 21 153093760644487053 := ⟨r13,354,709,t13,by decide +kernel⟩
def r14 : Suite := ⟨⟨4750,1562,79236,6975,44,1409,672,1055,1476,1025,1562,4⟩,1377,1409,1061,8,7,0,1554,405463,7252348,168193,6526507,151359,3510,⟨2003,6,792,90,22,53,11,106,23,2002500800053,586,187⟩,⟨86363,6,792,172,843,500,48,1800,200,100,2829,542⟩,5321,1698,3040,262⟩
theorem ts14 : SoundFracSemi r14 376 48121 1116 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t14 : PreparedSemantic r14 372 376 48121 1116 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r14 372 376 g4 g4 g4loss 9739058208533884512 575572052799721224 18154669213945807560 1182073305531164112 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts14.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_3_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1559,514⟩ ⟨2329,766⟩) 372 376 48121 1116 399312) 20 146875759136074137 := ⟨r14,354,737,t14,by decide +kernel⟩
theorem sched1_3 : Schedule (strip auxSeed1 ⟨1559,514⟩ ⟨2329,766⟩) 376 236946790338374492 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1559,514⟩ ⟨2329,766⟩) 372 376 48121 1116 399312) := schedule (strip auxSeed1 ⟨1559,514⟩ ⟨2329,766⟩) 376 236946790338374492 40630557185935566 [⟨21,4548449,153093760644487053⟩,⟨20,100000000,146875759136074137⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1559,514⟩ ⟨2329,766⟩) 372 376 48121 1116 399312) (by decide +kernel) ⟨leaf1_3_0,leaf1_3_1,trivial⟩
def r15 : Suite := ⟨⟨3980,1310,79236,6975,44,1191,612,902,1246,859,1310,4⟩,1159,1191,908,6,5,0,1012,262746,3780582,87677,3538838,82071,1903,⟨2264,6,664,97,23,59,11,111,24,2002600870059,630,201⟩,⟨97621,6,664,184,870,500,48,1800,200,100,2901,566⟩,6065,1936,3529,297⟩
theorem ts15 : SoundFracSemi r15 376 48121 1116 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t15 : PreparedSemantic r15 372 376 48121 1116 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r15 372 376 g0 g0 g0loss 4719159638559831168 301608018077491584 9004494143233179000 620489394923402232 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts15.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_4_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2329,766⟩ ⟨5615,1848⟩) 372 376 48121 1116 399312) 24 203717537428891193 := ⟨r15,289,579,t15,by decide +kernel⟩
def r16 : Suite := ⟨⟨3980,1310,79236,6975,44,1191,569,837,1246,859,1310,4⟩,1159,1191,844,8,7,0,999,225399,5108593,118476,4656304,107986,2504,⟨1676,6,664,75,22,59,10,104,22,2002500660059,497,157⟩,⟨72243,6,664,155,860,500,48,1800,200,100,2727,508⟩,4396,1390,3036,259⟩
theorem ts16 : SoundFracSemi r16 376 48121 1116 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t16 : PreparedSemantic r16 372 376 48121 1116 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r16 372 376 g0 g0 g0loss 4719159638559831168 301608018077491584 9004494143233179000 620489394923402232 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts16.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_4_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2329,766⟩ ⟨5615,1848⟩) 372 376 48121 1116 399312) 21 120606676103116335 := ⟨r16,354,708,t16,by decide +kernel⟩
theorem sched1_4 : Schedule (strip auxSeed1 ⟨2329,766⟩ ⟨5615,1848⟩) 376 236946790338374492 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2329,766⟩ ⟨5615,1848⟩) 372 376 48121 1116 399312) := schedule (strip auxSeed1 ⟨2329,766⟩ ⟨5615,1848⟩) 376 236946790338374492 98164727337714942 [⟨24,12051372,203717537428891193⟩,⟨21,100000000,120606676103116335⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2329,766⟩ ⟨5615,1848⟩) 372 376 48121 1116 399312) (by decide +kernel) ⟨leaf1_4_0,leaf1_4_1,trivial⟩
theorem leaf1_5_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5615,1848⟩ (finish auxSeed1)) 372 376 48121 1116 399312) 24 203717537428891193 := ⟨r15,289,579,t15,by decide +kernel⟩
theorem leaf1_5_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5615,1848⟩ (finish auxSeed1)) 372 376 48121 1116 399312) 21 120606676103116335 := ⟨r16,354,708,t16,by decide +kernel⟩
theorem sched1_5 : Schedule (strip auxSeed1 ⟨5615,1848⟩ (finish auxSeed1)) 376 236946790338374492 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5615,1848⟩ (finish auxSeed1)) 372 376 48121 1116 399312) := schedule (strip auxSeed1 ⟨5615,1848⟩ (finish auxSeed1)) 376 236946790338374492 113049219531307192 [⟨24,12051372,203717537428891193⟩,⟨21,100000000,120606676103116335⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5615,1848⟩ (finish auxSeed1)) 372 376 48121 1116 399312) (by decide +kernel) ⟨leaf1_5_0,leaf1_5_1,trivial⟩
theorem f1 : windowSemantic d0 372 376 48121 1116 399312 236946790338374492 := ⟨auxSeed1,g5loss,g5ok,g5lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨340,112⟩ sched1_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,280⟩ sched1_1 (WindowCoverSemantic.more ⟨850,280⟩ ⟨1559,514⟩ sched1_2 (WindowCoverSemantic.more ⟨1559,514⟩ ⟨2329,766⟩ sched1_3 (WindowCoverSemantic.more ⟨2329,766⟩ ⟨5615,1848⟩ sched1_4 (WindowCoverSemantic.last ⟨5615,1848⟩ sched1_5)))))⟩
def g8 : Grid := ⟨5980,1968,4395,⟨4848214325,33606075295900,12406321431240,539202502263180576⟩,73395174840840⟩
theorem g8ok : Ready g8 := Ready.ok _ (by decide +kernel)
def g8loss : ℤ := 532776487079829312
theorem g8lossok : GoodLoss g8 g8loss := checkLossFull_ok _ _ g8ok (by decide +kernel)
def auxSeed2 : Seed := ⟨g8,6000,1651766,1659525⟩
theorem auxSeed2s : SafePlus auxSeed2 g8loss 372 376 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e32 : Band.Earn 5980 1968 1796 79236 27080988380122239072 := approveClipFast 5980 1968 1796 79236 0 3725 4040 27080988380122239072 (by decide +kernel)
theorem e33 : Band.Earn 5980 1968 1796 6000 1141888196456943048 := approveClipFast 5980 1968 1796 6000 0 1989 4040 1141888196456943048 (by decide +kernel)
theorem e34 : Band.Earn 5980 1968 1290 79236 45351799165115122032 := approveClipFast 5980 1968 1290 79236 35 2207 4546 45351799165115122032 (by decide +kernel)
theorem e35 : Band.Earn 5980 1968 1290 6000 2131533708356448360 := approveClipFast 5980 1968 1290 6000 35 1954 4546 2131533708356448360 (by decide +kernel)
def r17 : Suite := ⟨⟨5980,1968,79236,6000,44,1706,810,1396,1796,1290,1968,4⟩,1674,1706,1400,7,6,0,2221,819957,9328376,216339,8413263,195116,4525,⟨3112,6,997,126,24,69,12,131,28,2002701150069,821,259⟩,⟨134162,6,997,221,931,500,48,1800,200,100,3123,640⟩,8288,2616,3131,273⟩
theorem ts17 : SoundFracSemi r17 376 48121 1116 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t17 : PreparedSemantic r17 372 376 48121 1116 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r17 372 376 g8 g8 g8loss 27080988380122239072 1141888196456943048 45351799165115122032 2131533708356448360 g8ok g8ok g8lossok fp e32 e33 e34 e35 (by decide +kernel) P hm
  exact ts17.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 372 376 48121 1116 349680) 13 227736790707284787 := ⟨r17,310,896,t17,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨340,112⟩) 376 263439391060646016 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 372 376 48121 1116 349680) := schedule (strip auxSeed2 empty ⟨340,112⟩) 376 263439391060646016 2105750303208893 [⟨13,100000000,227736790707284787⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 372 376 48121 1116 349680) (by decide +kernel) ⟨leaf2_0_0,trivial⟩
def g9 : Grid := ⟨5640,1856,4145,⟨4067512233,26591280528904,9816102926432,402414293515731264⟩,58072942771716⟩
theorem g9ok : Ready g9 := Ready.ok _ (by decide +kernel)
def g9loss : ℤ := 397618393762729104
theorem g9lossok : GoodLoss g9 g9loss := checkLossFull_ok _ _ g9ok (by decide +kernel)
theorem e36 : Band.Earn 5640 1856 1704 79236 21103334485895383704 := approveClipFast 5640 1856 1704 79236 0 3544 3801 21103334485895383704 (by decide +kernel)
theorem e37 : Band.Earn 5640 1856 1704 6000 951259216960655208 := approveClipFast 5640 1856 1704 6000 0 2217 3801 951259216960655208 (by decide +kernel)
theorem e38 : Band.Earn 5640 1856 1217 79236 35942336889195505176 := approveClipFast 5640 1856 1217 79236 33 2083 4288 35942336889195505176 (by decide +kernel)
theorem e39 : Band.Earn 5640 1856 1217 6000 1725987160234400760 := approveClipFast 5640 1856 1217 6000 33 2083 4288 1725987160234400760 (by decide +kernel)
def r18 : Suite := ⟨⟨5640,1856,79236,6000,44,1620,789,1310,1704,1217,1856,4⟩,1588,1620,1315,7,6,0,2232,684273,8183433,189786,7409600,171840,3985,⟨2976,6,940,119,25,66,12,128,27,2002701090066,779,245⟩,⟨128289,6,940,214,942,500,48,1800,200,100,3081,626⟩,7740,2434,3152,274⟩
theorem ts18 : SoundFracSemi r18 376 48121 1116 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t18 : PreparedSemantic r18 372 376 48121 1116 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r18 372 376 g9 g9 g9loss 21103334485895383704 951259216960655208 35942336889195505176 1725987160234400760 g9ok g9ok g9lossok fp e36 e37 e38 e39 (by decide +kernel) P hm
  exact ts18.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 372 376 48121 1116 349680) 15 215161855565356544 := ⟨r18,310,831,t18,by decide +kernel⟩
def r19 : Suite := ⟨⟨5640,1856,79236,6000,44,1620,769,1310,1704,1217,1856,4⟩,1588,1620,1315,7,6,0,2317,710490,8388268,194536,7587925,175975,4081,⟨2903,6,940,119,24,65,12,126,27,2002701080065,771,247⟩,⟨125157,6,940,212,920,500,48,1800,200,100,3069,622⟩,7648,2450,3114,271⟩
theorem ts19 : SoundFracSemi r19 376 48121 1116 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t19 : PreparedSemantic r19 372 376 48121 1116 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r19 372 376 g9 g9 g9loss 21103334485895383704 951259216960655208 35942336889195505176 1725987160234400760 g9ok g9ok g9lossok fp e36 e37 e38 e39 (by decide +kernel) P hm
  exact ts19.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 372 376 48121 1116 349680) 14 209898885427197930 := ⟨r19,310,851,t19,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 376 263439391060646016 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 372 376 48121 1116 349680) := schedule (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 376 263439391060646016 8691782342912148 [⟨15,6257659,215161855565356544⟩,⟨14,100000000,209898885427197930⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 372 376 48121 1116 349680) (by decide +kernel) ⟨leaf2_1_0,leaf2_1_1,trivial⟩
def g10 : Grid := ⟨5130,1688,3770,⟨3061025175,18201592564350,6718384530780,250565041309064352⟩,39748204282320⟩
theorem g10ok : Ready g10 := Ready.ok _ (by decide +kernel)
def g10loss : ℤ := 247578977574202440
theorem g10lossok : GoodLoss g10 g10loss := checkLossFull_ok _ _ g10ok (by decide +kernel)
theorem e40 : Band.Earn 5130 1688 1563 79236 14126813310034899864 := approveClipFast 5130 1688 1563 79236 0 3263 3444 14126813310034899864 (by decide +kernel)
theorem e41 : Band.Earn 5130 1688 1563 6000 673964479564121088 := approveClipFast 5130 1688 1563 6000 0 2559 3444 673964479564121088 (by decide +kernel)
theorem e42 : Band.Earn 5130 1688 1107 79236 24669171823789419624 := approveClipFast 5130 1688 1107 79236 30 1895 3900 24669171823789419624 (by decide +kernel)
theorem e43 : Band.Earn 5130 1688 1107 6000 1248074668798241544 := approveClipFast 5130 1688 1107 6000 30 1895 3900 1248074668798241544 (by decide +kernel)
def r20 : Suite := ⟨⟨5130,1688,79236,6000,44,1488,743,1178,1563,1107,1688,4⟩,1456,1488,1183,7,6,0,1679,513992,6696068,155292,6101549,141504,3281,⟨2736,6,855,109,25,61,12,123,26,2002701000061,720,225⟩,⟨117962,6,855,202,964,500,48,1800,200,100,3009,602⟩,7002,2190,3170,274⟩
theorem ts20 : SoundFracSemi r20 376 48121 1116 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t20 : PreparedSemantic r20 372 376 48121 1116 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r20 372 376 g10 g10 g10loss 14126813310034899864 673964479564121088 24669171823789419624 1248074668798241544 g10ok g10ok g10lossok fp e40 e41 e42 e43 (by decide +kernel) P hm
  exact ts20.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,280⟩ ⟨1230,406⟩) 372 376 48121 1116 349680) 17 195742874526906027 := ⟨r20,310,745,t20,by decide +kernel⟩
def r21 : Suite := ⟨⟨5130,1688,79236,6000,44,1488,708,1178,1563,1107,1688,4⟩,1456,1488,1183,7,6,0,1813,555253,7024297,162904,6388189,148151,3435,⟨2608,6,855,109,24,59,12,119,26,2002600990059,713,225⟩,⟨112450,6,855,199,905,500,48,1800,200,100,2991,596⟩,6909,2182,3095,267⟩
theorem ts21 : SoundFracSemi r21 376 48121 1116 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t21 : PreparedSemantic r21 372 376 48121 1116 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r21 372 376 g10 g10 g10loss 14126813310034899864 673964479564121088 24669171823789419624 1248074668798241544 g10ok g10ok g10lossok fp e40 e41 e42 e43 (by decide +kernel) P hm
  exact ts21.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,280⟩ ⟨1230,406⟩) 372 376 48121 1116 349680) 16 185761037827715992 := ⟨r21,310,780,t21,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨850,280⟩ ⟨1230,406⟩) 376 263439391060646016 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,280⟩ ⟨1230,406⟩) 372 376 48121 1116 349680) := schedule (strip auxSeed2 ⟨850,280⟩ ⟨1230,406⟩) 376 263439391060646016 16275769791936271 [⟨17,5560970,195742874526906027⟩,⟨16,100000000,185761037827715992⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,280⟩ ⟨1230,406⟩) 372 376 48121 1116 349680) (by decide +kernel) ⟨leaf2_2_0,leaf2_2_1,trivial⟩
theorem e44 : Band.Earn 4750 1562 1456 79236 10194632817380764056 := approveClipFast 4750 1562 1456 79236 0 3048 3180 10194632817380764056 (by decide +kernel)
theorem e45 : Band.Earn 4750 1562 1456 6000 489670015106019240 := approveClipFast 4750 1562 1456 6000 0 2813 3180 489670015106019240 (by decide +kernel)
theorem e46 : Band.Earn 4750 1562 1025 6000 953066219956590312 := approveClipFast 4750 1562 1025 6000 27 1755 3611 953066219956590312 (by decide +kernel)
def r22 : Suite := ⟨⟨4750,1562,79236,6000,44,1386,726,1076,1456,1025,1562,4⟩,1354,1386,1082,7,6,0,1450,377989,5484712,127198,5035253,116775,2708,⟨2649,6,792,101,26,60,12,120,26,2002900910060,663,211⟩,⟨114197,6,792,197,995,500,48,1800,200,100,2979,592⟩,6350,2022,3242,278⟩
theorem ts22 : SoundFracSemi r22 376 48121 1116 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t22 : PreparedSemantic r22 372 376 48121 1116 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r22 372 376 g4 g4 g4loss 10194632817380764056 489670015106019240 18154669213945807560 953066219956590312 g4ok g4ok g4lossok fp e44 e45 e14 e46 (by decide +kernel) P hm
  exact ts22.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_3_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1230,406⟩ ⟨2000,658⟩) 372 376 48121 1116 349680) 19 187177655875875685 := ⟨r22,310,660,t22,by decide +kernel⟩
def r23 : Suite := ⟨⟨4750,1562,79236,6000,44,1386,660,1076,1456,1025,1562,4⟩,1354,1386,1081,7,6,0,1468,449064,6061065,140565,5538722,128451,2978,⟨2397,6,792,101,24,62,11,116,25,2002600910062,659,209⟩,⟨103338,6,792,189,903,500,48,1800,200,100,2931,576⟩,6268,1988,3084,265⟩
theorem ts23 : SoundFracSemi r23 376 48121 1116 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t23 : PreparedSemantic r23 372 376 48121 1116 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r23 372 376 g4 g4 g4loss 10194632817380764056 489670015106019240 18154669213945807560 953066219956590312 g4ok g4ok g4lossok fp e44 e45 e14 e46 (by decide +kernel) P hm
  exact ts23.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_3_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1230,406⟩ ⟨2000,658⟩) 372 376 48121 1116 349680) 17 167947683969620658 := ⟨r23,310,726,t23,by decide +kernel⟩
theorem sched2_3 : Schedule (strip auxSeed2 ⟨1230,406⟩ ⟨2000,658⟩) 376 263439391060646016 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1230,406⟩ ⟨2000,658⟩) 372 376 48121 1116 349680) := schedule (strip auxSeed2 ⟨1230,406⟩ ⟨2000,658⟩) 376 263439391060646016 38246684124952900 [⟨19,10030284,187177655875875685⟩,⟨17,100000000,167947683969620658⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1230,406⟩ ⟨2000,658⟩) 372 376 48121 1116 349680) (by decide +kernel) ⟨leaf2_3_0,leaf2_3_1,trivial⟩
theorem e47 : Band.Earn 3980 1310 1233 79236 4895935216097486688 := approveClipFast 3980 1310 1233 79236 0 2592 2651 4895935216097486688 (by decide +kernel)
theorem e48 : Band.Earn 3980 1310 1233 6000 251034482574466272 := approveClipFast 3980 1310 1233 6000 0 2592 2651 251034482574466272 (by decide +kernel)
theorem e49 : Band.Earn 3980 1310 859 6000 507366069345261432 := approveClipFast 3980 1310 859 6000 23 1470 3025 507366069345261432 (by decide +kernel)
def r24 : Suite := ⟨⟨3980,1310,79236,6000,44,1175,644,910,1233,859,1310,4⟩,1143,1175,917,5,5,0,1077,243212,3083783,71517,2936108,68092,1579,⟨2776,6,664,113,24,62,12,125,26,2002701030062,743,233⟩,⟨119679,6,664,201,1042,500,48,1800,200,100,3003,600⟩,7633,2394,3625,304⟩
theorem ts24 : SoundFracSemi r24 376 48121 1116 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t24 : PreparedSemantic r24 372 376 48121 1116 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r24 372 376 g0 g0 g0loss 4895935216097486688 251034482574466272 9004494143233179000 507366069345261432 g0ok g0ok g0lossok fp e47 e48 e18 e49 (by decide +kernel) P hm
  exact ts24.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_4_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2000,658⟩ ⟨5322,1752⟩) 372 376 48121 1116 349680) 22 252329177358747938 := ⟨r24,265,531,t24,by decide +kernel⟩
def r25 : Suite := ⟨⟨3980,1310,79236,6000,44,1175,601,888,1233,859,1310,4⟩,1143,1175,894,6,5,0,986,256006,3665580,85010,3437210,79714,1848,⟨2335,6,664,97,24,61,11,114,24,2002600890061,645,201⟩,⟨100683,6,664,186,905,500,48,1800,200,100,2913,570⟩,6243,1946,3324,281⟩
theorem ts25 : SoundFracSemi r25 376 48121 1116 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t25 : PreparedSemantic r25 372 376 48121 1116 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r25 372 376 g0 g0 g0loss 4895935216097486688 251034482574466272 9004494143233179000 507366069345261432 g0ok g0ok g0lossok fp e47 e48 e18 e49 (by decide +kernel) P hm
  exact ts25.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_4_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2000,658⟩ ⟨5322,1752⟩) 372 376 48121 1116 349680) 21 182362732907517196 := ⟨r25,287,574,t25,by decide +kernel⟩
def r26 : Suite := ⟨⟨3980,1310,79236,6000,44,1175,560,867,1233,859,1310,4⟩,1143,1175,873,7,6,0,1029,267317,4267380,98967,3952047,91654,2125,⟨2006,6,664,85,23,53,11,106,23,2002600760053,562,177⟩,⟨86484,6,664,171,878,500,48,1800,200,100,2823,540⟩,5190,1636,3081,262⟩
theorem ts26 : SoundFracSemi r26 376 48121 1116 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t26 : PreparedSemantic r26 372 376 48121 1116 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r26 372 376 g0 g0 g0loss 4895935216097486688 251034482574466272 9004494143233179000 507366069345261432 g0ok g0ok g0lossok fp e47 e48 e18 e49 (by decide +kernel) P hm
  exact ts26.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_4_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2000,658⟩ ⟨5322,1752⟩) 372 376 48121 1116 349680) 20 137879626541643152 := ⟨r26,308,616,t26,by decide +kernel⟩
theorem sched2_4 : Schedule (strip auxSeed2 ⟨2000,658⟩ ⟨5322,1752⟩) 376 263439391060646016 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2000,658⟩ ⟨5322,1752⟩) 372 376 48121 1116 349680) := schedule (strip auxSeed2 ⟨2000,658⟩ ⟨5322,1752⟩) 376 263439391060646016 107373252234823851 [⟨22,4350452,252329177358747938⟩,⟨21,8715808,182362732907517196⟩,⟨20,100000000,137879626541643152⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2000,658⟩ ⟨5322,1752⟩) 372 376 48121 1116 349680) (by decide +kernel) ⟨leaf2_4_0,leaf2_4_1,leaf2_4_2,trivial⟩
theorem leaf2_5_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5322,1752⟩ (finish auxSeed2)) 372 376 48121 1116 349680) 22 252329177358747938 := ⟨r24,265,531,t24,by decide +kernel⟩
def r27 : Suite := ⟨⟨3980,1310,79236,6000,44,1175,560,865,1233,859,1310,4⟩,1143,1175,871,7,6,0,1020,264969,4298290,99683,3977700,92248,2139,⟨1992,6,664,85,23,52,11,105,23,2002600760052,558,177⟩,⟨85863,6,664,170,889,500,48,1800,200,100,2817,538⟩,5144,1632,3070,261⟩
theorem ts27 : SoundFracSemi r27 376 48121 1116 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t27 : PreparedSemantic r27 372 376 48121 1116 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r27 372 376 g0 g0 g0loss 4895935216097486688 251034482574466272 9004494143233179000 507366069345261432 g0ok g0ok g0lossok fp e47 e48 e18 e49 (by decide +kernel) P hm
  exact ts27.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_5_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5322,1752⟩ (finish auxSeed2)) 372 376 48121 1116 349680) 19 136463363918102924 := ⟨r27,310,620,t27,by decide +kernel⟩
theorem sched2_5 : Schedule (strip auxSeed2 ⟨5322,1752⟩ (finish auxSeed2)) 376 263439391060646016 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5322,1752⟩ (finish auxSeed2)) 372 376 48121 1116 349680) := schedule (strip auxSeed2 ⟨5322,1752⟩ (finish auxSeed2)) 376 263439391060646016 123659928114886243 [⟨22,13108822,252329177358747938⟩,⟨19,100000000,136463363918102924⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5322,1752⟩ (finish auxSeed2)) 372 376 48121 1116 349680) (by decide +kernel) ⟨leaf2_5_0,leaf2_5_1,trivial⟩
theorem f2 : windowSemantic d0 372 376 48121 1116 349680 263439391060646016 := ⟨auxSeed2,g8loss,g8ok,g8lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨340,112⟩ sched2_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,280⟩ sched2_1 (WindowCoverSemantic.more ⟨850,280⟩ ⟨1230,406⟩ sched2_2 (WindowCoverSemantic.more ⟨1230,406⟩ ⟨2000,658⟩ sched2_3 (WindowCoverSemantic.more ⟨2000,658⟩ ⟨5322,1752⟩ sched2_4 (WindowCoverSemantic.last ⟨5322,1752⟩ sched2_5)))))⟩
def stops : List Stop := [⟨465864,44414028407952681,221391602995099030⟩,⟨399312,28858841064677219,236946790338374492⟩,⟨349680,2366240342405695,263439391060646016⟩]
theorem gate : doorsSemantic d0 372 376 48121 1116 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨443684360833043190001,338732346032199001,1001119,[]⟩
theorem fit : fitAllPlus d0 g0loss 372 376 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 376 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[17220],[39963,38832],[46178,45339,32476]],[(0,349680),(349680,47749),(397429,1883),(399312,45866),(445178,1883),(447061,18803),(465864,27063),(492927,1883),(494810,18803),(513613,27063),(540676,1883),(542559,18803),(561362,27063),(588425,1883),(590308,18803),(609111,27063),(636174,1883),(638057,18803),(656860,27063),(683923,1883),(685806,18803),(704609,27063),(731672,1883),(733555,18803),(752358,27063),(779421,1883),(781304,18803),(800107,27063),(827170,1883),(829053,18803),(847856,27063),(874919,1883),(876802,18803),(895605,27063),(922668,1883),(924551,18803),(943354,27063),(970417,1883),(972300,18803),(991103,27063),(1018166,1883),(1020049,18803),(1038852,27063),(1065915,1883),(1067798,18803),(1086601,27063),(1113664,1883),(1115547,18803),(1134350,27063),(1161413,1883),(1163296,18803),(1182099,27063),(1209162,1883),(1211045,18803),(1229848,27063),(1256911,1883),(1258794,18803),(1277597,27063),(1304660,1883),(1306543,18803),(1325346,27063),(1352409,1883),(1354292,18803),(1373095,27063),(1400158,1883),(1402041,18803),(1420844,27063),(1447907,1883),(1449790,18803),(1468593,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 372 376 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 372 376 48121 1116 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan372to376
