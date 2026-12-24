import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan410to416
theorem fp : FracPrice 410 48159 1230 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3980,1310,2925,⟨1431297536,6603199305600,2437793776800,70530502451161728⟩,14421141912660⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 69688895484338232
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,87330,585778,585778⟩
def g1 : Grid := ⟨6146,2022,4517,⟨5260003584,37471033999256,13829594757616,617949531354161952⟩,81843616220652⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 610590547793624856
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,6709,1827041,1839762⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 410 416 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 6146 2022 1788 87330 36346569914484449496 := approveClipFast 6146 2022 1788 87330 0 3655 4210 36346569914484449496 (by decide +kernel)
theorem e1 : Band.Earn 6146 2022 1788 6709 1704858040391144256 := approveClipFast 6146 2022 1788 6709 0 2586 4210 1704858040391144256 (by decide +kernel)
theorem e2 : Band.Earn 6146 2022 1263 87330 57875447418133522968 := approveClipFast 6146 2022 1263 87330 61 2080 4735 57875447418133522968 (by decide +kernel)
theorem e3 : Band.Earn 6146 2022 1263 6709 2911919977127105496 := approveClipFast 6146 2022 1263 6709 61 2080 4735 2911919977127105496 (by decide +kernel)
def r0 : Suite := ⟨⟨6146,2022,87330,6709,40,1695,802,1318,1788,1263,2022,4⟩,1666,1695,1323,9,8,0,2698,681854,12796811,326835,11169569,285275,7286,⟨2461,6,1025,104,23,64,11,117,25,2002600930064,672,215⟩,⟨96354,6,1025,184,840,500,48,1800,200,100,2901,566⟩,6149,2022,2767,244⟩
theorem ts0 : SoundFracSemi r0 416 48159 1230 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 410 416 48159 1230 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 410 416 g1 g1 g1loss 36346569914484449496 1704858040391144256 57875447418133522968 2911919977127105496 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 410 416 48159 1230 470496) 15 165219144932880246 := ⟨r0,377,893,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨340,112⟩) 416 212936224670201886 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 410 416 48159 1230 470496) := schedule (strip auxSeed0 empty ⟨340,112⟩) 416 212936224670201886 1451100643566372 [⟨15,100000000,165219144932880246⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 410 416 48159 1230 470496) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
def g2 : Grid := ⟨5806,1910,4267,⟨4434417472,29841883511832,11013080536320,464934093159684192⟩,65178291860556⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 459397195005150792
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e4 : Band.Earn 5806 1910 1699 87330 28578407700540054312 := approveClipFast 5806 1910 1699 87330 0 3483 3968 28578407700540054312 (by decide +kernel)
theorem e5 : Band.Earn 5806 1910 1699 6709 1370333866869380376 := approveClipFast 5806 1910 1699 6709 0 2814 3968 1370333866869380376 (by decide +kernel)
theorem e6 : Band.Earn 5806 1910 1193 87330 46167741564379891200 := approveClipFast 5806 1910 1193 87330 58 1965 4474 46167741564379891200 (by decide +kernel)
theorem e7 : Band.Earn 5806 1910 1193 6709 2392418822921738208 := approveClipFast 5806 1910 1193 6709 58 1965 4474 2392418822921738208 (by decide +kernel)
def r1 : Suite := ⟨⟨5806,1910,87330,6709,40,1612,794,1235,1699,1193,1910,4⟩,1583,1612,1241,9,8,0,2533,546257,11103896,283597,9730559,248522,6347,⟨2391,6,968,99,24,62,11,116,25,2002700890062,647,207⟩,⟨93603,6,968,180,856,500,48,1800,200,100,2877,558⟩,5878,1910,2807,247⟩
theorem ts1 : SoundFracSemi r1 416 48159 1230 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 410 416 48159 1230 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 410 416 g2 g2 g2loss 28578407700540054312 1370333866869380376 46167741564379891200 2392418822921738208 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 410 416 48159 1230 470496) 17 160717574619484231 := ⟨r1,377,818,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨5806,1910,87330,6709,40,1612,763,1235,1699,1193,1910,4⟩,1583,1612,1240,9,8,0,2315,584569,11540131,294739,10099288,257939,6587,⟨2301,6,968,99,23,60,11,113,24,2002600890060,647,205⟩,⟨90065,6,968,177,830,500,48,1800,200,100,2859,552⟩,5863,1910,2753,242⟩
theorem ts2 : SoundFracSemi r2 416 48159 1230 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 410 416 48159 1230 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 410 416 g2 g2 g2loss 28578407700540054312 1370333866869380376 46167741564379891200 2392418822921738208 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 410 416 48159 1230 470496) 16 154670674432909797 := ⟨r2,377,849,t2,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 416 212936224670201886 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 410 416 48159 1230 470496) := schedule (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 416 212936224670201886 6281856578603673 [⟨17,5560970,160717574619484231⟩,⟨16,100000000,154670674432909797⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 410 416 48159 1230 470496) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
def g3 : Grid := ⟨5296,1742,3892,⟨3365459584,20658425410016,7622992571376,293612122519376448⟩,45118265373540⟩
theorem g3ok : Ready g3 := Ready.ok _ (by decide +kernel)
def g3loss : ℤ := 290115887229921264
theorem g3lossok : GoodLoss g3 g3loss := checkLossFull_ok _ _ g3ok (by decide +kernel)
theorem e8 : Band.Earn 5296 1742 1563 87330 19406931456350081808 := approveClipFast 5296 1742 1563 87330 0 3217 3606 19406931456350081808 (by decide +kernel)
theorem e9 : Band.Earn 5296 1742 1563 6709 930522239221036824 := approveClipFast 5296 1742 1563 6709 0 3156 3606 930522239221036824 (by decide +kernel)
theorem e10 : Band.Earn 5296 1742 1088 87330 32041676360150666424 := approveClipFast 5296 1742 1088 87330 53 1792 4081 32041676360150666424 (by decide +kernel)
theorem e11 : Band.Earn 5296 1742 1088 6709 1732568556652991064 := approveClipFast 5296 1742 1088 6709 53 1792 4081 1732568556652991064 (by decide +kernel)
def r3 : Suite := ⟨⟨5296,1742,87330,6709,40,1484,744,1114,1563,1088,1742,4⟩,1455,1484,1120,9,8,0,1923,413623,9012282,230177,7953426,203133,5188,⟨2235,6,883,90,25,58,11,110,24,2002800810058,593,189⟩,⟨87507,6,883,172,883,500,48,1800,200,100,2829,542⟩,5296,1742,2842,248⟩
theorem ts3 : SoundFracSemi r3 416 48159 1230 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 410 416 48159 1230 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 410 416 g3 g3 g3loss 19406931456350081808 930522239221036824 32041676360150666424 1732568556652991064 g3ok g3ok g3lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1396,460⟩) 410 416 48159 1230 470496) 19 149111858679086405 := ⟨r3,370,740,t3,by decide +kernel⟩
def r4 : Suite := ⟨⟨5296,1742,87330,6709,40,1484,704,1107,1563,1088,1742,4⟩,1455,1484,1113,9,8,0,2078,447587,9714614,248115,8541868,218162,5571,⟨2074,6,883,90,23,54,11,107,23,2002600810054,590,189⟩,⟨81180,6,883,167,811,500,48,1800,200,100,2799,532⟩,5296,1742,2737,240⟩
theorem ts4 : SoundFracSemi r4 416 48159 1230 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 410 416 48159 1230 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 410 416 g3 g3 g3loss 19406931456350081808 930522239221036824 32041676360150666424 1732568556652991064 g3ok g3ok g3lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1396,460⟩) 410 416 48159 1230 470496) 17 138756389476775926 := ⟨r4,377,780,t4,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨850,280⟩ ⟨1396,460⟩) 416 212936224670201886 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1396,460⟩) 410 416 48159 1230 470496) := schedule (strip auxSeed0 ⟨850,280⟩ ⟨1396,460⟩) 416 212936224670201886 16899205057112773 [⟨19,10030284,149111858679086405⟩,⟨17,100000000,138756389476775926⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1396,460⟩) 410 416 48159 1230 470496) (by decide +kernel) ⟨leaf0_2_0,leaf0_2_1,trivial⟩
def g4 : Grid := ⟨4750,1562,3491,⟨2427750280,13365559966838,4930732704216,170401708697782320⟩,29198837036604⟩
theorem g4ok : Ready g4 := Ready.ok _ (by decide +kernel)
def g4loss : ℤ := 168373317990291384
theorem g4lossok : GoodLoss g4 g4loss := checkLossFull_ok _ _ g4ok (by decide +kernel)
theorem e12 : Band.Earn 4750 1562 1412 87330 12351222060181037208 := approveClipFast 4750 1562 1412 87330 0 2916 3224 12351222060181037208 (by decide +kernel)
theorem e13 : Band.Earn 4750 1562 1412 6709 624760741677194496 := approveClipFast 4750 1562 1412 6709 0 2916 3224 624760741677194496 (by decide +kernel)
theorem e14 : Band.Earn 4750 1562 976 87330 20783132891697250800 := approveClipFast 4750 1562 976 87330 47 1608 3660 20783132891697250800 (by decide +kernel)
theorem e15 : Band.Earn 4750 1562 976 6709 1173546401018916312 := approveClipFast 4750 1562 976 6709 47 1608 3660 1173546401018916312 (by decide +kernel)
def r5 : Suite := ⟨⟨4750,1562,87330,6709,40,1343,680,1012,1412,976,1562,4⟩,1314,1343,1018,8,7,0,1571,337295,6427760,164167,5769288,147349,3763,⟨2260,6,792,90,25,59,11,111,24,2002800810059,594,189⟩,⟨88481,6,792,173,887,500,48,1800,200,100,2835,544⟩,5397,1718,3018,261⟩
theorem ts5 : SoundFracSemi r5 416 48159 1230 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 410 416 48159 1230 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 410 416 g4 g4 g4loss 12351222060181037208 624760741677194496 20783132891697250800 1173546401018916312 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_3_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1396,460⟩ ⟨2166,712⟩) 410 416 48159 1230 470496) 21 161121516696658017 := ⟨r5,331,663,t5,by decide +kernel⟩
def r6 : Suite := ⟨⟨4750,1562,87330,6709,40,1343,641,992,1412,976,1562,4⟩,1314,1343,998,8,8,0,1627,349501,7274860,185802,6477636,165441,4225,⟨1997,6,792,90,22,53,11,105,23,2002500800053,582,187⟩,⟨78178,6,792,162,855,500,48,1800,200,100,2769,522⟩,5225,1680,2836,246⟩
theorem ts6 : SoundFracSemi r6 416 48159 1230 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 410 416 48159 1230 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 410 416 g4 g4 g4loss 12351222060181037208 624760741677194496 20783132891697250800 1173546401018916312 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_3_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1396,460⟩ ⟨2166,712⟩) 410 416 48159 1230 470496) 20 140642919860393475 := ⟨r6,351,702,t6,by decide +kernel⟩
def r7 : Suite := ⟨⟨4750,1562,87330,6709,40,1343,638,973,1412,976,1562,4⟩,1314,1343,980,9,8,0,1749,327231,7738359,197640,6857379,175140,4473,⟨1878,6,792,81,23,59,10,104,22,2002600730059,539,169⟩,⟨73496,6,792,157,832,500,48,1800,200,100,2739,512⟩,4750,1562,2750,239⟩
theorem ts7 : SoundFracSemi r7 416 48159 1230 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 410 416 48159 1230 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 410 416 g4 g4 g4loss 12351222060181037208 624760741677194496 20783132891697250800 1173546401018916312 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_3_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1396,460⟩ ⟨2166,712⟩) 410 416 48159 1230 470496) 19 125172057689654225 := ⟨r7,370,740,t7,by decide +kernel⟩
theorem sched0_3 : Schedule (strip auxSeed0 ⟨1396,460⟩ ⟨2166,712⟩) 416 212936224670201886 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1396,460⟩ ⟨2166,712⟩) 410 416 48159 1230 470496) := schedule (strip auxSeed0 ⟨1396,460⟩ ⟨2166,712⟩) 416 212936224670201886 34504869185790288 [⟨21,4548449,161121516696658017⟩,⟨20,9113855,140642919860393475⟩,⟨19,100000000,125172057689654225⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1396,460⟩ ⟨2166,712⟩) 410 416 48159 1230 470496) (by decide +kernel) ⟨leaf0_3_0,leaf0_3_1,leaf0_3_2,trivial⟩
theorem e16 : Band.Earn 3980 1310 1194 87330 5982202575295686144 := approveClipFast 3980 1310 1194 87330 0 2475 2690 5982202575295686144 (by decide +kernel)
theorem e17 : Band.Earn 3980 1310 1194 6709 328196787543029088 := approveClipFast 3980 1310 1194 6709 0 2475 2690 328196787543029088 (by decide +kernel)
theorem e18 : Band.Earn 3980 1310 818 87330 10301860851301275768 := approveClipFast 3980 1310 818 87330 40 1347 3066 10301860851301275768 (by decide +kernel)
theorem e19 : Band.Earn 3980 1310 818 6709 616363424739388440 := approveClipFast 3980 1310 818 6709 40 1347 3066 616363424739388440 (by decide +kernel)
def r8 : Suite := ⟨⟨3980,1310,87330,6709,40,1137,553,845,1194,818,1310,4⟩,1108,1137,851,7,6,0,1158,247853,4133464,105570,3795647,96942,2475,⟨2071,6,664,85,24,54,11,107,23,2002700760054,560,179⟩,⟨81075,6,664,166,835,500,48,1800,200,100,2793,530⟩,5132,1642,3154,268⟩
theorem ts8 : SoundFracSemi r8 416 48159 1230 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 410 416 48159 1230 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 410 416 g0 g0 g0loss 5982202575295686144 328196787543029088 10301860851301275768 616363424739388440 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_4_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2166,712⟩ ⟨5470,1800⟩) 410 416 48159 1230 470496) 23 160030262044005840 := ⟨r8,292,584,t8,by decide +kernel⟩
def r9 : Suite := ⟨⟨3980,1310,87330,6709,40,1137,541,760,1194,818,1310,4⟩,1108,1137,769,9,8,0,1144,167403,5585566,142657,5000936,127725,3262,⟨1533,6,664,68,22,59,10,104,22,2002600600059,461,143⟩,⟨59998,6,664,141,799,500,48,1800,200,100,2643,480⟩,3980,1310,2713,233⟩
theorem ts9 : SoundFracSemi r9 416 48159 1230 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 410 416 48159 1230 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 410 416 g0 g0 g0loss 5982202575295686144 328196787543029088 10301860851301275768 616363424739388440 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_4_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2166,712⟩ ⟨5470,1800⟩) 410 416 48159 1230 470496) 18 102381406635349599 := ⟨r9,377,754,t9,by decide +kernel⟩
theorem sched0_4 : Schedule (strip auxSeed0 ⟨2166,712⟩ ⟨5470,1800⟩) 416 212936224670201886 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2166,712⟩ ⟨5470,1800⟩) 410 416 48159 1230 470496) := schedule (strip auxSeed0 ⟨2166,712⟩ ⟨5470,1800⟩) 416 212936224670201886 102605393593940909 [⟨23,21081349,160030262044005840⟩,⟨18,100000000,102381406635349599⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2166,712⟩ ⟨5470,1800⟩) 410 416 48159 1230 470496) (by decide +kernel) ⟨leaf0_4_0,leaf0_4_1,trivial⟩
def r10 : Suite := ⟨⟨3980,1310,87330,6709,40,1137,592,865,1194,818,1310,4⟩,1108,1137,871,6,6,0,1109,237260,3550968,90693,3300596,84298,2153,⟨2411,6,664,97,25,62,11,116,25,2002800870062,635,203⟩,⟨94374,6,664,178,942,500,48,1800,200,100,2865,554⟩,6086,1946,3403,288⟩
theorem ts10 : SoundFracSemi r10 416 48159 1230 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t10 : PreparedSemantic r10 410 416 48159 1230 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r10 410 416 g0 g0 g0loss 5982202575295686144 328196787543029088 10301860851301275768 616363424739388440 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts10.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_5_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5470,1800⟩ (finish auxSeed0)) 410 416 48159 1230 470496) 24 210342257020648186 := ⟨r10,272,545,t10,by decide +kernel⟩
theorem leaf0_5_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5470,1800⟩ (finish auxSeed0)) 410 416 48159 1230 470496) 23 160030262044005840 := ⟨r8,292,584,t8,by decide +kernel⟩
def r11 : Suite := ⟨⟨3980,1310,87330,6709,40,1137,541,767,1194,818,1310,4⟩,1108,1137,776,9,8,0,1190,174318,5473237,139788,4908099,125354,3201,⟨1564,6,664,68,23,59,10,104,22,2002600600059,461,143⟩,⟨61229,6,664,143,770,500,48,1800,200,100,2655,484⟩,3980,1310,2741,236⟩
theorem ts11 : SoundFracSemi r11 416 48159 1230 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t11 : PreparedSemantic r11 410 416 48159 1230 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r11 410 416 g0 g0 g0loss 5982202575295686144 328196787543029088 10301860851301275768 616363424739388440 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts11.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_5_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5470,1800⟩ (finish auxSeed0)) 410 416 48159 1230 470496) 19 104229045471481057 := ⟨r11,370,740,t11,by decide +kernel⟩
theorem sched0_5 : Schedule (strip auxSeed0 ⟨5470,1800⟩ (finish auxSeed0)) 416 212936224670201886 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5470,1800⟩ (finish auxSeed0)) 410 416 48159 1230 470496) := schedule (strip auxSeed0 ⟨5470,1800⟩ (finish auxSeed0)) 416 212936224670201886 104541051822114563 [⟨24,4002052,210342257020648186⟩,⟨23,20221098,160030262044005840⟩,⟨19,100000000,104229045471481057⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5470,1800⟩ (finish auxSeed0)) 410 416 48159 1230 470496) (by decide +kernel) ⟨leaf0_5_0,leaf0_5_1,leaf0_5_2,trivial⟩
theorem f0 : windowSemantic d0 410 416 48159 1230 470496 212936224670201886 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨340,112⟩ sched0_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,280⟩ sched0_1 (WindowCoverSemantic.more ⟨850,280⟩ ⟨1396,460⟩ sched0_2 (WindowCoverSemantic.more ⟨1396,460⟩ ⟨2166,712⟩ sched0_3 (WindowCoverSemantic.more ⟨2166,712⟩ ⟨5470,1800⟩ sched0_4 (WindowCoverSemantic.last ⟨5470,1800⟩ sched0_5)))))⟩
def g5 : Grid := ⟨5789,1904,4255,⟨4393915142,29481908192310,10878275245824,458009527237057992⟩,64414200881268⟩
theorem g5ok : Ready g5 := Ready.ok _ (by decide +kernel)
def g5loss : ℤ := 452557752507612432
theorem g5lossok : GoodLoss g5 g5loss := checkLossFull_ok _ _ g5ok (by decide +kernel)
def auxSeed1 : Seed := ⟨g5,5859,1672795,1684136⟩
theorem auxSeed1s : SafePlus auxSeed1 g5loss 410 416 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 5789 1904 1664 87330 29502773980515418824 := approveClipFast 5789 1904 1664 87330 0 3383 3986 29502773980515418824 (by decide +kernel)
theorem e21 : Band.Earn 5789 1904 1664 5859 1135043491964010192 := approveClipFast 5789 1904 1664 5859 0 1975 3986 1135043491964010192 (by decide +kernel)
theorem e22 : Band.Earn 5789 1904 1190 87330 45605392055373186648 := approveClipFast 5789 1904 1190 87330 57 1961 4460 45605392055373186648 (by decide +kernel)
theorem e23 : Band.Earn 5789 1904 1190 5859 1915231856432998896 := approveClipFast 5789 1904 1190 5859 57 1918 4460 1915231856432998896 (by decide +kernel)
def r12 : Suite := ⟨⟨5789,1904,87330,5859,40,1577,746,1294,1664,1190,1904,4⟩,1548,1577,1298,7,6,0,2337,710883,8059078,205832,7259822,185418,4735,⟨3264,6,965,123,26,72,12,133,29,2002901110071,796,255⟩,⟨127788,6,965,215,918,500,48,1800,200,100,3087,628⟩,7956,2550,3070,268⟩
theorem ts12 : SoundFracSemi r12 416 48159 1230 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t12 : PreparedSemantic r12 410 416 48159 1230 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r12 410 416 g5 g5 g5loss 29502773980515418824 1135043491964010192 45605392055373186648 1915231856432998896 g5ok g5ok g5lossok fp e20 e21 e22 e23 (by decide +kernel) P hm
  exact ts12.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 410 416 48159 1230 353184) 13 233541371826459322 := ⟨r12,283,831,t12,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨340,112⟩) 416 260301367677810218 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 410 416 48159 1230 353184) := schedule (strip auxSeed1 empty ⟨340,112⟩) 416 260301367677810218 2039097654220931 [⟨13,100000000,233541371826459322⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 410 416 48159 1230 353184) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def g6 : Grid := ⟨5449,1792,4005,⟨3664189386,23141382514458,8537951525376,338414939775851640⟩,50560420630824⟩
theorem g6ok : Ready g6 := Ready.ok _ (by decide +kernel)
def g6loss : ℤ := 334386746619699240
theorem g6lossok : GoodLoss g6 g6loss := checkLossFull_ok _ _ g6ok (by decide +kernel)
theorem e24 : Band.Earn 5449 1792 1578 87330 22791293105664917304 := approveClipFast 5449 1792 1578 87330 0 3220 3740 22791293105664917304 (by decide +kernel)
theorem e25 : Band.Earn 5449 1792 1578 5859 921337281258001128 := approveClipFast 5449 1792 1578 5859 0 2203 3740 921337281258001128 (by decide +kernel)
theorem e26 : Band.Earn 5449 1792 1120 87330 35855879786330762664 := approveClipFast 5449 1792 1120 87330 54 1846 4198 35855879786330762664 (by decide +kernel)
theorem e27 : Band.Earn 5449 1792 1120 5859 1556458632989739504 := approveClipFast 5449 1792 1120 5859 54 1846 4198 1556458632989739504 (by decide +kernel)
def r13 : Suite := ⟨⟨5449,1792,87330,5859,40,1495,725,1212,1578,1120,1792,4⟩,1466,1495,1217,7,6,0,2343,591884,7051768,180104,6377209,162876,4159,⟨3111,6,909,116,27,69,12,131,28,2003001050069,758,241⟩,⟨121771,6,909,208,926,500,48,1800,200,100,3045,614⟩,7464,2374,3089,268⟩
theorem ts13 : SoundFracSemi r13 416 48159 1230 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t13 : PreparedSemantic r13 410 416 48159 1230 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r13 410 416 g6 g6 g6loss 22791293105664917304 921337281258001128 35855879786330762664 1556458632989739504 g6ok g6ok g6lossok fp e24 e25 e26 e27 (by decide +kernel) P hm
  exact ts13.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 410 416 48159 1230 353184) 15 220606678835784247 := ⟨r13,283,770,t13,by decide +kernel⟩
def r14 : Suite := ⟨⟨5449,1792,87330,5859,40,1495,708,1212,1578,1120,1792,4⟩,1466,1495,1216,7,6,0,2014,612503,7213533,184236,6517971,166471,4251,⟨3041,6,909,116,26,68,12,130,28,2002901050068,757,241⟩,⟨119040,6,909,206,909,500,48,1800,200,100,3033,610⟩,7446,2372,3054,265⟩
theorem ts14 : SoundFracSemi r14 416 48159 1230 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t14 : PreparedSemantic r14 410 416 48159 1230 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r14 410 416 g6 g6 g6loss 22791293105664917304 921337281258001128 35855879786330762664 1556458632989739504 g6ok g6ok g6lossok fp e24 e25 e26 e27 (by decide +kernel) P hm
  exact ts14.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 410 416 48159 1230 353184) 14 215553029031730684 := ⟨r14,283,787,t14,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 416 260301367677810218 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 410 416 48159 1230 353184) := schedule (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 416 260301367677810218 8412630825441036 [⟨15,6257659,220606678835784247⟩,⟨14,100000000,215553029031730684⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 410 416 48159 1230 353184) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
def g7 : Grid := ⟨4939,1624,3630,⟨2728480032,15618675437700,5761533935304,207050341361357568⟩,34123800241980⟩
theorem g7ok : Ready g7 := Ready.ok _ (by decide +kernel)
def g7loss : ℤ := 204586218895078416
theorem g7lossok : GoodLoss g7 g7loss := checkLossFull_ok _ _ g7ok (by decide +kernel)
theorem e28 : Band.Earn 4939 1624 1443 87330 15092021120788703304 := approveClipFast 4939 1624 1443 87330 0 2957 3377 15092021120788703304 (by decide +kernel)
theorem e29 : Band.Earn 4939 1624 1443 5859 631528753325661936 := approveClipFast 4939 1624 1443 5859 0 2545 3377 631528753325661936 (by decide +kernel)
theorem e30 : Band.Earn 4939 1624 1015 87330 24261531576740479656 := approveClipFast 4939 1624 1015 87330 49 1673 3805 24261531576740479656 (by decide +kernel)
theorem e31 : Band.Earn 4939 1624 1015 5859 1108198236532859496 := approveClipFast 4939 1624 1015 5859 49 1673 3805 1108198236532859496 (by decide +kernel)
def r15 : Suite := ⟨⟨4939,1624,87330,5859,40,1369,676,1086,1443,1015,1624,4⟩,1340,1369,1091,7,6,0,1772,446712,5775982,147520,5255839,134236,3428,⟨2827,6,824,105,27,63,12,127,27,2003000940063,688,219⟩,⟨110675,6,824,196,926,500,48,1800,200,100,2973,590⟩,6606,2104,3093,267⟩
theorem ts15 : SoundFracSemi r15 416 48159 1230 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t15 : PreparedSemantic r15 410 416 48159 1230 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r15 410 416 g7 g7 g7loss 15092021120788703304 631528753325661936 24261531576740479656 1108198236532859496 g7ok g7ok g7lossok fp e28 e29 e30 e31 (by decide +kernel) P hm
  exact ts15.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1039,342⟩) 410 416 48159 1230 353184) 17 196189256191239618 := ⟨r15,283,693,t15,by decide +kernel⟩
def r16 : Suite := ⟨⟨4939,1624,87330,5859,40,1369,649,1086,1443,1015,1624,4⟩,1340,1369,1091,7,6,0,1887,476058,6010822,153518,5460589,139465,3562,⟨2717,6,824,105,26,61,12,122,26,2002900950061,689,219⟩,⟨106351,6,824,193,889,500,48,1800,200,100,2955,584⟩,6606,2100,3032,262⟩
theorem ts16 : SoundFracSemi r16 416 48159 1230 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t16 : PreparedSemantic r16 410 416 48159 1230 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r16 410 416 g7 g7 g7loss 15092021120788703304 631528753325661936 24261531576740479656 1108198236532859496 g7ok g7ok g7lossok fp e28 e29 e30 e31 (by decide +kernel) P hm
  exact ts16.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1039,342⟩) 410 416 48159 1230 353184) 16 188594678485826983 := ⟨r16,283,720,t16,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨850,280⟩ ⟨1039,342⟩) 416 260301367677810218 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1039,342⟩) 410 416 48159 1230 353184) := schedule (strip auxSeed1 ⟨850,280⟩ ⟨1039,342⟩) 416 260301367677810218 9963955116356997 [⟨17,5560970,196189256191239618⟩,⟨16,100000000,188594678485826983⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1039,342⟩) 410 416 48159 1230 353184) (by decide +kernel) ⟨leaf1_2_0,leaf1_2_1,trivial⟩
theorem e32 : Band.Earn 4750 1562 1392 87330 12831140023385582592 := approveClipFast 4750 1562 1392 87330 0 2856 3244 12831140023385582592 (by decide +kernel)
theorem e33 : Band.Earn 4750 1562 1392 5859 536637957975384984 := approveClipFast 4750 1562 1392 5859 0 2672 3244 536637957975384984 (by decide +kernel)
theorem e34 : Band.Earn 4750 1562 976 5859 966799418011057512 := approveClipFast 4750 1562 976 5859 47 1608 3660 966799418011057512 (by decide +kernel)
def r17 : Suite := ⟨⟨4750,1562,87330,5859,40,1322,706,1039,1392,976,1562,4⟩,1293,1322,1045,7,6,0,1617,347325,4927162,125841,4511534,115226,2942,⟨2949,6,792,101,29,66,12,127,27,2003200920066,676,211⟩,⟨115429,6,792,198,1003,500,48,1800,200,100,2985,594⟩,6479,2024,3221,277⟩
theorem ts17 : SoundFracSemi r17 416 48159 1230 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t17 : PreparedSemantic r17 410 416 48159 1230 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r17 410 416 g4 g4 g4loss 12831140023385582592 536637957975384984 20783132891697250800 966799418011057512 g4ok g4ok g4lossok fp e32 e33 e14 e34 (by decide +kernel) P hm
  exact ts17.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_3_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1039,342⟩ ⟨1809,594⟩) 410 416 48159 1230 353184) 19 205033019829846058 := ⟨r17,283,616,t17,by decide +kernel⟩
def r18 : Suite := ⟨⟨4750,1562,87330,5859,40,1322,627,1039,1392,976,1562,4⟩,1293,1322,1044,7,6,0,1704,429477,5590187,142775,5090053,130001,3320,⟨2599,6,792,101,26,59,12,119,26,2002900910059,662,211⟩,⟨101738,6,792,188,885,500,48,1800,200,100,2925,574⟩,6288,2006,3024,260⟩
theorem ts18 : SoundFracSemi r18 416 48159 1230 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t18 : PreparedSemantic r18 410 416 48159 1230 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r18 410 416 g4 g4 g4loss 12831140023385582592 536637957975384984 20783132891697250800 966799418011057512 g4ok g4ok g4lossok fp e32 e33 e14 e34 (by decide +kernel) P hm
  exact ts18.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_3_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1039,342⟩ ⟨1809,594⟩) 410 416 48159 1230 353184) 16 179026210837618708 := ⟨r18,283,695,t18,by decide +kernel⟩
theorem sched1_3 : Schedule (strip auxSeed1 ⟨1039,342⟩ ⟨1809,594⟩) 416 260301367677810218 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1039,342⟩ ⟨1809,594⟩) 410 416 48159 1230 353184) := schedule (strip auxSeed1 ⟨1039,342⟩ ⟨1809,594⟩) 416 260301367677810218 30220994869620374 [⟨19,15097617,205033019829846058⟩,⟨16,100000000,179026210837618708⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1039,342⟩ ⟨1809,594⟩) 410 416 48159 1230 353184) (by decide +kernel) ⟨leaf1_3_0,leaf1_3_1,trivial⟩
theorem e35 : Band.Earn 3980 1310 1181 87330 6168713408857511280 := approveClipFast 3980 1310 1181 87330 0 2436 2703 6168713408857511280 (by decide +kernel)
theorem e36 : Band.Earn 3980 1310 1181 5859 277516976024117520 := approveClipFast 3980 1310 1181 5859 0 2436 2703 277516976024117520 (by decide +kernel)
theorem e37 : Band.Earn 3980 1310 818 5859 514247687988695640 := approveClipFast 3980 1310 818 5859 40 1347 3066 514247687988695640 (by decide +kernel)
def r19 : Suite := ⟨⟨3980,1310,87330,5859,40,1122,624,873,1181,818,1310,4⟩,1093,1122,880,6,5,0,1176,218478,2882718,73625,2724688,69589,1777,⟨2970,6,664,97,31,66,12,128,27,3003500870066,647,205⟩,⟨116252,6,664,198,1031,500,48,1800,200,100,2985,594⟩,6332,2008,3530,297⟩
theorem ts19 : SoundFracSemi r19 416 48159 1230 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t19 : PreparedSemantic r19 410 416 48159 1230 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r19 410 416 g0 g0 g0loss 6168713408857511280 277516976024117520 10301860851301275768 514247687988695640 g0ok g0ok g0lossok fp e35 e36 e18 e37 (by decide +kernel) P hm
  exact ts19.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_4_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1809,594⟩ ⟨5152,1694⟩) 410 416 48159 1230 353184) 22 228825290357533315 := ⟨r19,249,498,t19,by decide +kernel⟩
def r20 : Suite := ⟨⟨3980,1310,87330,5859,40,1122,532,839,1181,818,1310,4⟩,1093,1122,845,7,6,0,1207,258694,3980624,101666,3667451,93668,2392,⟨2151,6,664,85,25,56,11,110,23,2002800760056,563,179⟩,⟨84188,6,664,169,856,500,48,1800,200,100,2811,536⟩,5181,1648,3004,256⟩
theorem ts20 : SoundFracSemi r20 416 48159 1230 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t20 : PreparedSemantic r20 410 416 48159 1230 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r20 410 416 g0 g0 g0loss 6168713408857511280 277516976024117520 10301860851301275768 514247687988695640 g0ok g0ok g0lossok fp e35 e36 e18 e37 (by decide +kernel) P hm
  exact ts20.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_4_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1809,594⟩ ⟨5152,1694⟩) 410 416 48159 1230 353184) 19 145111070814411885 := ⟨r20,283,590,t20,by decide +kernel⟩
theorem sched1_4 : Schedule (strip auxSeed1 ⟨1809,594⟩ ⟨5152,1694⟩) 416 260301367677810218 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1809,594⟩ ⟨5152,1694⟩) 410 416 48159 1230 353184) := schedule (strip auxSeed1 ⟨1809,594⟩ ⟨5152,1694⟩) 416 260301367677810218 97365211456808125 [⟨22,13108822,228825290357533315⟩,⟨19,100000000,145111070814411885⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1809,594⟩ ⟨5152,1694⟩) 410 416 48159 1230 353184) (by decide +kernel) ⟨leaf1_4_0,leaf1_4_1,trivial⟩
theorem leaf1_5_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5152,1694⟩ (finish auxSeed1)) 410 416 48159 1230 353184) 22 228825290357533315 := ⟨r19,249,498,t19,by decide +kernel⟩
theorem leaf1_5_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5152,1694⟩ (finish auxSeed1)) 410 416 48159 1230 353184) 19 145111070814411885 := ⟨r20,283,590,t20,by decide +kernel⟩
theorem sched1_5 : Schedule (strip auxSeed1 ⟨5152,1694⟩ (finish auxSeed1)) 416 260301367677810218 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5152,1694⟩ (finish auxSeed1)) 410 416 48159 1230 353184) := schedule (strip auxSeed1 ⟨5152,1694⟩ (finish auxSeed1)) 416 260301367677810218 112132268527110781 [⟨22,13108822,228825290357533315⟩,⟨19,100000000,145111070814411885⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5152,1694⟩ (finish auxSeed1)) 410 416 48159 1230 353184) (by decide +kernel) ⟨leaf1_5_0,leaf1_5_1,trivial⟩
theorem f1 : windowSemantic d0 410 416 48159 1230 353184 260301367677810218 := ⟨auxSeed1,g5loss,g5ok,g5lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨340,112⟩ sched1_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,280⟩ sched1_1 (WindowCoverSemantic.more ⟨850,280⟩ ⟨1039,342⟩ sched1_2 (WindowCoverSemantic.more ⟨1039,342⟩ ⟨1809,594⟩ sched1_3 (WindowCoverSemantic.more ⟨1809,594⟩ ⟨5152,1694⟩ sched1_4 (WindowCoverSemantic.last ⟨5152,1694⟩ sched1_5)))))⟩
def stops : List Stop := [⟨470496,52869406732849825,212936224670201886⟩,⟨353184,5504263725241493,260301367677810218⟩]
theorem gate : doorsSemantic d0 410 416 48159 1230 stops := ⟨f0,f1,trivial⟩
def ticket : Ticket := ⟨443954417651012940001,338938496274924001,1001119,[]⟩
theorem fit : fitAllPlus d0 g0loss 410 416 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 416 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[22893],[48945,47175]],[(0,353184),(353184,47749),(400933,47749),(448682,21814),(470496,25935),(496431,21814),(518245,25935),(544180,21814),(565994,25935),(591929,21814),(613743,25935),(639678,21814),(661492,25935),(687427,21814),(709241,25935),(735176,21814),(756990,25935),(782925,21814),(804739,25935),(830674,21814),(852488,25935),(878423,21814),(900237,25935),(926172,21814),(947986,25935),(973921,21814),(995735,25935),(1021670,21814),(1043484,25935),(1069419,21814),(1091233,25935),(1117168,21814),(1138982,25935),(1164917,21814),(1186731,25935),(1212666,21814),(1234480,25935),(1260415,21814),(1282229,25935),(1308164,21814),(1329978,25935),(1355913,21814),(1377727,25935),(1403662,21814),(1425476,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 410 416 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 410 416 48159 1230 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan410to416
