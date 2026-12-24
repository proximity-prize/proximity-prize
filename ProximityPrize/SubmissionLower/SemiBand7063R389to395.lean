import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan389to395
theorem fp : FracPrice 389 48138 1167 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3980,1310,2925,⟨1431297536,6603199305600,2437793776800,70530502451161728⟩,14421141912660⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 69688895484338232
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,82857,585770,585770⟩
def g1 : Grid := ⟨6293,2070,4625,⟨5644463664,41170635858072,15192852297420,695226131958726816⟩,89926957448280⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 686950347011001984
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,6856,1825553,1838560⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 389 395 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 6293 2070 1872 82857 35617655368457812944 := approveClipFast 6293 2070 1872 82857 0 3867 4270 35617655368457812944 (by decide +kernel)
theorem e1 : Band.Earn 6293 2070 1872 6856 1798646382996928128 := approveClipFast 6293 2070 1872 6856 0 2634 4270 1798646382996928128 (by decide +kernel)
theorem e2 : Band.Earn 6293 2070 1329 82857 59027488709797612224 := approveClipFast 6293 2070 1329 82857 48 2238 4813 59027488709797612224 (by decide +kernel)
theorem e3 : Band.Earn 6293 2070 1329 6856 3173290979712613848 := approveClipFast 6293 2070 1329 6856 48 2238 4813 3173290979712613848 (by decide +kernel)
def r0 : Suite := ⟨⟨6293,2070,82857,6856,42,1777,843,1381,1872,1329,2070,4⟩,1746,1777,1386,9,8,0,2655,744823,13964556,338539,12371832,299927,7271,⟨2421,6,1049,107,22,63,11,116,25,2002500960063,689,221⟩,⟨99827,6,1049,188,843,500,48,1800,200,100,2925,574⟩,6450,2070,2814,247⟩
theorem ts0 : SoundFracSemi r0 395 48138 1167 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 389 395 48138 1167 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 389 395 g1 g1 g1loss 35617655368457812944 1798646382996928128 59027488709797612224 3173290979712613848 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 389 395 48138 1167 469260) 15 164845216817422010 := ⟨r0,396,934,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨340,112⟩) 395 215341174472734810 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 389 395 48138 1167 469260) := schedule (strip auxSeed0 empty ⟨340,112⟩) 395 215341174472734810 1485652571502919 [⟨15,100000000,164845216817422010⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 389 395 48138 1167 469260) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
def g2 : Grid := ⟨5953,1958,4375,⟨4777990000,32967298813400,12164692455300,526651984404281568⟩,72006940959648⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 520382865063390000
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e4 : Band.Earn 5953 1958 1781 82857 28126036032789239784 := approveClipFast 5953 1958 1781 82857 0 3688 4029 28126036032789239784 (by decide +kernel)
theorem e5 : Band.Earn 5953 1958 1781 6856 1459364770910508480 := approveClipFast 5953 1958 1781 6856 0 2862 4029 1459364770910508480 (by decide +kernel)
theorem e6 : Band.Earn 5953 1958 1257 82857 47356724449472847120 := approveClipFast 5953 1958 1257 82857 45 2116 4553 47356724449472847120 (by decide +kernel)
theorem e7 : Band.Earn 5953 1958 1257 6856 2622437512442891856 := approveClipFast 5953 1958 1257 6856 45 2116 4553 2622437512442891856 (by decide +kernel)
def r1 : Suite := ⟨⟨5953,1958,82857,6856,42,1691,831,1295,1781,1257,1958,4⟩,1660,1691,1301,9,8,0,2517,602579,12189133,295498,10840649,262807,6371,⟨2347,6,993,101,23,61,11,115,25,2002600900061,652,209⟩,⟨96799,6,993,183,872,500,48,1800,200,100,2895,564⟩,6026,1958,2850,249⟩
theorem ts1 : SoundFracSemi r1 395 48138 1167 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 389 395 48138 1167 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 389 395 g2 g2 g2loss 28126036032789239784 1459364770910508480 47356724449472847120 2622437512442891856 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 389 395 48138 1167 469260) 17 158929841103094336 := ⟨r1,396,860,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨5953,1958,82857,6856,42,1691,802,1295,1781,1257,1958,4⟩,1660,1691,1300,9,8,0,2284,640159,12615409,305832,11206072,271666,6585,⟨2268,6,993,101,22,59,11,111,24,2002500910059,654,209⟩,⟨93528,6,993,181,833,500,48,1800,200,100,2883,560⟩,6040,1958,2801,245⟩
theorem ts2 : SoundFracSemi r2 395 48138 1167 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 389 395 48138 1167 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 389 395 g2 g2 g2loss 28126036032789239784 1459364770910508480 47356724449472847120 2622437512442891856 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 389 395 48138 1167 469260) 16 153795132738823344 := ⟨r2,396,889,t2,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 395 215341174472734810 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 389 395 48138 1167 469260) := schedule (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 395 215341174472734810 6433552909509808 [⟨17,5560970,158929841103094336⟩,⟨16,100000000,153795132738823344⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 389 395 48138 1167 469260) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
def g3 : Grid := ⟨5443,1790,4000,⟨3652009984,23039020490752,8500076941440,336548699758881792⟩,50319389272788⟩
theorem g3ok : Ready g3 := Ready.ok _ (by decide +kernel)
def g3loss : ℤ := 332543118533957928
theorem g3lossok : GoodLoss g3 g3loss := checkLossFull_ok _ _ g3ok (by decide +kernel)
theorem e8 : Band.Earn 5443 1790 1641 82857 19282008358509575040 := approveClipFast 5443 1790 1641 82857 0 3410 3671 19282008358509575040 (by decide +kernel)
theorem e9 : Band.Earn 5443 1790 1641 6856 1007806400274795984 := approveClipFast 5443 1790 1641 6856 0 3204 3671 1007806400274795984 (by decide +kernel)
theorem e10 : Band.Earn 5443 1790 1149 82857 33183550502813530440 := approveClipFast 5443 1790 1149 82857 42 1934 4163 33183550502813530440 (by decide +kernel)
theorem e11 : Band.Earn 5443 1790 1149 6856 1917609583254781752 := approveClipFast 5443 1790 1149 6856 42 1934 4163 1917609583254781752 (by decide +kernel)
def r3 : Suite := ⟨⟨5443,1790,82857,6856,42,1560,781,1171,1641,1149,1790,4⟩,1529,1560,1177,9,8,0,1918,458206,9936508,240888,8899234,215742,5230,⟨2200,6,908,93,24,57,11,112,23,2002600840057,613,195⟩,⟨90741,6,908,176,873,500,48,1800,200,100,2853,550⟩,5603,1790,2886,250⟩
theorem ts3 : SoundFracSemi r3 395 48138 1167 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 389 395 48138 1167 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 389 395 g3 g3 g3loss 19282008358509575040 1007806400274795984 33183550502813530440 1917609583254781752 g3ok g3ok g3lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1543,508⟩) 389 395 48138 1167 469260) 19 149124917632504572 := ⟨r3,389,779,t3,by decide +kernel⟩
def r4 : Suite := ⟨⟨5443,1790,82857,6856,42,1560,741,1164,1641,1149,1790,4⟩,1529,1560,1170,9,8,0,2066,493910,10672237,258724,9524306,230895,5597,⟨2049,6,908,92,22,54,11,106,23,2002500820054,598,191⟩,⟨84486,6,908,170,837,500,48,1800,200,100,2817,538⟩,5443,1790,2784,242⟩
theorem ts4 : SoundFracSemi r4 395 48138 1167 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 389 395 48138 1167 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 389 395 g3 g3 g3loss 19282008358509575040 1007806400274795984 33183550502813530440 1917609583254781752 g3ok g3ok g3lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1543,508⟩) 389 395 48138 1167 469260) 18 138075329858813505 := ⟨r4,396,819,t4,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨850,280⟩ ⟨1543,508⟩) 395 215341174472734810 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1543,508⟩) 389 395 48138 1167 469260) := schedule (strip auxSeed0 ⟨850,280⟩ ⟨1543,508⟩) 395 215341174472734810 22111798462605032 [⟨19,5003968,149124917632504572⟩,⟨18,100000000,138075329858813505⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1543,508⟩) 389 395 48138 1167 469260) (by decide +kernel) ⟨leaf0_2_0,leaf0_2_1,trivial⟩
def g4 : Grid := ⟨4750,1562,3491,⟨2427750280,13365559966838,4930732704216,170401708697782320⟩,29198837036604⟩
theorem g4ok : Ready g4 := Ready.ok _ (by decide +kernel)
def g4loss : ℤ := 168373317990291384
theorem g4lossok : GoodLoss g4 g4loss := checkLossFull_ok _ _ g4ok (by decide +kernel)
theorem e12 : Band.Earn 4750 1562 1444 82857 10958249658143839248 := approveClipFast 4750 1562 1444 82857 0 3012 3192 10958249658143839248 (by decide +kernel)
theorem e13 : Band.Earn 4750 1562 1444 6856 603017218180438488 := approveClipFast 4750 1562 1444 6856 0 3012 3192 603017218180438488 (by decide +kernel)
theorem e14 : Band.Earn 4750 1562 1003 82857 19316323746178419096 := approveClipFast 4750 1562 1003 82857 36 1689 3633 19316323746178419096 (by decide +kernel)
theorem e15 : Band.Earn 4750 1562 1003 6856 1178988380829562104 := approveClipFast 4750 1562 1003 6856 36 1689 3633 1178988380829562104 (by decide +kernel)
def r5 : Suite := ⟨⟨4750,1562,82857,6856,42,1376,678,1027,1444,1003,1562,4⟩,1345,1376,1033,8,7,0,1509,359764,6924422,167867,6311040,152997,3709,⟨2098,6,792,90,23,55,11,107,23,2002600800055,587,187⟩,⟨86531,6,792,172,849,500,48,1800,200,100,2829,542⟩,5400,1722,3017,259⟩
theorem ts5 : SoundFracSemi r5 395 48138 1167 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 389 395 48138 1167 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 389 395 g4 g4 g4loss 10958249658143839248 603017218180438488 19316323746178419096 1178988380829562104 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_3_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1543,508⟩ ⟨2313,760⟩) 389 395 48138 1167 469260) 21 150888057573145885 := ⟨r5,349,698,t5,by decide +kernel⟩
def r6 : Suite := ⟨⟨4750,1562,82857,6856,42,1376,655,980,1444,1003,1562,4⟩,1345,1376,987,9,8,0,1542,319774,8220986,199299,7396137,179303,4346,⟨1767,6,792,81,22,59,10,104,22,2002500720059,533,169⟩,⟨72884,6,792,157,803,500,48,1800,200,100,2739,512⟩,4750,1562,2768,239⟩
theorem ts6 : SoundFracSemi r6 395 48138 1167 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 389 395 48138 1167 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 389 395 g4 g4 g4loss 10958249658143839248 603017218180438488 19316323746178419096 1178988380829562104 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_3_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1543,508⟩ ⟨2313,760⟩) 389 395 48138 1167 469260) 18 118847800342500996 := ⟨r6,396,792,t6,by decide +kernel⟩
theorem sched0_3 : Schedule (strip auxSeed0 ⟨1543,508⟩ ⟨2313,760⟩) 395 215341174472734810 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1543,508⟩ ⟨2313,760⟩) 389 395 48138 1167 469260) := schedule (strip auxSeed0 ⟨1543,508⟩ ⟨2313,760⟩) 395 215341174472734810 40000822020000197 [⟨21,13710624,150888057573145885⟩,⟨18,100000000,118847800342500996⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1543,508⟩ ⟨2313,760⟩) 389 395 48138 1167 469260) (by decide +kernel) ⟨leaf0_3_0,leaf0_3_1,trivial⟩
theorem e16 : Band.Earn 3980 1310 1221 82857 5294628717613527240 := approveClipFast 3980 1310 1221 82857 0 2556 2663 5294628717613527240 (by decide +kernel)
theorem e17 : Band.Earn 3980 1310 1221 6856 315506411682129000 := approveClipFast 3980 1310 1221 6856 0 2556 2663 315506411682129000 (by decide +kernel)
theorem e18 : Band.Earn 3980 1310 840 82857 9582548754708558360 := approveClipFast 3980 1310 840 82857 31 1413 3044 9582548754708558360 (by decide +kernel)
theorem e19 : Band.Earn 3980 1310 840 6856 619383993454374840 := approveClipFast 3980 1310 840 6856 31 1413 3044 619383993454374840 (by decide +kernel)
def r7 : Suite := ⟨⟨3980,1310,82857,6856,42,1164,590,877,1221,840,1310,4⟩,1133,1164,883,6,6,0,1065,252838,3823934,92702,3611289,87547,2122,⟨2239,6,664,97,23,58,11,110,24,2002600870058,629,201⟩,⟨92329,6,664,176,934,500,48,1800,200,100,2853,550⟩,6108,1952,3403,285⟩
theorem ts7 : SoundFracSemi r7 395 48138 1167 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 389 395 48138 1167 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 389 395 g0 g0 g0loss 5294628717613527240 315506411682129000 9582548754708558360 619383993454374840 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_4_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2313,760⟩ ⟨5601,1842⟩) 389 395 48138 1167 469260) 24 197242455377922404 := ⟨r7,287,574,t7,by decide +kernel⟩
def r8 : Suite := ⟨⟨3980,1310,82857,6856,42,1164,554,795,1221,840,1310,4⟩,1133,1164,803,8,8,0,1058,192612,5382108,130477,4933225,119595,2899,⟨1591,6,664,75,21,59,10,104,22,2002400660059,497,157⟩,⟨65599,6,664,148,799,500,48,1800,200,100,2685,494⟩,4421,1398,2868,244⟩
theorem ts8 : SoundFracSemi r8 395 48138 1167 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 389 395 48138 1167 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 389 395 g0 g0 g0loss 5294628717613527240 315506411682129000 9582548754708558360 619383993454374840 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_4_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2313,760⟩ ⟨5601,1842⟩) 389 395 48138 1167 469260) 20 112475035444032111 := ⟨r8,369,738,t8,by decide +kernel⟩
def r9 : Suite := ⟨⟨3980,1310,82857,6856,42,1164,554,768,1221,840,1310,4⟩,1133,1164,777,9,8,0,1019,165318,5811726,140892,5293917,128339,3111,⟨1473,6,664,68,22,59,10,104,22,2002500590059,455,143⟩,⟨60750,6,664,142,794,500,48,1800,200,100,2649,482⟩,3980,1310,2760,235⟩
theorem ts9 : SoundFracSemi r9 395 48138 1167 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 389 395 48138 1167 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 389 395 g0 g0 g0loss 5294628717613527240 315506411682129000 9582548754708558360 619383993454374840 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_4_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2313,760⟩ ⟨5601,1842⟩) 389 395 48138 1167 469260) 18 99123855469951211 := ⟨r9,396,792,t9,by decide +kernel⟩
theorem sched0_4 : Schedule (strip auxSeed0 ⟨2313,760⟩ ⟨5601,1842⟩) 395 215341174472734810 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2313,760⟩ ⟨5601,1842⟩) 389 395 48138 1167 469260) := schedule (strip auxSeed0 ⟨2313,760⟩ ⟨5601,1842⟩) 395 215341174472734810 97391708816485165 [⟨24,16117396,197242455377922404⟩,⟨20,24368365,112475035444032111⟩,⟨18,100000000,99123855469951211⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2313,760⟩ ⟨5601,1842⟩) 389 395 48138 1167 469260) (by decide +kernel) ⟨leaf0_4_0,leaf0_4_1,leaf0_4_2,trivial⟩
theorem leaf0_5_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5601,1842⟩ (finish auxSeed0)) 389 395 48138 1167 469260) 24 197242455377922404 := ⟨r7,287,574,t7,by decide +kernel⟩
theorem leaf0_5_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5601,1842⟩ (finish auxSeed0)) 389 395 48138 1167 469260) 18 99123855469951211 := ⟨r9,396,792,t9,by decide +kernel⟩
theorem sched0_5 : Schedule (strip auxSeed0 ⟨5601,1842⟩ (finish auxSeed0)) 395 215341174472734810 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5601,1842⟩ (finish auxSeed0)) 389 395 48138 1167 469260) := schedule (strip auxSeed0 ⟨5601,1842⟩ (finish auxSeed0)) 395 215341174472734810 112151906472795123 [⟨24,24368365,197242455377922404⟩,⟨18,100000000,99123855469951211⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5601,1842⟩ (finish auxSeed0)) 389 395 48138 1167 469260) (by decide +kernel) ⟨leaf0_5_0,leaf0_5_1,trivial⟩
theorem f0 : windowSemantic d0 389 395 48138 1167 469260 215341174472734810 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨340,112⟩ sched0_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,280⟩ sched0_1 (WindowCoverSemantic.more ⟨850,280⟩ ⟨1543,508⟩ sched0_2 (WindowCoverSemantic.more ⟨1543,508⟩ ⟨2313,760⟩ sched0_3 (WindowCoverSemantic.more ⟨2313,760⟩ ⟨5601,1842⟩ sched0_4 (WindowCoverSemantic.last ⟨5601,1842⟩ sched0_5)))))⟩
def g5 : Grid := ⟨5856,1926,4304,⟨4547974624,30868707273336,11389821040056,485103354068182944⟩,67435234571592⟩
theorem g5ok : Ready g5 := Ready.ok _ (by decide +kernel)
def g5loss : ℤ := 479329810444535664
theorem g5lossok : GoodLoss g5 g5loss := checkLossFull_ok _ _ g5ok (by decide +kernel)
def auxSeed1 : Seed := ⟨g5,5956,1655631,1667147⟩
theorem auxSeed1s : SafePlus auxSeed1 g5loss 389 395 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 5856 1926 1722 82857 27627155812140777720 := approveClipFast 5856 1926 1722 82857 0 3539 3993 27627155812140777720 (by decide +kernel)
theorem e21 : Band.Earn 5856 1926 1722 5956 1136026751567688360 := approveClipFast 5856 1926 1722 5956 0 2027 3993 1136026751567688360 (by decide +kernel)
theorem e22 : Band.Earn 5856 1926 1237 82857 44351619639217522848 := approveClipFast 5856 1926 1237 82857 44 2084 4478 44351619639217522848 (by decide +kernel)
theorem e23 : Band.Earn 5856 1926 1237 5956 1992359861455209552 := approveClipFast 5856 1926 1237 5956 44 1983 4478 1992359861455209552 (by decide +kernel)
def r10 : Suite := ⟨⟨5856,1926,82857,5956,42,1634,774,1337,1722,1237,1926,4⟩,1603,1634,1341,7,6,0,2235,754556,8580218,208008,7858156,190503,4618,⟨3174,6,976,124,25,70,12,132,28,2002801130070,807,257⟩,⟨130888,6,976,217,938,500,48,1800,200,100,3099,632⟩,8234,2622,3114,269⟩
theorem ts10 : SoundFracSemi r10 395 48138 1167 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t10 : PreparedSemantic r10 389 395 48138 1167 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r10 389 395 g5 g5 g5loss 27627155812140777720 1136026751567688360 44351619639217522848 1992359861455209552 g5ok g5ok g5lossok fp e20 e21 e22 e23 (by decide +kernel) P hm
  exact ts10.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 389 395 48138 1167 351945) 13 230635967265449824 := ⟨r10,297,860,t10,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨340,112⟩) 395 260968215837617729 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 389 395 48138 1167 351945) := schedule (strip auxSeed1 empty ⟨340,112⟩) 395 260968215837617729 2062269171967507 [⟨13,100000000,230635967265449824⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 389 395 48138 1167 351945) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def g6 : Grid := ⟨5516,1814,4054,⟨3800779040,24299113763448,8964972019416,359713822455623904⟩,53082419991084⟩
theorem g6ok : Ready g6 := Ready.ok _ (by decide +kernel)
def g6loss : ℤ := 355432674212251152
theorem g6lossok : GoodLoss g6 g6loss := checkLossFull_ok _ _ g6ok (by decide +kernel)
theorem e24 : Band.Earn 5516 1814 1634 82857 21369120861420504216 := approveClipFast 5516 1814 1634 82857 0 3369 3750 21369120861420504216 (by decide +kernel)
theorem e25 : Band.Earn 5516 1814 1634 5956 927214764399698328 := approveClipFast 5516 1814 1634 5956 0 2255 3750 927214764399698328 (by decide +kernel)
theorem e26 : Band.Earn 5516 1814 1165 82857 34974259049139624216 := approveClipFast 5516 1814 1165 82857 42 1962 4219 34974259049139624216 (by decide +kernel)
theorem e27 : Band.Earn 5516 1814 1165 5956 1618369215605586864 := approveClipFast 5516 1814 1165 5956 42 1962 4219 1618369215605586864 (by decide +kernel)
def r11 : Suite := ⟨⟨5516,1814,82857,5956,42,1550,753,1253,1634,1165,1814,4⟩,1519,1550,1258,7,6,0,2241,628191,7512962,182135,6908328,167477,4060,⟨3029,6,920,117,26,67,12,130,28,2002901060067,763,243⟩,⟨124905,6,920,210,949,500,48,1800,200,100,3057,618⟩,7659,2440,3135,270⟩
theorem ts11 : SoundFracSemi r11 395 48138 1167 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t11 : PreparedSemantic r11 389 395 48138 1167 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r11 389 395 g6 g6 g6loss 21369120861420504216 927214764399698328 34974259049139624216 1618369215605586864 g6ok g6ok g6lossok fp e24 e25 e26 e27 (by decide +kernel) P hm
  exact ts11.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 389 395 48138 1167 351945) 15 217398120202949798 := ⟨r11,297,797,t11,by decide +kernel⟩
def r12 : Suite := ⟨⟨5516,1814,82857,5956,42,1550,735,1253,1634,1165,1814,4⟩,1519,1550,1258,7,6,0,2321,650760,7689452,186413,7064304,171258,4151,⟨2959,6,920,117,25,66,12,128,27,2002801060066,761,243⟩,⟨122039,6,920,209,914,500,48,1800,200,100,3051,616⟩,7628,2436,3099,267⟩
theorem ts12 : SoundFracSemi r12 395 48138 1167 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t12 : PreparedSemantic r12 389 395 48138 1167 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r12 389 395 g6 g6 g6loss 21369120861420504216 927214764399698328 34974259049139624216 1618369215605586864 g6ok g6ok g6lossok fp e24 e25 e26 e27 (by decide +kernel) P hm
  exact ts12.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 389 395 48138 1167 351945) 14 212119847535350027 := ⟨r12,297,815,t12,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 395 260968215837617729 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 389 395 48138 1167 351945) := schedule (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 395 260968215837617729 8509690194587212 [⟨15,6257659,217398120202949798⟩,⟨14,100000000,212119847535350027⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 389 395 48138 1167 351945) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
def g7 : Grid := ⟨5006,1646,3679,⟨2840835584,16482395997536,6080072122496,221463505851268800⟩,36005290740672⟩
theorem g7ok : Ready g7 := Ready.ok _ (by decide +kernel)
def g7loss : ℤ := 218828228731755840
theorem g7lossok : GoodLoss g7 g7loss := checkLossFull_ok _ _ g7ok (by decide +kernel)
theorem e28 : Band.Earn 5006 1646 1495 82857 14217463515556578240 := approveClipFast 5006 1646 1495 82857 0 3094 3391 14217463515556578240 (by decide +kernel)
theorem e29 : Band.Earn 5006 1646 1495 5956 641896290838658736 := approveClipFast 5006 1646 1495 5956 0 2597 3391 641896290838658736 (by decide +kernel)
theorem e30 : Band.Earn 5006 1646 1057 82857 23790710481214860360 := approveClipFast 5006 1646 1057 82857 38 1780 3829 23790710481214860360 (by decide +kernel)
theorem e31 : Band.Earn 5006 1646 1057 5956 1158677599242613968 := approveClipFast 5006 1646 1057 5956 38 1780 3829 1158677599242613968 (by decide +kernel)
def r13 : Suite := ⟨⟨5006,1646,82857,5956,42,1421,705,1124,1495,1057,1646,4⟩,1390,1421,1129,7,6,0,1689,472452,6148282,149051,5689988,137941,3344,⟨2765,6,835,106,26,62,12,124,26,2002900960062,697,221⟩,⟨114053,6,835,199,940,500,48,1800,200,100,2991,596⟩,6829,2166,3145,269⟩
theorem ts13 : SoundFracSemi r13 395 48138 1167 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t13 : PreparedSemantic r13 389 395 48138 1167 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r13 389 395 g7 g7 g7loss 14217463515556578240 641896290838658736 23790710481214860360 1158677599242613968 g7ok g7ok g7lossok fp e28 e29 e30 e31 (by decide +kernel) P hm
  exact ts13.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1106,364⟩) 389 395 48138 1167 351945) 17 194607373346480020 := ⟨r13,297,716,t13,by decide +kernel⟩
def r14 : Suite := ⟨⟨5006,1646,82857,5956,42,1421,674,1124,1495,1057,1646,4⟩,1390,1421,1129,7,6,0,1812,507324,6426404,155794,5936260,143911,3488,⟨2646,6,835,106,25,60,12,120,26,2002800960060,693,221⟩,⟨109116,6,835,195,911,500,48,1800,200,100,2967,588⟩,6771,2160,3076,263⟩
theorem ts14 : SoundFracSemi r14 395 48138 1167 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t14 : PreparedSemantic r14 389 395 48138 1167 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r14 389 395 g7 g7 g7loss 14217463515556578240 641896290838658736 23790710481214860360 1158677599242613968 g7ok g7ok g7lossok fp e28 e29 e30 e31 (by decide +kernel) P hm
  exact ts14.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1106,364⟩) 389 395 48138 1167 351945) 16 185707692984114406 := ⟨r14,297,747,t14,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨850,280⟩ ⟨1106,364⟩) 395 260968215837617729 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1106,364⟩) 389 395 48138 1167 351945) := schedule (strip auxSeed1 ⟨850,280⟩ ⟨1106,364⟩) 395 260968215837617729 11976793182865830 [⟨17,5560970,194607373346480020⟩,⟨16,100000000,185707692984114406⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1106,364⟩) 389 395 48138 1167 351945) (by decide +kernel) ⟨leaf1_2_0,leaf1_2_1,trivial⟩
theorem e32 : Band.Earn 4750 1562 1426 82857 11378040980365379736 := approveClipFast 4750 1562 1426 82857 0 2958 3210 11378040980365379736 (by decide +kernel)
theorem e33 : Band.Earn 4750 1562 1426 5956 513780677981325720 := approveClipFast 4750 1562 1426 5956 0 2769 3210 513780677981325720 (by decide +kernel)
theorem e34 : Band.Earn 4750 1562 1003 5956 964206972311069304 := approveClipFast 4750 1562 1003 5956 36 1689 3633 964206972311069304 (by decide +kernel)
def r15 : Suite := ⟨⟨4750,1562,82857,5956,42,1355,721,1058,1426,1003,1562,4⟩,1324,1355,1064,7,6,0,1502,357906,5155596,124986,4804603,116477,2823,⟨2818,6,792,101,28,63,12,126,26,2003100910063,669,211⟩,⟨116218,6,792,199,996,500,48,1800,200,100,2991,596⟩,6514,2056,3259,277⟩
theorem ts15 : SoundFracSemi r15 395 48138 1167 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t15 : PreparedSemantic r15 389 395 48138 1167 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r15 389 395 g4 g4 g4loss 11378040980365379736 513780677981325720 19316323746178419096 964206972311069304 g4ok g4ok g4lossok fp e32 e33 e14 e34 (by decide +kernel) P hm
  exact ts15.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_3_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1106,364⟩ ⟨1876,616⟩) 389 395 48138 1167 351945) 19 197745911277769324 := ⟨r15,297,634,t15,by decide +kernel⟩
def r16 : Suite := ⟨⟨4750,1562,82857,5956,42,1355,644,1058,1426,1003,1562,4⟩,1324,1355,1063,7,6,0,1571,439441,5813676,140939,5387885,130617,3166,⟨2499,6,792,101,25,65,11,118,25,2002700910065,661,211⟩,⟨103064,6,792,189,896,500,48,1800,200,100,2931,576⟩,6388,2040,3069,262⟩
theorem ts16 : SoundFracSemi r16 395 48138 1167 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t16 : PreparedSemantic r16 389 395 48138 1167 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r16 389 395 g4 g4 g4loss 11378040980365379736 513780677981325720 19316323746178419096 964206972311069304 g4ok g4ok g4lossok fp e32 e33 e14 e34 (by decide +kernel) P hm
  exact ts16.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_3_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1106,364⟩ ⟨1876,616⟩) 389 395 48138 1167 351945) 17 174373220051796577 := ⟨r16,297,711,t16,by decide +kernel⟩
theorem sched1_3 : Schedule (strip auxSeed1 ⟨1106,364⟩ ⟨1876,616⟩) 395 260968215837617729 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1106,364⟩ ⟨1876,616⟩) 389 395 48138 1167 351945) := schedule (strip auxSeed1 ⟨1106,364⟩ ⟨1876,616⟩) 395 260968215837617729 32928311087877680 [⟨19,10030284,197745911277769324⟩,⟨17,100000000,174373220051796577⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1106,364⟩ ⟨1876,616⟩) 389 395 48138 1167 351945) (by decide +kernel) ⟨leaf1_3_0,leaf1_3_1,trivial⟩
theorem e35 : Band.Earn 3980 1310 1208 82857 5475771577727353008 := approveClipFast 3980 1310 1208 82857 0 2517 2676 5475771577727353008 (by decide +kernel)
theorem e36 : Band.Earn 3980 1310 1208 5956 265590282943582560 := approveClipFast 3980 1310 1208 5956 0 2517 2676 265590282943582560 (by decide +kernel)
theorem e37 : Band.Earn 3980 1310 840 5956 513242649457206840 := approveClipFast 3980 1310 840 5956 31 1413 3044 513242649457206840 (by decide +kernel)
def r17 : Suite := ⟨⟨3980,1310,82857,5956,42,1149,638,894,1208,840,1310,4⟩,1118,1149,901,6,5,0,1115,229992,2919176,70769,2820131,68367,1657,⟨2933,6,664,97,30,65,12,127,27,3003400870065,646,205⟩,⟨120944,6,664,202,1050,500,48,1800,200,100,3009,602⟩,6460,2050,3630,302⟩
theorem ts17 : SoundFracSemi r17 395 48138 1167 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t17 : PreparedSemantic r17 389 395 48138 1167 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r17 389 395 g0 g0 g0loss 5475771577727353008 265590282943582560 9582548754708558360 513242649457206840 g0ok g0ok g0lossok fp e35 e36 e18 e37 (by decide +kernel) P hm
  exact ts17.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_4_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1876,616⟩ ⟨5212,1714⟩) 389 395 48138 1167 351945) 22 228849685106488543 := ⟨r17,255,511,t17,by decide +kernel⟩
def r18 : Suite := ⟨⟨3980,1310,82857,5956,42,1149,547,852,1208,840,1310,4⟩,1118,1149,858,7,6,0,1098,260991,4122648,99944,3868731,93788,2273,⟨2077,6,664,85,24,54,11,107,23,2002700760054,560,179⟩,⟨85639,6,664,170,879,500,48,1800,200,100,2817,538⟩,5244,1678,3054,258⟩
theorem ts18 : SoundFracSemi r18 395 48138 1167 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t18 : PreparedSemantic r18 389 395 48138 1167 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r18 389 395 g0 g0 g0loss 5475771577727353008 265590282943582560 9582548754708558360 513242649457206840 g0ok g0ok g0lossok fp e35 e36 e18 e37 (by decide +kernel) P hm
  exact ts18.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_4_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1876,616⟩ ⟨5212,1714⟩) 389 395 48138 1167 351945) 19 141792477093064803 := ⟨r18,297,602,t18,by decide +kernel⟩
theorem sched1_4 : Schedule (strip auxSeed1 ⟨1876,616⟩ ⟨5212,1714⟩) 395 260968215837617729 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1876,616⟩ ⟨5212,1714⟩) 389 395 48138 1167 351945) := schedule (strip auxSeed1 ⟨1876,616⟩ ⟨5212,1714⟩) 395 260968215837617729 100758386089733371 [⟨22,13108822,228849685106488543⟩,⟨19,100000000,141792477093064803⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1876,616⟩ ⟨5212,1714⟩) 389 395 48138 1167 351945) (by decide +kernel) ⟨leaf1_4_0,leaf1_4_1,trivial⟩
theorem leaf1_5_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5212,1714⟩ (finish auxSeed1)) 389 395 48138 1167 351945) 22 228849685106488543 := ⟨r17,255,511,t17,by decide +kernel⟩
theorem leaf1_5_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5212,1714⟩ (finish auxSeed1)) 389 395 48138 1167 351945) 19 141792477093064803 := ⟨r18,297,602,t18,by decide +kernel⟩
theorem sched1_5 : Schedule (strip auxSeed1 ⟨5212,1714⟩ (finish auxSeed1)) 395 260968215837617729 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5212,1714⟩ (finish auxSeed1)) 389 395 48138 1167 351945) := schedule (strip auxSeed1 ⟨5212,1714⟩ (finish auxSeed1)) 395 260968215837617729 116029838346509955 [⟨22,13108822,228849685106488543⟩,⟨19,100000000,141792477093064803⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5212,1714⟩ (finish auxSeed1)) 389 395 48138 1167 351945) (by decide +kernel) ⟨leaf1_5_0,leaf1_5_1,trivial⟩
theorem f1 : windowSemantic d0 389 395 48138 1167 351945 260968215837617729 := ⟨auxSeed1,g5loss,g5ok,g5lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨340,112⟩ sched1_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,280⟩ sched1_1 (WindowCoverSemantic.more ⟨850,280⟩ ⟨1106,364⟩ sched1_2 (WindowCoverSemantic.more ⟨1106,364⟩ ⟨1876,616⟩ sched1_3 (WindowCoverSemantic.more ⟨1876,616⟩ ⟨5212,1714⟩ sched1_4 (WindowCoverSemantic.last ⟨5212,1714⟩ sched1_5)))))⟩
def stops : List Stop := [⟨469260,50464456930316901,215341174472734810⟩,⟨351945,4837415565433982,260968215837617729⟩]
theorem gate : doorsSemantic d0 389 395 48138 1167 stops := ⟨f0,f1,trivial⟩
def ticket : Ticket := ⟨443812627576397467501,338830259576744251,1001119,[]⟩
theorem fit : fitAllPlus d0 g0loss 389 395 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 395 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[21920],[48193,46593]],[(0,351945),(351945,47749),(399694,47749),(447443,21817),(469260,25932),(495192,21817),(517009,25932),(542941,21817),(564758,25932),(590690,21817),(612507,25932),(638439,21817),(660256,25932),(686188,21817),(708005,25932),(733937,21817),(755754,25932),(781686,21817),(803503,25932),(829435,21817),(851252,25932),(877184,21817),(899001,25932),(924933,21817),(946750,25932),(972682,21817),(994499,25932),(1020431,21817),(1042248,25932),(1068180,21817),(1089997,25932),(1115929,21817),(1137746,25932),(1163678,21817),(1185495,25932),(1211427,21817),(1233244,25932),(1259176,21817),(1280993,25932),(1306925,21817),(1328742,25932),(1354674,21817),(1376491,25932),(1402423,21817),(1424240,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 389 395 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 389 395 48138 1167 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan389to395
