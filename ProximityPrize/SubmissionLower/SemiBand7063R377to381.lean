import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan377to381
theorem fp : FracPrice 377 48126 1131 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3980,1310,2925,⟨1431297536,6603199305600,2437793776800,70530502451161728⟩,14421141912660⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 69688895484338232
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,80301,585816,585816⟩
def g1 : Grid := ⟨6377,2098,4687,⟨5875222500,43426818093750,16027830815150,743070987105931680⟩,94862225826672⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 734221391410361472
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,6940,1824067,1832849⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 377 381 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 6377 2098 1928 80301 34685638058353966200 := approveClipFast 6377 2098 1928 80301 0 4011 4296 34685638058353966200 (by decide +kernel)
theorem e1 : Band.Earn 6377 2098 1928 6940 1828525099514088528 := approveClipFast 6377 2098 1928 6940 0 2662 4296 1828525099514088528 (by decide +kernel)
theorem e2 : Band.Earn 6377 2098 1367 80301 59578105169154310416 := approveClipFast 6377 2098 1367 80301 41 2328 4857 59578105169154310416 (by decide +kernel)
theorem e3 : Band.Earn 6377 2098 1367 6940 3330550892406610512 := approveClipFast 6377 2098 1367 6940 41 2328 4857 3330550892406610512 (by decide +kernel)
def r0 : Suite := ⟨⟨6377,2098,80301,6940,43,1831,869,1424,1928,1367,2098,4⟩,1800,1831,1429,9,8,0,2651,792220,14811304,348077,12672554,297815,6998,⟨2376,6,1063,108,22,62,11,116,25,2002400980062,701,223⟩,⟨101063,6,1063,189,851,500,48,1800,200,100,2931,576⟩,6377,2098,2830,253⟩
theorem ts0 : SoundFracSemi r0 381 48126 1131 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 377 381 48126 1131 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 377 381 g1 g1 g1loss 34685638058353966200 1828525099514088528 59578105169154310416 3330550892406610512 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 377 381 48126 1131 465201) 15 168275370094050637 := ⟨r0,407,962,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨340,112⟩) 381 221641197216447190 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 377 381 48126 1131 465201) := schedule (strip auxSeed0 empty ⟨340,112⟩) 381 221641197216447190 1505340715218146 [⟨15,100000000,168275370094050637⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 377 381 48126 1131 465201) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
def g2 : Grid := ⟨6037,1986,4437,⟨4984641620,34879328230390,12872266417710,565024304616401952⟩,76189320230940⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 558296430762843600
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e4 : Band.Earn 6037 1986 1834 80301 27515136669699645144 := approveClipFast 6037 1986 1834 80301 0 3824 4058 27515136669699645144 (by decide +kernel)
theorem e5 : Band.Earn 6037 1986 1834 6940 1496263327540372080 := approveClipFast 6037 1986 1834 6940 0 2890 4058 1496263327540372080 (by decide +kernel)
theorem e6 : Band.Earn 6037 1986 1294 80301 47947465660174877736 := approveClipFast 6037 1986 1294 80301 38 2204 4598 47947465660174877736 (by decide +kernel)
theorem e7 : Band.Earn 6037 1986 1294 6940 2760867062653693536 := approveClipFast 6037 1986 1294 6940 38 2204 4598 2760867062653693536 (by decide +kernel)
def r1 : Suite := ⟨⟨6037,1986,80301,6940,43,1744,857,1337,1834,1294,1986,4⟩,1713,1744,1343,9,8,0,2523,643513,12959972,304569,11129421,261550,6146,⟨2303,6,1007,102,22,60,11,113,24,2002500930060,668,211⟩,⟨97981,6,1007,185,858,500,48,1800,200,100,2907,568⟩,6037,1986,2864,255⟩
theorem ts1 : SoundFracSemi r1 381 48126 1131 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 377 381 48126 1131 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 377 381 g2 g2 g2loss 27515136669699645144 1496263327540372080 47947465660174877736 2760867062653693536 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 377 381 48126 1131 465201) 17 162820277623185167 := ⟨r1,407,887,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨6037,1986,80301,6940,43,1744,828,1337,1834,1294,1986,4⟩,1713,1744,1342,9,8,0,2285,682311,13399019,314887,11493277,270101,6347,⟨2228,6,1007,102,22,58,11,109,24,2002400940058,670,211⟩,⟨94770,6,1007,182,843,500,48,1800,200,100,2889,562⟩,6037,1986,2817,251⟩
theorem ts2 : SoundFracSemi r2 381 48126 1131 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 377 381 48126 1131 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 377 381 g2 g2 g2loss 27515136669699645144 1496263327540372080 47947465660174877736 2760867062653693536 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 377 381 48126 1131 465201) 16 157611243222959410 := ⟨r2,407,916,t2,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 381 221641197216447190 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 377 381 48126 1131 465201) := schedule (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 381 221641197216447190 6519994192494697 [⟨17,5560970,162820277623185167⟩,⟨16,100000000,157611243222959410⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 377 381 48126 1131 465201) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
def g3 : Grid := ⟨5527,1818,4062,⟨3824993900,24503369276750,9041928689430,363438659473090656⟩,53522411412120⟩
theorem g3ok : Ready g3 := Ready.ok _ (by decide +kernel)
def g3loss : ℤ := 359111632968990720
theorem g3lossok : GoodLoss g3 g3loss := checkLossFull_ok _ _ g3ok (by decide +kernel)
theorem e8 : Band.Earn 5527 1818 1692 80301 18932194448642649888 := approveClipFast 5527 1818 1692 80301 0 3540 3702 18932194448642649888 (by decide +kernel)
theorem e9 : Band.Earn 5527 1818 1692 6940 1042711945627871016 := approveClipFast 5527 1818 1692 6940 0 3232 3702 1042711945627871016 (by decide +kernel)
theorem e10 : Band.Earn 5527 1818 1185 80301 33766213452803324640 := approveClipFast 5527 1818 1185 80301 35 2019 4209 33766213452803324640 (by decide +kernel)
theorem e11 : Band.Earn 5527 1818 1185 6940 2028750003791849880 := approveClipFast 5527 1818 1185 6940 35 2019 4209 2028750003791849880 (by decide +kernel)
def r3 : Suite := ⟨⟨5527,1818,80301,6940,43,1610,807,1209,1692,1185,1818,4⟩,1579,1610,1215,9,8,0,1916,487581,10602548,249168,9164666,215377,5061,⟨2160,6,922,94,23,56,11,110,23,2002500860056,623,195⟩,⟨91885,6,922,177,882,500,48,1800,200,100,2859,552⟩,5527,1818,2899,256⟩
theorem ts3 : SoundFracSemi r3 381 48126 1131 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 377 381 48126 1131 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 377 381 g3 g3 g3loss 18932194448642649888 1042711945627871016 33766213452803324640 2028750003791849880 g3ok g3ok g3lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1627,536⟩) 377 381 48126 1131 465201) 19 152132930484327846 := ⟨r3,401,803,t3,by decide +kernel⟩
def r4 : Suite := ⟨⟨5527,1818,80301,6940,43,1610,766,1203,1692,1185,1818,4⟩,1579,1610,1209,9,8,0,2070,527299,11346599,266654,9776651,229759,5399,⟨2018,6,922,94,21,53,11,106,23,2002300870053,625,195⟩,⟨85859,6,922,172,828,500,48,1800,200,100,2829,542⟩,5527,1818,2802,248⟩
theorem ts4 : SoundFracSemi r4 381 48126 1131 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 377 381 48126 1131 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 377 381 g3 g3 g3loss 18932194448642649888 1042711945627871016 33766213452803324640 2028750003791849880 g3ok g3ok g3lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1627,536⟩) 377 381 48126 1131 465201) 18 142524468749998190 := ⟨r4,407,844,t4,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨850,280⟩ ⟨1627,536⟩) 381 221641197216447190 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1627,536⟩) 377 381 48126 1131 465201) := schedule (strip auxSeed0 ⟨850,280⟩ ⟨1627,536⟩) 381 221641197216447190 25406966924255759 [⟨19,5003968,152132930484327846⟩,⟨18,100000000,142524468749998190⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1627,536⟩) 377 381 48126 1131 465201) (by decide +kernel) ⟨leaf0_2_0,leaf0_2_1,trivial⟩
def g4 : Grid := ⟨4750,1562,3491,⟨2427750280,13365559966838,4930732704216,170401708697782320⟩,29198837036604⟩
theorem g4ok : Ready g4 := Ready.ok _ (by decide +kernel)
def g4loss : ℤ := 168373317990291384
theorem g4lossok : GoodLoss g4 g4loss := checkLossFull_ok _ _ g4ok (by decide +kernel)
theorem e12 : Band.Earn 4750 1562 1467 80301 10082764072522610496 := approveClipFast 4750 1562 1467 80301 0 3081 3169 10082764072522610496 (by decide +kernel)
theorem e13 : Band.Earn 4750 1562 1467 6940 583253900042434632 := approveClipFast 4750 1562 1467 6940 0 3081 3169 583253900042434632 (by decide +kernel)
theorem e14 : Band.Earn 4750 1562 1018 80301 18500501164717157904 := approveClipFast 4750 1562 1018 80301 30 1734 3618 18500501164717157904 (by decide +kernel)
theorem e15 : Band.Earn 4750 1562 1018 6940 1181848918833299592 := approveClipFast 4750 1562 1018 6940 30 1734 3618 1181848918833299592 (by decide +kernel)
def r5 : Suite := ⟨⟨4750,1562,80301,6940,43,1400,681,1041,1467,1018,1562,4⟩,1369,1400,1047,8,7,0,1481,376124,7262674,170678,6388532,150135,3528,⟨2001,6,792,90,22,53,11,105,23,2002500800053,582,187⟩,⟨85106,6,792,170,858,500,48,1800,200,100,2817,538⟩,5161,1660,3010,263⟩
theorem ts5 : SoundFracSemi r5 381 48126 1131 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 377 381 48126 1131 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 377 381 g4 g4 g4loss 10082764072522610496 583253900042434632 18500501164717157904 1181848918833299592 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_3_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1627,536⟩ ⟨2397,788⟩) 377 381 48126 1131 465201) 21 146402404952132134 := ⟨r5,359,719,t5,by decide +kernel⟩
def r6 : Suite := ⟨⟨4750,1562,80301,6940,43,1400,667,993,1467,1018,1562,4⟩,1369,1400,1000,9,8,0,1471,325005,8494560,199629,7383471,173517,4077,⟨1710,6,792,81,21,59,10,104,22,2002300750059,551,170⟩,⟨72764,6,792,157,798,500,48,1800,200,100,2739,512⟩,4750,1562,2783,244⟩
theorem ts6 : SoundFracSemi r6 381 48126 1131 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 377 381 48126 1131 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 377 381 g4 g4 g4loss 10082764072522610496 583253900042434632 18500501164717157904 1181848918833299592 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_3_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1627,536⟩ ⟨2397,788⟩) 377 381 48126 1131 465201) 18 120492125355166983 := ⟨r6,407,814,t6,by decide +kernel⟩
theorem sched0_3 : Schedule (strip auxSeed0 ⟨1627,536⟩ ⟨2397,788⟩) 381 221641197216447190 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1627,536⟩ ⟨2397,788⟩) 377 381 48126 1131 465201) := schedule (strip auxSeed0 ⟨1627,536⟩ ⟨2397,788⟩) 381 221641197216447190 43331700664263094 [⟨21,13710624,146402404952132134⟩,⟨18,100000000,120492125355166983⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1627,536⟩ ⟨2397,788⟩) 377 381 48126 1131 465201) (by decide +kernel) ⟨leaf0_3_0,leaf0_3_1,trivial⟩
theorem e16 : Band.Earn 3980 1310 1239 80301 4881007894752246240 := approveClipFast 3980 1310 1239 80301 0 2610 2645 4881007894752246240 (by decide +kernel)
theorem e17 : Band.Earn 3980 1310 1239 6940 305485754085552240 := approveClipFast 3980 1310 1239 6940 0 2610 2645 305485754085552240 (by decide +kernel)
theorem e18 : Band.Earn 3980 1310 853 80301 9175487553877642056 := approveClipFast 3980 1310 853 80301 26 1452 3031 9175487553877642056 (by decide +kernel)
theorem e19 : Band.Earn 3980 1310 853 6940 620429160740542704 := approveClipFast 3980 1310 853 6940 26 1452 3031 620429160740542704 (by decide +kernel)
def r7 : Suite := ⟨⟨3980,1310,80301,6940,43,1184,593,889,1239,853,1310,4⟩,1153,1184,895,6,6,0,1045,264303,4007719,94184,3649631,85769,2015,⟨2136,6,664,97,22,56,11,109,23,2002400870056,628,201⟩,⟨90876,6,664,175,911,500,48,1800,200,100,2847,548⟩,5879,1882,3397,290⟩
theorem ts7 : SoundFracSemi r7 381 48126 1131 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 377 381 48126 1131 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 377 381 g0 g0 g0loss 4881007894752246240 305485754085552240 9175487553877642056 620429160740542704 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_4_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2397,788⟩ ⟨5676,1868⟩) 377 381 48126 1131 465201) 24 191764697610407921 := ⟨r7,295,591,t7,by decide +kernel⟩
def r8 : Suite := ⟨⟨3980,1310,80301,6940,43,1184,565,777,1239,853,1310,4⟩,1153,1184,787,9,8,0,1061,165697,5992627,140831,5273274,123926,2912,⟨1429,6,664,68,21,59,10,104,22,2002300610059,467,143⟩,⟨60776,6,664,142,797,500,48,1800,200,100,2649,482⟩,3980,1310,2777,241⟩
theorem ts8 : SoundFracSemi r8 381 48126 1131 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 377 381 48126 1131 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 377 381 g0 g0 g0loss 4881007894752246240 305485754085552240 9175487553877642056 620429160740542704 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_4_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2397,788⟩ ⟨5676,1868⟩) 377 381 48126 1131 465201) 18 100723723032825738 := ⟨r8,407,814,t8,by decide +kernel⟩
theorem sched0_4 : Schedule (strip auxSeed0 ⟨2397,788⟩ ⟨5676,1868⟩) 381 221641197216447190 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2397,788⟩ ⟨5676,1868⟩) 377 381 48126 1131 465201) := schedule (strip auxSeed0 ⟨2397,788⟩ ⟨5676,1868⟩) 381 221641197216447190 101359242936038972 [⟨24,24368365,191764697610407921⟩,⟨18,100000000,100723723032825738⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2397,788⟩ ⟨5676,1868⟩) 377 381 48126 1131 465201) (by decide +kernel) ⟨leaf0_4_0,leaf0_4_1,trivial⟩
theorem leaf0_5_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5676,1868⟩ (finish auxSeed0)) 377 381 48126 1131 465201) 24 191764697610407921 := ⟨r7,295,591,t7,by decide +kernel⟩
theorem leaf0_5_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5676,1868⟩ (finish auxSeed0)) 377 381 48126 1131 465201) 18 100723723032825738 := ⟨r8,407,814,t8,by decide +kernel⟩
theorem sched0_5 : Schedule (strip auxSeed0 ⟨5676,1868⟩ (finish auxSeed0)) 381 221641197216447190 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5676,1868⟩ (finish auxSeed0)) 377 381 48126 1131 465201) := schedule (strip auxSeed0 ⟨5676,1868⟩ (finish auxSeed0)) 381 221641197216447190 116715376347717702 [⟨24,24368365,191764697610407921⟩,⟨18,100000000,100723723032825738⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5676,1868⟩ (finish auxSeed0)) 377 381 48126 1131 465201) (by decide +kernel) ⟨leaf0_5_0,leaf0_5_1,trivial⟩
theorem f0 : windowSemantic d0 377 381 48126 1131 465201 221641197216447190 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨340,112⟩ sched0_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,280⟩ sched0_1 (WindowCoverSemantic.more ⟨850,280⟩ ⟨1627,536⟩ sched0_2 (WindowCoverSemantic.more ⟨1627,536⟩ ⟨2397,788⟩ sched0_3 (WindowCoverSemantic.more ⟨2397,788⟩ ⟨5676,1868⟩ sched0_4 (WindowCoverSemantic.last ⟨5676,1868⟩ sched0_5)))))⟩
def g5 : Grid := ⟨6274,2064,4611,⟨5594747627,40685446518390,15015323070024,684936192393575520⟩,88862208724872⟩
theorem g5ok : Ready g5 := Ready.ok _ (by decide +kernel)
def g5loss : ℤ := 676780510468170840
theorem g5lossok : GoodLoss g5 g5loss := checkLossFull_ok _ _ g5ok (by decide +kernel)
def auxSeed1 : Seed := ⟨g5,6940,1802390,1811125⟩
theorem auxSeed1s : SafePlus auxSeed1 g5loss 377 381 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 6274 2064 1899 80301 32406117285231665136 := approveClipFast 6274 2064 1899 80301 0 3953 4224 32406117285231665136 (by decide +kernel)
theorem e21 : Band.Earn 6274 2064 1899 6940 1727725836933322560 := approveClipFast 6274 2064 1899 6940 0 2731 4224 1727725836933322560 (by decide +kernel)
theorem e22 : Band.Earn 6274 2064 1345 80301 55847581950862722096 := approveClipFast 6274 2064 1345 80301 40 2291 4778 55847581950862722096 (by decide +kernel)
theorem e23 : Band.Earn 6274 2064 1345 6940 3150300253143107304 := approveClipFast 6274 2064 1345 6940 40 2291 4778 3150300253143107304 (by decide +kernel)
def r9 : Suite := ⟨⟨6274,2064,80301,6940,43,1805,857,1455,1899,1345,2064,4⟩,1774,1805,1460,8,7,0,2917,872056,12198842,286682,10587130,248806,5847,⟨2746,6,1046,118,23,62,12,123,26,2002601070062,762,243⟩,⟨116845,6,1046,205,886,500,48,1800,200,100,3027,608⟩,7217,2302,3068,272⟩
theorem ts9 : SoundFracSemi r9 381 48126 1131 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 377 381 48126 1131 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 377 381 g5 g5 g5loss 32406117285231665136 1727725836933322560 55847581950862722096 3150300253143107304 g5ok g5ok g5lossok fp e20 e21 e22 e23 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 377 381 48126 1131 400050) 15 210051433696047568 := ⟨r9,350,948,t9,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨340,112⟩) 381 235510125366028956 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 377 381 48126 1131 400050) := schedule (strip auxSeed1 empty ⟨340,112⟩) 381 235510125366028956 1480811353983559 [⟨15,100000000,210051433696047568⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 377 381 48126 1131 400050) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def g6 : Grid := ⟨5934,1952,4361,⟨4733509311,32556695229458,12014462459536,518414719563424128⟩,71105889337392⟩
theorem g6ok : Ready g6 := Ready.ok _ (by decide +kernel)
def g6loss : ℤ := 512242060162146552
theorem g6lossok : GoodLoss g6 g6loss := checkLossFull_ok _ _ g6ok (by decide +kernel)
theorem e24 : Band.Earn 5934 1952 1805 80301 25598221990551317952 := approveClipFast 5934 1952 1805 80301 0 3766 3987 25598221990551317952 (by decide +kernel)
theorem e25 : Band.Earn 5934 1952 1805 6940 1400184286756846992 := approveClipFast 5934 1952 1805 6940 0 2959 3987 1400184286756846992 (by decide +kernel)
theorem e26 : Band.Earn 5934 1952 1272 80301 44772081779351100672 := approveClipFast 5934 1952 1272 80301 38 2167 4520 44772081779351100672 (by decide +kernel)
theorem e27 : Band.Earn 5934 1952 1272 6940 2600624893635728856 := approveClipFast 5934 1952 1272 6940 38 2167 4520 2600624893635728856 (by decide +kernel)
def r10 : Suite := ⟨⟨5934,1952,80301,6940,43,1717,815,1367,1805,1272,1952,4⟩,1686,1717,1372,8,7,0,2532,756428,11012164,258794,9582322,225192,5292,⟨2574,6,989,112,23,66,11,119,26,2002501010065,722,231⟩,⟨109498,6,989,197,881,500,48,1800,200,100,2979,592⟩,6735,2156,3054,270⟩
theorem ts10 : SoundFracSemi r10 381 48126 1131 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t10 : PreparedSemantic r10 377 381 48126 1131 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r10 377 381 g6 g6 g6loss 25598221990551317952 1400184286756846992 44772081779351100672 2600624893635728856 g6ok g6ok g6lossok fp e24 e25 e26 e27 (by decide +kernel) P hm
  exact ts10.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 377 381 48126 1131 400050) 16 194903106224826650 := ⟨r10,350,902,t10,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 381 235510125366028956 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 377 381 48126 1131 400050) := schedule (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 381 235510125366028956 7611775795445480 [⟨16,100000000,194903106224826650⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 377 381 48126 1131 400050) (by decide +kernel) ⟨leaf1_1_0,trivial⟩
def g7 : Grid := ⟨5424,1784,3986,⟨3614836317,22725318826480,8385312353204,330795017377096896⟩,49631009261832⟩
theorem g7ok : Ready g7 := Ready.ok _ (by decide +kernel)
def g7loss : ℤ := 326856805634179440
theorem g7lossok : GoodLoss g7 g7loss := checkLossFull_ok _ _ g7ok (by decide +kernel)
theorem e28 : Band.Earn 5424 1784 1662 80301 17517202395589845864 := approveClipFast 5424 1784 1662 80301 0 3479 3632 17517202395589845864 (by decide +kernel)
theorem e29 : Band.Earn 5424 1784 1662 6940 962016322238990856 := approveClipFast 5424 1784 1662 6940 0 3301 3632 962016322238990856 (by decide +kernel)
theorem e30 : Band.Earn 5424 1784 1163 80301 31333049523648362952 := approveClipFast 5424 1784 1163 80301 34 1982 4131 31333049523648362952 (by decide +kernel)
theorem e31 : Band.Earn 5424 1784 1163 6940 1898294240033426376 := approveClipFast 5424 1784 1163 6940 34 1982 4131 1898294240033426376 (by decide +kernel)
def r11 : Suite := ⟨⟨5424,1784,80301,6940,43,1583,799,1233,1662,1163,1784,4⟩,1552,1583,1239,8,7,0,2107,536736,8764093,205963,7679151,180466,4241,⟨2469,6,904,102,24,64,11,117,25,2002700920064,666,213⟩,⟨105047,6,904,190,924,500,48,1800,200,100,2937,578⟩,6100,1952,3129,275⟩
theorem ts11 : SoundFracSemi r11 381 48126 1131 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t11 : PreparedSemantic r11 377 381 48126 1131 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r11 377 381 g7 g7 g7loss 17517202395589845864 962016322238990856 31333049523648362952 1898294240033426376 g7ok g7ok g7lossok fp e28 e29 e30 e31 (by decide +kernel) P hm
  exact ts11.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1524,502⟩) 377 381 48126 1131 400050) 19 184930229634254081 := ⟨r11,350,784,t11,by decide +kernel⟩
def r12 : Suite := ⟨⟨5424,1784,80301,6940,43,1583,753,1233,1662,1163,1784,4⟩,1552,1583,1238,8,7,0,1989,593494,9299434,218544,8129674,191053,4489,⟨2327,6,904,102,23,60,11,114,24,2002500920060,663,211⟩,⟨99000,6,904,186,862,500,48,1800,200,100,2913,570⟩,6047,1926,3038,267⟩
theorem ts12 : SoundFracSemi r12 381 48126 1131 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t12 : PreparedSemantic r12 377 381 48126 1131 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r12 377 381 g7 g7 g7loss 17517202395589845864 962016322238990856 31333049523648362952 1898294240033426376 g7ok g7ok g7lossok fp e28 e29 e30 e31 (by decide +kernel) P hm
  exact ts12.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1524,502⟩) 377 381 48126 1131 400050) 17 173073890346843787 := ⟨r12,350,830,t12,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨850,280⟩ ⟨1524,502⟩) 381 235510125366028956 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1524,502⟩) 377 381 48126 1131 400050) := schedule (strip auxSeed1 ⟨850,280⟩ ⟨1524,502⟩) 381 235510125366028956 21393989146384231 [⟨19,10030284,184930229634254081⟩,⟨17,100000000,173073890346843787⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1524,502⟩) 377 381 48126 1131 400050) (by decide +kernel) ⟨leaf1_2_0,leaf1_2_1,trivial⟩
def r13 : Suite := ⟨⟨4750,1562,80301,6940,43,1400,700,1050,1467,1018,1562,4⟩,1369,1400,1056,8,7,0,1453,368864,6868409,161413,6063846,142505,3348,⟨2115,6,792,90,23,55,11,108,23,2002600800055,588,187⟩,⟨89991,6,792,175,877,500,48,1800,200,100,2847,548⟩,5240,1668,3095,270⟩
theorem ts13 : SoundFracSemi r13 381 48126 1131 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t13 : PreparedSemantic r13 377 381 48126 1131 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r13 377 381 g4 g4 g4loss 10082764072522610496 583253900042434632 18500501164717157904 1181848918833299592 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts13.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_3_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1524,502⟩ ⟨2294,754⟩) 377 381 48126 1131 400050) 21 155320422037240452 := ⟨r13,350,700,t13,by decide +kernel⟩
def r14 : Suite := ⟨⟨4750,1562,80301,6940,43,1400,667,1050,1467,1018,1562,4⟩,1369,1400,1056,8,7,0,1588,403543,7207175,169374,6349685,149222,3506,⟨2016,6,792,90,22,53,11,106,23,2002500800053,586,187⟩,⟨85761,6,792,171,851,500,48,1800,200,100,2823,540⟩,5209,1664,3022,263⟩
theorem ts14 : SoundFracSemi r14 381 48126 1131 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t14 : PreparedSemantic r14 377 381 48126 1131 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r14 377 381 g4 g4 g4loss 10082764072522610496 583253900042434632 18500501164717157904 1181848918833299592 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts14.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_3_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1524,502⟩ ⟨2294,754⟩) 377 381 48126 1131 400050) 20 147800363364571516 := ⟨r14,350,733,t14,by decide +kernel⟩
theorem sched1_3 : Schedule (strip auxSeed1 ⟨1524,502⟩ ⟨2294,754⟩) 381 235510125366028956 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1524,502⟩ ⟨2294,754⟩) 377 381 48126 1131 400050) := schedule (strip auxSeed1 ⟨1524,502⟩ ⟨2294,754⟩) 381 235510125366028956 39263012228407957 [⟨21,4548449,155320422037240452⟩,⟨20,100000000,147800363364571516⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1524,502⟩ ⟨2294,754⟩) 377 381 48126 1131 400050) (by decide +kernel) ⟨leaf1_3_0,leaf1_3_1,trivial⟩
def r15 : Suite := ⟨⟨3980,1310,80301,6940,43,1184,612,898,1239,853,1310,4⟩,1153,1184,904,6,5,0,1020,257987,3739819,87888,3424585,80480,1891,⟨2289,6,664,97,23,60,11,112,24,2002600870060,634,201⟩,⟨97386,6,664,184,865,500,48,1800,200,100,2901,566⟩,5977,1896,3516,299⟩
theorem ts15 : SoundFracSemi r15 381 48126 1131 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t15 : PreparedSemantic r15 377 381 48126 1131 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r15 377 381 g0 g0 g0loss 4881007894752246240 305485754085552240 9175487553877642056 620429160740542704 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts15.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_4_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2294,754⟩ ⟨5584,1836⟩) 377 381 48126 1131 400050) 24 206269698639382816 := ⟨r15,286,572,t15,by decide +kernel⟩
def r16 : Suite := ⟨⟨3980,1310,80301,6940,43,1184,565,834,1239,853,1310,4⟩,1153,1184,841,8,7,0,1025,225427,5084420,119488,4534944,106574,2504,⟨1684,6,664,75,22,59,10,104,22,2002600660059,497,157⟩,⟨71632,6,664,155,821,500,48,1800,200,100,2727,508⟩,4302,1360,3015,260⟩
theorem ts16 : SoundFracSemi r16 381 48126 1131 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t16 : PreparedSemantic r16 377 381 48126 1131 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r16 377 381 g0 g0 g0loss 4881007894752246240 305485754085552240 9175487553877642056 620429160740542704 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts16.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_4_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2294,754⟩ ⟨5584,1836⟩) 377 381 48126 1131 400050) 21 121126048894856326 := ⟨r16,350,700,t16,by decide +kernel⟩
theorem sched1_4 : Schedule (strip auxSeed1 ⟨2294,754⟩ ⟨5584,1836⟩) 381 235510125366028956 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2294,754⟩ ⟨5584,1836⟩) 377 381 48126 1131 400050) := schedule (strip auxSeed1 ⟨2294,754⟩ ⟨5584,1836⟩) 381 235510125366028956 96510492124736918 [⟨24,12051372,206269698639382816⟩,⟨21,100000000,121126048894856326⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2294,754⟩ ⟨5584,1836⟩) 377 381 48126 1131 400050) (by decide +kernel) ⟨leaf1_4_0,leaf1_4_1,trivial⟩
theorem leaf1_5_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5584,1836⟩ (finish auxSeed1)) 377 381 48126 1131 400050) 24 206269698639382816 := ⟨r15,286,572,t15,by decide +kernel⟩
theorem leaf1_5_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5584,1836⟩ (finish auxSeed1)) 377 381 48126 1131 400050) 21 121126048894856326 := ⟨r16,350,700,t16,by decide +kernel⟩
theorem sched1_5 : Schedule (strip auxSeed1 ⟨5584,1836⟩ (finish auxSeed1)) 381 235510125366028956 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5584,1836⟩ (finish auxSeed1)) 377 381 48126 1131 400050) := schedule (strip auxSeed1 ⟨5584,1836⟩ (finish auxSeed1)) 381 235510125366028956 111139718742438836 [⟨24,12051372,206269698639382816⟩,⟨21,100000000,121126048894856326⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5584,1836⟩ (finish auxSeed1)) 377 381 48126 1131 400050) (by decide +kernel) ⟨leaf1_5_0,leaf1_5_1,trivial⟩
theorem f1 : windowSemantic d0 377 381 48126 1131 400050 235510125366028956 := ⟨auxSeed1,g5loss,g5ok,g5lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨340,112⟩ sched1_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,280⟩ sched1_1 (WindowCoverSemantic.more ⟨850,280⟩ ⟨1524,502⟩ sched1_2 (WindowCoverSemantic.more ⟨1524,502⟩ ⟨2294,754⟩ sched1_3 (WindowCoverSemantic.more ⟨2294,754⟩ ⟨5584,1836⟩ sched1_4 (WindowCoverSemantic.last ⟨5584,1836⟩ sched1_5)))))⟩
def g8 : Grid := ⟨5980,1968,4395,⟨4848214325,33606075295900,12406321431240,539202502263180576⟩,73395174840840⟩
theorem g8ok : Ready g8 := Ready.ok _ (by decide +kernel)
def g8loss : ℤ := 532776487079829312
theorem g8lossok : GoodLoss g8 g8loss := checkLossFull_ok _ _ g8ok (by decide +kernel)
def auxSeed2 : Seed := ⟨g8,6000,1661465,1669224⟩
theorem auxSeed2s : SafePlus auxSeed2 g8loss 377 381 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e32 : Band.Earn 5980 1968 1785 80301 27946909495638458064 := approveClipFast 5980 1968 1785 80301 0 3692 4051 27946909495638458064 (by decide +kernel)
theorem e33 : Band.Earn 5980 1968 1785 6000 1166600615814306288 := approveClipFast 5980 1968 1785 6000 0 1989 4051 1166600615814306288 (by decide +kernel)
theorem e34 : Band.Earn 5980 1968 1282 80301 46202081577136477632 := approveClipFast 5980 1968 1282 80301 38 2183 4554 46202081577136477632 (by decide +kernel)
theorem e35 : Band.Earn 5980 1968 1282 6000 2144446494467973480 := approveClipFast 5980 1968 1282 6000 38 1951 4554 2144446494467973480 (by decide +kernel)
def r17 : Suite := ⟨⟨5980,1968,80301,6000,43,1695,804,1389,1785,1282,1968,4⟩,1664,1695,1393,7,6,0,2265,814458,9251531,217418,8169839,191997,4512,⟨3138,6,997,127,24,70,12,131,28,2002701160070,827,261⟩,⟨133497,6,997,220,935,500,48,1800,200,100,3117,638⟩,8198,2588,3123,275⟩
theorem ts17 : SoundFracSemi r17 381 48126 1131 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t17 : PreparedSemantic r17 377 381 48126 1131 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r17 377 381 g8 g8 g8loss 27946909495638458064 1166600615814306288 46202081577136477632 2144446494467973480 g8ok g8ok g8lossok fp e32 e33 e34 e35 (by decide +kernel) P hm
  exact ts17.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 377 381 48126 1131 349758) 13 232422839723458670 := ⟨r17,306,891,t17,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨340,112⟩) 381 265061690114278149 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 377 381 48126 1131 349758) := schedule (strip auxSeed2 empty ⟨340,112⟩) 381 265061690114278149 2105910494940616 [⟨13,100000000,232422839723458670⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 377 381 48126 1131 349758) (by decide +kernel) ⟨leaf2_0_0,trivial⟩
def g9 : Grid := ⟨5640,1856,4145,⟨4067512233,26591280528904,9816102926432,402414293515731264⟩,58072942771716⟩
theorem g9ok : Ready g9 := Ready.ok _ (by decide +kernel)
def g9loss : ℤ := 397618393762729104
theorem g9lossok : GoodLoss g9 g9loss := checkLossFull_ok _ _ g9ok (by decide +kernel)
theorem e36 : Band.Earn 5640 1856 1694 80301 21772538475604673040 := approveClipFast 5640 1856 1694 80301 0 3514 3811 21772538475604673040 (by decide +kernel)
theorem e37 : Band.Earn 5640 1856 1694 6000 969210001050109128 := approveClipFast 5640 1856 1694 6000 0 2217 3811 969210001050109128 (by decide +kernel)
theorem e38 : Band.Earn 5640 1856 1209 80301 36625667580194531616 := approveClipFast 5640 1856 1209 80301 36 2059 4296 36625667580194531616 (by decide +kernel)
theorem e39 : Band.Earn 5640 1856 1209 6000 1739163541287386160 := approveClipFast 5640 1856 1209 6000 36 2059 4296 1739163541287386160 (by decide +kernel)
def r18 : Suite := ⟨⟨5640,1856,80301,6000,43,1610,782,1304,1694,1209,1856,4⟩,1579,1610,1309,7,6,0,2286,682446,8136225,191207,7211774,169482,3982,⟨2993,6,940,119,25,67,12,129,27,2002701090067,780,245⟩,⟨127336,6,940,213,942,500,48,1800,200,100,3075,624⟩,7589,2384,3141,276⟩
theorem ts18 : SoundFracSemi r18 381 48126 1131 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t18 : PreparedSemantic r18 377 381 48126 1131 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r18 377 381 g9 g9 g9loss 21772538475604673040 969210001050109128 36625667580194531616 1739163541287386160 g9ok g9ok g9lossok fp e36 e37 e38 e39 (by decide +kernel) P hm
  exact ts18.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 377 381 48126 1131 349758) 15 217460682763435497 := ⟨r18,306,828,t18,by decide +kernel⟩
def r19 : Suite := ⟨⟨5640,1856,80301,6000,43,1610,764,1304,1694,1209,1856,4⟩,1579,1610,1309,7,6,0,2364,705934,8319963,195525,7368539,173166,4069,⟨2927,6,940,119,24,65,12,127,27,2002701090065,778,245⟩,⟨124524,6,940,211,925,500,48,1800,200,100,3063,620⟩,7559,2382,3106,273⟩
theorem ts19 : SoundFracSemi r19 381 48126 1131 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t19 : PreparedSemantic r19 377 381 48126 1131 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r19 377 381 g9 g9 g9loss 21772538475604673040 969210001050109128 36625667580194531616 1739163541287386160 g9ok g9ok g9lossok fp e36 e37 e38 e39 (by decide +kernel) P hm
  exact ts19.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 377 381 48126 1131 349758) 14 212443949246765964 := ⟨r19,306,846,t19,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 381 265061690114278149 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 377 381 48126 1131 349758) := schedule (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 381 265061690114278149 8692443556952174 [⟨15,6257659,217460682763435497⟩,⟨14,100000000,212443949246765964⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 377 381 48126 1131 349758) (by decide +kernel) ⟨leaf2_1_0,leaf2_1_1,trivial⟩
def g10 : Grid := ⟨5130,1688,3770,⟨3061025175,18201592564350,6718384530780,250565041309064352⟩,39748204282320⟩
theorem g10ok : Ready g10 := Ready.ok _ (by decide +kernel)
def g10loss : ℤ := 247578977574202440
theorem g10lossok : GoodLoss g10 g10loss := checkLossFull_ok _ _ g10ok (by decide +kernel)
theorem e40 : Band.Earn 5130 1688 1555 80301 14551676404407446904 := approveClipFast 5130 1688 1555 80301 0 3239 3452 14551676404407446904 (by decide +kernel)
theorem e41 : Band.Earn 5130 1688 1555 6000 683888902008180264 := approveClipFast 5130 1688 1555 6000 0 2559 3452 683888902008180264 (by decide +kernel)
theorem e42 : Band.Earn 5130 1688 1100 80301 25130413934366402160 := approveClipFast 5130 1688 1100 80301 33 1874 3907 25130413934366402160 (by decide +kernel)
theorem e43 : Band.Earn 5130 1688 1100 6000 1256710697683358832 := approveClipFast 5130 1688 1100 6000 33 1874 3907 1256710697683358832 (by decide +kernel)
def r20 : Suite := ⟨⟨5130,1688,80301,6000,43,1479,735,1173,1555,1100,1688,4⟩,1448,1479,1178,7,6,0,1729,515334,6674917,156865,5952945,139899,3287,⟨2745,6,855,109,25,62,12,123,26,2002701000062,720,225⟩,⟨116779,6,855,202,937,500,48,1800,200,100,3009,602⟩,6854,2142,3154,275⟩
theorem ts20 : SoundFracSemi r20 381 48126 1131 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t20 : PreparedSemantic r20 377 381 48126 1131 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r20 377 381 g10 g10 g10loss 14551676404407446904 683888902008180264 25130413934366402160 1256710697683358832 g10ok g10ok g10lossok fp e40 e41 e42 e43 (by decide +kernel) P hm
  exact ts20.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,280⟩ ⟨1230,406⟩) 377 381 48126 1131 349758) 17 197118471516731525 := ⟨r20,306,744,t20,by decide +kernel⟩
def r21 : Suite := ⟨⟨5130,1688,80301,6000,43,1479,703,1173,1555,1100,1688,4⟩,1448,1479,1178,7,6,0,1854,552898,6974463,163905,6208962,145915,3429,⟨2627,6,855,109,24,59,12,119,26,2002600990059,713,225⟩,⟨111763,6,855,198,909,500,48,1800,200,100,2985,594⟩,6763,2136,3085,269⟩
theorem ts21 : SoundFracSemi r21 381 48126 1131 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t21 : PreparedSemantic r21 377 381 48126 1131 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r21 377 381 g10 g10 g10loss 14551676404407446904 683888902008180264 25130413934366402160 1256710697683358832 g10ok g10ok g10lossok fp e40 e41 e42 e43 (by decide +kernel) P hm
  exact ts21.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,280⟩ ⟨1230,406⟩) 377 381 48126 1131 349758) 16 187865909471825547 := ⟨r21,306,776,t21,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨850,280⟩ ⟨1230,406⟩) 381 265061690114278149 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,280⟩ ⟨1230,406⟩) 377 381 48126 1131 349758) := schedule (strip auxSeed2 ⟨850,280⟩ ⟨1230,406⟩) 381 265061690114278149 16277007946215114 [⟨17,5560970,197118471516731525⟩,⟨16,100000000,187865909471825547⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,280⟩ ⟨1230,406⟩) 377 381 48126 1131 349758) (by decide +kernel) ⟨leaf2_2_0,leaf2_2_1,trivial⟩
theorem e44 : Band.Earn 4750 1562 1448 80301 10518925424784545160 := approveClipFast 4750 1562 1448 80301 0 3024 3188 10518925424784545160 (by decide +kernel)
theorem e45 : Band.Earn 4750 1562 1448 6000 496997278979954400 := approveClipFast 4750 1562 1448 6000 0 2813 3188 496997278979954400 (by decide +kernel)
theorem e46 : Band.Earn 4750 1562 1018 6000 959939006057699112 := approveClipFast 4750 1562 1018 6000 30 1734 3618 959939006057699112 (by decide +kernel)
def r22 : Suite := ⟨⟨4750,1562,80301,6000,43,1378,761,1072,1448,1018,1562,4⟩,1347,1378,1079,7,6,0,1516,334742,5103438,119934,4599750,108097,2540,⟨2847,6,792,101,28,64,12,127,26,2003100910064,670,211⟩,⟨121114,6,792,202,1056,500,48,1800,200,100,3009,602⟩,6311,1988,3339,289⟩
theorem ts22 : SoundFracSemi r22 381 48126 1131 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t22 : PreparedSemantic r22 377 381 48126 1131 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r22 377 381 g4 g4 g4loss 10518925424784545160 496997278979954400 18500501164717157904 959939006057699112 g4ok g4ok g4lossok fp e44 e45 e14 e46 (by decide +kernel) P hm
  exact ts22.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_3_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1230,406⟩ ⟨2000,658⟩) 377 381 48126 1131 349758) 20 202939629731412134 := ⟨r22,306,617,t22,by decide +kernel⟩
def r23 : Suite := ⟨⟨4750,1562,80301,6000,43,1378,656,1072,1448,1018,1562,4⟩,1347,1378,1077,7,6,0,1502,447396,6017769,141422,5382440,126491,2972,⟨2414,6,792,101,24,62,11,116,25,2002600920062,665,209⟩,⟨102712,6,792,189,888,500,48,1800,200,100,2931,576⟩,6200,1950,3075,267⟩
theorem ts23 : SoundFracSemi r23 381 48126 1131 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t23 : PreparedSemantic r23 377 381 48126 1131 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r23 377 381 g4 g4 g4loss 10518925424784545160 496997278979954400 18500501164717157904 959939006057699112 g4ok g4ok g4lossok fp e44 e45 e14 e46 (by decide +kernel) P hm
  exact ts23.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_3_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1230,406⟩ ⟨2000,658⟩) 377 381 48126 1131 349758) 17 170599120265495200 := ⟨r23,306,722,t23,by decide +kernel⟩
theorem sched2_3 : Schedule (strip auxSeed2 ⟨1230,406⟩ ⟨2000,658⟩) 381 265061690114278149 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1230,406⟩ ⟨2000,658⟩) 377 381 48126 1131 349758) := schedule (strip auxSeed2 ⟨1230,406⟩ ⟨2000,658⟩) 381 265061690114278149 33041437151854724 [⟨20,14370591,202939629731412134⟩,⟨17,100000000,170599120265495200⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1230,406⟩ ⟨2000,658⟩) 377 381 48126 1131 349758) (by decide +kernel) ⟨leaf2_3_0,leaf2_3_1,trivial⟩
theorem e47 : Band.Earn 3980 1310 1226 80301 5059173777244454664 := approveClipFast 3980 1310 1226 80301 0 2571 2658 5059173777244454664 (by decide +kernel)
theorem e48 : Band.Earn 3980 1310 1226 6000 255923740445864040 := approveClipFast 3980 1310 1226 6000 0 2571 2658 255923740445864040 (by decide +kernel)
theorem e49 : Band.Earn 3980 1310 853 6000 510810223027740624 := approveClipFast 3980 1310 853 6000 26 1452 3031 510810223027740624 (by decide +kernel)
def r24 : Suite := ⟨⟨3980,1310,80301,6000,43,1168,636,902,1226,853,1310,4⟩,1137,1168,909,6,5,0,1096,241076,3147527,73969,2922444,68679,1614,⟨2720,6,664,97,28,61,12,122,26,2003100880061,647,203⟩,⟨115712,6,664,198,1012,500,48,1800,200,100,2985,594⟩,6212,1950,3564,303⟩
theorem ts24 : SoundFracSemi r24 381 48126 1131 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t24 : PreparedSemantic r24 377 381 48126 1131 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r24 377 381 g0 g0 g0loss 5059173777244454664 255923740445864040 9175487553877642056 510810223027740624 g0ok g0ok g0lossok fp e47 e48 e18 e49 (by decide +kernel) P hm
  exact ts24.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_4_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2000,658⟩ ⟨5322,1752⟩) 377 381 48126 1131 349758) 22 214398839645623102 := ⟨r24,266,532,t24,by decide +kernel⟩
def r25 : Suite := ⟨⟨3980,1310,80301,6000,43,1168,556,862,1226,853,1310,4⟩,1137,1168,868,7,6,0,1047,264914,4271070,100373,3867198,90882,2135,⟨2004,6,664,85,23,53,11,106,23,2002600760053,562,177⟩,⟨85273,6,664,170,864,500,48,1800,200,100,2817,538⟩,5074,1598,3059,263⟩
theorem ts25 : SoundFracSemi r25 381 48126 1131 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t25 : PreparedSemantic r25 377 381 48126 1131 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r25 377 381 g0 g0 g0loss 5059173777244454664 255923740445864040 9175487553877642056 510810223027740624 g0ok g0ok g0lossok fp e47 e48 e18 e49 (by decide +kernel) P hm
  exact ts25.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_4_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2000,658⟩ ⟨5322,1752⟩) 377 381 48126 1131 349758) 20 138310101821051240 := ⟨r25,306,612,t25,by decide +kernel⟩
theorem sched2_4 : Schedule (strip auxSeed2 ⟨2000,658⟩ ⟨5322,1752⟩) 381 265061690114278149 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2000,658⟩ ⟨5322,1752⟩) 377 381 48126 1131 349758) := schedule (strip auxSeed2 ⟨2000,658⟩ ⟨5322,1752⟩) 381 265061690114278149 107381420490665961 [⟨22,8715808,214398839645623102⟩,⟨20,100000000,138310101821051240⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2000,658⟩ ⟨5322,1752⟩) 377 381 48126 1131 349758) (by decide +kernel) ⟨leaf2_4_0,leaf2_4_1,trivial⟩
theorem leaf2_5_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5322,1752⟩ (finish auxSeed2)) 377 381 48126 1131 349758) 22 214398839645623102 := ⟨r24,266,532,t24,by decide +kernel⟩
theorem leaf2_5_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5322,1752⟩ (finish auxSeed2)) 377 381 48126 1131 349758) 20 138310101821051240 := ⟨r25,306,612,t25,by decide +kernel⟩
theorem sched2_5 : Schedule (strip auxSeed2 ⟨5322,1752⟩ (finish auxSeed2)) 381 265061690114278149 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5322,1752⟩ (finish auxSeed2)) 377 381 48126 1131 349758) := schedule (strip auxSeed2 ⟨5322,1752⟩ (finish auxSeed2)) 381 265061690114278149 123669335354671159 [⟨22,8715808,214398839645623102⟩,⟨20,100000000,138310101821051240⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5322,1752⟩ (finish auxSeed2)) 377 381 48126 1131 349758) (by decide +kernel) ⟨leaf2_5_0,leaf2_5_1,trivial⟩
theorem f2 : windowSemantic d0 377 381 48126 1131 349758 265061690114278149 := ⟨auxSeed2,g8loss,g8ok,g8lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨340,112⟩ sched2_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,280⟩ sched2_1 (WindowCoverSemantic.more ⟨850,280⟩ ⟨1230,406⟩ sched2_2 (WindowCoverSemantic.more ⟨1230,406⟩ ⟨2000,658⟩ sched2_3 (WindowCoverSemantic.more ⟨2000,658⟩ ⟨5322,1752⟩ sched2_4 (WindowCoverSemantic.last ⟨5322,1752⟩ sched2_5)))))⟩
def stops : List Stop := [⟨465201,44164434186604521,221641197216447190⟩,⟨400050,30295506037022755,235510125366028956⟩,⟨349758,743941288773562,265061690114278149⟩]
theorem gate : doorsSemantic d0 377 381 48126 1131 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨443718113441788815001,338758111382386501,1001119,[]⟩
theorem fit : fitAllPlus d0 g0loss 377 381 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 381 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[11630],[40618,40281],[46090,45828,31247]],[(0,349758),(349758,47749),(397507,2543),(400050,45206),(445256,2543),(447799,17402),(465201,27804),(493005,2543),(495548,17402),(512950,27804),(540754,2543),(543297,17402),(560699,27804),(588503,2543),(591046,17402),(608448,27804),(636252,2543),(638795,17402),(656197,27804),(684001,2543),(686544,17402),(703946,27804),(731750,2543),(734293,17402),(751695,27804),(779499,2543),(782042,17402),(799444,27804),(827248,2543),(829791,17402),(847193,27804),(874997,2543),(877540,17402),(894942,27804),(922746,2543),(925289,17402),(942691,27804),(970495,2543),(973038,17402),(990440,27804),(1018244,2543),(1020787,17402),(1038189,27804),(1065993,2543),(1068536,17402),(1085938,27804),(1113742,2543),(1116285,17402),(1133687,27804),(1161491,2543),(1164034,17402),(1181436,27804),(1209240,2543),(1211783,17402),(1229185,27804),(1256989,2543),(1259532,17402),(1276934,27804),(1304738,2543),(1307281,17402),(1324683,27804),(1352487,2543),(1355030,17402),(1372432,27804),(1400236,2543),(1402779,17402),(1420181,27804),(1447985,2543),(1450528,17402),(1467930,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 377 381 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 377 381 48126 1131 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan377to381
