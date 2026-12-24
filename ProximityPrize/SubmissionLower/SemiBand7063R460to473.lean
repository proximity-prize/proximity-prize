import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan460to473
theorem fp : FracPrice 460 48209 1380 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,101200,589042,589042⟩
def g1 : Grid := ⟨5320,1750,3910,⟨3411753696,21037669953720,7763334285000,300351160667681760⟩,45955736173368⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 296774091345382176
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,5700,1652778,1676329⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 460 473 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 5320 1750 1460 101200 27129710778060677256 := approveClipFast 5320 1750 1460 101200 0 2901 3732 27129710778060677256 (by decide +kernel)
theorem e1 : Band.Earn 5320 1750 1460 5700 922126170884869512 := approveClipFast 5320 1750 1460 5700 0 2131 3732 922126170884869512 (by decide +kernel)
theorem e2 : Band.Earn 5320 1750 974 101200 40736969158782845952 := approveClipFast 5320 1750 974 101200 100 1443 4218 40736969158782845952 (by decide +kernel)
theorem e3 : Band.Earn 5320 1750 974 5700 1524753654713597952 := approveClipFast 5320 1750 974 5700 100 1443 4218 1524753654713597952 (by decide +kernel)
def r0 : Suite := ⟨⟨5320,1750,101200,5700,35,1381,652,1012,1460,974,1750,4⟩,1355,1381,1019,10,9,0,2453,365656,9363126,268022,8225842,235467,6740,⟨2181,6,887,83,26,57,11,111,23,2002700810057,594,183⟩,⟨76185,6,887,160,841,312,32,855,108,54,1812,426⟩,5320,1750,2438,218⟩
theorem ts0 : SoundFracSemi r0 473 48209 1380 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 460 473 48209 1380 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 460 473 g1 g1 g1loss 27129710778060677256 922126170884869512 40736969158782845952 1524753654713597952 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨660,216⟩) 460 473 48209 1380 525030) 13 123931324228362994 := ⟨r0,369,738,t0,by decide +kernel⟩
def r1 : Suite := ⟨⟨5320,1750,101200,5700,35,1381,652,1011,1460,974,1750,4⟩,1355,1381,1018,10,9,0,2444,364283,9390391,268803,8248114,236105,6758,⟨2175,6,887,83,26,57,11,111,23,2002700810057,594,183⟩,⟨75964,6,887,160,830,312,32,855,108,54,1812,426⟩,5320,1750,2434,218⟩
theorem ts1 : SoundFracSemi r1 473 48209 1380 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 460 473 48209 1380 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 460 473 g1 g1 g1loss 27129710778060677256 922126170884869512 40736969158782845952 1524753654713597952 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨660,216⟩) 460 473 48209 1380 525030) 12 123600684933069930 := ⟨r1,370,740,t1,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨660,216⟩) 473 214419708408167025 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨660,216⟩) 460 473 48209 1380 525030) := schedule (strip auxSeed0 empty ⟨660,216⟩) 473 214419708408167025 6900942004346098 [⟨13,7154193,123931324228362994⟩,⟨12,100000000,123600684933069930⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨660,216⟩) 460 473 48209 1380 525030) (by decide +kernel) ⟨leaf0_0_0,leaf0_0_1,trivial⟩
def g2 : Grid := ⟨4660,1534,3425,⟨2296774656,12406614097920,4580941248000,155134931498121216⟩,27097910113380⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 153283914130439280
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e4 : Band.Earn 4660 1534 1298 101200 15594141592098053064 := approveClipFast 4660 1534 1298 101200 0 2598 3250 15594141592098053064 (by decide +kernel)
theorem e5 : Band.Earn 4660 1534 1298 5700 539882042958126792 := approveClipFast 4660 1534 1298 5700 0 2575 3250 539882042958126792 (by decide +kernel)
theorem e6 : Band.Earn 4660 1534 853 101200 24084688294012685256 := approveClipFast 4660 1534 853 101200 88 1263 3695 24084688294012685256 (by decide +kernel)
theorem e7 : Band.Earn 4660 1534 853 5700 959032568427197256 := approveClipFast 4660 1534 853 5700 88 1263 3695 959032568427197256 (by decide +kernel)
def r2 : Suite := ⟨⟨4660,1534,101200,5700,35,1228,581,893,1298,853,1534,4⟩,1202,1228,900,9,8,0,1884,279794,6612065,189272,5895322,168755,4830,⟨2079,6,777,80,26,55,11,107,23,2003000710055,530,169⟩,⟨72601,6,777,156,828,312,32,855,108,54,1788,418⟩,4660,1534,2542,225⟩
theorem ts2 : SoundFracSemi r2 473 48209 1380 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 460 473 48209 1380 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 460 473 g2 g2 g2loss 15594141592098053064 539882042958126792 24084688294012685256 959032568427197256 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨660,216⟩ ⟨1320,434⟩) 460 473 48209 1380 525030) 15 116826404412939887 := ⟨r2,335,670,t2,by decide +kernel⟩
def r3 : Suite := ⟨⟨4660,1534,101200,5700,35,1228,581,858,1298,853,1534,4⟩,1202,1228,866,10,9,0,1823,238778,7358452,210638,6509345,186332,5333,⟨1868,6,777,73,26,59,10,104,22,2002600720059,533,164⟩,⟨65237,6,777,147,839,312,32,855,108,54,1734,400⟩,4660,1534,2409,214⟩
theorem ts3 : SoundFracSemi r3 473 48209 1380 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 460 473 48209 1380 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 460 473 g2 g2 g2loss 15594141592098053064 539882042958126792 24084688294012685256 959032568427197256 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨660,216⟩ ⟨1320,434⟩) 460 473 48209 1380 525030) 12 106026798206317088 := ⟨r3,370,740,t3,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨660,216⟩ ⟨1320,434⟩) 473 214419708408167025 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨660,216⟩ ⟨1320,434⟩) 460 473 48209 1380 525030) := schedule (strip auxSeed0 ⟨660,216⟩ ⟨1320,434⟩) 473 214419708408167025 26917071005343239 [⟨15,18934261,116826404412939887⟩,⟨12,100000000,106026798206317088⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨660,216⟩ ⟨1320,434⟩) 460 473 48209 1380 525030) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
theorem e8 : Band.Earn 4000 1316 1128 101200 8268900233848281288 := approveClipFast 4000 1316 1128 101200 0 2272 2776 8268900233848281288 (by decide +kernel)
theorem e9 : Band.Earn 4000 1316 1128 5700 310136417309241288 := approveClipFast 4000 1316 1128 5700 0 2272 2776 310136417309241288 (by decide +kernel)
theorem e10 : Band.Earn 4000 1316 732 101200 13102346702003256432 := approveClipFast 4000 1316 732 101200 76 1084 3172 13102346702003256432 (by decide +kernel)
theorem e11 : Band.Earn 4000 1316 732 5700 552811718037456432 := approveClipFast 4000 1316 732 5700 76 1084 3172 552811718037456432 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1316,101200,5700,35,1068,570,819,1128,732,1316,4⟩,1042,1068,826,6,6,0,1388,204979,3148715,90133,2936511,84058,2406,⟨2758,6,667,97,28,62,12,124,26,2003200870062,646,203⟩,⟨96323,6,667,179,999,314,34,903,115,57,1974,471⟩,6230,1958,3162,272⟩
theorem ts4 : SoundFracSemi r4 473 48209 1380 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 460 473 48209 1380 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 460 473 g0 g0 g0loss 8268900233848281288 310136417309241288 13102346702003256432 552811718037456432 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1320,434⟩ (finish auxSeed0)) 460 473 48209 1380 525030) 20 204585929988189271 := ⟨r4,249,498,t4,by decide +kernel⟩
def r5 : Suite := ⟨⟨4000,1316,101200,5700,35,1068,506,733,1128,732,1316,4⟩,1042,1068,741,9,8,0,1287,167335,4947381,141620,4453630,127486,3649,⟨1755,6,667,69,26,59,10,104,22,2002900610059,467,147⟩,⟨61304,6,667,143,776,312,32,855,108,54,1710,392⟩,4029,1316,2522,221⟩
theorem ts5 : SoundFracSemi r5 473 48209 1380 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 460 473 48209 1380 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 460 473 g0 g0 g0loss 8268900233848281288 310136417309241288 13102346702003256432 552811718037456432 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1320,434⟩ (finish auxSeed0)) 460 473 48209 1380 525030) 15 98793641068857745 := ⟨r5,335,670,t5,by decide +kernel⟩
def r6 : Suite := ⟨⟨4000,1316,101200,5700,35,1068,506,703,1128,732,1316,4⟩,1042,1068,713,10,9,0,1334,139378,5425922,155318,4851103,138864,3975,⟨1601,6,667,63,26,59,10,104,22,2002600610059,467,142⟩,⟨55897,6,667,136,779,312,32,855,108,54,1668,378⟩,4000,1316,2408,211⟩
theorem ts6 : SoundFracSemi r6 473 48209 1380 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 460 473 48209 1380 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 460 473 g0 g0 g0loss 8268900233848281288 310136417309241288 13102346702003256432 552811718037456432 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1320,434⟩ (finish auxSeed0)) 460 473 48209 1380 525030) 13 90898288532253620 := ⟨r6,365,730,t6,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨1320,434⟩ (finish auxSeed0)) 473 214419708408167025 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1320,434⟩ (finish auxSeed0)) 460 473 48209 1380 525030) := schedule (strip auxSeed0 ⟨1320,434⟩ (finish auxSeed0)) 473 214419708408167025 114464430697966832 [⟨20,24169816,204585929988189271⟩,⟨15,34237382,98793641068857745⟩,⟨13,100000000,90898288532253620⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1320,434⟩ (finish auxSeed0)) 460 473 48209 1380 525030) (by decide +kernel) ⟨leaf0_2_0,leaf0_2_1,leaf0_2_2,trivial⟩
theorem f0 : windowSemantic d0 460 473 48209 1380 525030 214419708408167025 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨660,216⟩ sched0_0 (WindowCoverSemantic.more ⟨660,216⟩ ⟨1320,434⟩ sched0_1 (WindowCoverSemantic.last ⟨1320,434⟩ sched0_2))⟩
def g3 : Grid := ⟨5560,1830,4087,⟨3898254176,25123860100920,9275770812600,374798568906130464⟩,54890695398936⟩
theorem g3ok : Ready g3 := Ready.ok _ (by decide +kernel)
def g3loss : ℤ := 370330247266271400
theorem g3lossok : GoodLoss g3 g3loss := checkLossFull_ok _ _ g3ok (by decide +kernel)
def auxSeed1 : Seed := ⟨g3,6120,1747314,1772392⟩
theorem auxSeed1s : SafePlus auxSeed1 g3loss 460 473 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e12 : Band.Earn 5560 1830 1534 101200 32036873062742078328 := approveClipFast 5560 1830 1534 101200 0 3056 3892 32036873062742078328 (by decide +kernel)
theorem e13 : Band.Earn 5560 1830 1534 6120 1183666421868696432 := approveClipFast 5560 1830 1534 6120 0 2391 3892 1183666421868696432 (by decide +kernel)
theorem e14 : Band.Earn 5560 1830 1018 101200 48598537142247246144 := approveClipFast 5560 1830 1018 101200 105 1508 4408 48598537142247246144 (by decide +kernel)
theorem e15 : Band.Earn 5560 1830 1018 6120 1982719886469257664 := approveClipFast 5560 1830 1018 6120 105 1508 4408 1982719886469257664 (by decide +kernel)
def r7 : Suite := ⟨⟨5560,1830,101200,6120,35,1451,685,1164,1534,1018,1830,4⟩,1425,1451,1169,8,7,0,2782,559144,7894039,225969,7068448,202336,5791,⟨2956,6,927,105,28,66,12,128,27,2003100950066,695,219⟩,⟨103260,6,927,190,880,319,35,935,120,58,2072,498⟩,6579,2074,2876,255⟩
theorem ts7 : SoundFracSemi r7 473 48209 1380 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 460 473 48209 1380 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 460 473 g3 g3 g3loss 32036873062742078328 1183666421868696432 48598537142247246144 1982719886469257664 g3ok g3ok g3lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨780,258⟩) 460 473 48209 1380 407253) 14 196332344403729995 := ⟨r7,287,766,t7,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨780,258⟩) 473 237585088930146106 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨780,258⟩) 460 473 48209 1380 407253) := schedule (strip auxSeed1 empty ⟨780,258⟩) 473 237585088930146106 8341151559858711 [⟨14,100000000,196332344403729995⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨780,258⟩) 460 473 48209 1380 407253) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def g4 : Grid := ⟨4780,1572,3513,⟨2474379155,13708458153598,5057602517586,175872166284372288⟩,29946100573584⟩
theorem g4ok : Ready g4 := Ready.ok _ (by decide +kernel)
def g4loss : ℤ := 173778463256375616
theorem g4lossok : GoodLoss g4 g4loss := checkLossFull_ok _ _ g4ok (by decide +kernel)
theorem e16 : Band.Earn 4780 1572 1340 101200 16979410445849208936 := approveClipFast 4780 1572 1340 101200 0 2692 3325 16979410445849208936 (by decide +kernel)
theorem e17 : Band.Earn 4780 1572 1340 6120 646576920325083816 := approveClipFast 4780 1572 1340 6120 0 2692 3325 646576920325083816 (by decide +kernel)
theorem e18 : Band.Earn 4780 1572 875 101200 26602534517925186072 := approveClipFast 4780 1572 875 101200 90 1297 3790 26602534517925186072 (by decide +kernel)
theorem e19 : Band.Earn 4780 1572 875 6120 1160032253079692952 := approveClipFast 4780 1572 875 6120 90 1297 3790 1160032253079692952 (by decide +kernel)
def r8 : Suite := ⟨⟨4780,1572,101200,6120,35,1268,666,981,1340,875,1572,4⟩,1242,1268,987,8,7,0,1819,310280,5355488,153302,4854514,138962,3977,⟨2765,6,797,91,31,62,12,124,26,3003400820062,613,193⟩,⟨96574,6,797,180,956,315,34,905,116,57,1982,474⟩,5666,1784,3001,263⟩
theorem ts8 : SoundFracSemi r8 473 48209 1380 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 460 473 48209 1380 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 460 473 g4 g4 g4loss 16979410445849208936 646576920325083816 26602534517925186072 1160032253079692952 g4ok g4ok g4lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨780,258⟩ ⟨1560,514⟩) 460 473 48209 1380 407253) 19 182497649280375146 := ⟨r8,287,602,t8,by decide +kernel⟩
def r9 : Suite := ⟨⟨4780,1572,101200,6120,35,1268,600,981,1340,875,1572,4⟩,1242,1268,986,8,7,0,1872,375086,5969126,170868,5386727,154197,4413,⟨2481,6,797,91,27,64,11,117,25,2003100810064,600,191⟩,⟨86646,6,797,172,852,299,33,859,109,55,1888,451⟩,5497,1750,2843,250⟩
theorem ts9 : SoundFracSemi r9 473 48209 1380 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 460 473 48209 1380 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 460 473 g4 g4 g4loss 16979410445849208936 646576920325083816 26602534517925186072 1160032253079692952 g4ok g4ok g4lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨780,258⟩ ⟨1560,514⟩) 460 473 48209 1380 407253) 17 161347603035997051 := ⟨r9,287,668,t9,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨780,258⟩ ⟨1560,514⟩) 473 237585088930146106 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨780,258⟩ ⟨1560,514⟩) 460 473 48209 1380 407253) := schedule (strip auxSeed1 ⟨780,258⟩ ⟨1560,514⟩) 473 237585088930146106 21153527017012729 [⟨19,10030284,182497649280375146⟩,⟨17,100000000,161347603035997051⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨780,258⟩ ⟨1560,514⟩) 460 473 48209 1380 407253) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
theorem e20 : Band.Earn 4000 1316 1134 101200 8173517478965618616 := approveClipFast 4000 1316 1134 101200 0 2290 2770 8173517478965618616 (by decide +kernel)
theorem e21 : Band.Earn 4000 1316 1134 6120 340656124542968376 := approveClipFast 4000 1316 1134 6120 0 2290 2770 340656124542968376 (by decide +kernel)
theorem e22 : Band.Earn 4000 1316 732 6120 608003390218248432 := approveClipFast 4000 1316 732 6120 76 1084 3172 608003390218248432 (by decide +kernel)
def r10 : Suite := ⟨⟨4000,1316,101200,6120,35,1076,579,828,1134,732,1316,4⟩,1050,1076,835,6,6,0,1404,207229,3152009,90227,2940735,84179,2409,⟨2755,6,667,97,28,62,12,124,26,2003200870062,646,203⟩,⟨96222,6,667,179,991,313,34,902,115,57,1973,471⟩,6233,1960,3275,282⟩
theorem ts10 : SoundFracSemi r10 473 48209 1380 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t10 : PreparedSemantic r10 460 473 48209 1380 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r10 460 473 g0 g0 g0loss 8173517478965618616 340656124542968376 13102346702003256432 608003390218248432 g0ok g0ok g0lossok fp e20 e21 e10 e22 (by decide +kernel) P hm
  exact ts10.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1560,514⟩ (finish auxSeed1)) 460 473 48209 1380 407253) 22 219582243013138060 := ⟨r10,248,497,t10,by decide +kernel⟩
def r11 : Suite := ⟨⟨4000,1316,101200,6120,35,1076,510,789,1134,732,1316,4⟩,1050,1076,795,8,7,0,1301,221177,4244624,121503,3873111,110869,3173,⟨2046,6,667,76,27,54,11,106,23,2003100670054,508,161⟩,⟨71454,6,667,155,811,312,32,855,108,54,1782,416⟩,4522,1434,2821,245⟩
theorem ts11 : SoundFracSemi r11 473 48209 1380 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t11 : PreparedSemantic r11 460 473 48209 1380 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r11 460 473 g0 g0 g0loss 8173517478965618616 340656124542968376 13102346702003256432 608003390218248432 g0ok g0ok g0lossok fp e20 e21 e10 e22 (by decide +kernel) P hm
  exact ts11.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1560,514⟩ (finish auxSeed1)) 460 473 48209 1380 407253) 19 130565255615805421 := ⟨r11,287,574,t11,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨1560,514⟩ (finish auxSeed1)) 473 237585088930146106 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1560,514⟩ (finish auxSeed1)) 460 473 48209 1380 407253) := schedule (strip auxSeed1 ⟨1560,514⟩ (finish auxSeed1)) 473 237585088930146106 99560017405073503 [⟨22,13108822,219582243013138060⟩,⟨19,100000000,130565255615805421⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1560,514⟩ (finish auxSeed1)) 460 473 48209 1380 407253) (by decide +kernel) ⟨leaf1_2_0,leaf1_2_1,trivial⟩
theorem f1 : windowSemantic d0 460 473 48209 1380 407253 237585088930146106 := ⟨auxSeed1,g3loss,g3ok,g3lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨780,258⟩ sched1_0 (WindowCoverSemantic.more ⟨780,258⟩ ⟨1560,514⟩ sched1_1 (WindowCoverSemantic.last ⟨1560,514⟩ sched1_2))⟩
def g5 : Grid := ⟨5420,1784,3984,⟨3611646521,22690725488860,8377725953860,329978656331796576⟩,49571747024508⟩
theorem g5ok : Ready g5 := Ready.ok _ (by decide +kernel)
def g5loss : ℤ := 326043836175617616
theorem g5lossok : GoodLoss g5 g5loss := checkLossFull_ok _ _ g5ok (by decide +kernel)
def auxSeed2 : Seed := ⟨g5,5950,1700016,1724420⟩
theorem auxSeed2s : SafePlus auxSeed2 g5loss 460 473 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e23 : Band.Earn 5420 1784 1494 101200 29008328481306528120 := approveClipFast 5420 1784 1494 101200 0 2975 3796 29008328481306528120 (by decide +kernel)
theorem e24 : Band.Earn 5420 1784 1494 5950 1040324977369525896 := approveClipFast 5420 1784 1494 5950 0 2315 3796 1040324977369525896 (by decide +kernel)
theorem e25 : Band.Earn 5420 1784 992 101200 43922951960871574296 := approveClipFast 5420 1784 992 101200 103 1469 4298 43922951960871574296 (by decide +kernel)
theorem e26 : Band.Earn 5420 1784 992 5950 1739031127957414296 := approveClipFast 5420 1784 992 5950 103 1469 4298 1739031127957414296 (by decide +kernel)
def r12 : Suite := ⟨⟨5420,1784,101200,5950,35,1413,674,1161,1494,992,1784,4⟩,1387,1413,1165,7,6,0,2343,566999,6414337,183612,5833725,166992,4780,⟨3371,6,904,115,29,66,13,135,29,2003201050066,762,239⟩,⟨117730,6,904,205,902,344,36,990,129,61,2217,537⟩,7546,2368,3067,270⟩
theorem ts12 : SoundFracSemi r12 473 48209 1380 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t12 : PreparedSemantic r12 460 473 48209 1380 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r12 460 473 g5 g5 g5loss 29008328481306528120 1040324977369525896 43922951960871574296 1739031127957414296 g5ok g5ok g5lossok fp e23 e24 e25 e26 (by decide +kernel) P hm
  exact ts12.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨710,234⟩) 460 473 48209 1380 357588) 14 242590045673077031 := ⟨r12,252,739,t12,by decide +kernel⟩
def r13 : Suite := ⟨⟨5420,1784,101200,5950,35,1413,667,1161,1494,992,1784,4⟩,1387,1413,1165,7,6,0,2377,575132,6477310,185415,5888983,168574,4825,⟨3338,6,904,115,29,74,12,134,29,2003201040071,755,239⟩,⟨116585,6,904,204,897,340,36,987,128,60,2208,534⟩,7461,2362,3052,269⟩
theorem ts13 : SoundFracSemi r13 473 48209 1380 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t13 : PreparedSemantic r13 460 473 48209 1380 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r13 460 473 g5 g5 g5loss 29008328481306528120 1040324977369525896 43922951960871574296 1739031127957414296 g5ok g5ok g5lossok fp e23 e24 e25 e26 (by decide +kernel) P hm
  exact ts13.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨710,234⟩) 460 473 48209 1380 357588) 13 239141563947425001 := ⟨r13,252,746,t13,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨710,234⟩) 473 263369802004374395 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨710,234⟩) 460 473 48209 1380 357588) := schedule (strip auxSeed2 empty ⟨710,234⟩) 473 263369802004374395 6699773795671181 [⟨14,6675925,242590045673077031⟩,⟨13,100000000,239141563947425001⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨710,234⟩) 460 473 48209 1380 357588) (by decide +kernel) ⟨leaf2_0_0,leaf2_0_1,trivial⟩
def g6 : Grid := ⟨4710,1550,3462,⟨2370164736,12939917688160,4776679640000,163552092476992320⟩,28270138582224⟩
theorem g6ok : Ready g6 := Ready.ok _ (by decide +kernel)
def g6loss : ℤ := 161602039316489448
theorem g6lossok : GoodLoss g6 g6loss := checkLossFull_ok _ _ g6ok (by decide +kernel)
theorem e27 : Band.Earn 4710 1550 1318 101200 16102062240695399520 := approveClipFast 4710 1550 1318 101200 0 2644 3279 16102062240695399520 (by decide +kernel)
theorem e28 : Band.Earn 4710 1550 1318 5950 591398156061227520 := approveClipFast 4710 1550 1318 5950 0 2644 3279 591398156061227520 (by decide +kernel)
theorem e29 : Band.Earn 4710 1550 862 101200 25118502043367357280 := approveClipFast 4710 1550 862 101200 89 1276 3735 25118502043367357280 (by decide +kernel)
theorem e30 : Band.Earn 4710 1550 862 5950 1058830421081669280 := approveClipFast 4710 1550 862 5950 89 1276 3735 1058830421081669280 (by decide +kernel)
def r14 : Suite := ⟨⟨4710,1550,101200,5950,35,1247,644,995,1318,862,1550,4⟩,1221,1247,1000,7,6,0,1751,350556,4569611,130806,4200926,120253,3442,⟨3104,6,785,101,31,69,12,131,28,3003400910069,674,213⟩,⟨108411,6,785,193,939,334,35,954,123,59,2109,507⟩,6492,2052,3158,275⟩
theorem ts14 : SoundFracSemi r14 473 48209 1380 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t14 : PreparedSemantic r14 460 473 48209 1380 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r14 460 473 g6 g6 g6loss 16102062240695399520 591398156061227520 25118502043367357280 1058830421081669280 g6ok g6ok g6lossok fp e27 e28 e29 e30 (by decide +kernel) P hm
  exact ts14.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨710,234⟩ ⟨1420,468⟩) 460 473 48209 1380 357588) 18 220819904497494355 := ⟨r14,252,603,t14,by decide +kernel⟩
def r15 : Suite := ⟨⟨4710,1550,101200,5950,35,1247,610,995,1318,862,1550,4⟩,1221,1247,1000,7,6,0,1918,384417,4838873,138514,4437790,127033,3636,⟨2931,6,785,100,29,65,12,127,27,2003200910065,670,209⟩,⟨102378,6,785,188,902,332,34,928,119,58,2053,493⟩,6416,2002,3069,268⟩
theorem ts15 : SoundFracSemi r15 473 48209 1380 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t15 : PreparedSemantic r15 460 473 48209 1380 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r15 460 473 g6 g6 g6loss 16102062240695399520 591398156061227520 25118502043367357280 1058830421081669280 g6ok g6ok g6lossok fp e27 e28 e29 e30 (by decide +kernel) P hm
  exact ts15.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨710,234⟩ ⟨1420,468⟩) 460 473 48209 1380 357588) 17 205781510568768957 := ⟨r15,252,637,t15,by decide +kernel⟩
def r16 : Suite := ⟨⟨4710,1550,101200,5950,35,1247,590,995,1318,862,1550,4⟩,1221,1247,1000,7,6,0,2016,404335,4997262,143048,4577122,131021,3750,⟨2838,6,785,100,28,63,12,127,27,2003200900063,664,209⟩,⟨99133,6,785,186,865,322,34,914,117,57,2027,487⟩,6341,1996,3020,263⟩
theorem ts16 : SoundFracSemi r16 473 48209 1380 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t16 : PreparedSemantic r16 460 473 48209 1380 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r16 460 473 g6 g6 g6loss 16102062240695399520 591398156061227520 25118502043367357280 1058830421081669280 g6ok g6ok g6lossok fp e27 e28 e29 e30 (by decide +kernel) P hm
  exact ts16.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨710,234⟩ ⟨1420,468⟩) 460 473 48209 1380 357588) 16 198435495040052388 := ⟨r16,252,657,t16,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨710,234⟩ ⟨1420,468⟩) 473 263369802004374395 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨710,234⟩ ⟨1420,468⟩) 460 473 48209 1380 357588) := schedule (strip auxSeed2 ⟨710,234⟩ ⟨1420,468⟩) 473 263369802004374395 19443496885233766 [⟨18,5267775,220819904497494355⟩,⟨17,10561466,205781510568768957⟩,⟨16,100000000,198435495040052388⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨710,234⟩ ⟨1420,468⟩) 460 473 48209 1380 357588) (by decide +kernel) ⟨leaf2_1_0,leaf2_1_1,leaf2_1_2,trivial⟩
theorem e31 : Band.Earn 4000 1316 1132 101200 8205379340905447920 := approveClipFast 4000 1316 1132 101200 0 2284 2772 8205379340905447920 (by decide +kernel)
theorem e32 : Band.Earn 4000 1316 1132 5950 328090934864797920 := approveClipFast 4000 1316 1132 5950 0 2284 2772 328090934864797920 (by decide +kernel)
theorem e33 : Band.Earn 4000 1316 732 5950 585663903859356432 := approveClipFast 4000 1316 732 5950 76 1084 3172 585663903859356432 (by decide +kernel)
def r17 : Suite := ⟨⟨4000,1316,101200,5950,35,1073,610,842,1132,732,1316,4⟩,1047,1073,849,6,5,0,1333,196399,2694753,77138,2546173,72885,2086,⟨3222,6,667,98,33,71,12,133,29,3003700880070,658,207⟩,⟨112549,6,667,195,1007,329,36,971,126,60,2138,514⟩,6464,2034,3492,299⟩
theorem ts17 : SoundFracSemi r17 473 48209 1380 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t17 : PreparedSemantic r17 460 473 48209 1380 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r17 460 473 g0 g0 g0loss 8205379340905447920 328090934864797920 13102346702003256432 585663903859356432 g0ok g0ok g0lossok fp e31 e32 e10 e33 (by decide +kernel) P hm
  exact ts17.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1420,468⟩ (finish auxSeed2)) 460 473 48209 1380 357588) 22 254081556589915200 := ⟨r17,231,463,t17,by decide +kernel⟩
def r18 : Suite := ⟨⟨4000,1316,101200,5950,35,1073,508,821,1132,732,1316,4⟩,1047,1073,826,7,6,0,1292,258082,3660365,104779,3386964,96953,2775,⟨2372,6,667,86,28,61,11,116,25,2003100770061,575,181⟩,⟨82859,6,667,168,839,312,32,855,108,54,1860,442⟩,5337,1680,2996,259⟩
theorem ts18 : SoundFracSemi r18 473 48209 1380 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t18 : PreparedSemantic r18 460 473 48209 1380 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r18 460 473 g0 g0 g0loss 8205379340905447920 328090934864797920 13102346702003256432 585663903859356432 g0ok g0ok g0lossok fp e31 e32 e10 e33 (by decide +kernel) P hm
  exact ts18.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1420,468⟩ (finish auxSeed2)) 460 473 48209 1380 357588) 19 163843052667114844 := ⟨r18,252,565,t18,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨1420,468⟩ (finish auxSeed2)) 473 263369802004374395 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1420,468⟩ (finish auxSeed2)) 460 473 48209 1380 357588) := schedule (strip auxSeed2 ⟨1420,468⟩ (finish auxSeed2)) 473 263369802004374395 92234454661550780 [⟨22,13108822,254081556589915200⟩,⟨19,100000000,163843052667114844⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1420,468⟩ (finish auxSeed2)) 460 473 48209 1380 357588) (by decide +kernel) ⟨leaf2_2_0,leaf2_2_1,trivial⟩
theorem f2 : windowSemantic d0 460 473 48209 1380 357588 263369802004374395 := ⟨auxSeed2,g5loss,g5ok,g5lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨710,234⟩ sched2_0 (WindowCoverSemantic.more ⟨710,234⟩ ⟨1420,468⟩ sched2_1 (WindowCoverSemantic.last ⟨1420,468⟩ sched2_2))⟩
def stops : List Stop := [⟨525030,51319395000008686,214419708408167025⟩,⟨407253,28154014478029605,237585088930146106⟩,⟨357588,2369301403801316,263369802004374395⟩]
theorem gate : doorsSemantic d0 460 473 48209 1380 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨450711664894399144321,342528501791855521,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 460 473 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 473 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[17137],[39426,38280],[48216,47458,36928]],[(0,357588),(357588,47749),(405337,1916),(407253,45833),(453086,1916),(455002,45833),(500835,1916),(502751,22279),(525030,23554),(548584,1916),(550500,22279),(572779,23554),(596333,1916),(598249,22279),(620528,23554),(644082,1916),(645998,22279),(668277,23554),(691831,1916),(693747,22279),(716026,23554),(739580,1916),(741496,22279),(763775,23554),(787329,1916),(789245,22279),(811524,23554),(835078,1916),(836994,22279),(859273,23554),(882827,1916),(884743,22279),(907022,23554),(930576,1916),(932492,22279),(954771,23554),(978325,1916),(980241,22279),(1002520,23554),(1026074,1916),(1027990,22279),(1050269,23554),(1073823,1916),(1075739,22279),(1098018,23554),(1121572,1916),(1123488,22279),(1145767,23554),(1169321,1916),(1171237,22279),(1193516,23554),(1217070,1916),(1218986,22279),(1241265,23554),(1264819,1916),(1266735,22279),(1289014,23554),(1312568,1916),(1314484,22279),(1336763,23554),(1360317,1916),(1362233,22279),(1384512,23554),(1408066,1916),(1409982,22279),(1432261,23554),(1455815,1916),(1457731,22279),(1480010,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 460 473 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 460 473 48209 1380 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan460to473
