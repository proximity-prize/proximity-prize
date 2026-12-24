import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan785to810
theorem fp : FracPrice 785 48534 2355 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,172700,589009,589009⟩
def g1 : Grid := ⟨4730,1556,3476,⟨2398842473,13151448442544,4853248132142,166948814287610784⟩,28721858492820⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 164959965024787968
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,5010,1974851,2014791⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 785 810 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4730 1556 1067 172700 38090589283848304152 := approveClipFast 4730 1556 1067 172700 9 1886 3549 38090589283848304152 (by decide +kernel)
theorem e1 : Band.Earn 4730 1556 1067 5010 677046770103738744 := approveClipFast 4730 1556 1067 5010 9 1828 3549 677046770103738744 (by decide +kernel)
theorem e2 : Band.Earn 4730 1556 778 172700 46265377642882559352 := approveClipFast 4730 1556 778 172700 124 1019 3838 46265377642882559352 (by decide +kernel)
theorem e3 : Band.Earn 4730 1556 778 5010 897510256224062472 := approveClipFast 4730 1556 778 5010 124 1019 3838 897510256224062472 (by decide +kernel)
def r0 : Suite := ⟨⟨4730,1556,172700,5010,21,1014,485,802,1067,778,1556,5⟩,999,1014,806,10,9,0,3045,255328,4909090,238202,4284433,207892,10087,⟨2924,6,789,75,40,65,12,126,27,3004300700065,543,165⟩,⟨60254,6,789,142,757,312,32,855,108,54,1704,390⟩,4730,1556,2155,194⟩
theorem ts0 : SoundFracSemi r0 810 48534 2355 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 785 810 48534 2355 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 785 810 g1 g1 g1loss 38090589283848304152 677046770103738744 46265377642882559352 897510256224062472 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨730,240⟩) 785 810 48534 2355 515160) 15 146291795425888867 := ⟨r0,212,529,t0,by decide +kernel⟩
def r1 : Suite := ⟨⟨4730,1556,172700,5010,21,1014,483,802,1067,778,1556,5⟩,999,1014,806,10,9,0,3064,256934,4928191,239129,4300631,208678,10125,⟨2913,6,789,75,40,65,12,126,27,3004300700065,543,165⟩,⟨60020,6,789,142,744,312,32,855,108,54,1704,390⟩,4730,1556,2151,193⟩
theorem ts1 : SoundFracSemi r1 810 48534 2355 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 785 810 48534 2355 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 785 810 g1 g1 g1loss 38090589283848304152 677046770103738744 46265377642882559352 897510256224062472 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨730,240⟩) 785 810 48534 2355 515160) 14 145736456589502309 := ⟨r1,212,531,t1,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨730,240⟩) 810 185941846111532264 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨730,240⟩) 785 810 48534 2355 515160) := schedule (strip auxSeed0 empty ⟨730,240⟩) 810 185941846111532264 5074184886710744 [⟨15,6257659,146291795425888867⟩,⟨14,100000000,145736456589502309⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨730,240⟩) 785 810 48534 2355 515160) (by decide +kernel) ⟨leaf0_0_0,leaf0_0_1,trivial⟩
theorem e4 : Band.Earn 4000 1316 927 172700 19069993365108234408 := approveClipFast 4000 1316 927 172700 0 1669 2977 19069993365108234408 (by decide +kernel)
theorem e5 : Band.Earn 4000 1316 927 5010 367182824770904328 := approveClipFast 4000 1316 927 5010 0 1669 2977 367182824770904328 (by decide +kernel)
theorem e6 : Band.Earn 4000 1316 658 172700 23714999775041719968 := approveClipFast 4000 1316 658 172700 105 862 3246 23714999775041719968 (by decide +kernel)
theorem e7 : Band.Earn 4000 1316 658 5010 495526238805001248 := approveClipFast 4000 1316 658 5010 105 862 3246 495526238805001248 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1316,172700,5010,21,878,493,686,927,658,1316,5⟩,863,878,692,9,8,0,2269,133264,2743162,133105,2445548,118664,5757,⟨3165,6,667,70,47,70,12,132,28,3005300630070,507,157⟩,⟨65226,6,667,147,838,312,32,855,108,54,1734,400⟩,4402,1364,2439,216⟩
theorem ts2 : SoundFracSemi r2 810 48534 2355 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 785 810 48534 2355 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 785 810 g0 g0 g0loss 19069993365108234408 367182824770904328 23714999775041719968 495526238805001248 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨730,240⟩ (finish auxSeed0)) 785 810 48534 2355 515160) 22 163042064975148035 := ⟨r2,192,385,t2,by decide +kernel⟩
def r3 : Suite := ⟨⟨4000,1316,172700,5010,21,878,416,666,927,658,1316,5⟩,863,878,671,10,9,0,2417,167400,3688332,178967,3240218,157224,7628,⟨2354,6,667,64,38,61,11,115,25,3004100600061,472,143⟩,⟨48511,6,667,127,698,312,32,855,108,54,1614,360⟩,4000,1316,2103,187⟩
theorem ts3 : SoundFracSemi r3 810 48534 2355 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 785 810 48534 2355 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 785 810 g0 g0 g0loss 19069993365108234408 367182824770904328 23714999775041719968 495526238805001248 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨730,240⟩ (finish auxSeed0)) 785 810 48534 2355 515160) 18 117666383523050745 := ⟨r3,212,462,t3,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨730,240⟩ (finish auxSeed0)) 810 185941846111532264 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨730,240⟩ (finish auxSeed0)) 785 810 48534 2355 515160) := schedule (strip auxSeed0 ⟨730,240⟩ (finish auxSeed0)) 810 185941846111532264 61553880733033811 [⟨22,17540168,163042064975148035⟩,⟨18,100000000,117666383523050745⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨730,240⟩ (finish auxSeed0)) 785 810 48534 2355 515160) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
theorem f0 : windowSemantic d0 785 810 48534 2355 515160 185941846111532264 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨730,240⟩ sched0_0 (WindowCoverSemantic.last ⟨730,240⟩ sched0_1)⟩
def auxSeed1 : Seed := ⟨g1,5010,1974851,2014791⟩
theorem auxSeed1s : SafePlus auxSeed1 g1loss 785 810 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r4 : Suite := ⟨⟨4730,1556,172700,5010,21,1014,485,851,1067,778,1556,5⟩,999,1014,855,7,6,0,3724,312652,3688323,178967,3294371,159851,7756,⟨3892,6,789,102,39,76,13,146,31,3004300920075,695,217⟩,⟨80197,6,789,172,702,312,32,855,108,54,1884,450⟩,6565,2050,2487,221⟩
theorem ts4 : SoundFracSemi r4 810 48534 2355 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 785 810 48534 2355 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 785 810 g1 g1 g1loss 38090589283848304152 677046770103738744 46265377642882559352 897510256224062472 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨730,240⟩) 785 810 48534 2355 396090) 15 238145175700486615 := ⟨r4,163,529,t4,by decide +kernel⟩
def r5 : Suite := ⟨⟨4730,1556,172700,5010,21,1014,483,851,1067,778,1556,5⟩,999,1014,855,7,6,0,3744,314356,3702675,179663,3306826,160456,7785,⟨3877,6,789,102,39,75,13,145,31,3004300920075,694,217⟩,⟨79886,6,789,172,697,312,32,855,108,54,1884,450⟩,6553,2050,2482,221⟩
theorem ts5 : SoundFracSemi r5 810 48534 2355 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 785 810 48534 2355 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 785 810 g1 g1 g1loss 38090589283848304152 677046770103738744 46265377642882559352 897510256224062472 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨730,240⟩) 785 810 48534 2355 396090) 14 237103264225917680 := ⟨r5,163,531,t5,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨730,240⟩) 810 252802417918538282 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨730,240⟩) 785 810 48534 2355 396090) := schedule (strip auxSeed1 empty ⟨730,240⟩) 810 252802417918538282 5074184886710744 [⟨15,6257659,238145175700486615⟩,⟨14,100000000,237103264225917680⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨730,240⟩) 785 810 48534 2355 396090) (by decide +kernel) ⟨leaf1_0_0,leaf1_0_1,trivial⟩
def r6 : Suite := ⟨⟨4000,1316,172700,5010,21,878,514,715,927,658,1316,5⟩,863,878,721,7,6,0,2460,144617,2163655,104986,1963017,95250,4621,⟨4013,6,667,87,47,78,13,147,32,3005400780076,612,191⟩,⟨82695,6,667,167,865,312,32,855,108,54,1854,440⟩,5661,1768,2746,241⟩
theorem ts6 : SoundFracSemi r6 810 48534 2355 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 785 810 48534 2355 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 785 810 g0 g0 g0loss 19069993365108234408 367182824770904328 23714999775041719968 495526238805001248 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨730,240⟩ (finish auxSeed1)) 785 810 48534 2355 396090) 23 246692382627947376 := ⟨r6,163,364,t6,by decide +kernel⟩
def r7 : Suite := ⟨⟨4000,1316,172700,5010,21,878,493,715,927,658,1316,5⟩,863,878,720,7,6,0,2309,159652,2293830,111302,2076254,100745,4888,⟨3785,6,667,87,45,74,13,144,31,3005000780074,609,191⟩,⟨78003,6,667,163,813,312,32,855,108,54,1830,432⟩,5616,1762,2667,234⟩
theorem ts7 : SoundFracSemi r7 810 48534 2355 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 785 810 48534 2355 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 785 810 g0 g0 g0loss 19069993365108234408 367182824770904328 23714999775041719968 495526238805001248 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨730,240⟩ (finish auxSeed1)) 785 810 48534 2355 396090) 22 232151929318635915 := ⟨r7,163,385,t7,by decide +kernel⟩
def r8 : Suite := ⟨⟨4000,1316,172700,5010,21,878,416,715,927,658,1316,5⟩,863,878,719,7,6,0,2564,214778,2771137,134463,2491457,120892,5866,⟨3133,6,667,86,37,69,12,131,28,3004200770069,590,185⟩,⟨64567,6,667,152,662,312,32,855,108,54,1764,410⟩,5359,1682,2426,214⟩
theorem ts8 : SoundFracSemi r8 810 48534 2355 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 785 810 48534 2355 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 785 810 g0 g0 g0loss 19069993365108234408 367182824770904328 23714999775041719968 495526238805001248 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨730,240⟩ (finish auxSeed1)) 785 810 48534 2355 396090) 18 186259978612959124 := ⟨r8,163,462,t8,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨730,240⟩ (finish auxSeed1)) 810 252802417918538282 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨730,240⟩ (finish auxSeed1)) 785 810 48534 2355 396090) := schedule (strip auxSeed1 ⟨730,240⟩ (finish auxSeed1)) 810 252802417918538282 54175786087877776 [⟨23,4168982,246692382627947376⟩,⟨22,21081349,232151929318635915⟩,⟨18,100000000,186259978612959124⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨730,240⟩ (finish auxSeed1)) 785 810 48534 2355 396090) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,leaf1_1_2,trivial⟩
theorem f1 : windowSemantic d0 785 810 48534 2355 396090 252802417918538282 := ⟨auxSeed1,g1loss,g1ok,g1lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨730,240⟩ sched1_0 (WindowCoverSemantic.last ⟨730,240⟩ sched1_1)⟩
def stops : List Stop := [⟨515160,79797257296643447,185941846111532264⟩,⟨396090,12936685489637429,252802417918538282⟩]
theorem gate : doorsSemantic d0 785 810 48534 2355 stops := ⟨f0,f1,trivial⟩
def ticket : Ticket := ⟨453023832307661260129,344285467911355609,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 785 810 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 810 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[30314],[55803,52594]],[(0,396090),(396090,47749),(443839,47749),(491588,23572),(515160,24177),(539337,23572),(562909,24177),(587086,23572),(610658,24177),(634835,23572),(658407,24177),(682584,23572),(706156,24177),(730333,23572),(753905,24177),(778082,23572),(801654,24177),(825831,23572),(849403,24177),(873580,23572),(897152,24177),(921329,23572),(944901,24177),(969078,23572),(992650,24177),(1016827,23572),(1040399,24177),(1064576,23572),(1088148,24177),(1112325,23572),(1135897,24177),(1160074,23572),(1183646,24177),(1207823,23572),(1231395,24177),(1255572,23572),(1279144,24177),(1303321,23572),(1326893,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 785 810 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 785 810 48534 2355 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan785to810
