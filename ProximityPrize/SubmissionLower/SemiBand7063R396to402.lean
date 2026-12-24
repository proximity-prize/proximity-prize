import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan396to402
theorem fp : FracPrice 396 48145 1188 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3980,1310,2925,⟨1431297536,6603199305600,2437793776800,70530502451161728⟩,14421141912660⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 69688895484338232
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,84348,585773,585773⟩
def g1 : Grid := ⟨6244,2054,4589,⟨5514298912,39908335494840,14727726520104,668654909810078112⟩,87168909118788⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 660693640055652168
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,6807,1826273,1839185⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 396 402 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 6244 2054 1844 84348 35889060649467967416 := approveClipFast 6244 2054 1844 84348 0 3796 4250 35889060649467967416 (by decide +kernel)
theorem e1 : Band.Earn 6244 2054 1844 6807 1767791435813464392 := approveClipFast 6244 2054 1844 6807 0 2618 4250 1767791435813464392 (by decide +kernel)
theorem e2 : Band.Earn 6244 2054 1307 84348 58676028346575446688 := approveClipFast 6244 2054 1307 84348 52 2185 4787 58676028346575446688 (by decide +kernel)
theorem e3 : Band.Earn 6244 2054 1307 6807 3084678003834270432 := approveClipFast 6244 2054 1307 6807 52 2185 4787 3084678003834270432 (by decide +kernel)
def r0 : Suite := ⟨⟨6244,2054,84348,6807,41,1749,829,1360,1844,1307,2054,4⟩,1719,1749,1365,9,8,0,2672,723979,13554383,334460,11815926,291563,7194,⟨2436,6,1041,106,23,63,11,117,25,2002600950063,684,219⟩,⟨98712,6,1041,187,837,500,48,1800,200,100,2919,572⟩,6285,2054,2799,248⟩
theorem ts0 : SoundFracSemi r0 402 48145 1188 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 396 402 48145 1188 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 396 402 g1 g1 g1loss 35889060649467967416 1767791435813464392 58676028346575446688 3084678003834270432 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 396 402 48145 1188 469134) 15 166455645444861887 := ⟨r0,389,920,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨340,112⟩) 402 214940557267409468 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 396 402 48145 1188 469134) := schedule (strip auxSeed0 empty ⟨340,112⟩) 402 214940557267409468 1474137739784137 [⟨15,100000000,166455645444861887⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 396 402 48145 1188 469134) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
def g2 : Grid := ⟨5904,1942,4339,⟨4661564256,31899484949688,11771252836776,505392902705507040⟩,69673879845288⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 499375744086601584
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e4 : Band.Earn 5904 1942 1753 84348 28329860479230709344 := approveClipFast 5904 1942 1753 84348 0 3618 4009 28329860479230709344 (by decide +kernel)
theorem e5 : Band.Earn 5904 1942 1753 6807 1431261124896245760 := approveClipFast 5904 1942 1753 6807 0 2846 4009 1431261124896245760 (by decide +kernel)
theorem e6 : Band.Earn 5904 1942 1236 84348 46975986631792910160 := approveClipFast 5904 1942 1236 84348 49 2067 4526 46975986631792910160 (by decide +kernel)
theorem e7 : Band.Earn 5904 1942 1236 6807 2543446797859352880 := approveClipFast 5904 1942 1236 6807 49 2067 4526 2543446797859352880 (by decide +kernel)
def r1 : Suite := ⟨⟨5904,1942,84348,6807,41,1664,818,1275,1753,1236,1942,4⟩,1634,1664,1281,9,8,0,2528,584349,11813022,291491,10337571,255084,6294,⟨2363,6,984,100,23,61,11,115,25,2002600900061,652,207⟩,⟨95737,6,984,182,867,500,48,1800,200,100,2889,562⟩,5922,1942,2835,250⟩
theorem ts1 : SoundFracSemi r1 402 48145 1188 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 396 402 48145 1188 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 396 402 g2 g2 g2loss 28329860479230709344 1431261124896245760 46975986631792910160 2543446797859352880 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 396 402 48145 1188 469134) 17 160940573477003150 := ⟨r1,389,846,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨5904,1942,84348,6807,41,1664,789,1275,1753,1236,1942,4⟩,1634,1664,1280,9,8,0,2296,621349,12232820,301850,10691859,263826,6510,⟨2282,6,984,100,23,59,11,112,24,2002500900059,652,207⟩,⟨92451,6,984,180,827,500,48,1800,200,100,2877,558⟩,5915,1942,2786,245⟩
theorem ts2 : SoundFracSemi r2 402 48145 1188 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 396 402 48145 1188 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 396 402 g2 g2 g2loss 28329860479230709344 1431261124896245760 46975986631792910160 2543446797859352880 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 396 402 48145 1188 469134) 16 155496672252735355 := ⟨r2,389,875,t2,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 402 214940557267409468 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 396 402 48145 1188 469134) := schedule (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 402 214940557267409468 6382998341953872 [⟨17,5560970,160940573477003150⟩,⟨16,100000000,155496672252735355⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 396 402 48145 1188 469134) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
def g3 : Grid := ⟨5394,1774,3964,⟨3554756352,22223791171680,8199733156384,321713413226858688⟩,48538260093156⟩
theorem g3ok : Ready g3 := Ready.ok _ (by decide +kernel)
def g3loss : ℤ := 317883640698891984
theorem g3lossok : GoodLoss g3 g3loss := checkLossFull_ok _ _ g3ok (by decide +kernel)
theorem e8 : Band.Earn 5394 1774 1614 84348 19374678399996662616 := approveClipFast 5394 1774 1614 84348 0 3343 3650 19374678399996662616 (by decide +kernel)
theorem e9 : Band.Earn 5394 1774 1614 6807 983384792742626496 := approveClipFast 5394 1774 1614 6807 0 3188 3650 983384792742626496 (by decide +kernel)
theorem e10 : Band.Earn 5394 1774 1129 84348 32814372967453142856 := approveClipFast 5394 1774 1129 84348 45 1888 4135 32814372967453142856 (by decide +kernel)
theorem e11 : Band.Earn 5394 1774 1129 6807 1854016231108541616 := approveClipFast 5394 1774 1129 6807 45 1888 4135 1854016231108541616 (by decide +kernel)
def r3 : Suite := ⟨⟨5394,1774,84348,6807,41,1534,768,1151,1614,1129,1774,4⟩,1504,1534,1157,9,8,0,1918,442323,9643418,237955,8495794,209637,5172,⟨2207,6,899,92,24,58,11,112,23,2002700830058,607,193⟩,⟨89412,6,899,174,888,500,48,1800,200,100,2841,546⟩,5443,1774,2867,251⟩
theorem ts3 : SoundFracSemi r3 402 48145 1188 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 396 402 48145 1188 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 396 402 g3 g3 g3loss 19374678399996662616 983384792742626496 32814372967453142856 1854016231108541616 g3ok g3ok g3lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1494,492⟩) 396 402 48145 1188 469134) 19 150011187735392179 := ⟨r3,383,766,t3,by decide +kernel⟩
def r4 : Suite := ⟨⟨5394,1774,84348,6807,41,1534,728,1145,1614,1129,1774,4⟩,1504,1534,1151,9,8,0,2075,478980,10340273,255150,9079433,224039,5528,⟨2058,6,899,92,22,54,11,106,23,2002500830054,601,193⟩,⟨83386,6,899,169,829,500,48,1800,200,100,2811,536⟩,5394,1774,2769,243⟩
theorem ts4 : SoundFracSemi r4 402 48145 1188 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 396 402 48145 1188 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 396 402 g3 g3 g3loss 19374678399996662616 983384792742626496 32814372967453142856 1854016231108541616 g3ok g3ok g3lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1494,492⟩) 396 402 48145 1188 469134) 18 139914042742924644 := ⟨r4,389,806,t4,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨850,280⟩ ⟨1494,492⟩) 402 214940557267409468 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1494,492⟩) 396 402 48145 1188 469134) := schedule (strip auxSeed0 ⟨850,280⟩ ⟨1494,492⟩) 402 214940557267409468 20295925290543778 [⟨19,5003968,150011187735392179⟩,⟨18,100000000,139914042742924644⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1494,492⟩) 396 402 48145 1188 469134) (by decide +kernel) ⟨leaf0_2_0,leaf0_2_1,trivial⟩
def g4 : Grid := ⟨4750,1562,3491,⟨2427750280,13365559966838,4930732704216,170401708697782320⟩,29198837036604⟩
theorem g4ok : Ready g4 := Ready.ok _ (by decide +kernel)
def g4loss : ℤ := 168373317990291384
theorem g4lossok : GoodLoss g4 g4loss := checkLossFull_ok _ _ g4ok (by decide +kernel)
theorem e12 : Band.Earn 4750 1562 1433 84348 11423366082468453528 := approveClipFast 4750 1562 1433 84348 0 2979 3203 11423366082468453528 (by decide +kernel)
theorem e13 : Band.Earn 4750 1562 1433 6807 610949671710513768 := approveClipFast 4750 1562 1433 6807 0 2979 3203 610949671710513768 (by decide +kernel)
theorem e14 : Band.Earn 4750 1562 994 84348 19799955112652578728 := approveClipFast 4750 1562 994 84348 40 1662 3642 19799955112652578728 (by decide +kernel)
theorem e15 : Band.Earn 4750 1562 994 6807 1177282271017485288 := approveClipFast 4750 1562 994 6807 40 1662 3642 1177282271017485288 (by decide +kernel)
def r5 : Suite := ⟨⟨4750,1562,84348,6807,41,1364,678,1021,1433,994,1562,4⟩,1334,1364,1027,8,7,0,1527,351532,6760026,166806,6058927,149506,3689,⟨2149,6,792,90,24,56,11,110,23,2002600820056,599,187⟩,⟨87081,6,792,172,867,500,48,1800,200,100,2829,542⟩,5434,1698,3015,261⟩
theorem ts5 : SoundFracSemi r5 402 48145 1188 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 396 402 48145 1188 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 396 402 g4 g4 g4loss 11423366082468453528 610949671710513768 19799955112652578728 1177282271017485288 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_3_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1494,492⟩ ⟨2264,744⟩) 396 402 48145 1188 469134) 21 155268991966426101 := ⟨r5,343,686,t5,by decide +kernel⟩
def r6 : Suite := ⟨⟨4750,1562,84348,6807,41,1364,648,975,1433,994,1562,4⟩,1334,1364,982,9,8,0,1597,320095,8107892,200065,7171845,176968,4366,⟨1792,6,792,81,22,59,10,104,22,2002500730059,539,169⟩,⟨72605,6,792,157,792,500,48,1800,200,100,2739,512⟩,4750,1562,2753,239⟩
theorem ts6 : SoundFracSemi r6 402 48145 1188 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 396 402 48145 1188 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 396 402 g4 g4 g4loss 11423366082468453528 610949671710513768 19799955112652578728 1177282271017485288 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_3_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1494,492⟩ ⟨2264,744⟩) 396 402 48145 1188 469134) 18 121572367231737555 := ⟨r6,389,778,t6,by decide +kernel⟩
theorem sched0_3 : Schedule (strip auxSeed0 ⟨1494,492⟩ ⟨2264,744⟩) 402 214940557267409468 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1494,492⟩ ⟨2264,744⟩) 396 402 48145 1188 469134) := schedule (strip auxSeed0 ⟨1494,492⟩ ⟨2264,744⟩) 402 214940557267409468 38125381175713538 [⟨21,13710624,155268991966426101⟩,⟨18,100000000,121572367231737555⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1494,492⟩ ⟨2264,744⟩) 396 402 48145 1188 469134) (by decide +kernel) ⟨leaf0_3_0,leaf0_3_1,trivial⟩
theorem e16 : Band.Earn 3980 1310 1211 84348 5534405427324102048 := approveClipFast 3980 1310 1211 84348 0 2526 2673 5534405427324102048 (by decide +kernel)
theorem e17 : Band.Earn 3980 1310 1211 6807 320717343794212728 := approveClipFast 3980 1310 1211 6807 0 2526 2673 320717343794212728 (by decide +kernel)
theorem e18 : Band.Earn 3980 1310 833 84348 9817229342406725640 := approveClipFast 3980 1310 833 84348 34 1392 3051 9817229342406725640 (by decide +kernel)
theorem e19 : Band.Earn 3980 1310 833 6807 618224017832938728 := approveClipFast 3980 1310 833 6807 34 1392 3051 618224017832938728 (by decide +kernel)
def r7 : Suite := ⟨⟨3980,1310,84348,6807,41,1155,591,873,1211,833,1310,4⟩,1125,1155,879,6,6,0,1079,247317,3736517,92200,3468147,85578,2111,⟨2291,6,664,97,23,60,11,112,24,2002600870060,634,201⟩,⟨92832,6,664,176,961,500,48,1800,200,100,2853,550⟩,6059,1922,3400,288⟩
theorem ts7 : SoundFracSemi r7 402 48145 1188 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 396 402 48145 1188 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 396 402 g0 g0 g0loss 5534405427324102048 320717343794212728 9817229342406725640 618224017832938728 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_4_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2264,744⟩ ⟨5557,1828⟩) 396 402 48145 1188 469134) 24 201755209801840368 := ⟨r7,282,564,t7,by decide +kernel⟩
def r8 : Suite := ⟨⟨3980,1310,84348,6807,41,1155,550,853,1211,833,1310,4⟩,1125,1155,859,7,6,0,1131,259590,4342625,107156,3984039,98308,2425,⟨1971,6,664,85,23,52,11,105,23,2002600760052,558,177⟩,⟨79875,6,664,165,822,500,48,1800,200,100,2787,528⟩,5100,1618,3154,268⟩
theorem ts8 : SoundFracSemi r8 402 48145 1188 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 396 402 48145 1188 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 396 402 g0 g0 g0loss 5534405427324102048 320717343794212728 9817229342406725640 618224017832938728 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_4_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2264,744⟩ ⟨5557,1828⟩) 396 402 48145 1188 469134) 23 153458032947510287 := ⟨r8,302,605,t8,by decide +kernel⟩
def r9 : Suite := ⟨⟨3980,1310,84348,6807,41,1155,550,772,1211,833,1310,4⟩,1125,1155,781,9,8,0,1098,172361,5635585,139060,5052421,124670,3076,⟨1519,6,664,68,22,59,10,104,22,2002500600059,461,143⟩,⟨61550,6,664,143,795,500,48,1800,200,100,2655,484⟩,3980,1310,2768,238⟩
theorem ts9 : SoundFracSemi r9 402 48145 1188 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 396 402 48145 1188 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 396 402 g0 g0 g0loss 5534405427324102048 320717343794212728 9817229342406725640 618224017832938728 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_4_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2264,744⟩ ⟨5557,1828⟩) 396 402 48145 1188 469134) 19 102887035962486557 := ⟨r9,383,766,t9,by decide +kernel⟩
theorem sched0_4 : Schedule (strip auxSeed0 ⟨2264,744⟩ ⟨5557,1828⟩) 402 214940557267409468 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2264,744⟩ ⟨5557,1828⟩) 396 402 48145 1188 469134) := schedule (strip auxSeed0 ⟨2264,744⟩ ⟨5557,1828⟩) 402 214940557267409468 95146039049700349 [⟨24,4002052,201755209801840368⟩,⟨23,20221098,153458032947510287⟩,⟨19,100000000,102887035962486557⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2264,744⟩ ⟨5557,1828⟩) 396 402 48145 1188 469134) (by decide +kernel) ⟨leaf0_4_0,leaf0_4_1,leaf0_4_2,trivial⟩
theorem leaf0_5_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5557,1828⟩ (finish auxSeed0)) 396 402 48145 1188 469134) 24 201755209801840368 := ⟨r7,282,564,t7,by decide +kernel⟩
def r10 : Suite := ⟨⟨3980,1310,84348,6807,41,1155,550,766,1211,833,1310,4⟩,1125,1155,775,9,8,0,1061,166422,5731360,141423,5131560,126623,3124,⟨1494,6,664,68,22,59,10,104,22,2002500600059,461,143⟩,⟨60521,6,664,142,775,500,48,1800,200,100,2649,482⟩,3980,1310,2745,236⟩
theorem ts10 : SoundFracSemi r10 402 48145 1188 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t10 : PreparedSemantic r10 396 402 48145 1188 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r10 396 402 g0 g0 g0loss 5534405427324102048 320717343794212728 9817229342406725640 618224017832938728 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts10.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_5_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5557,1828⟩ (finish auxSeed0)) 396 402 48145 1188 469134) 18 101377437984969199 := ⟨r10,389,778,t10,by decide +kernel⟩
theorem sched0_5 : Schedule (strip auxSeed0 ⟨5557,1828⟩ (finish auxSeed0)) 402 214940557267409468 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5557,1828⟩ (finish auxSeed0)) 396 402 48145 1188 469134) := schedule (strip auxSeed0 ⟨5557,1828⟩ (finish auxSeed0)) 402 214940557267409468 109575471461370112 [⟨24,24368365,201755209801840368⟩,⟨18,100000000,101377437984969199⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5557,1828⟩ (finish auxSeed0)) 396 402 48145 1188 469134) (by decide +kernel) ⟨leaf0_5_0,leaf0_5_1,trivial⟩
theorem f0 : windowSemantic d0 396 402 48145 1188 469134 214940557267409468 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨340,112⟩ sched0_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,280⟩ sched0_1 (WindowCoverSemantic.more ⟨850,280⟩ ⟨1494,492⟩ sched0_2 (WindowCoverSemantic.more ⟨1494,492⟩ ⟨2264,744⟩ sched0_3 (WindowCoverSemantic.more ⟨2264,744⟩ ⟨5557,1828⟩ sched0_4 (WindowCoverSemantic.last ⟨5557,1828⟩ sched0_5)))))⟩
def g5 : Grid := ⟨6141,2020,4513,⟨5245524972,37336627355352,13777957040240,615263154577692240⟩,81540604926180⟩
theorem g5ok : Ready g5 := Ready.ok _ (by decide +kernel)
def g5loss : ℤ := 607937864214355128
theorem g5lossok : GoodLoss g5 g5loss := checkLossFull_ok _ _ g5ok (by decide +kernel)
def auxSeed1 : Seed := ⟨g5,6807,1804336,1817177⟩
theorem auxSeed1s : SafePlus auxSeed1 g5loss 396 402 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 6141 2020 1816 84348 33476185254880998216 := approveClipFast 6141 2020 1816 84348 0 3741 4178 33476185254880998216 (by decide +kernel)
theorem e21 : Band.Earn 6141 2020 1816 6807 1664657200665430488 := approveClipFast 6141 2020 1816 6807 0 2687 4178 1664657200665430488 (by decide +kernel)
theorem e22 : Band.Earn 6141 2020 1285 84348 54931520843264981160 := approveClipFast 6141 2020 1285 84348 52 2148 4709 54931520843264981160 (by decide +kernel)
theorem e23 : Band.Earn 6141 2020 1285 6807 2914334639435114640 := approveClipFast 6141 2020 1285 6807 52 2148 4709 2914334639435114640 (by decide +kernel)
def r11 : Suite := ⟨⟨6141,2020,84348,6807,41,1724,817,1390,1816,1285,2020,4⟩,1694,1724,1395,8,7,0,2945,798354,11145971,275031,9859199,243280,6003,⟨2818,6,1024,116,24,63,12,126,26,2002601060063,759,239⟩,⟨114187,6,1024,202,886,500,48,1800,200,100,3009,602⟩,7302,2300,3036,267⟩
theorem ts11 : SoundFracSemi r11 402 48145 1188 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t11 : PreparedSemantic r11 396 402 48145 1188 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r11 396 402 g5 g5 g5loss 33476185254880998216 1664657200665430488 54931520843264981160 2914334639435114640 g5ok g5ok g5lossok fp e20 e21 e22 e23 (by decide +kernel) P hm
  exact ts11.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 396 402 48145 1188 402804) 15 211491220344587683 := ⟨r11,334,907,t11,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨340,112⟩) 402 232648034884347096 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 396 402 48145 1188 402804) := schedule (strip auxSeed1 empty ⟨340,112⟩) 402 232648034884347096 1449600541029498 [⟨15,100000000,211491220344587683⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 396 402 48145 1188 402804) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def g6 : Grid := ⟨5801,1908,4264,⟨4421497200,29728582137900,10969553691480,462794780661486528⟩,64959058830600⟩
theorem g6ok : Ready g6 := Ready.ok _ (by decide +kernel)
def g6loss : ℤ := 457285955364951576
theorem g6lossok : GoodLoss g6 g6loss := checkLossFull_ok _ _ g6ok (by decide +kernel)
theorem e24 : Band.Earn 5801 1908 1725 84348 26308463098398669072 := approveClipFast 5801 1908 1725 84348 0 3563 3937 26308463098398669072 (by decide +kernel)
theorem e25 : Band.Earn 5801 1908 1725 6807 1334782540993549968 := approveClipFast 5801 1908 1725 6807 0 2915 3937 1334782540993549968 (by decide +kernel)
theorem e26 : Band.Earn 5801 1908 1214 84348 43808565150892504296 := approveClipFast 5801 1908 1214 84348 49 2030 4448 43808565150892504296 (by decide +kernel)
theorem e27 : Band.Earn 5801 1908 1214 6807 2393023776856056720 := approveClipFast 5801 1908 1214 6807 49 2030 4448 2393023776856056720 (by decide +kernel)
def r12 : Suite := ⟨⟨5801,1908,84348,6807,41,1638,777,1304,1725,1214,1908,4⟩,1608,1638,1309,8,7,0,2544,688971,10025297,247378,8892337,219422,5414,⟨2641,6,967,109,24,59,12,120,26,2002601000059,717,225⟩,⟨106995,6,967,194,884,500,48,1800,200,100,2961,586⟩,6784,2130,3024,265⟩
theorem ts12 : SoundFracSemi r12 402 48145 1188 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t12 : PreparedSemantic r12 396 402 48145 1188 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r12 396 402 g6 g6 g6loss 26308463098398669072 1334782540993549968 43808565150892504296 2393023776856056720 g6ok g6ok g6lossok fp e24 e25 e26 e27 (by decide +kernel) P hm
  exact ts12.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 396 402 48145 1188 402804) 16 195115939401591824 := ⟨r12,334,861,t12,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 402 232648034884347096 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 396 402 48145 1188 402804) := schedule (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 402 232648034884347096 7449113381265260 [⟨16,100000000,195115939401591824⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 396 402 48145 1188 402804) (by decide +kernel) ⟨leaf1_1_0,trivial⟩
def g7 : Grid := ⟨5291,1740,3889,⟨3354710502,20572448834782,7589966275580,292131294089002056⟩,44951908103580⟩
theorem g7ok : Ready g7 := Ready.ok _ (by decide +kernel)
def g7loss : ℤ := 288654487596832992
theorem g7lossok : GoodLoss g7 g7loss := checkLossFull_ok _ _ g7ok (by decide +kernel)
theorem e28 : Band.Earn 5291 1740 1586 84348 17854113561856806456 := approveClipFast 5291 1740 1586 84348 0 3288 3578 17854113561856806456 (by decide +kernel)
theorem e29 : Band.Earn 5291 1740 1586 6807 902552758897736304 := approveClipFast 5291 1740 1586 6807 0 3257 3578 902552758897736304 (by decide +kernel)
theorem e30 : Band.Earn 5291 1740 1107 84348 30401865730457675352 := approveClipFast 5291 1740 1107 84348 44 1851 4057 30401865730457675352 (by decide +kernel)
theorem e31 : Band.Earn 5291 1740 1107 6807 1732264892558695152 := approveClipFast 5291 1740 1107 6807 44 1851 4057 1732264892558695152 (by decide +kernel)
def r13 : Suite := ⟨⟨5291,1740,84348,6807,41,1507,759,1173,1586,1107,1740,4⟩,1477,1507,1179,8,7,0,2110,487161,7956472,196329,7107585,175382,4327,⟨2524,6,882,100,25,65,11,118,25,2002800900065,655,209⟩,⟨102265,6,882,187,924,500,48,1800,200,100,2919,572⟩,6085,1942,3096,269⟩
theorem ts13 : SoundFracSemi r13 402 48145 1188 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t13 : PreparedSemantic r13 396 402 48145 1188 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r13 396 402 g7 g7 g7loss 17854113561856806456 902552758897736304 30401865730457675352 1732264892558695152 g7ok g7ok g7lossok fp e28 e29 e30 e31 (by decide +kernel) P hm
  exact ts13.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1391,458⟩) 396 402 48145 1188 402804) 19 184743928083239802 := ⟨r13,334,748,t13,by decide +kernel⟩
def r14 : Suite := ⟨⟨5291,1740,84348,6807,41,1507,716,1173,1586,1107,1740,4⟩,1477,1507,1178,8,7,0,1988,537638,8432939,208086,7516147,185464,4576,⟨2381,6,882,100,24,62,11,116,25,2002600900062,653,207⟩,⟨96487,6,882,183,864,500,48,1800,200,100,2895,564⟩,6042,1916,3007,262⟩
theorem ts14 : SoundFracSemi r14 402 48145 1188 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t14 : PreparedSemantic r14 396 402 48145 1188 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r14 396 402 g7 g7 g7loss 17854113561856806456 902552758897736304 30401865730457675352 1732264892558695152 g7ok g7ok g7lossok fp e28 e29 e30 e31 (by decide +kernel) P hm
  exact ts14.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1391,458⟩) 396 402 48145 1188 402804) 17 173169368350515104 := ⟨r14,334,791,t14,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨850,280⟩ ⟨1391,458⟩) 402 232648034884347096 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1391,458⟩) 396 402 48145 1188 402804) := schedule (strip auxSeed1 ⟨850,280⟩ ⟨1391,458⟩) 402 232648034884347096 16729613408242974 [⟨19,10030284,184743928083239802⟩,⟨17,100000000,173169368350515104⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1391,458⟩) 396 402 48145 1188 402804) (by decide +kernel) ⟨leaf1_2_0,leaf1_2_1,trivial⟩
def r15 : Suite := ⟨⟨4750,1562,84348,6807,41,1364,697,1031,1433,994,1562,4⟩,1334,1364,1037,8,7,0,1502,345685,6354563,156801,5719400,141128,3482,⟨2286,6,792,90,25,59,11,112,24,2002800810059,595,189⟩,⟨92638,6,792,177,908,500,48,1800,200,100,2859,552⟩,5422,1724,3110,268⟩
theorem ts15 : SoundFracSemi r15 402 48145 1188 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t15 : PreparedSemantic r15 396 402 48145 1188 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r15 396 402 g4 g4 g4loss 11423366082468453528 610949671710513768 19799955112652578728 1177282271017485288 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts15.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_3_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1391,458⟩ ⟨2161,710⟩) 396 402 48145 1188 402804) 21 165527151028304098 := ⟨r15,333,667,t15,by decide +kernel⟩
def r16 : Suite := ⟨⟨4750,1562,84348,6807,41,1364,648,1030,1433,994,1562,4⟩,1334,1364,1036,8,7,0,1713,394833,6865917,169419,6157967,151950,3749,⟨2116,6,792,90,23,55,11,108,23,2002600800055,588,187⟩,⟨85738,6,792,171,851,500,48,1800,200,100,2823,540⟩,5324,1694,2992,259⟩
theorem ts16 : SoundFracSemi r16 402 48145 1188 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t16 : PreparedSemantic r16 396 402 48145 1188 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r16 396 402 g4 g4 g4loss 11423366082468453528 610949671710513768 19799955112652578728 1177282271017485288 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts16.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_3_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1391,458⟩ ⟨2161,710⟩) 396 402 48145 1188 402804) 19 151547338922626900 := ⟨r16,334,716,t16,by decide +kernel⟩
theorem sched1_3 : Schedule (strip auxSeed1 ⟨1391,458⟩ ⟨2161,710⟩) 402 232648034884347096 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1391,458⟩ ⟨2161,710⟩) 396 402 48145 1188 402804) := schedule (strip auxSeed1 ⟨1391,458⟩ ⟨2161,710⟩) 402 232648034884347096 34310075901209202 [⟨21,9113855,165527151028304098⟩,⟨19,100000000,151547338922626900⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1391,458⟩ ⟨2161,710⟩) 396 402 48145 1188 402804) (by decide +kernel) ⟨leaf1_3_0,leaf1_3_1,trivial⟩
def r17 : Suite := ⟨⟨3980,1310,84348,6807,41,1155,609,882,1211,833,1310,4⟩,1125,1155,888,6,5,0,1056,241917,3481657,85911,3250338,80203,1979,⟨2459,6,664,97,25,64,11,117,25,2002800870064,636,203⟩,⟨99627,6,664,186,877,500,48,1800,200,100,2913,570⟩,6124,1956,3522,297⟩
theorem ts17 : SoundFracSemi r17 402 48145 1188 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t17 : PreparedSemantic r17 396 402 48145 1188 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r17 396 402 g0 g0 g0loss 5534405427324102048 320717343794212728 9817229342406725640 618224017832938728 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts17.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_4_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2161,710⟩ ⟨5465,1798⟩) 396 402 48145 1188 402804) 24 217908599016491258 := ⟨r17,273,546,t17,by decide +kernel⟩
def r18 : Suite := ⟨⟨3980,1310,84348,6807,41,1155,569,862,1211,833,1310,4⟩,1125,1155,868,7,6,0,1106,253696,4060227,100187,3743950,92383,2279,⟨2109,6,664,85,25,55,11,108,23,2002800760055,561,179⟩,⟨85431,6,664,170,871,500,48,1800,200,100,2817,538⟩,5164,1648,3262,277⟩
theorem ts18 : SoundFracSemi r18 402 48145 1188 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t18 : PreparedSemantic r18 396 402 48145 1188 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r18 396 402 g0 g0 g0loss 5534405427324102048 320717343794212728 9817229342406725640 618224017832938728 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts18.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_4_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2161,710⟩ ⟨5465,1798⟩) 396 402 48145 1188 402804) 23 165373671247392426 := ⟨r18,293,586,t18,by decide +kernel⟩
def r19 : Suite := ⟨⟨3980,1310,84348,6807,41,1155,550,822,1211,833,1310,4⟩,1125,1155,829,8,7,0,1126,224656,4837461,119366,4392926,108397,2674,⟨1770,6,664,76,23,59,10,104,22,2002600680059,509,159⟩,⟨71705,6,664,155,824,500,48,1800,200,100,2727,508⟩,4504,1408,2988,255⟩
theorem ts19 : SoundFracSemi r19 402 48145 1188 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t19 : PreparedSemantic r19 396 402 48145 1188 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r19 396 402 g0 g0 g0loss 5534405427324102048 320717343794212728 9817229342406725640 618224017832938728 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts19.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_4_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2161,710⟩ ⟨5465,1798⟩) 396 402 48145 1188 402804) 21 126089778816355981 := ⟨r19,333,666,t19,by decide +kernel⟩
theorem sched1_4 : Schedule (strip auxSeed1 ⟨2161,710⟩ ⟨5465,1798⟩) 402 232648034884347096 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2161,710⟩ ⟨5465,1798⟩) 396 402 48145 1188 402804) := schedule (strip auxSeed1 ⟨2161,710⟩ ⟨5465,1798⟩) 402 232648034884347096 90498645671154880 [⟨24,4002052,217908599016491258⟩,⟨23,12051372,165373671247392426⟩,⟨21,100000000,126089778816355981⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2161,710⟩ ⟨5465,1798⟩) 396 402 48145 1188 402804) (by decide +kernel) ⟨leaf1_4_0,leaf1_4_1,leaf1_4_2,trivial⟩
theorem leaf1_5_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5465,1798⟩ (finish auxSeed1)) 396 402 48145 1188 402804) 24 217908599016491258 := ⟨r17,273,546,t17,by decide +kernel⟩
def r20 : Suite := ⟨⟨3980,1310,84348,6807,41,1155,550,821,1211,833,1310,4⟩,1125,1155,828,8,7,0,1121,223561,4853424,119760,4406116,108722,2682,⟨1764,6,664,76,23,59,10,104,22,2002600670059,503,159⟩,⟨71469,6,664,155,812,500,48,1800,200,100,2727,508⟩,4443,1406,2983,255⟩
theorem ts20 : SoundFracSemi r20 402 48145 1188 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t20 : PreparedSemantic r20 396 402 48145 1188 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r20 396 402 g0 g0 g0loss 5534405427324102048 320717343794212728 9817229342406725640 618224017832938728 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts20.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_5_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5465,1798⟩ (finish auxSeed1)) 396 402 48145 1188 402804) 20 125124464295517725 := ⟨r20,334,668,t20,by decide +kernel⟩
theorem sched1_5 : Schedule (strip auxSeed1 ⟨5465,1798⟩ (finish auxSeed1)) 402 232648034884347096 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5465,1798⟩ (finish auxSeed1)) 396 402 48145 1188 402804) := schedule (strip auxSeed1 ⟨5465,1798⟩ (finish auxSeed1)) 402 232648034884347096 104230875631077908 [⟨24,16117396,217908599016491258⟩,⟨20,100000000,125124464295517725⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5465,1798⟩ (finish auxSeed1)) 396 402 48145 1188 402804) (by decide +kernel) ⟨leaf1_5_0,leaf1_5_1,trivial⟩
theorem f1 : windowSemantic d0 396 402 48145 1188 402804 232648034884347096 := ⟨auxSeed1,g5loss,g5ok,g5lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨340,112⟩ sched1_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,280⟩ sched1_1 (WindowCoverSemantic.more ⟨850,280⟩ ⟨1391,458⟩ sched1_2 (WindowCoverSemantic.more ⟨1391,458⟩ ⟨2161,710⟩ sched1_3 (WindowCoverSemantic.more ⟨2161,710⟩ ⟨5465,1798⟩ sched1_4 (WindowCoverSemantic.last ⟨5465,1798⟩ sched1_5)))))⟩
def g8 : Grid := ⟨5887,1936,4327,⟨4619688120,31521020925840,11629534353360,497989577152622112⟩,68870531585700⟩
theorem g8ok : Ready g8 := Ready.ok _ (by decide +kernel)
def g8loss : ℤ := 492063101220725760
theorem g8lossok : GoodLoss g8 g8loss := checkLossFull_ok _ _ g8ok (by decide +kernel)
def auxSeed2 : Seed := ⟨g8,5957,1675176,1686707⟩
theorem auxSeed2s : SafePlus auxSeed2 g8loss 396 402 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e32 : Band.Earn 5887 1936 1718 84348 29298708365344512984 := approveClipFast 5887 1936 1718 84348 0 3518 4028 29298708365344512984 (by decide +kernel)
theorem e33 : Band.Earn 5887 1936 1718 5957 1180106774234984304 := approveClipFast 5887 1936 1718 5957 0 2007 4028 1180106774234984304 (by decide +kernel)
theorem e34 : Band.Earn 5887 1936 1232 84348 46434965096526271056 := approveClipFast 5887 1936 1232 84348 49 2060 4514 46434965096526271056 (by decide +kernel)
theorem e35 : Band.Earn 5887 1936 1232 5957 2048821369958607768 := approveClipFast 5887 1936 1232 5957 49 1958 4514 2048821369958607768 (by decide +kernel)
def r21 : Suite := ⟨⟨5887,1936,84348,5957,41,1629,772,1337,1718,1232,1936,4⟩,1599,1629,1341,7,6,0,2323,757232,8550746,210993,7695682,189894,4685,⟨3235,6,982,125,26,72,12,133,29,2002901130070,808,259⟩,⟨131073,6,982,218,926,500,48,1800,200,100,3105,634⟩,8114,2602,3109,271⟩
theorem ts21 : SoundFracSemi r21 402 48145 1188 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t21 : PreparedSemantic r21 396 402 48145 1188 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r21 396 402 g8 g8 g8loss 29298708365344512984 1180106774234984304 46434965096526271056 2048821369958607768 g8ok g8ok g8lossok fp e32 e33 e34 e35 (by decide +kernel) P hm
  exact ts21.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 396 402 48145 1188 352152) 13 236180154831996748 := ⟨r21,292,857,t21,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨340,112⟩) 402 264572506538205573 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 396 402 48145 1188 352152) := schedule (strip auxSeed2 empty ⟨340,112⟩) 402 264572506538205573 2073512426281194 [⟨13,100000000,236180154831996748⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 396 402 48145 1188 352152) (by decide +kernel) ⟨leaf2_0_0,trivial⟩
def g9 : Grid := ⟨5547,1824,4077,⟨3864425884,24844520710724,9165384870752,369864738726899856⟩,54282475638924⟩
theorem g9ok : Ready g9 := Ready.ok _ (by decide +kernel)
def g9loss : ℤ := 365464156121785416
theorem g9lossok : GoodLoss g9 g9loss := checkLossFull_ok _ _ g9ok (by decide +kernel)
theorem e36 : Band.Earn 5547 1824 1630 84348 22732368148047169224 := approveClipFast 5547 1824 1630 84348 0 3349 3784 22732368148047169224 (by decide +kernel)
theorem e37 : Band.Earn 5547 1824 1630 5957 965901586000883472 := approveClipFast 5547 1824 1630 5957 0 2235 3784 965901586000883472 (by decide +kernel)
theorem e38 : Band.Earn 5547 1824 1161 84348 36658365500189118240 := approveClipFast 5547 1824 1161 84348 46 1942 4253 36658365500189118240 (by decide +kernel)
theorem e39 : Band.Earn 5547 1824 1161 5957 1665855882306060984 := approveClipFast 5547 1824 1161 5957 46 1942 4253 1665855882306060984 (by decide +kernel)
def r22 : Suite := ⟨⟨5547,1824,84348,5957,41,1546,747,1254,1630,1161,1824,4⟩,1516,1546,1259,7,6,0,2355,637476,7538386,186013,6809376,168024,4146,⟨3069,6,925,118,26,68,12,131,28,2002901070068,770,245⟩,⟨124351,6,925,210,939,500,48,1800,200,100,3057,618⟩,7616,2424,3119,271⟩
theorem ts22 : SoundFracSemi r22 402 48145 1188 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t22 : PreparedSemantic r22 396 402 48145 1188 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r22 396 402 g9 g9 g9loss 22732368148047169224 965901586000883472 36658365500189118240 1665855882306060984 g9ok g9ok g9lossok fp e36 e37 e38 e39 (by decide +kernel) P hm
  exact ts22.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,278⟩) 396 402 48145 1188 352152) 15 222080254420010251 := ⟨r22,292,799,t22,by decide +kernel⟩
def r23 : Suite := ⟨⟨5547,1824,84348,5957,41,1546,733,1254,1630,1161,1824,4⟩,1516,1546,1258,7,6,0,2010,655044,7675616,189399,6928681,170968,4218,⟨3014,6,925,118,25,67,12,130,28,2002801070067,769,245⟩,⟨122128,6,925,209,915,500,48,1800,200,100,3051,616⟩,7599,2422,3091,269⟩
theorem ts23 : SoundFracSemi r23 402 48145 1188 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t23 : PreparedSemantic r23 396 402 48145 1188 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r23 396 402 g9 g9 g9loss 22732368148047169224 965901586000883472 36658365500189118240 1665855882306060984 g9ok g9ok g9lossok fp e36 e37 e38 e39 (by decide +kernel) P hm
  exact ts23.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,278⟩) 396 402 48145 1188 352152) 14 217985648016006443 := ⟨r23,292,813,t23,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨340,112⟩ ⟨850,278⟩) 402 264572506538205573 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,278⟩) 396 402 48145 1188 352152) := schedule (strip auxSeed2 ⟨340,112⟩ ⟨850,278⟩) 402 264572506538205573 8436417476350231 [⟨15,6257659,222080254420010251⟩,⟨14,100000000,217985648016006443⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,278⟩) 396 402 48145 1188 352152) (by decide +kernel) ⟨leaf2_1_0,leaf2_1_1,trivial⟩
def g10 : Grid := ⟨5037,1658,3702,⟨2899580100,16929839779750,6250845538490,228812100216712128⟩,36975139283700⟩
theorem g10ok : Ready g10 := Ready.ok _ (by decide +kernel)
def g10loss : ℤ := 226082935246458624
theorem g10lossok : GoodLoss g10 g10loss := checkLossFull_ok _ _ g10ok (by decide +kernel)
theorem e40 : Band.Earn 5037 1658 1494 84348 15176049374267919936 := approveClipFast 5037 1658 1494 84348 0 3081 3422 15176049374267919936 (by decide +kernel)
theorem e41 : Band.Earn 5037 1658 1494 5957 671106155862016584 := approveClipFast 5037 1658 1494 5957 0 2579 3422 671106155862016584 (by decide +kernel)
theorem e42 : Band.Earn 5037 1658 1054 84348 25042750473155104008 := approveClipFast 5037 1658 1054 84348 43 1761 3862 25042750473155104008 (by decide +kernel)
theorem e43 : Band.Earn 5037 1658 1054 5957 1197735907753624104 := approveClipFast 5037 1658 1054 5957 43 1761 3862 1197735907753624104 (by decide +kernel)
def r24 : Suite := ⟨⟨5037,1658,84348,5957,41,1418,699,1126,1494,1054,1658,4⟩,1388,1418,1131,7,6,0,1785,482307,6183953,152591,5620313,138683,3422,⟨2806,6,840,107,26,63,12,126,26,2002900970063,705,223⟩,⟨113713,6,840,199,932,500,48,1800,200,100,2991,596⟩,6806,2154,3129,270⟩
theorem ts24 : SoundFracSemi r24 402 48145 1188 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t24 : PreparedSemantic r24 396 402 48145 1188 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r24 396 402 g10 g10 g10loss 15176049374267919936 671106155862016584 25042750473155104008 1197735907753624104 g10ok g10ok g10lossok fp e40 e41 e42 e43 (by decide +kernel) P hm
  exact ts24.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,278⟩ ⟨1137,374⟩) 396 402 48145 1188 352152) 17 199166849420736916 := ⟨r24,292,719,t24,by decide +kernel⟩
def r25 : Suite := ⟨⟨5037,1658,84348,5957,41,1418,673,1126,1494,1054,1658,4⟩,1388,1418,1131,7,6,0,1892,511606,6417292,158349,5823537,143698,3545,⟨2704,6,840,107,25,61,12,122,26,2002800970061,701,223⟩,⟨109578,6,840,196,901,500,48,1800,200,100,2973,590⟩,6750,2148,3071,265⟩
theorem ts25 : SoundFracSemi r25 402 48145 1188 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t25 : PreparedSemantic r25 396 402 48145 1188 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r25 396 402 g10 g10 g10loss 15176049374267919936 671106155862016584 25042750473155104008 1197735907753624104 g10ok g10ok g10lossok fp e40 e41 e42 e43 (by decide +kernel) P hm
  exact ts25.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,278⟩ ⟨1137,374⟩) 396 402 48145 1188 352152) 16 191397358200235679 := ⟨r25,292,745,t25,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨850,278⟩ ⟨1137,374⟩) 402 264572506538205573 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,278⟩ ⟨1137,374⟩) 396 402 48145 1188 352152) := schedule (strip auxSeed2 ⟨850,278⟩ ⟨1137,374⟩) 402 264572506538205573 12984420910264609 [⟨17,5560970,199166849420736916⟩,⟨16,100000000,191397358200235679⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,278⟩ ⟨1137,374⟩) 396 402 48145 1188 352152) (by decide +kernel) ⟨leaf2_2_0,leaf2_2_1,trivial⟩
theorem e44 : Band.Earn 4750 1562 1414 84348 11870768784112638480 := approveClipFast 4750 1562 1414 84348 0 2922 3222 11870768784112638480 (by decide +kernel)
theorem e45 : Band.Earn 4750 1562 1414 5957 524677194027437832 := approveClipFast 4750 1562 1414 5957 0 2770 3222 524677194027437832 (by decide +kernel)
theorem e46 : Band.Earn 4750 1562 994 5957 973141598142621288 := approveClipFast 4750 1562 994 5957 40 1662 3642 973141598142621288 (by decide +kernel)
def r26 : Suite := ⟨⟨4750,1562,84348,5957,41,1344,705,1052,1414,994,1562,4⟩,1314,1344,1058,7,6,0,1591,366407,5174582,127685,4734349,116822,2882,⟨2808,6,792,101,28,63,12,126,26,2003100910063,669,211⟩,⟨113762,6,792,197,982,500,48,1800,200,100,2979,592⟩,6395,2018,3224,277⟩
theorem ts26 : SoundFracSemi r26 402 48145 1188 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t26 : PreparedSemantic r26 396 402 48145 1188 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r26 396 402 g4 g4 g4loss 11870768784112638480 524677194027437832 19799955112652578728 973141598142621288 g4ok g4ok g4lossok fp e44 e45 e14 e46 (by decide +kernel) P hm
  exact ts26.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_3_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1137,374⟩ ⟨1907,626⟩) 396 402 48145 1188 352152) 19 197656653178362776 := ⟨r26,292,639,t26,by decide +kernel⟩
def r27 : Suite := ⟨⟨4750,1562,84348,5957,41,1344,638,1052,1414,994,1562,4⟩,1314,1344,1057,7,6,0,1618,436951,5743823,141731,5230711,129070,3184,⟨2529,6,792,101,25,65,11,118,26,2002800910065,661,211⟩,⟨102488,6,792,188,904,500,48,1800,200,100,2925,574⟩,6277,2004,3060,264⟩
theorem ts27 : SoundFracSemi r27 402 48145 1188 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t27 : PreparedSemantic r27 396 402 48145 1188 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r27 396 402 g4 g4 g4loss 11870768784112638480 524677194027437832 19799955112652578728 973141598142621288 g4ok g4ok g4lossok fp e44 e45 e14 e46 (by decide +kernel) P hm
  exact ts27.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_3_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1137,374⟩ ⟨1907,626⟩) 396 402 48145 1188 352152) 17 177072444863303188 := ⟨r27,292,706,t27,by decide +kernel⟩
theorem sched2_3 : Schedule (strip auxSeed2 ⟨1137,374⟩ ⟨1907,626⟩) 402 264572506538205573 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1137,374⟩ ⟨1907,626⟩) 396 402 48145 1188 352152) := schedule (strip auxSeed2 ⟨1137,374⟩ ⟨1907,626⟩) 402 264572506538205573 34221573652311249 [⟨19,10030284,197656653178362776⟩,⟨17,100000000,177072444863303188⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1137,374⟩ ⟨1907,626⟩) 396 402 48145 1188 352152) (by decide +kernel) ⟨leaf2_3_0,leaf2_3_1,trivial⟩
theorem e47 : Band.Earn 3980 1310 1199 84348 5703258373160054040 := approveClipFast 3980 1310 1199 84348 0 2490 2685 5703258373160054040 (by decide +kernel)
theorem e48 : Band.Earn 3980 1310 1199 5957 271952219482604280 := approveClipFast 3980 1310 1199 5957 0 2490 2685 271952219482604280 (by decide +kernel)
theorem e49 : Band.Earn 3980 1310 833 5957 517385048437551528 := approveClipFast 3980 1310 833 5957 34 1392 3051 517385048437551528 (by decide +kernel)
def r28 : Suite := ⟨⟨3980,1310,84348,5957,41,1141,623,882,1199,833,1310,4⟩,1111,1141,889,6,5,0,1152,229557,3064469,75617,2890103,71314,1759,⟨2793,6,664,97,29,63,12,125,26,2003200870063,647,203⟩,⟨113190,6,664,196,995,500,48,1800,200,100,2973,590⟩,6310,1980,3512,296⟩
theorem ts28 : SoundFracSemi r28 402 48145 1188 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t28 : PreparedSemantic r28 396 402 48145 1188 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r28 396 402 g0 g0 g0loss 5703258373160054040 271952219482604280 9817229342406725640 517385048437551528 g0ok g0ok g0lossok fp e47 e48 e18 e49 (by decide +kernel) P hm
  exact ts28.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_4_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1907,626⟩ ⟨5239,1724⟩) 396 402 48145 1188 352152) 22 217757041558545720 := ⟨r28,259,518,t28,by decide +kernel⟩
def r29 : Suite := ⟨⟨3980,1310,84348,5957,41,1141,543,849,1199,833,1310,4⟩,1111,1141,855,7,6,0,1137,260923,4080662,100692,3761423,92814,2290,⟨2098,6,664,85,25,55,11,107,23,2002800760055,560,179⟩,⟨85003,6,664,169,890,500,48,1800,200,100,2811,536⟩,5152,1648,3043,259⟩
theorem ts29 : SoundFracSemi r29 402 48145 1188 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t29 : PreparedSemantic r29 396 402 48145 1188 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r29 396 402 g0 g0 g0loss 5703258373160054040 271952219482604280 9817229342406725640 517385048437551528 g0ok g0ok g0lossok fp e47 e48 e18 e49 (by decide +kernel) P hm
  exact ts29.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_4_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1907,626⟩ ⟨5239,1724⟩) 396 402 48145 1188 352152) 20 143737608858900298 := ⟨r29,292,598,t29,by decide +kernel⟩
theorem sched2_4 : Schedule (strip auxSeed2 ⟨1907,626⟩ ⟨5239,1724⟩) 402 264572506538205573 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1907,626⟩ ⟨5239,1724⟩) 396 402 48145 1188 352152) := schedule (strip auxSeed2 ⟨1907,626⟩ ⟨5239,1724⟩) 402 264572506538205573 102345423641630978 [⟨22,8715808,217757041558545720⟩,⟨20,100000000,143737608858900298⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1907,626⟩ ⟨5239,1724⟩) 396 402 48145 1188 352152) (by decide +kernel) ⟨leaf2_4_0,leaf2_4_1,trivial⟩
theorem leaf2_5_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5239,1724⟩ (finish auxSeed2)) 396 402 48145 1188 352152) 22 217757041558545720 := ⟨r28,259,518,t28,by decide +kernel⟩
theorem leaf2_5_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5239,1724⟩ (finish auxSeed2)) 396 402 48145 1188 352152) 20 143737608858900298 := ⟨r29,292,598,t29,by decide +kernel⟩
theorem sched2_5 : Schedule (strip auxSeed2 ⟨5239,1724⟩ (finish auxSeed2)) 402 264572506538205573 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5239,1724⟩ (finish auxSeed2)) 396 402 48145 1188 352152) := schedule (strip auxSeed2 ⟨5239,1724⟩ (finish auxSeed2)) 402 264572506538205573 117873364291833494 [⟨22,8715808,217757041558545720⟩,⟨20,100000000,143737608858900298⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5239,1724⟩ (finish auxSeed2)) 396 402 48145 1188 352152) (by decide +kernel) ⟨leaf2_5_0,leaf2_5_1,trivial⟩
theorem f2 : windowSemantic d0 396 402 48145 1188 352152 264572506538205573 := ⟨auxSeed2,g8loss,g8ok,g8lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨340,112⟩ sched2_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,278⟩ sched2_1 (WindowCoverSemantic.more ⟨850,278⟩ ⟨1137,374⟩ sched2_2 (WindowCoverSemantic.more ⟨1137,374⟩ ⟨1907,626⟩ sched2_3 (WindowCoverSemantic.more ⟨1907,626⟩ ⟨5239,1724⟩ sched2_4 (WindowCoverSemantic.last ⟨5239,1724⟩ sched2_5)))))⟩
def stops : List Stop := [⟨469134,50865074135642243,214940557267409468⟩,⟨402804,33157596518704615,232648034884347096⟩,⟨352152,1233124864846138,264572506538205573⟩]
theorem gate : doorsSemantic d0 396 402 48145 1188 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨443859888418242292501,338866336555251751,1001119,[]⟩
theorem fit : fitAllPlus d0 g0loss 396 402 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 402 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[13807],[41862,41334],[48319,47923,33916]],[(0,352152),(352152,47749),(399901,2903),(402804,44846),(447650,2903),(450553,18581),(469134,26265),(495399,2903),(498302,18581),(516883,26265),(543148,2903),(546051,18581),(564632,26265),(590897,2903),(593800,18581),(612381,26265),(638646,2903),(641549,18581),(660130,26265),(686395,2903),(689298,18581),(707879,26265),(734144,2903),(737047,18581),(755628,26265),(781893,2903),(784796,18581),(803377,26265),(829642,2903),(832545,18581),(851126,26265),(877391,2903),(880294,18581),(898875,26265),(925140,2903),(928043,18581),(946624,26265),(972889,2903),(975792,18581),(994373,26265),(1020638,2903),(1023541,18581),(1042122,26265),(1068387,2903),(1071290,18581),(1089871,26265),(1116136,2903),(1119039,18581),(1137620,26265),(1163885,2903),(1166788,18581),(1185369,26265),(1211634,2903),(1214537,18581),(1233118,26265),(1259383,2903),(1262286,18581),(1280867,26265),(1307132,2903),(1310035,18581),(1328616,26265),(1354881,2903),(1357784,18581),(1376365,26265),(1402630,2903),(1405533,18581),(1424114,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 396 402 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 396 402 48145 1188 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan396to402
