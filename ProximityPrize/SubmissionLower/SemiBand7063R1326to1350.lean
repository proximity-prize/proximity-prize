import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1326to1350
theorem fp : FracPrice 1326 49075 3978 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,420000,590592,590592⟩
def g1 : Grid := ⟨4000,1276,2933,⟨1373183523,6341037574554,2280210678702,68679467117232480⟩,13909470669600⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,6500,2833403,2873877⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 1326 1350 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4000 1312 849 420000 50096418172228586664 := approveClipFast 4000 1312 849 420000 0 1070 3055 50096418172228586664 (by decide +kernel)
theorem e1 : Band.Earn 4000 1312 849 6500 590560823747882664 := approveClipFast 4000 1312 849 6500 0 1070 3055 590560823747882664 (by decide +kernel)
theorem e2 : Band.Earn 4000 1276 638 420000 55635157359472014288 := approveClipFast 4000 1276 638 420000 100 760 3269 55635157359472014288 (by decide +kernel)
theorem e3 : Band.Earn 4000 1276 638 6500 674485883653374288 := approveClipFast 4000 1276 638 6500 100 760 3269 674485883653374288 (by decide +kernel)
def r0 : Suite := ⟨⟨4000,1312,420000,6500,13,813,397,648,849,638,1276,5⟩,802,813,652,13,12,0,5461,163531,4054661,328669,4054661,356664,28911,⟨2130,6,667,51,44,78,9,114,25,12,417,125⟩,⟨26271,7,656,87,520,276,18,387,78,39,993,250⟩,4000,1312,1765,169⟩
theorem ts0 : SoundFracSemi r0 1350 49075 3978 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 1326 1350 49075 3978 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 1326 1350 g0 g1 g0loss 50096418172228586664 590560823747882664 55635157359472014288 674485883653374288 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 1326 1350 49075 3978 668250) 24 121771581327575655 := ⟨r0,165,416,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1770,726⟩) 1350 151770185572394086 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 1326 1350 49075 3978 668250) := schedule (strip auxSeed0 empty ⟨1770,726⟩) 1350 151770185572394086 9684667767624286 [⟨24,100000000,121771581327575655⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 1326 1350 49075 3978 668250) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1326 1350 49075 3978 668250) 24 121771581327575655 := ⟨r0,165,416,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1350 151770185572394086 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1326 1350 49075 3978 668250) := schedule (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1350 151770185572394086 19378029129515573 [⟨24,100000000,121771581327575655⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1326 1350 49075 3978 668250) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1326 1350 49075 3978 668250) 24 121771581327575655 := ⟨r0,165,416,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1350 151770185572394086 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1326 1350 49075 3978 668250) := schedule (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1350 151770185572394086 29071390491406861 [⟨24,100000000,121771581327575655⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1326 1350 49075 3978 668250) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 1326 1350 49075 3978 668250 151770185572394086 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched0_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched0_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched0_2))⟩
theorem e4 : Band.Earn 4000 1312 825 420000 51142875143516395848 := approveClipFast 4000 1312 825 420000 0 1070 3079 51142875143516395848 (by decide +kernel)
theorem e5 : Band.Earn 4000 1312 825 5450 476606223955656648 := approveClipFast 4000 1312 825 5450 0 1070 3079 476606223955656648 (by decide +kernel)
theorem e6 : Band.Earn 4000 1276 638 5450 534924323678502288 := approveClipFast 4000 1276 638 5450 100 760 3269 534924323678502288 (by decide +kernel)
def auxSeed2 : Seed := ⟨g0,5450,2672281,2709840⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 1326 1350 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,420000,5450,13,792,380,664,825,638,1276,5⟩,781,792,668,10,9,0,6320,189506,2970262,240768,2970262,266951,21638,⟨2907,6,667,64,47,75,11,115,31,3005500560015,448,147⟩,⟨35862,6,667,111,533,282,21,453,89,45,1116,309⟩,4286,1408,1888,180⟩
theorem ts2 : SoundFracSemi r2 1350 49075 3978 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 1326 1350 49075 3978 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 1326 1350 g0 g1 g0loss 51142875143516395848 476606223955656648 55635157359472014288 534924323678502288 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1326 1350 49075 3978 518400) 21 145911316078458573 := ⟨r2,128,412,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 1350 189693479198647013 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1326 1350 49075 3978 518400) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 1350 189693479198647013 14211394991465952 [⟨21,100000000,145911316078458573⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1326 1350 49075 3978 518400) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1326 1350 49075 3978 518400) 21 145911316078458573 := ⟨r2,128,412,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1350 189693479198647013 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1326 1350 49075 3978 518400) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1350 189693479198647013 28435547065052670 [⟨21,100000000,145911316078458573⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1326 1350 49075 3978 518400) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1326 1350 49075 3978 518400) 21 145911316078458573 := ⟨r2,128,412,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1350 189693479198647013 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1326 1350 49075 3978 518400) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1350 189693479198647013 42659699138639388 [⟨21,100000000,145911316078458573⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1326 1350 49075 3978 518400) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 1326 1350 49075 3978 518400 189693479198647013 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def auxSeed4 : Seed := ⟨g0,4850,2548896,2584221⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 1326 1350 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 4000 1312 805 420000 51979697657749520856 := approveClipFast 4000 1312 805 420000 0 1070 3099 51979697657749520856 (by decide +kernel)
theorem e8 : Band.Earn 4000 1312 805 4850 411527592197951256 := approveClipFast 4000 1312 805 4850 0 1070 3099 411527592197951256 (by decide +kernel)
theorem e9 : Band.Earn 4000 1276 638 4850 455174860835718288 := approveClipFast 4000 1276 638 4850 100 760 3269 455174860835718288 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,420000,4850,13,777,383,669,805,638,1276,5⟩,766,777,673,8,7,0,6411,192270,2306858,186993,2306858,211323,17129,⟨3743,6,667,78,50,82,12,137,32,3005600700016,554,175⟩,⟨46175,6,667,129,551,331,22,535,96,48,1306,352⟩,5526,1746,2021,192⟩
theorem ts4 : SoundFracSemi r4 1350 49075 3978 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 1326 1350 49075 3978 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 1326 1350 g0 g1 g0loss 51979697657749520856 411527592197951256 55635157359472014288 455174860835718288 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1326 1350 49075 3978 437400) 20 199139262685530880 := ⟨r4,108,394,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 1350 249393032361130285 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1326 1350 49075 3978 437400) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 1350 249393032361130285 16339804974530770 [⟨20,100000000,199139262685530880⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1326 1350 49075 3978 437400) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1326 1350 49075 3978 437400) 20 199139262685530880 := ⟨r4,108,394,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1350 249393032361130285 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1326 1350 49075 3978 437400) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1350 249393032361130285 32694277631862739 [⟨20,100000000,199139262685530880⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1326 1350 49075 3978 437400) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1326 1350 49075 3978 437400) 20 199139262685530880 := ⟨r4,108,394,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1350 249393032361130285 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1326 1350 49075 3978 437400) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1350 249393032361130285 49048750289194709 [⟨20,100000000,199139262685530880⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1326 1350 49075 3978 437400) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 1326 1350 49075 3978 437400 249393032361130285 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed6 : Seed := ⟨g0,5050,2593282,2629410⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 1326 1350 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 813 420000 51648803900266956480 := approveClipFast 4000 1312 813 420000 0 1070 3091 51648803900266956480 (by decide +kernel)
theorem e11 : Band.Earn 4000 1312 813 5050 432943936983924480 := approveClipFast 4000 1312 813 5050 0 1070 3091 432943936983924480 (by decide +kernel)
theorem e12 : Band.Earn 4000 1276 638 5050 481758015116646288 := approveClipFast 4000 1276 638 5050 100 760 3269 481758015116646288 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,420000,5050,13,782,377,680,813,638,1276,5⟩,771,782,683,8,7,0,5492,207003,2240867,181643,2240867,206476,16736,⟨3854,6,667,78,51,84,12,141,32,3005800700016,558,175⟩,⟨47535,6,667,131,558,341,22,544,98,48,1327,358⟩,5572,1748,2093,198⟩
theorem ts6 : SoundFracSemi r6 1350 49075 3978 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1326 1350 49075 3978 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1326 1350 g0 g1 g0loss 51648803900266956480 432943936983924480 55635157359472014288 481758015116646288 g0ok g1ok g0lossok fp e10 e11 e2 e12 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1326 1350 49075 3978 413100) 20 214033700992569663 := ⟨r6,102,405,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 1350 264287470668169068 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1326 1350 49075 3978 413100) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 1350 264287470668169068 16339804974530770 [⟨20,100000000,214033700992569663⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1326 1350 49075 3978 413100) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1326 1350 49075 3978 413100) 20 214033700992569663 := ⟨r6,102,405,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1350 264287470668169068 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1326 1350 49075 3978 413100) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1350 264287470668169068 32694277631862739 [⟨20,100000000,214033700992569663⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1326 1350 49075 3978 413100) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1326 1350 49075 3978 413100) 20 214033700992569663 := ⟨r6,102,405,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1350 264287470668169068 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1326 1350 49075 3978 413100) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1350 264287470668169068 49048750289194709 [⟨20,100000000,214033700992569663⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1326 1350 49075 3978 413100) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 1326 1350 49075 3978 413100 264287470668169068 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨668250,113994680517989625,151770185572394086⟩,⟨518400,76071386891736698,189693479198647013⟩,⟨437400,16371833729253426,249393032361130285⟩,⟨413100,1477395422214643,264287470668169068⟩]
theorem gate : doorsSemantic d0 1326 1350 49075 3978 stops := ⟨f0,f2,f4,f6,trivial⟩
def ticket : Ticket := ⟨454240476375623122945,346262425412378113,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 1326 1350 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1350 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[14566],[32780,31754],[54867,54508,50589],[62823,62549,59646,43453]],[(0,413100),(413100,47749),(460849,47749),(508598,9802),(518400,37947),(556347,9802),(566149,37947),(604096,47749),(651845,24300),(676145,23449),(699594,24300),(723894,23449),(747343,24300),(771643,23449),(795092,47749),(842841,286494),(1129335,2130954980)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1326 1350 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1326 1350 49075 3978 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1326to1350
