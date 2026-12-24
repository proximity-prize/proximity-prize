import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2176to2200
theorem fp : FracPrice 2176 49925 6528 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,840000,591812,591812⟩
def g1 : Grid := ⟨4000,1240,2927,⟨1303852221,5999010828480,2105695556100,65504217085100352⟩,13212379851264⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1240 620 840000 107231281340424751080 := approveClipFast 4000 1240 620 840000 110 720 3289 107231281340424751080 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5751,4088139,4126642⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 2176 2200 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 4000 1312 759 840000 107761841497744082640 := approveClipFast 4000 1312 759 840000 0 890 3145 107761841497744082640 (by decide +kernel)
theorem e5 : Band.Earn 4000 1312 759 5751 546125803658836704 := approveClipFast 4000 1312 759 5751 0 890 3145 546125803658836704 (by decide +kernel)
theorem e6 : Band.Earn 4000 1240 620 5751 553693045244272920 := approveClipFast 4000 1240 620 5751 110 720 3289 553693045244272920 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1312,840000,5751,8,743,364,638,759,620,1240,6⟩,735,735,641,12,12,1,12142,175707,3462868,452791,4376692,572279,74829,⟨2494,6,667,55,48,50,14,132,24,3005400500010,429,127⟩,⟨19069,6,667,82,364,177,21,399,61,30,888,223⟩,5115,1514,1414,140⟩
theorem ts1 : SoundFracSemi r1 2200 49925 6528 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 2176 2200 49925 6528 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 2176 2200 g0 g1 g0loss 107761841497744082640 546125803658836704 107231281340424751080 553693045244272920 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2176 2200 49925 6528 693000) 32 114908593928423045 := ⟨r1,105,379,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1770,726⟩) 2200 128340242440571014 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2176 2200 49925 6528 693000) := schedule (strip auxSeed1 empty ⟨1770,726⟩) 2200 128340242440571014 4265011577072123 [⟨32,100000000,114908593928423045⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2176 2200 49925 6528 693000) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2176 2200 49925 6528 693000) 32 114908593928423045 := ⟨r1,105,379,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2200 128340242440571014 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2176 2200 49925 6528 693000) := schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2200 128340242440571014 8533851708833450 [⟨32,100000000,114908593928423045⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2176 2200 49925 6528 693000) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2176 2200 49925 6528 693000) 32 114908593928423045 := ⟨r1,105,379,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2200 128340242440571014 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2176 2200 49925 6528 693000) := schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2200 128340242440571014 12802691840594778 [⟨32,100000000,114908593928423045⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2176 2200 49925 6528 693000) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 2176 2200 49925 6528 693000 128340242440571014 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched1_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched1_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched1_2))⟩
def g2 : Grid := ⟨4000,1220,2923,⟨1265931511,5812716233090,2012371239450,63762102039975456⟩,12824852143932⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
theorem e9 : Band.Earn 4000 1220 610 840000 104867761900684811904 := approveClipFast 4000 1220 610 840000 110 720 3301 104867761900684811904 (by decide +kernel)
def auxSeed4 : Seed := ⟨g0,4869,3807172,3842576⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 2176 2200 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e14 : Band.Earn 4000 1312 733 840000 109715530210461610056 := approveClipFast 4000 1312 733 840000 20 890 3171 109715530210461610056 (by decide +kernel)
theorem e15 : Band.Earn 4000 1312 733 4869 442979725685953176 := approveClipFast 4000 1312 733 4869 20 890 3171 442979725685953176 (by decide +kernel)
theorem e16 : Band.Earn 4000 1220 610 4869 431554455179265744 := approveClipFast 4000 1220 610 4869 110 720 3301 431554455179265744 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,840000,4869,8,721,355,636,733,610,1220,6⟩,715,721,639,10,9,0,12410,179616,2664881,348449,2664881,351512,45962,⟨3241,6,667,65,52,54,15,135,29,3005900590011,486,149⟩,⟨24780,6,667,97,371,198,22,454,65,32,1033,257⟩,4708,1444,1483,165⟩
theorem ts4 : SoundFracSemi r4 2200 49925 6528 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 2176 2200 49925 6528 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 2176 2200 g0 g2 g0loss 109715530210461610056 442979725685953176 104867761900684811904 431554455179265744 g0ok g2ok g0lossok fp e14 e15 e9 e16 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2176 2200 49925 6528 561000) 28 151425657703461868 := ⟨r4,85,366,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 2200 171043384522066197 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2176 2200 49925 6528 561000) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 2200 171043384522066197 6284461070369464 [⟨28,100000000,151425657703461868⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2176 2200 49925 6528 561000) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2176 2200 49925 6528 561000) 28 151425657703461868 := ⟨r4,85,366,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2200 171043384522066197 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2176 2200 49925 6528 561000) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2200 171043384522066197 12574563486012042 [⟨28,100000000,151425657703461868⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2176 2200 49925 6528 561000) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2176 2200 49925 6528 561000) 28 151425657703461868 := ⟨r4,85,366,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2200 171043384522066197 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2176 2200 49925 6528 561000) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2200 171043384522066197 18864665901654620 [⟨28,100000000,151425657703461868⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2176 2200 49925 6528 561000) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 2176 2200 49925 6528 561000 171043384522066197 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4444,3631976,3665448⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 2176 2200 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e17 : Band.Earn 4000 1312 711 840000 111392240887807706880 := approveClipFast 4000 1312 711 840000 50 890 3193 111392240887807706880 (by decide +kernel)
theorem e18 : Band.Earn 4000 1312 711 4444 395293820959100736 := approveClipFast 4000 1312 711 4444 50 890 3193 395293820959100736 (by decide +kernel)
theorem e19 : Band.Earn 4000 1240 620 4444 386563557643088040 := approveClipFast 4000 1240 620 4444 110 720 3289 386563557643088040 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,840000,4444,8,708,353,636,711,620,1240,6⟩,702,708,639,9,8,0,12497,180889,2120051,277209,2120051,283893,37120,⟨4073,6,667,72,60,58,16,152,31,4006500670013,551,165⟩,⟨31148,6,667,109,414,196,24,484,71,34,1135,287⟩,5475,1640,1589,176⟩
theorem ts5 : SoundFracSemi r5 2200 49925 6528 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 2176 2200 49925 6528 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 2176 2200 g0 g1 g0loss 111392240887807706880 395293820959100736 107231281340424751080 386563557643088040 g0ok g1ok g0lossok fp e17 e18 e2 e19 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2176 2200 49925 6528 475200) 26 192615445477042723 := ⟨r5,72,355,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 2200 216824720174874922 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2176 2200 49925 6528 475200) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 2200 216824720174874922 7787010163351159 [⟨26,100000000,192615445477042723⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2176 2200 49925 6528 475200) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2176 2200 49925 6528 475200) 26 192615445477042723 := ⟨r5,72,355,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2200 216824720174874922 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2176 2200 49925 6528 475200) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2200 216824720174874922 15581010458789193 [⟨26,100000000,192615445477042723⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2176 2200 49925 6528 475200) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2176 2200 49925 6528 475200) 26 192615445477042723 := ⟨r5,72,355,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2200 216824720174874922 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2176 2200 49925 6528 475200) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2200 216824720174874922 23375010754227227 [⟨26,100000000,192615445477042723⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2176 2200 49925 6528 475200) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 2176 2200 49925 6528 475200 216824720174874922 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4240,3535410,3567817⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2176 2200 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 4000 1312 709 840000 111544902508648556160 := approveClipFast 4000 1312 709 840000 50 890 3195 111544902508648556160 (by decide +kernel)
theorem e21 : Band.Earn 4000 1312 709 4240 368876764899803520 := approveClipFast 4000 1312 709 4240 50 890 3195 368876764899803520 (by decide +kernel)
theorem e22 : Band.Earn 4000 1240 620 4240 360477547336552680 := approveClipFast 4000 1240 620 4240 110 720 3289 360477547336552680 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,840000,4240,8,700,346,635,709,620,1240,6⟩,694,700,638,8,7,0,12740,184421,1870628,244596,1870628,252752,33048,⟨4616,6,667,79,61,64,16,161,33,4006800720013,590,181⟩,⟨35301,6,667,118,423,206,25,514,76,36,1219,310⟩,5978,1834,1652,183⟩
theorem ts6 : SoundFracSemi r6 2200 49925 6528 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2176 2200 49925 6528 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2176 2200 g0 g1 g0loss 111544902508648556160 368876764899803520 107231281340424751080 360477547336552680 g0ok g1ok g0lossok fp e20 e21 e2 e22 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2176 2200 49925 6528 429000) 24 225484903168336371 := ⟨r6,65,354,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 2200 255864239780897404 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2176 2200 49925 6528 429000) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 2200 255864239780897404 9809390146895415 [⟨24,100000000,225484903168336371⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2176 2200 49925 6528 429000) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2176 2200 49925 6528 429000) 24 225484903168336371 := ⟨r6,65,354,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2200 255864239780897404 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2176 2200 49925 6528 429000) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2200 255864239780897404 19627585847062252 [⟨24,100000000,225484903168336371⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2176 2200 49925 6528 429000) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2176 2200 49925 6528 429000) 24 225484903168336371 := ⟨r6,65,354,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2200 255864239780897404 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2176 2200 49925 6528 429000) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2200 255864239780897404 29445781547229089 [⟨24,100000000,225484903168336371⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2176 2200 49925 6528 429000) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2176 2200 49925 6528 429000 255864239780897404 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨693000,137424623649812697,128340242440571014⟩,⟨561000,94721481568317514,171043384522066197⟩,⟨475200,48940145915508789,216824720174874922⟩,⟨429000,9900626309486307,255864239780897404⟩]
theorem gate : doorsSemantic d0 2176 2200 49925 6528 stops := ⟨f1,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨460090336622167916545,350721160356390913,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 2176 2200 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2200 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[27562],[47128,43690],[58794,56661,46086],[66592,64947,57469,45023]],[(0,429000),(429000,47749),(476749,47749),(524498,47749),(572247,47749),(619996,47749),(667745,25255),(693000,22494),(715494,25255),(740749,22494),(763243,25255),(788498,22494),(810992,47749),(858741,47749),(906490,190996),(1097486,2130981680)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2176 2200 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2176 2200 49925 6528 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2176to2200
