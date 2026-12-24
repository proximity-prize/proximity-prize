import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2201to2225
theorem fp : FracPrice 2201 49950 6603 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,840000,591751,591751⟩
def g2 : Grid := ⟨4000,1240,2927,⟨1303852221,5999010828480,2105695556100,65504217085100352⟩,13212379851264⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed2 : Seed := ⟨g0,5407,4028430,4065845⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 2201 2225 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 4000 1312 727 840000 110173856952390878160 := approveClipFast 4000 1312 727 840000 35 890 3177 110173856952390878160 (by decide +kernel)
theorem e8 : Band.Earn 4000 1312 727 5407 516069143471895264 := approveClipFast 4000 1312 727 5407 35 890 3177 516069143471895264 (by decide +kernel)
theorem e9 : Band.Earn 4000 1240 620 840000 107231281340424751080 := approveClipFast 4000 1240 620 840000 110 720 3289 107231281340424751080 (by decide +kernel)
theorem e10 : Band.Earn 4000 1240 620 5407 509704871001879960 := approveClipFast 4000 1240 620 5407 110 720 3289 509704871001879960 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,840000,5407,8,734,371,637,727,620,1240,6⟩,726,726,640,11,11,1,12034,170328,3034961,401198,3871317,511757,67650,⟨2845,6,667,60,50,47,15,129,26,3005400560011,462,137⟩,⟨21522,6,667,88,374,173,21,390,61,30,915,235⟩,5636,1672,1456,143⟩
theorem ts2 : SoundFracSemi r2 2225 49950 6603 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 2201 2225 49950 6603 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 2201 2225 g0 g2 g0loss 110173856952390878160 516069143471895264 107231281340424751080 509704871001879960 g0ok g2ok g0lossok fp e7 e8 e9 e10 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2201 2225 49950 6603 647475) 32 131552563010037373 := ⟨r2,97,363,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 2225 144989122359391866 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2201 2225 49950 6603 647475) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 2225 144989122359391866 4266611767165700 [⟨32,100000000,131552563010037373⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2201 2225 49950 6603 647475) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2201 2225 49950 6603 647475) 32 131552563010037373 := ⟨r2,97,363,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2225 144989122359391866 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2201 2225 49950 6603 647475) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2225 144989122359391866 8537053525456398 [⟨32,100000000,131552563010037373⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2201 2225 49950 6603 647475) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2201 2225 49950 6603 647475) 32 131552563010037373 := ⟨r2,97,363,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2225 144989122359391866 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2201 2225 49950 6603 647475) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2225 144989122359391866 12807495283747096 [⟨32,100000000,131552563010037373⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2201 2225 49950 6603 647475) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 2201 2225 49950 6603 647475 144989122359391866 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def auxSeed4 : Seed := ⟨g0,4840,3832948,3868231⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 2201 2225 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e14 : Band.Earn 4000 1312 711 840000 111392240887807706880 := approveClipFast 4000 1312 711 840000 50 890 3193 111392240887807706880 (by decide +kernel)
theorem e15 : Band.Earn 4000 1312 711 4840 447899260975655040 := approveClipFast 4000 1312 711 4840 50 890 3193 447899260975655040 (by decide +kernel)
theorem e16 : Band.Earn 4000 1240 620 4840 437201107061656680 := approveClipFast 4000 1240 620 4840 110 720 3289 437201107061656680 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,840000,4840,8,719,364,636,711,620,1240,6⟩,713,719,639,10,9,0,12283,173883,2535521,335176,2535521,342903,45329,⟨3406,6,667,65,55,50,16,134,30,3006200590012,485,151⟩,⟨25761,6,667,99,377,189,22,436,65,32,1027,261⟩,4703,1466,1508,166⟩
theorem ts4 : SoundFracSemi r4 2225 49950 6603 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 2201 2225 49950 6603 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 2201 2225 g0 g2 g0loss 111392240887807706880 447899260975655040 107231281340424751080 437201107061656680 g0ok g2ok g0lossok fp e14 e15 e9 e16 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2201 2225 49950 6603 554025) 29 159132492413109572 := ⟨r4,83,355,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 2225 176897245119518340 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2201 2225 49950 6603 554025) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 2225 176897245119518340 5678860262097547 [⟨29,100000000,159132492413109572⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2201 2225 49950 6603 554025) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2201 2225 49950 6603 554025) 29 159132492413109572 := ⟨r4,83,355,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2225 176897245119518340 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2201 2225 49950 6603 554025) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2225 176897245119518340 11362818242382466 [⟨29,100000000,159132492413109572⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2201 2225 49950 6603 554025) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2201 2225 49950 6603 554025) 29 159132492413109572 := ⟨r4,83,355,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2225 176897245119518340 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2201 2225 49950 6603 554025) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2225 176897245119518340 17046776222667384 [⟨29,100000000,159132492413109572⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2201 2225 49950 6603 554025) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 2201 2225 49950 6603 554025 176897245119518340 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4440,3665014,3698466⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 2201 2225 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e17 : Band.Earn 4000 1312 711 4440 394762452878125440 := approveClipFast 4000 1312 711 4440 50 890 3193 394762452878125440 (by decide +kernel)
theorem e18 : Band.Earn 4000 1240 620 4440 386052067244920680 := approveClipFast 4000 1240 620 4440 110 720 3289 386052067244920680 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,840000,4440,8,707,352,636,711,620,1240,6⟩,701,707,639,8,8,0,12819,181526,2106282,278434,2106282,288480,38134,⟨4100,6,667,79,54,58,16,149,32,3006000720013,581,177⟩,⟨31011,6,667,109,411,195,24,485,71,34,1136,287⟩,5860,1786,1585,174⟩
theorem ts5 : SoundFracSemi r5 2225 49950 6603 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 2201 2225 49950 6603 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 2201 2225 g0 g2 g0loss 111392240887807706880 394762452878125440 107231281340424751080 386052067244920680 g0ok g2ok g0lossok fp e14 e17 e9 e18 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2201 2225 49950 6603 473925) 26 205880775733195867 := ⟨r5,71,355,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 2225 230098980931660118 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2201 2225 49950 6603 473925) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 2225 230098980931660118 7789931772424618 [⟨26,100000000,205880775733195867⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2201 2225 49950 6603 473925) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2201 2225 49950 6603 473925) 26 205880775733195867 := ⟨r5,71,355,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2225 230098980931660118 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2201 2225 49950 6603 473925) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2225 230098980931660118 15586856299564424 [⟨26,100000000,205880775733195867⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2201 2225 49950 6603 473925) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2201 2225 49950 6603 473925) 26 205880775733195867 := ⟨r5,71,355,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2225 230098980931660118 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2201 2225 49950 6603 473925) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2225 230098980931660118 23383780826704231 [⟨26,100000000,205880775733195867⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2201 2225 49950 6603 473925) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 2201 2225 49950 6603 473925 230098980931660118 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4236,3567158,3599543⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2201 2225 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 703 840000 111999019303547208648 := approveClipFast 4000 1312 703 840000 50 890 3201 111999019303547208648 (by decide +kernel)
theorem e20 : Band.Earn 4000 1312 703 4236 370375868022198408 := approveClipFast 4000 1312 703 4236 50 890 3201 370375868022198408 (by decide +kernel)
theorem e21 : Band.Earn 4000 1240 620 4236 359966056938385320 := approveClipFast 4000 1240 620 4236 110 720 3289 359966056938385320 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,840000,4236,8,699,348,635,703,620,1240,6⟩,693,699,638,8,7,0,12933,183149,1837150,242856,1837150,254417,33632,⟨4700,6,667,79,63,66,16,168,33,4007000720012,597,181⟩,⟨35554,6,667,119,419,222,24,525,74,36,1236,310⟩,6060,1838,1657,181⟩
theorem ts6 : SoundFracSemi r6 2225 49950 6603 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2201 2225 49950 6603 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2201 2225 g0 g2 g0loss 111999019303547208648 370375868022198408 107231281340424751080 359966056938385320 g0ok g2ok g0lossok fp e19 e20 e9 e21 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2201 2225 49950 6603 427200) 25 230572169062974324 := ⟨r6,64,351,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 2225 257640673005037387 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2201 2225 49950 6603 427200) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 2225 257640673005037387 8723783971133008 [⟨25,100000000,230572169062974324⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2201 2225 49950 6603 427200) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2201 2225 49950 6603 427200) 25 230572169062974324 := ⟨r6,64,351,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2225 257640673005037387 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2201 2225 49950 6603 427200) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2225 257640673005037387 17455398984087765 [⟨25,100000000,230572169062974324⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2201 2225 49950 6603 427200) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2201 2225 49950 6603 427200) 25 230572169062974324 := ⟨r6,64,351,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2225 257640673005037387 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2201 2225 49950 6603 427200) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2225 257640673005037387 26187013997042523 [⟨25,100000000,230572169062974324⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2201 2225 49950 6603 427200) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2201 2225 49950 6603 427200 257640673005037387 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨647475,120775743730991845,144989122359391866⟩,⟨554025,88867620970865371,176897245119518340⟩,⟨473925,35665885158723593,230098980931660118⟩,⟨427200,8124193085346324,257640673005037387⟩]
theorem gate : doorsSemantic d0 2201 2225 49950 6603 stops := ⟨f2,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨460262957958712786945,350852731497050113,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 2201 2225 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2225 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[25785],[42380,38861],[57544,55727,48459],[63768,62299,56718,40827]],[(0,427200),(427200,47749),(474949,47749),(522698,31327),(554025,16422),(570447,47749),(618196,47749),(665945,47749),(713694,47749),(761443,47749),(809192,47749),(856941,47749),(904690,47749),(952439,47749),(1000188,47749),(1047937,95498),(1143435,2130926708)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2201 2225 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2201 2225 49950 6603 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2201to2225
