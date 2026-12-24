import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2226to2250
theorem fp : FracPrice 2226 49975 6678 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,840000,591690,591690⟩
def g1 : Grid := ⟨4000,1220,2923,⟨1265931511,5812716233090,2012371239450,63762102039975456⟩,12824852143932⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e0 : Band.Earn 4000 1312 739 840000 109266085804663111248 := approveClipFast 4000 1312 739 840000 20 890 3165 109266085804663111248 (by decide +kernel)
theorem e2 : Band.Earn 4000 1220 610 840000 104867761900684811904 := approveClipFast 4000 1220 610 840000 110 720 3301 104867761900684811904 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5656,4141702,4179918⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 2226 2250 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 4000 1312 739 5656 543186447844333392 := approveClipFast 4000 1312 739 5656 20 890 3165 543186447844333392 (by decide +kernel)
theorem e5 : Band.Earn 4000 1220 610 5656 529971703802072064 := approveClipFast 4000 1220 610 5656 110 720 3301 529971703802072064 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1312,840000,5656,8,739,370,637,739,610,1220,6⟩,731,731,640,12,12,1,12342,170966,3325833,444420,4225066,564582,75443,⟨2597,6,667,55,50,69,11,109,31,3005700490015,400,129⟩,⟨19429,6,667,83,364,157,21,365,59,30,860,223⟩,4767,1538,1415,138⟩
theorem ts1 : SoundFracSemi r1 2250 49975 6678 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 2226 2250 49975 6678 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 2226 2250 g0 g1 g0loss 109266085804663111248 543186447844333392 104867761900684811904 529971703802072064 g0ok g1ok g0lossok fp e0 e4 e2 e5 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2226 2250 49975 6678 688500) 33 115261888951636095 := ⟨r1,102,369,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1770,726⟩) 2250 127580719907632803 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2226 2250 49975 6678 688500) := schedule (strip auxSeed1 empty ⟨1770,726⟩) 2250 127580719907632803 3902573374068759 [⟨33,100000000,115261888951636095⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2226 2250 49975 6678 688500) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2226 2250 49975 6678 688500) 33 115261888951636095 := ⟨r1,102,369,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2250 127580719907632803 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2226 2250 49975 6678 688500) := schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2250 127580719907632803 7808649954476178 [⟨33,100000000,115261888951636095⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2226 2250 49975 6678 688500) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2226 2250 49975 6678 688500) 33 115261888951636095 := ⟨r1,102,369,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2250 127580719907632803 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2226 2250 49975 6678 688500) := schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2250 127580719907632803 11714726534883597 [⟨33,100000000,115261888951636095⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2226 2250 49975 6678 688500) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 2226 2250 49975 6678 688500 127580719907632803 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched1_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched1_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched1_2))⟩
def auxSeed3 : Seed := ⟨g0,5041,3944874,3980968⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 2226 2250 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e9 : Band.Earn 4000 1312 715 840000 111084980883314730624 := approveClipFast 4000 1312 715 840000 50 890 3189 111084980883314730624 (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 715 5041 472934526062142528 := approveClipFast 4000 1312 715 5041 50 890 3189 472934526062142528 (by decide +kernel)
theorem e11 : Band.Earn 4000 1220 610 5041 453063688677515664 := approveClipFast 4000 1220 610 5041 110 720 3301 453063688677515664 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,840000,5041,8,724,367,636,715,610,1220,6⟩,718,724,639,11,10,0,12414,171972,2772101,370427,2772101,381261,50946,⟨3115,6,667,60,55,79,11,129,29,3006300540015,450,141⟩,⟨23309,6,667,92,384,187,21,403,64,32,952,246⟩,4302,1348,1464,160⟩
theorem ts3 : SoundFracSemi r3 2250 49975 6678 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 2226 2250 49975 6678 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 2226 2250 g0 g1 g0loss 111084980883314730624 472934526062142528 104867761900684811904 453063688677515664 g0ok g1ok g0lossok fp e9 e10 e2 e11 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2226 2250 49975 6678 594000) 31 142252522324270007 := ⟨r3,88,357,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 2250 156960250320347209 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2226 2250 49975 6678 594000) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 2250 156960250320347209 4680991940136673 [⟨31,100000000,142252522324270007⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2226 2250 49975 6678 594000) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2226 2250 49975 6678 594000) 31 142252522324270007 := ⟨r3,88,357,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2250 156960250320347209 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2226 2250 49975 6678 594000) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2250 156960250320347209 9366185846274771 [⟨31,100000000,142252522324270007⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2226 2250 49975 6678 594000) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2226 2250 49975 6678 594000) 31 142252522324270007 := ⟨r3,88,357,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2250 156960250320347209 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2226 2250 49975 6678 594000) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2250 156960250320347209 14051379752412869 [⟨31,100000000,142252522324270007⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2226 2250 49975 6678 594000) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 2226 2250 49975 6678 594000 156960250320347209 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def g2 : Grid := ⟨4000,1244,2927,⟨1311487891,6036589743450,2124670210110,65854526421631584⟩,13281917160324⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed4 : Seed := ⟨g0,4645,3790557,3824987⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 2226 2250 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e12 : Band.Earn 4000 1312 703 840000 111999019303547208648 := approveClipFast 4000 1312 703 840000 50 890 3201 111999019303547208648 (by decide +kernel)
theorem e13 : Band.Earn 4000 1312 703 4645 425003867272141848 := approveClipFast 4000 1312 703 4645 50 890 3201 425003867272141848 (by decide +kernel)
theorem e14 : Band.Earn 4000 1244 622 840000 107702439565155231528 := approveClipFast 4000 1244 622 840000 110 890 3287 107702439565155231528 (by decide +kernel)
theorem e15 : Band.Earn 4000 1244 622 4645 413580384508112928 := approveClipFast 4000 1244 622 4645 110 890 3287 413580384508112928 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,840000,4645,8,712,361,636,703,622,1244,6⟩,706,712,639,9,8,0,12687,175794,2289694,305964,2289694,318691,42585,⟨3771,6,667,71,56,97,11,141,32,3006300640016,522,163⟩,⟨28220,6,667,106,373,192,23,466,67,33,1099,277⟩,5145,1608,1546,168⟩
theorem ts4 : SoundFracSemi r4 2250 49975 6678 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 2226 2250 49975 6678 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 2226 2250 g0 g2 g0loss 111999019303547208648 425003867272141848 107702439565155231528 413580384508112928 g0ok g2ok g0lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2226 2250 49975 6678 513000) 28 181117110826245070 := ⟨r4,76,351,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 2250 200749272796394140 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2226 2250 49975 6678 513000) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 2250 200749272796394140 6289177247709972 [⟨28,100000000,181117110826245070⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2226 2250 49975 6678 513000) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2226 2250 49975 6678 513000) 28 181117110826245070 := ⟨r4,76,351,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2250 200749272796394140 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2226 2250 49975 6678 513000) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2250 200749272796394140 12584000074243786 [⟨28,100000000,181117110826245070⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2226 2250 49975 6678 513000) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2226 2250 49975 6678 513000) 28 181117110826245070 := ⟨r4,76,351,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2250 200749272796394140 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2226 2250 49975 6678 513000) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2250 200749272796394140 18878822900777600 [⟨28,100000000,181117110826245070⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2226 2250 49975 6678 513000) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 2226 2250 49975 6678 513000 200749272796394140 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed6 : Seed := ⟨g0,4248,3606977,3639428⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2226 2250 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e18 : Band.Earn 4000 1312 703 4248 371978645506304328 := approveClipFast 4000 1312 703 4248 50 890 3201 371978645506304328 (by decide +kernel)
theorem e19 : Band.Earn 4000 1244 622 4248 362591670614358888 := approveClipFast 4000 1244 622 4248 110 890 3287 362591670614358888 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,840000,4248,8,699,348,636,703,622,1244,6⟩,694,699,639,8,7,0,13281,184074,1873326,250326,1666065,222630,29749,⟨4610,6,667,79,61,100,12,154,35,4007000710017,580,181⟩,⟨34493,6,667,118,407,216,24,510,74,35,1215,308⟩,5215,1628,1635,193⟩
theorem ts6 : SoundFracSemi r6 2250 49975 6678 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2226 2250 49975 6678 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2226 2250 g0 g2 g0loss 111999019303547208648 371978645506304328 107702439565155231528 362591670614358888 g0ok g2ok g0lossok fp e12 e18 e14 e19 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2226 2250 49975 6678 425250) 25 229480621932724804 := ⟨r6,63,351,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 2250 256559122178875767 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2226 2250 49975 6678 425250) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 2250 256559122178875767 8727056434592541 [⟨25,100000000,229480621932724804⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2226 2250 49975 6678 425250) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2226 2250 49975 6678 425250) 25 229480621932724804 := ⟨r6,63,351,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2250 256559122178875767 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2226 2250 49975 6678 425250) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2250 256559122178875767 17461946848585098 [⟨25,100000000,229480621932724804⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2226 2250 49975 6678 425250) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2226 2250 49975 6678 425250) 25 229480621932724804 := ⟨r6,63,351,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2250 256559122178875767 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2226 2250 49975 6678 425250) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2250 256559122178875767 26196837262577656 [⟨25,100000000,229480621932724804⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2226 2250 49975 6678 425250) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2226 2250 49975 6678 425250 256559122178875767 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨688500,138184146182750908,127580719907632803⟩,⟨594000,108804615770036502,156960250320347209⟩,⟨513000,65015593293989571,200749272796394140⟩,⟨425250,9205743911507944,256559122178875767⟩]
theorem gate : doorsSemantic d0 2226 2250 49975 6678 stops := ⟨f1,f3,f4,f6,trivial⟩
def ticket : Ticket := ⟨460435611673738297345,350984327316429313,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 2226 2250 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2250 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[26889],[51820,49236],[61571,59776,45392],[66698,65177,53912,39707]],[(0,425250),(425250,47749),(472999,40001),(513000,7748),(520748,40001),(560749,7748),(568497,40001),(608498,7748),(616246,40001),(656247,7748),(663995,25503),(689498,14498),(703996,7748),(711744,47749),(759493,47749),(807242,95498),(902740,190996),(1093736,2130970681)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2226 2250 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2226 2250 49975 6678 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2226to2250
