import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1926to1950
theorem fp : FracPrice 1926 49675 5778 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,700000,591470,591470⟩
def g1 : Grid := ⟨4000,1240,2927,⟨1303852221,5999010828480,2105695556100,65504217085100352⟩,13212379851264⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e0 : Band.Earn 4000 1312 757 700000 89893865804174622936 := approveClipFast 4000 1312 757 700000 0 940 3147 89893865804174622936 (by decide +kernel)
theorem e2 : Band.Earn 4000 1240 620 700000 89332742001894835536 := approveClipFast 4000 1240 620 700000 100 760 3289 89332742001894835536 (by decide +kernel)
def auxSeed2 : Seed := ⟨g0,5564,3640922,3678851⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 1926 1950 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e6 : Band.Earn 4000 1312 757 5564 522998908531111512 := approveClipFast 4000 1312 757 5564 0 940 3147 522998908531111512 (by decide +kernel)
theorem e7 : Band.Earn 4000 1240 620 5564 529882256300389776 := approveClipFast 4000 1240 620 5564 100 760 3289 529882256300389776 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,700000,5564,9,750,372,639,757,620,1240,6⟩,743,750,642,12,11,0,9384,171502,3340345,388535,3340345,396821,46156,⟨2585,6,667,55,50,67,11,114,29,3005300520015,423,131⟩,⟨22223,6,667,89,387,231,18,335,76,38,866,252⟩,4000,1312,1501,160⟩
theorem ts2 : SoundFracSemi r2 1950 49675 5778 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 1926 1950 49675 5778 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 1926 1950 g0 g1 g0loss 89893865804174622936 522998908531111512 89332742001894835536 529882256300389776 g0ok g1ok g0lossok fp e0 e6 e2 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1926 1950 49675 5778 649350) 29 126261375411301849 := ⟨r2,111,378,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 1950 143954438788392760 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1926 1950 49675 5778 649350) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 1950 143954438788392760 5655453851176419 [⟨29,100000000,126261375411301849⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1926 1950 49675 5778 649350) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1926 1950 49675 5778 649350) 29 126261375411301849 := ⟨r2,111,378,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1950 143954438788392760 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1926 1950 49675 5778 649350) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1950 143954438788392760 11315984409407493 [⟨29,100000000,126261375411301849⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1926 1950 49675 5778 649350) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1926 1950 49675 5778 649350) 29 126261375411301849 := ⟨r2,111,378,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1950 143954438788392760 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1926 1950 49675 5778 649350) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1950 143954438788392760 16976514967638566 [⟨29,100000000,126261375411301849⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1926 1950 49675 5778 649350) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 1926 1950 49675 5778 649350 143954438788392760 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,4889,3445010,3480497⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 1926 1950 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e8 : Band.Earn 4000 1312 743 700000 90757504302271910856 := approveClipFast 4000 1312 743 700000 30 940 3161 90757504302271910856 (by decide +kernel)
theorem e9 : Band.Earn 4000 1312 743 4889 441537303671150616 := approveClipFast 4000 1312 743 4889 30 940 3161 441537303671150616 (by decide +kernel)
theorem e10 : Band.Earn 4000 1240 620 4889 443564827007731776 := approveClipFast 4000 1240 620 4889 100 760 3289 443564827007731776 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,700000,4889,9,733,362,638,743,620,1240,6⟩,726,733,641,10,9,0,9681,176985,2710890,315320,2710890,325907,37908,⟨3186,6,667,65,51,84,11,127,31,3005800590015,478,149⟩,⟨27383,6,667,101,401,258,19,395,78,39,998,278⟩,4618,1440,1562,167⟩
theorem ts3 : SoundFracSemi r3 1950 49675 5778 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 1926 1950 49675 5778 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 1926 1950 g0 g1 g0loss 90757504302271910856 441537303671150616 89332742001894835536 443564827007731776 g0ok g1ok g0lossok fp e8 e9 e2 e10 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1926 1950 49675 5778 555750) 26 148290481790642964 := ⟨r3,95,371,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 1950 172410543612030464 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1926 1950 49675 5778 555750) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 1950 172410543612030464 7757824212862029 [⟨26,100000000,148290481790642964⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1926 1950 49675 5778 555750) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1926 1950 49675 5778 555750) 26 148290481790642964 := ⟨r3,95,371,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1950 172410543612030464 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1926 1950 49675 5778 555750) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1950 172410543612030464 15522612358583666 [⟨26,100000000,148290481790642964⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1926 1950 49675 5778 555750) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1926 1950 49675 5778 555750) 26 148290481790642964 := ⟨r3,95,371,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1950 172410543612030464 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1926 1950 49675 5778 555750) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1950 172410543612030464 23287400504305304 [⟨26,100000000,148290481790642964⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1926 1950 49675 5778 555750) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 1926 1950 49675 5778 555750 172410543612030464 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4451,3286103,3319610⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 1926 1950 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e11 : Band.Earn 4000 1312 715 700000 92522311379566008840 := approveClipFast 4000 1312 715 700000 30 940 3189 92522311379566008840 (by decide +kernel)
theorem e12 : Band.Earn 4000 1312 715 4451 394518628163388744 := approveClipFast 4000 1312 715 4451 30 940 3189 394518628163388744 (by decide +kernel)
theorem e13 : Band.Earn 4000 1240 620 4451 387554406222273696 := approveClipFast 4000 1240 620 4451 100 760 3289 387554406222273696 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,700000,4451,9,720,363,638,715,620,1240,6⟩,713,720,641,9,8,0,9646,176346,2182657,253878,2182657,265986,30938,⟨3956,6,667,71,59,100,11,149,31,4006500650015,539,163⟩,⟨34010,6,667,112,454,268,21,432,89,44,1101,311⟩,5329,1612,1662,177⟩
theorem ts4 : SoundFracSemi r4 1950 49675 5778 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 1926 1950 49675 5778 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 1926 1950 g0 g1 g0loss 92522311379566008840 394518628163388744 89332742001894835536 387554406222273696 g0ok g1ok g0lossok fp e11 e12 e2 e13 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1926 1950 49675 5778 479700) 24 184220005931467011 := ⟨r4,82,357,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 1950 214487109557302231 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1926 1950 49675 5778 479700) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 1950 214487109557302231 9772624254832852 [⟨24,100000000,184220005931467011⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1926 1950 49675 5778 479700) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1926 1950 49675 5778 479700) 24 184220005931467011 := ⟨r4,82,357,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1950 214487109557302231 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1926 1950 49675 5778 479700) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1950 214487109557302231 19554021059456147 [⟨24,100000000,184220005931467011⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1926 1950 49675 5778 479700) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1926 1950 49675 5778 479700) 24 184220005931467011 := ⟨r4,82,357,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1950 214487109557302231 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1926 1950 49675 5778 479700) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1950 214487109557302231 29335417864079442 [⟨24,100000000,184220005931467011⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1926 1950 49675 5778 479700) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 1926 1950 49675 5778 479700 214487109557302231 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed6 : Seed := ⟨g0,4164,3163855,3195838⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 1926 1950 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e16 : Band.Earn 4000 1312 715 4164 356504517698629896 := approveClipFast 4000 1312 715 4164 30 940 3189 356504517698629896 (by decide +kernel)
theorem e17 : Band.Earn 4000 1240 620 4164 350853514063765776 := approveClipFast 4000 1240 620 4164 100 760 3289 350853514063765776 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,700000,4164,9,709,352,637,715,620,1240,6⟩,703,709,640,8,7,0,9977,182449,1899832,220980,1730583,201294,23413,⟨4545,6,667,79,60,98,12,159,33,4006700720016,588,181⟩,⟨39073,6,667,122,466,282,22,462,96,47,1191,338⟩,5419,1670,1723,197⟩
theorem ts6 : SoundFracSemi r6 1950 49675 5778 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1926 1950 49675 5778 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1926 1950 g0 g1 g0loss 92522311379566008840 356504517698629896 89332742001894835536 350853514063765776 g0ok g1ok g0lossok fp e11 e16 e2 e17 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1926 1950 49675 5778 421200) 22 221817248046104053 := ⟨r6,72,357,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 1950 260545015101997738 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1926 1950 49675 5778 421200) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 1950 260545015101997738 12550115392599927 [⟨22,100000000,221817248046104053⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1926 1950 49675 5778 421200) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1926 1950 49675 5778 421200) 22 221817248046104053 := ⟨r6,72,357,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1950 260545015101997738 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1926 1950 49675 5778 421200) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1950 260545015101997738 25111496593572968 [⟨22,100000000,221817248046104053⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1926 1950 49675 5778 421200) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1926 1950 49675 5778 421200) 22 221817248046104053 := ⟨r6,72,357,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1950 260545015101997738 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1926 1950 49675 5778 421200) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1950 260545015101997738 37672877794546009 [⟨22,100000000,221817248046104053⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1926 1950 49675 5778 421200) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 1926 1950 49675 5778 421200 260545015101997738 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨649350,121810427301990951,143954438788392760⟩,⟨555750,93354322478353247,172410543612030464⟩,⟨479700,51277756533081480,214487109557302231⟩,⟨421200,5219850988385973,260545015101997738⟩]
theorem gate : doorsSemantic d0 1926 1950 49675 5778 stops := ⟨f2,f3,f4,f6,trivial⟩
def ticket : Ticket := ⟨458365904073154412545,349406806279398913,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 1926 1950 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1950 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[22246],[47931,46237],[58582,57465,44857],[64038,63107,53334,39343]],[(0,421200),(421200,47749),(468949,10751),(479700,36998),(516698,10751),(527449,36998),(564447,10751),(575198,36998),(612196,47749),(659945,47749),(707694,58500),(766194,36998),(803192,95498),(898690,238745),(1137435,2130934583)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1926 1950 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1926 1950 49675 5778 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1926to1950
