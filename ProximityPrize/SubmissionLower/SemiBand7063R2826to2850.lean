import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2826to2850
theorem fp : FracPrice 2826 50575 8478 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1000000,591339,591339⟩
def g1 : Grid := ⟨4000,1204,2921,⟨1235906991,5665608782370,1939561023330,62379792963978912⟩,12530697238620⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1204 602 1000000 122628285632459194272 := approveClipFast 4000 1204 602 1000000 100 760 3310 122628285632459194272 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5055,4853581,4889729⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 2826 2850 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 4000 1312 715 1000000 132258315349697208840 := approveClipFast 4000 1312 715 1000000 30 940 3189 132258315349697208840 (by decide +kernel)
theorem e5 : Band.Earn 4000 1312 715 5055 474520449489919560 := approveClipFast 4000 1312 715 5055 30 940 3189 474520449489919560 (by decide +kernel)
theorem e6 : Band.Earn 4000 1204 602 5055 446917556295171072 := approveClipFast 4000 1204 602 5055 100 760 3310 446917556295171072 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1312,1000000,5055,6,706,349,631,715,602,1204,6⟩,699,700,633,11,11,1,15155,178838,2814247,471758,4264261,714827,119828,⟨3069,6,667,60,54,68,12,116,32,3006200540016,437,141⟩,⟨18303,6,667,83,322,211,17,307,71,35,802,235⟩,6321,2040,1298,113⟩
theorem ts1 : SoundFracSemi r1 2850 50575 8478 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 2826 2850 50575 8478 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 2826 2850 g0 g1 g0loss 132258315349697208840 474520449489919560 122628285632459194272 446917556295171072 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2826 2850 50575 8478 641250) 36 127144206201459856 := ⟨r1,75,357,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1770,726⟩) 2850 136857725852675630 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2826 2850 50575 8478 641250) := schedule (strip auxSeed1 empty ⟨1770,726⟩) 2850 136857725852675630 3055502802051317 [⟨36,100000000,127144206201459856⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2826 2850 50575 8478 641250) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2826 2850 50575 8478 641250) 36 127144206201459856 := ⟨r1,75,357,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2850 136857725852675630 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2826 2850 50575 8478 641250) := schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2850 136857725852675630 6113748424226162 [⟨36,100000000,127144206201459856⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2826 2850 50575 8478 641250) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2826 2850 50575 8478 641250) 36 127144206201459856 := ⟨r1,75,357,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2850 136857725852675630 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2826 2850 50575 8478 641250) := schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2850 136857725852675630 9171994046401007 [⟨36,100000000,127144206201459856⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2826 2850 50575 8478 641250) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 2826 2850 50575 8478 641250 136857725852675630 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched1_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched1_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched1_2))⟩
def auxSeed3 : Seed := ⟨g0,4657,4657731,4692216⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 2826 2850 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 699 1000000 133723502594165994120 := approveClipFast 4000 1312 699 1000000 75 940 3205 133723502594165994120 (by decide +kernel)
theorem e11 : Band.Earn 4000 1312 699 4657 427886407886844240 := approveClipFast 4000 1312 699 4657 75 940 3205 427886407886844240 (by decide +kernel)
theorem e12 : Band.Earn 4000 1204 602 4657 398042307417782592 := approveClipFast 4000 1204 602 4657 100 760 3310 398042307417782592 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,1000000,4657,6,694,345,630,699,602,1204,6⟩,689,694,632,10,9,0,15291,180447,2370218,397324,2370218,440056,73767,⟨3643,6,667,65,60,80,12,135,32,4006700590016,486,153⟩,⟨21732,6,667,94,319,226,18,332,75,37,893,261⟩,4729,1490,1358,139⟩
theorem ts3 : SoundFracSemi r3 2850 50575 8478 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 2826 2850 50575 8478 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 2826 2850 g0 g1 g0loss 133723502594165994120 427886407886844240 122628285632459194272 398042307417782592 g0ok g1ok g0lossok fp e10 e11 e2 e12 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2826 2850 50575 8478 547200) 33 164780741465695478 := ⟨r3,64,349,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 2850 177207680433429829 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2826 2850 50575 8478 547200) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 2850 177207680433429829 3937776903936123 [⟨33,100000000,164780741465695478⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2826 2850 50575 8478 547200) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2826 2850 50575 8478 547200) 33 164780741465695478 := ⟨r3,64,349,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2850 177207680433429829 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2826 2850 50575 8478 547200) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2850 177207680433429829 7879088615212899 [⟨33,100000000,164780741465695478⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2826 2850 50575 8478 547200) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2826 2850 50575 8478 547200) 33 164780741465695478 := ⟨r3,64,349,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2850 177207680433429829 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2826 2850 50575 8478 547200) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2850 177207680433429829 11820400326489675 [⟨33,100000000,164780741465695478⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2826 2850 50575 8478 547200) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 2826 2850 50575 8478 547200 177207680433429829 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed5 : Seed := ⟨g0,4376,4498004,4531132⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 2826 2850 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e16 : Band.Earn 4000 1312 685 1000000 135025727851624213872 := approveClipFast 4000 1312 685 1000000 75 940 3219 135025727851624213872 (by decide +kernel)
theorem e17 : Band.Earn 4000 1312 685 4376 395260214531178096 := approveClipFast 4000 1312 685 4376 75 940 3219 395260214531178096 (by decide +kernel)
theorem e18 : Band.Earn 4000 1204 602 4376 363534908084752032 := approveClipFast 4000 1204 602 4376 100 760 3310 363534908084752032 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,1000000,4376,6,685,343,630,685,602,1204,6⟩,681,685,632,8,8,0,15398,181709,1995837,334566,1833087,307284,51510,⟨4327,6,667,79,57,94,12,149,34,4006400720017,578,179⟩,⟨25808,6,667,103,344,267,18,371,79,39,986,283⟩,5370,1664,1435,162⟩
theorem ts5 : SoundFracSemi r5 2850 50575 8478 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 2826 2850 50575 8478 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 2826 2850 g0 g1 g0loss 135025727851624213872 395260214531178096 122628285632459194272 363534908084752032 g0ok g1ok g0lossok fp e16 e17 e2 e18 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2826 2850 50575 8478 470250) 31 218985471389398656 := ⟨r5,55,342,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 2850 233822699183339388 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2826 2850 50575 8478 470250) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 2850 233822699183339388 4723217267831584 [⟨31,100000000,218985471389398656⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2826 2850 50575 8478 470250) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2826 2850 50575 8478 470250) 31 218985471389398656 := ⟨r5,55,342,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2850 233822699183339388 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2826 2850 50575 8478 470250) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2850 233822699183339388 9450674405893792 [⟨31,100000000,218985471389398656⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2826 2850 50575 8478 470250) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2826 2850 50575 8478 470250) 31 218985471389398656 := ⟨r5,55,342,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2850 233822699183339388 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2826 2850 50575 8478 470250) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2850 233822699183339388 14178131543955999 [⟨31,100000000,218985471389398656⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2826 2850 50575 8478 470250) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 2826 2850 50575 8478 470250 233822699183339388 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4234,4409226,4441600⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2826 2850 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 675 1000000 135932585089256565264 := approveClipFast 4000 1312 675 1000000 75 940 3229 135932585089256565264 (by decide +kernel)
theorem e20 : Band.Earn 4000 1312 675 4234 379427968064318400 := approveClipFast 4000 1312 675 4234 75 940 3229 379427968064318400 (by decide +kernel)
theorem e21 : Band.Earn 4000 1204 602 4234 346097005218950112 := approveClipFast 4000 1204 602 4234 100 760 3310 346097005218950112 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,1000000,4234,6,680,343,630,675,602,1204,6⟩,676,680,632,8,7,0,15398,181709,1764500,295787,1633237,273783,45894,⟨4894,6,667,79,65,93,13,158,36,4007300720018,587,183⟩,⟨29191,6,667,112,349,274,19,394,84,41,1063,306⟩,5522,1722,1501,169⟩
theorem ts6 : SoundFracSemi r6 2850 50575 8478 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2826 2850 50575 8478 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2826 2850 g0 g1 g0loss 135932585089256565264 379427968064318400 122628285632459194272 346097005218950112 g0ok g1ok g0lossok fp e19 e20 e2 e21 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2826 2850 50575 8478 427500) 30 243645857057904644 := ⟨r6,50,337,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 2850 259929623603518432 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2826 2850 50575 8478 427500) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 2850 259929623603518432 5195206049891086 [⟨30,100000000,243645857057904644⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2826 2850 50575 8478 427500) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2826 2850 50575 8478 427500) 30 243645857057904644 := ⟨r6,50,337,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2850 259929623603518432 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2826 2850 50575 8478 427500) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2850 259929623603518432 10395075658162793 [⟨30,100000000,243645857057904644⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2826 2850 50575 8478 427500) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2826 2850 50575 8478 427500) 30 243645857057904644 := ⟨r6,50,337,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2850 259929623603518432 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2826 2850 50575 8478 427500) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2850 259929623603518432 15594945266434500 [⟨30,100000000,243645857057904644⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2826 2850 50575 8478 427500) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2826 2850 50575 8478 427500 259929623603518432 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨641250,128907140237708081,136857725852675630⟩,⟨547200,88557185656953882,177207680433429829⟩,⟨470250,31942166907044323,233822699183339388⟩,⟨427500,5835242486865279,259929623603518432⟩]
theorem gate : doorsSemantic d0 2826 2850 50575 8478 stops := ⟨f1,f3,f5,f6,trivial⟩
def ticket : Ticket := ⟨464589014378542546945,354150030597530113,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 2826 2850 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2850 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[22993],[40714,38050],[57297,56005,49325],[64970,63970,59064,44032]],[(0,427500),(427500,47749),(475249,47749),(522998,24202),(547200,23547),(570747,24202),(594949,23547),(618496,47749),(666245,47749),(713994,47749),(761743,47749),(809492,47749),(857241,95498),(952739,190996),(1143735,2130920183)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2826 2850 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2826 2850 50575 8478 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2826to2850
