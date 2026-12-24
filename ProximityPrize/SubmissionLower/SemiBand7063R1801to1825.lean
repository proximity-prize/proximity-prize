import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1801to1825
theorem fp : FracPrice 1801 49550 5403 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,700000,591837,591837⟩
def g1 : Grid := ⟨4000,1240,2927,⟨1303852221,5999010828480,2105695556100,65504217085100352⟩,13212379851264⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1240 620 700000 89332742001894835536 := approveClipFast 4000 1240 620 700000 100 760 3289 89332742001894835536 (by decide +kernel)
def auxSeed2 : Seed := ⟨g0,5616,3455666,3493758⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 1801 1825 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e6 : Band.Earn 4000 1312 781 700000 88365281053074407856 := approveClipFast 4000 1312 781 700000 0 940 3123 88365281053074407856 (by decide +kernel)
theorem e7 : Band.Earn 4000 1312 781 5616 518612482087746480 := approveClipFast 4000 1312 781 5616 0 940 3123 518612482087746480 (by decide +kernel)
theorem e8 : Band.Earn 4000 1240 620 5616 536531895297750096 := approveClipFast 4000 1240 620 5616 100 760 3289 536531895297750096 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,700000,5616,10,758,368,640,781,620,1240,6⟩,750,758,644,12,11,0,10566,174975,3436931,374767,3436931,407087,44389,⟨2513,6,667,55,48,65,11,112,29,3005200520015,421,131⟩,⟨23040,6,667,90,404,239,18,349,75,38,886,253⟩,4000,1312,1536,164⟩
theorem ts2 : SoundFracSemi r2 1825 49550 5403 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 1801 1825 49550 5403 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 1801 1825 g0 g1 g0loss 88365281053074407856 518612482087746480 89332742001894835536 536531895297750096 g0ok g1ok g0lossok fp e6 e7 e2 e8 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1801 1825 49550 5403 646050) 27 123909407106680636 := ⟨r2,118,390,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 1825 145540026425814006 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1801 1825 49550 5403 646050) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 1825 145540026425814006 6942894722074011 [⟨27,100000000,123909407106680636⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1801 1825 49550 5403 646050) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1801 1825 49550 5403 646050) 27 123909407106680636 := ⟨r2,118,390,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1825 145540026425814006 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1801 1825 49550 5403 646050) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1825 145540026425814006 13892021842739329 [⟨27,100000000,123909407106680636⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1801 1825 49550 5403 646050) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1801 1825 49550 5403 646050) 27 123909407106680636 := ⟨r2,118,390,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1825 145540026425814006 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1801 1825 49550 5403 646050) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1825 145540026425814006 20841148963404647 [⟨27,100000000,123909407106680636⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1801 1825 49550 5403 646050) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 1801 1825 49550 5403 646050 145540026425814006 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,4929,3272437,3308087⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 1801 1825 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e9 : Band.Earn 4000 1312 761 700000 89644372436148199920 := approveClipFast 4000 1312 761 700000 0 940 3143 89644372436148199920 (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 761 4929 439709832200007216 := approveClipFast 4000 1312 761 4929 0 940 3143 439709832200007216 (by decide +kernel)
theorem e11 : Band.Earn 4000 1240 620 4929 448679933928778176 := approveClipFast 4000 1240 620 4929 100 760 3289 448679933928778176 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,700000,4929,10,741,361,639,761,620,1240,6⟩,734,741,643,10,9,0,10779,178542,2836756,309323,2732401,297944,32488,⟨3044,6,667,65,49,77,11,128,29,3005600580015,473,149⟩,⟨27914,6,667,101,417,263,19,398,79,39,1001,279⟩,4395,1386,1584,181⟩
theorem ts3 : SoundFracSemi r3 1825 49550 5403 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 1801 1825 49550 5403 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 1801 1825 g0 g1 g0loss 89644372436148199920 439709832200007216 89332742001894835536 448679933928778176 g0ok g1ok g0lossok fp e9 e10 e2 e11 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1801 1825 49550 5403 558450) 24 143851606896669433 := ⟨r3,102,380,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 1825 174062673053693692 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1801 1825 49550 5403 558450) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 1825 174062673053693692 9754267196093996 [⟨24,100000000,143851606896669433⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1801 1825 49550 5403 558450) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1801 1825 49550 5403 558450) 24 143851606896669433 := ⟨r3,102,380,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1825 174062673053693692 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1801 1825 49550 5403 558450) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1825 174062673053693692 19517290463476080 [⟨24,100000000,143851606896669433⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1801 1825 49550 5403 558450) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1801 1825 49550 5403 558450) 24 143851606896669433 := ⟨r3,102,380,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1825 174062673053693692 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1801 1825 49550 5403 558450) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1825 174062673053693692 29280313730858164 [⟨24,100000000,143851606896669433⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1801 1825 49550 5403 558450) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 1801 1825 49550 5403 558450 174062673053693692 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed5 : Seed := ⟨g0,4422,3100712,3134073⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 1801 1825 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e15 : Band.Earn 4000 1312 737 700000 91109861916114803400 := approveClipFast 4000 1312 737 700000 0 940 3167 91109861916114803400 (by decide +kernel)
theorem e16 : Band.Earn 4000 1312 737 4422 382810319077516488 := approveClipFast 4000 1312 737 4422 0 940 3167 382810319077516488 (by decide +kernel)
theorem e17 : Band.Earn 4000 1240 620 4422 383845953704515056 := approveClipFast 4000 1240 620 4422 100 760 3289 383845953704515056 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,700000,4422,10,725,357,638,737,620,1240,6⟩,718,725,641,9,8,0,8657,180179,2261713,246620,2208466,240814,26258,⟨3818,6,667,71,57,83,12,140,32,4006400640016,521,163⟩,⟨35011,6,667,113,469,275,21,439,90,45,1114,314⟩,5006,1568,1680,191⟩
theorem ts5 : SoundFracSemi r5 1825 49550 5403 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 1801 1825 49550 5403 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 1801 1825 g0 g1 g0loss 91109861916114803400 382810319077516488 89332742001894835536 383845953704515056 g0ok g1ok g0lossok fp e15 e16 e2 e17 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 1801 1825 49550 5403 476325) 22 175342018697592571 := ⟨r5,87,368,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 1825 213997917685705853 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 1801 1825 49550 5403 476325) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 1825 213997917685705853 12526541048653627 [⟨22,100000000,175342018697592571⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 1801 1825 49550 5403 476325) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1801 1825 49550 5403 476325) 22 175342018697592571 := ⟨r5,87,368,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1825 213997917685705853 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1801 1825 49550 5403 476325) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1825 213997917685705853 25064326743799930 [⟨22,100000000,175342018697592571⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1801 1825 49550 5403 476325) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1801 1825 49550 5403 476325) 22 175342018697592571 := ⟨r5,87,368,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1825 213997917685705853 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1801 1825 49550 5403 476325) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1825 213997917685705853 37602112438946233 [⟨22,100000000,175342018697592571⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1801 1825 49550 5403 476325) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 1801 1825 49550 5403 476325 213997917685705853 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4166,2998125,3030120⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 1801 1825 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e18 : Band.Earn 4000 1312 717 700000 92273695102501377264 := approveClipFast 4000 1312 717 700000 0 940 3187 92273695102501377264 (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 717 4166 355522812681782448 := approveClipFast 4000 1312 717 4166 0 940 3187 355522812681782448 (by decide +kernel)
theorem e20 : Band.Earn 4000 1240 620 4166 351109269409818096 := approveClipFast 4000 1240 620 4166 100 760 3289 351109269409818096 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,700000,4166,10,716,358,638,717,620,1240,6⟩,709,716,642,8,7,0,10839,179541,1927284,210153,1902355,207435,22619,⟨4481,6,667,79,60,97,12,150,35,4006700710017,573,181⟩,⟨41086,6,667,124,490,296,22,477,97,47,1218,343⟩,5699,1800,1767,201⟩
theorem ts6 : SoundFracSemi r6 1825 49550 5403 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1801 1825 49550 5403 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1801 1825 g0 g1 g0loss 92273695102501377264 355522812681782448 89332742001894835536 351109269409818096 g0ok g1ok g0lossok fp e18 e19 e2 e20 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1801 1825 49550 5403 427050) 21 212814622226457094 := ⟨r6,78,358,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 1825 256907931323993517 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1801 1825 49550 5403 427050) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 1825 256907931323993517 14313526008543265 [⟨21,100000000,212814622226457094⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1801 1825 49550 5403 427050) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1801 1825 49550 5403 427050) 21 212814622226457094 := ⟨r6,78,358,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1825 256907931323993517 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1801 1825 49550 5403 427050) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1825 256907931323993517 28639900778720299 [⟨21,100000000,212814622226457094⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1801 1825 49550 5403 427050) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1801 1825 49550 5403 427050) 21 212814622226457094 := ⟨r6,78,358,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1825 256907931323993517 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1801 1825 49550 5403 427050) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1825 256907931323993517 42966275548897334 [⟨21,100000000,212814622226457094⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1801 1825 49550 5403 427050) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 1801 1825 49550 5403 427050 256907931323993517 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨646050,120224839664569705,145540026425814006⟩,⟨558450,91702193036690019,174062673053693692⟩,⟨476325,51766948404677858,213997917685705853⟩,⟨427050,8856934766390194,256907931323993517⟩]
theorem gate : doorsSemantic d0 1801 1825 49550 5403 stops := ⟨f2,f3,f5,f6,trivial⟩
def ticket : Ticket := ⟨457504901991671660545,348750554692902913,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 1801 1825 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1825 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[26599],[48114,45182],[58270,56321,44106],[63798,62185,52836,39399]],[(0,427050),(427050,47749),(474799,1526),(476325,46223),(522548,1526),(524074,46223),(570297,47749),(618046,47749),(665795,47749),(713544,47749),(761293,47749),(809042,47749),(856791,49275),(906066,46223),(952289,47749),(1000038,143247),(1143285,2130925433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1801 1825 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1801 1825 49550 5403 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1801to1825
