import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1951to1975
theorem fp : FracPrice 1951 49700 5853 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,700000,591397,591397⟩
def g1 : Grid := ⟨4000,1240,2927,⟨1303852221,5999010828480,2105695556100,65504217085100352⟩,13212379851264⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1240 620 700000 89332742001894835536 := approveClipFast 4000 1240 620 700000 100 760 3289 89332742001894835536 (by decide +kernel)
def auxSeed2 : Seed := ⟨g0,5521,3669236,3707026⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 1951 1975 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e6 : Band.Earn 4000 1312 747 700000 90508409391164428368 := approveClipFast 4000 1312 747 700000 0 940 3157 90508409391164428368 (by decide +kernel)
theorem e7 : Band.Earn 4000 1312 747 5521 521852914064938392 := approveClipFast 4000 1312 747 5521 0 940 3157 521852914064938392 (by decide +kernel)
theorem e8 : Band.Earn 4000 1240 620 5521 524383516360264896 := approveClipFast 4000 1240 620 5521 100 760 3289 524383516360264896 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,700000,5521,9,748,375,639,747,620,1240,6⟩,741,748,642,12,11,0,9516,169583,3271578,385282,3271578,398947,46982,⟨2640,6,667,55,51,70,11,110,31,3005400520015,419,133⟩,⟨22411,6,667,89,394,233,18,341,75,38,872,251⟩,4000,1312,1502,158⟩
theorem ts2 : SoundFracSemi r2 1975 49700 5853 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 1951 1975 49700 5853 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 1951 1975 g0 g1 g0loss 90508409391164428368 521852914064938392 89332742001894835536 524383516360264896 g0ok g1ok g0lossok fp e6 e7 e2 e8 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1951 1975 49700 5853 645825) 29 127853425815099297 := ⟨r2,109,373,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 1975 145553000286061221 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1951 1975 49700 5853 645825) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 1975 145553000286061221 5657579709238436 [⟨29,100000000,127853425815099297⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1951 1975 49700 5853 645825) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1951 1975 49700 5853 645825) 29 127853425815099297 := ⟨r2,109,373,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1975 145553000286061221 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1951 1975 49700 5853 645825) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1975 145553000286061221 11320238033841435 [⟨29,100000000,127853425815099297⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1951 1975 49700 5853 645825) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1951 1975 49700 5853 645825) 29 127853425815099297 := ⟨r2,109,373,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1975 145553000286061221 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1951 1975 49700 5853 645825) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1975 145553000286061221 16982896358444434 [⟨29,100000000,127853425815099297⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1951 1975 49700 5853 645825) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 1951 1975 49700 5853 645825 145553000286061221 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,4893,3483313,3518816⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 1951 1975 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e9 : Band.Earn 4000 1312 735 700000 91272396398742280656 := approveClipFast 4000 1312 735 700000 30 940 3169 91272396398742280656 (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 735 4893 445259659311364608 := approveClipFast 4000 1312 735 4893 30 940 3169 445259659311364608 (by decide +kernel)
theorem e11 : Band.Earn 4000 1240 620 4893 444076337699836416 := approveClipFast 4000 1240 620 4893 100 760 3289 444076337699836416 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,700000,4893,9,732,365,638,735,620,1240,6⟩,725,732,641,10,9,0,9821,175068,2687961,316552,2687961,331469,39035,⟨3213,6,667,65,52,82,11,134,29,3005900580015,479,149⟩,⟨27276,6,667,101,398,235,20,368,85,42,971,285⟩,4629,1440,1560,164⟩
theorem ts3 : SoundFracSemi r3 1975 49700 5853 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 1951 1975 49700 5853 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 1951 1975 g0 g1 g0loss 91272396398742280656 445259659311364608 89332742001894835536 444076337699836416 g0ok g1ok g0lossok fp e9 e10 e2 e11 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1951 1975 49700 5853 556950) 26 149738963873664573 := ⟨r3,94,367,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 1975 173867939444797611 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1951 1975 49700 5853 556950) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 1975 173867939444797611 7760740341890859 [⟨26,100000000,149738963873664573⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1951 1975 49700 5853 556950) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1951 1975 49700 5853 556950) 26 149738963873664573 := ⟨r3,94,367,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1975 173867939444797611 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1951 1975 49700 5853 556950) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1975 173867939444797611 15528447234350391 [⟨26,100000000,149738963873664573⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1951 1975 49700 5853 556950) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1951 1975 49700 5853 556950) 26 149738963873664573 := ⟨r3,94,367,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1975 173867939444797611 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1951 1975 49700 5853 556950) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1975 173867939444797611 23296154126809923 [⟨26,100000000,149738963873664573⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1951 1975 49700 5853 556950) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 1951 1975 49700 5853 556950 173867939444797611 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4423,3309632,3342999⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 1951 1975 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e12 : Band.Earn 4000 1312 731 700000 91526638200346502712 := approveClipFast 4000 1312 731 700000 30 940 3173 91526638200346502712 (by decide +kernel)
theorem e13 : Band.Earn 4000 1312 731 4423 385259527456258104 := approveClipFast 4000 1312 731 4423 30 940 3173 385259527456258104 (by decide +kernel)
theorem e14 : Band.Earn 4000 1240 620 4423 383973831377541216 := approveClipFast 4000 1240 620 4423 100 760 3289 383973831377541216 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,700000,4423,9,717,352,637,731,620,1240,6⟩,711,717,640,9,8,0,10232,182449,2238353,263603,2043836,240695,28345,⟨3858,6,667,71,57,84,12,141,32,3006300650016,528,163⟩,⟨32755,6,667,111,433,280,20,415,90,44,1078,310⟩,4755,1468,1625,184⟩
theorem ts4 : SoundFracSemi r4 1975 49700 5853 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 1951 1975 49700 5853 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 1951 1975 g0 g1 g0loss 91526638200346502712 385259527456258104 89332742001894835536 383973831377541216 g0ok g1ok g0lossok fp e12 e13 e2 e14 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1951 1975 49700 5853 474000) 23 180674102753822496 := ⟨r4,80,365,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 1975 214833808016899526 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1951 1975 49700 5853 474000) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 1975 214833808016899526 11049960369606320 [⟨23,100000000,180674102753822496⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1951 1975 49700 5853 474000) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1951 1975 49700 5853 474000) 23 180674102753822496 := ⟨r4,80,365,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1975 214833808016899526 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1951 1975 49700 5853 474000) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1975 214833808016899526 22109839909846553 [⟨23,100000000,180674102753822496⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1951 1975 49700 5853 474000) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1951 1975 49700 5853 474000) 23 180674102753822496 := ⟨r4,80,365,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1975 214833808016899526 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1951 1975 49700 5853 474000) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1975 214833808016899526 33169719450086785 [⟨23,100000000,180674102753822496⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1951 1975 49700 5853 474000) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 1951 1975 49700 5853 474000 214833808016899526 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed6 : Seed := ⟨g0,4166,3198093,3230088⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 1951 1975 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e18 : Band.Earn 4000 1312 717 700000 92399711470360691760 := approveClipFast 4000 1312 717 700000 30 940 3187 92399711470360691760 (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 717 4166 356129600855821344 := approveClipFast 4000 1312 717 4166 30 940 3187 356129600855821344 (by decide +kernel)
theorem e20 : Band.Earn 4000 1240 620 4166 351109269409818096 := approveClipFast 4000 1240 620 4166 100 760 3289 351109269409818096 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,700000,4166,9,708,350,637,717,620,1240,6⟩,702,708,640,8,7,0,10303,183725,1904954,224340,1758476,207089,24388,⟨4533,6,667,79,60,98,12,151,35,4006800710017,574,181⟩,⟨38488,6,667,122,453,302,21,450,97,47,1179,339⟩,5343,1686,1710,193⟩
theorem ts6 : SoundFracSemi r6 1975 49700 5853 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1951 1975 49700 5853 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1951 1975 g0 g1 g0loss 92399711470360691760 356129600855821344 89332742001894835536 351109269409818096 g0ok g1ok g0lossok fp e18 e19 e2 e20 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1951 1975 49700 5853 420675) 22 218349509411773014 := ⟨r6,71,358,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 1975 257091658189143393 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1951 1975 49700 5853 420675) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 1975 257091658189143393 12554832920969653 [⟨22,100000000,218349509411773014⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1951 1975 49700 5853 420675) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1951 1975 49700 5853 420675) 22 218349509411773014 := ⟨r6,71,358,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1975 257091658189143393 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1951 1975 49700 5853 420675) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1975 257091658189143393 25120935885075922 [⟨22,100000000,218349509411773014⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1951 1975 49700 5853 420675) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1951 1975 49700 5853 420675) 22 218349509411773014 := ⟨r6,71,358,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1975 257091658189143393 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1951 1975 49700 5853 420675) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1975 257091658189143393 37687038849182191 [⟨22,100000000,218349509411773014⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1951 1975 49700 5853 420675) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 1951 1975 49700 5853 420675 257091658189143393 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨645825,120211865804322490,145553000286061221⟩,⟨556950,91896926645586100,173867939444797611⟩,⟨474000,50931058073484185,214833808016899526⟩,⟨420675,8673207901240318,257091658189143393⟩]
theorem gate : doorsSemantic d0 1951 1975 49700 5853 stops := ⟨f2,f3,f4,f6,trivial⟩
def ticket : Ticket := ⟨458538201624892882945,349538130632858113,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 1951 1975 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1975 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[26392],[47816,44916],[58267,56365,44451],[63748,62170,53008,39273]],[(0,420675),(420675,47749),(468424,5576),(474000,42173),(516173,47749),(563922,47749),(611671,47749),(659420,47749),(707169,53325),(760494,47749),(808243,89922),(898165,238745),(1136910,2130931583)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1951 1975 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1951 1975 49700 5853 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1951to1975
