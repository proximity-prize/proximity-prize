import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1601to1625
theorem fp : FracPrice 1601 49350 4803 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,520000,590775,590775⟩
def g1 : Grid := ⟨4000,1240,2927,⟨1303852221,5999010828480,2105695556100,65504217085100352⟩,13212379851264⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e0 : Band.Earn 4000 1312 807 520000 64299759488935819776 := approveClipFast 4000 1312 807 520000 0 940 3097 64299759488935819776 (by decide +kernel)
theorem e2 : Band.Earn 4000 1240 620 520000 66314760857186035536 := approveClipFast 4000 1240 620 520000 100 760 3289 66314760857186035536 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,6328,3269728,3309791⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 1601 1625 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 4000 1312 807 6328 594361369773203328 := approveClipFast 4000 1312 807 6328 0 940 3097 594361369773203328 (by decide +kernel)
theorem e5 : Band.Earn 4000 1240 620 6328 627580798492376016 := approveClipFast 4000 1240 620 6328 100 760 3289 627580798492376016 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1312,520000,6328,11,785,382,643,807,620,1240,6⟩,776,785,646,13,12,0,6461,168711,3958235,385236,3958235,414190,40311,⟨2182,6,667,51,45,73,10,111,28,14,414,128⟩,⟨22413,6,667,88,413,232,19,348,81,40,873,255⟩,4000,1312,1608,157⟩
theorem ts1 : SoundFracSemi r1 1625 49350 4803 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 1601 1625 49350 4803 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 1601 1625 g0 g1 g0loss 64299759488935819776 594361369773203328 66314760857186035536 627580798492376016 g0ok g1ok g0lossok fp e0 e4 e2 e5 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1601 1625 49350 4803 692250) 27 121290000303950489 := ⟨r1,142,403,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1770,726⟩) 1625 142856752043532941 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1601 1625 49350 4803 692250) := schedule (strip auxSeed1 empty ⟨1770,726⟩) 1625 142856752043532941 6922014365972720 [⟨27,100000000,121290000303950489⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1601 1625 49350 4803 692250) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1601 1625 49350 4803 692250) 27 121290000303950489 := ⟨r1,142,403,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1625 142856752043532941 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1601 1625 49350 4803 692250) := schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1625 142856752043532941 13850242386956849 [⟨27,100000000,121290000303950489⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1601 1625 49350 4803 692250) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1601 1625 49350 4803 692250) 27 121290000303950489 := ⟨r1,142,403,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1625 142856752043532941 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1601 1625 49350 4803 692250) := schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1625 142856752043532941 20778470407940978 [⟨27,100000000,121290000303950489⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1601 1625 49350 4803 692250) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 1601 1625 49350 4803 692250 142856752043532941 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched1_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched1_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched1_2))⟩
def auxSeed3 : Seed := ⟨g0,4964,2984739,3020530⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 1601 1625 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e9 : Band.Earn 4000 1312 779 520000 65690199796493355696 := approveClipFast 4000 1312 779 520000 0 940 3125 65690199796493355696 (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 779 4964 436948283542149072 := approveClipFast 4000 1312 779 4964 0 940 3125 436948283542149072 (by decide +kernel)
theorem e11 : Band.Earn 4000 1240 620 4964 453155652484693776 := approveClipFast 4000 1240 620 4964 100 760 3289 453155652484693776 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,520000,4964,11,755,366,641,779,620,1240,6⟩,747,755,644,10,10,0,6783,177174,2938839,286023,2854792,277843,27041,⟨2938,6,667,64,48,87,10,127,28,3005400580014,472,145⟩,⟨30188,6,667,102,484,239,21,399,86,43,1008,288⟩,4409,1356,1653,171⟩
theorem ts3 : SoundFracSemi r3 1625 49350 4803 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 1601 1625 49350 4803 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 1601 1625 g0 g1 g0loss 65690199796493355696 436948283542149072 66314760857186035536 453155652484693776 g0ok g1ok g0lossok fp e9 e10 e2 e11 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1601 1625 49350 4803 555750) 22 137250512807012805 := ⟨r3,114,389,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 1625 175791563423968057 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1601 1625 49350 4803 555750) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 1625 175791563423968057 12488868197734293 [⟨22,100000000,137250512807012805⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1601 1625 49350 4803 555750) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1601 1625 49350 4803 555750) 22 137250512807012805 := ⟨r3,114,389,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1625 175791563423968057 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1601 1625 49350 4803 555750) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1625 175791563423968057 24988947224334408 [⟨22,100000000,137250512807012805⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1601 1625 49350 4803 555750) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1601 1625 49350 4803 555750) 22 137250512807012805 := ⟨r3,114,389,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1625 175791563423968057 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1601 1625 49350 4803 555750) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1625 175791563423968057 37489026250934523 [⟨22,100000000,137250512807012805⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1601 1625 49350 4803 555750) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 1601 1625 49350 4803 555750 175791563423968057 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed5 : Seed := ⟨g0,4420,2822025,2855376⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 1601 1625 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e15 : Band.Earn 4000 1312 755 520000 66820714484283584856 := approveClipFast 4000 1312 755 520000 0 940 3149 66820714484283584856 (by decide +kernel)
theorem e16 : Band.Earn 4000 1312 755 4420 376460268711959736 := approveClipFast 4000 1312 755 4420 0 940 3149 376460268711959736 (by decide +kernel)
theorem e17 : Band.Earn 4000 1240 620 4420 383590198358462736 := approveClipFast 4000 1240 620 4420 100 760 3289 383590198358462736 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,520000,4420,11,739,362,641,755,620,1240,6⟩,731,739,644,9,8,0,6880,179742,2365288,230202,2329903,226758,22069,⟨3651,6,667,71,54,100,11,149,31,3006000650015,536,161⟩,⟨37508,6,667,116,500,311,21,488,91,45,1181,321⟩,5204,1564,1739,180⟩
theorem ts5 : SoundFracSemi r5 1625 49350 4803 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 1601 1625 49350 4803 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 1601 1625 g0 g1 g0loss 66820714484283584856 376460268711959736 66314760857186035536 383590198358462736 g0ok g1ok g0lossok fp e15 e16 e2 e17 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 1601 1625 49350 4803 477750) 20 167752777941505629 := ⟨r5,98,377,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 1625 218213369229697497 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 1601 1625 49350 4803 477750) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 1625 218213369229697497 16407737756379780 [⟨20,100000000,167752777941505629⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 1601 1625 49350 4803 477750) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1601 1625 49350 4803 477750) 20 167752777941505629 := ⟨r5,98,377,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1625 218213369229697497 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1601 1625 49350 4803 477750) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1625 218213369229697497 32830204176490308 [⟨20,100000000,167752777941505629⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1601 1625 49350 4803 477750) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1601 1625 49350 4803 477750) 20 167752777941505629 := ⟨r5,98,377,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1625 218213369229697497 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1601 1625 49350 4803 477750) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1625 218213369229697497 49252670596600835 [⟨20,100000000,167752777941505629⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1601 1625 49350 4803 477750) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 1601 1625 49350 4803 477750 218213369229697497 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4111,2710428,2742107⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 1601 1625 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e18 : Band.Earn 4000 1312 733 520000 67807692349050930912 := approveClipFast 4000 1312 733 520000 0 940 3171 67807692349050930912 (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 733 4111 343466118030007872 := approveClipFast 4000 1312 733 4111 0 940 3171 343466118030007872 (by decide +kernel)
theorem e20 : Band.Earn 4000 1240 620 4111 344075997393379296 := approveClipFast 4000 1240 620 4111 100 760 3289 344075997393379296 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,520000,4111,11,727,361,640,733,620,1240,6⟩,719,727,643,8,7,0,6870,179462,1981547,192854,1975683,192283,18714,⟨4358,6,667,79,58,94,12,157,32,4006400720016,586,179⟩,⟨44771,6,667,128,529,321,22,517,97,47,1282,351⟩,5894,1802,1832,189⟩
theorem ts6 : SoundFracSemi r6 1625 49350 4803 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1601 1625 49350 4803 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1601 1625 g0 g1 g0loss 67807692349050930912 343466118030007872 66314760857186035536 344075997393379296 g0ok g1ok g0lossok fp e18 e19 e2 e20 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1601 1625 49350 4803 424125) 19 204255252596104839 := ⟨r6,87,366,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 1625 262573734987067770 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1601 1625 49350 4803 424125) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 1625 262573734987067770 18994007420229143 [⟨19,100000000,204255252596104839⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1601 1625 49350 4803 424125) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1601 1625 49350 4803 424125) 19 204255252596104839 := ⟨r6,87,366,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1625 262573734987067770 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1601 1625 49350 4803 424125) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1625 262573734987067770 38005065109809593 [⟨19,100000000,204255252596104839⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1601 1625 49350 4803 424125) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1601 1625 49350 4803 424125) 19 204255252596104839 := ⟨r6,87,366,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1625 262573734987067770 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1601 1625 49350 4803 424125) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1625 262573734987067770 57016122799390042 [⟨19,100000000,204255252596104839⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1601 1625 49350 4803 424125) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 1601 1625 49350 4803 424125 262573734987067770 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨692250,122908114046850770,142856752043532941⟩,⟨555750,89973302666415654,175791563423968057⟩,⟨477750,47551496860686214,218213369229697497⟩,⟨424125,3191131103315941,262573734987067770⟩]
theorem gate : doorsSemantic d0 1601 1625 49350 4803 stops := ⟨f1,f3,f5,f6,trivial⟩
def ticket : Ticket := ⟨456128982342292537345,347701835447949313,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 1601 1625 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1625 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[18875],[46811,45734],[57958,57261,45054],[64336,63772,54618,41388]],[(0,424125),(424125,47749),(471874,5876),(477750,41873),(519623,5876),(525499,41873),(567372,5876),(573248,41873),(615121,5876),(620997,41873),(662870,5876),(668746,23504),(692250,18369),(710619,29380),(739999,18369),(758368,29380),(787748,18369),(806117,53625),(859742,89622),(949364,190996),(1140360,2130933556)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1601 1625 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1601 1625 49350 4803 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1601to1625
