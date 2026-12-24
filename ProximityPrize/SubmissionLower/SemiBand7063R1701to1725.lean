import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1701to1725
theorem fp : FracPrice 1701 49450 5103 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,620000,591478,591478⟩
def g1 : Grid := ⟨4000,1240,2927,⟨1303852221,5999010828480,2105695556100,65504217085100352⟩,13212379851264⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1240 620 620000 79102528159802035536 := approveClipFast 4000 1240 620 620000 100 760 3289 79102528159802035536 (by decide +kernel)
def auxSeed2 : Seed := ⟨g0,5703,3315891,3354250⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 1701 1725 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 4000 1312 793 620000 77542304035971943440 := approveClipFast 4000 1312 793 620000 0 940 3111 77542304035971943440 (by decide +kernel)
theorem e8 : Band.Earn 4000 1312 793 5703 523797579424397520 := approveClipFast 4000 1312 793 5703 0 940 3111 523797579424397520 (by decide +kernel)
theorem e9 : Band.Earn 4000 1240 620 5703 547657252851026016 := approveClipFast 4000 1240 620 5703 100 760 3289 547657252851026016 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,620000,5703,10,766,370,641,793,620,1240,6⟩,758,766,645,12,11,0,9445,174606,3553036,366656,3553036,375223,38721,⟨2431,6,667,55,46,63,11,109,29,3005000520015,418,131⟩,⟨23549,6,667,91,408,244,18,350,77,38,893,257⟩,4000,1312,1565,167⟩
theorem ts2 : SoundFracSemi r2 1725 49450 5103 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 1701 1725 49450 5103 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 1701 1725 g0 g1 g0loss 77542304035971943440 523797579424397520 79102528159802035536 547657252851026016 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1701 1725 49450 5103 646875) 26 121771144195759673 := ⟨r2,125,396,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 1725 145811057648426629 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1701 1725 49450 5103 646875) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 1725 145811057648426629 7731603711803392 [⟨26,100000000,121771144195759673⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1701 1725 49450 5103 646875) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1701 1725 49450 5103 646875) 26 121771144195759673 := ⟨r2,125,396,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1725 145811057648426629 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1701 1725 49450 5103 646875) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1725 145811057648426629 15470147819221425 [⟨26,100000000,121771144195759673⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1701 1725 49450 5103 646875) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1701 1725 49450 5103 646875) 26 121771144195759673 := ⟨r2,125,396,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1725 145811057648426629 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1701 1725 49450 5103 646875) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1725 145811057648426629 23208691926639457 [⟨26,100000000,121771144195759673⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1701 1725 49450 5103 646875) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 1701 1725 49450 5103 646875 145811057648426629 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,4920,3121306,3156920⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 1701 1725 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 769 620000 78929748667567865448 := approveClipFast 4000 1312 769 620000 0 940 3135 78929748667567865448 (by decide +kernel)
theorem e11 : Band.Earn 4000 1312 769 4920 435391913858727528 := approveClipFast 4000 1312 769 4920 0 940 3135 435391913858727528 (by decide +kernel)
theorem e12 : Band.Earn 4000 1240 620 4920 447529034871542736 := approveClipFast 4000 1240 620 4920 100 760 3289 447529034871542736 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,620000,4920,10,747,363,640,769,620,1240,6⟩,739,747,643,10,9,0,7669,178180,2840726,293149,2840726,303762,31346,⟨3040,6,667,65,49,94,10,136,28,3005400600014,493,147⟩,⟨29454,6,667,103,439,276,20,422,86,43,1037,290⟩,4771,1424,1626,173⟩
theorem ts3 : SoundFracSemi r3 1725 49450 5103 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 1701 1725 49450 5103 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 1701 1725 g0 g1 g0loss 78929748667567865448 435391913858727528 79102528159802035536 447529034871542736 g0ok g1ok g0lossok fp e10 e11 e2 e12 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1701 1725 49450 5103 553725) 23 143259497204436771 := ⟨r3,107,384,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 1725 177292646430443822 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1701 1725 49450 5103 553725) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 1725 177292646430443822 11008474816220064 [⟨23,100000000,143259497204436771⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1701 1725 49450 5103 553725) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1701 1725 49450 5103 553725) 23 143259497204436771 := ⟨r3,107,384,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1725 177292646430443822 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1701 1725 49450 5103 553725) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1725 177292646430443822 22026831562914880 [⟨23,100000000,143259497204436771⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1701 1725 49450 5103 553725) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1701 1725 49450 5103 553725) 23 143259497204436771 := ⟨r3,107,384,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1725 177292646430443822 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1701 1725 49450 5103 553725) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1725 177292646430443822 33045188309609695 [⟨23,100000000,143259497204436771⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1701 1725 49450 5103 553725) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 1701 1725 49450 5103 553725 177292646430443822 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4415,2959204,2992530⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 1701 1725 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e13 : Band.Earn 4000 1312 735 620000 80780283956304579240 := approveClipFast 4000 1312 735 620000 0 940 3169 80780283956304579240 (by decide +kernel)
theorem e14 : Band.Earn 4000 1312 735 4415 382560417687047400 := approveClipFast 4000 1312 735 4415 0 940 3169 382560417687047400 (by decide +kernel)
theorem e15 : Band.Earn 4000 1240 620 4415 382950809993331936 := approveClipFast 4000 1240 620 4415 100 760 3289 382950809993331936 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,620000,4415,10,731,364,639,735,620,1240,6⟩,723,731,643,9,8,0,9553,176622,2251806,232375,2251806,244297,25210,⟨3835,6,667,71,57,84,12,140,32,4006400640016,521,163⟩,⟨37157,6,667,116,489,291,21,463,90,45,1156,320⟩,5125,1604,1730,184⟩
theorem ts4 : SoundFracSemi r4 1725 49450 5103 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 1701 1725 49450 5103 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 1701 1725 g0 g1 g0loss 80780283956304579240 382560417687047400 79102528159802035536 382950809993331936 g0ok g1ok g0lossok fp e13 e14 e2 e15 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1701 1725 49450 5103 476100) 21 174604017664957607 := ⟨r4,92,367,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 1725 218631729762382134 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1701 1725 49450 5103 476100) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 1725 218631729762382134 14291994351937093 [⟨21,100000000,174604017664957607⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1701 1725 49450 5103 476100) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1701 1725 49450 5103 476100) 21 174604017664957607 := ⟨r4,92,367,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1725 218631729762382134 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1701 1725 49450 5103 476100) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1725 218631729762382134 28596818137277920 [⟨21,100000000,174604017664957607⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1701 1725 49450 5103 476100) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1701 1725 49450 5103 476100) 21 174604017664957607 := ⟨r4,92,367,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1725 218631729762382134 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1701 1725 49450 5103 476100) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1725 218631729762382134 42901641922618748 [⟨21,100000000,174604017664957607⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1701 1725 49450 5103 476100) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 1701 1725 49450 5103 476100 218631729762382134 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4213,2883484,2915743⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 1701 1725 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e16 : Band.Earn 4000 1312 729 620000 81092952563098197456 := approveClipFast 4000 1312 729 620000 0 940 3175 81092952563098197456 (by decide +kernel)
theorem e17 : Band.Earn 4000 1312 729 4213 358050796823839248 := approveClipFast 4000 1312 729 4213 0 940 3175 358050796823839248 (by decide +kernel)
theorem e18 : Band.Earn 4000 1240 620 4213 357119520042047616 := approveClipFast 4000 1240 620 4213 100 760 3289 357119520042047616 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,620000,4213,10,724,360,639,729,620,1240,6⟩,717,724,642,8,7,0,7711,179182,2062193,212808,1909951,197097,20339,⟨4187,6,667,79,55,91,12,155,32,3006200720016,584,179⟩,⟨40574,6,667,124,478,323,21,501,92,46,1242,338⟩,5456,1674,1766,200⟩
theorem ts5 : SoundFracSemi r5 1725 49450 5103 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 1701 1725 49450 5103 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 1701 1725 g0 g1 g0loss 81092952563098197456 358050796823839248 79102528159802035536 357119520042047616 g0ok g1ok g0lossok fp e16 e17 e2 e18 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 1701 1725 49450 5103 439875) 20 204212166771450654 := ⟨r5,85,364,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 1725 254748072297614102 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 1701 1725 49450 5103 439875) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 1725 254748072297614102 16432475527418871 [⟨20,100000000,204212166771450654⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 1701 1725 49450 5103 439875) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1701 1725 49450 5103 439875) 20 204212166771450654 := ⟨r5,85,364,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1725 254748072297614102 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1701 1725 49450 5103 439875) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1725 254748072297614102 32879701924817546 [⟨20,100000000,204212166771450654⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1701 1725 49450 5103 439875) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1701 1725 49450 5103 439875) 20 204212166771450654 := ⟨r5,85,364,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1725 254748072297614102 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1701 1725 49450 5103 439875) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1725 254748072297614102 49326928322216221 [⟨20,100000000,204212166771450654⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1701 1725 49450 5103 439875) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 1701 1725 49450 5103 439875 254748072297614102 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4106,2840358,2872008⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 1701 1725 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 721 620000 81503399195564123448 := approveClipFast 4000 1312 721 620000 0 940 3183 81503399195564123448 (by decide +kernel)
theorem e20 : Band.Earn 4000 1312 721 4106 346414541897683512 := approveClipFast 4000 1312 721 4106 0 940 3183 346414541897683512 (by decide +kernel)
theorem e21 : Band.Earn 4000 1240 620 4106 343436609028248496 := approveClipFast 4000 1240 620 4106 100 760 3289 343436609028248496 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,620000,4106,10,720,360,639,721,620,1240,6⟩,713,720,642,8,7,0,7711,179182,1923823,198529,1790201,184740,19064,⟨4489,6,667,79,60,97,12,161,32,4006500730016,596,179⟩,⟨43492,6,667,127,511,313,22,514,95,47,1273,347⟩,5610,1686,1805,204⟩
theorem ts6 : SoundFracSemi r6 1725 49450 5103 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1701 1725 49450 5103 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1701 1725 g0 g1 g0loss 81503399195564123448 346414541897683512 79102528159802035536 343436609028248496 g0ok g1ok g0lossok fp e19 e20 e2 e21 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1701 1725 49450 5103 419175) 20 214914178088847437 := ⟨r6,81,360,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 1725 265450083615010885 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1701 1725 49450 5103 419175) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 1725 265450083615010885 16432475527418871 [⟨20,100000000,214914178088847437⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1701 1725 49450 5103 419175) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1701 1725 49450 5103 419175) 20 214914178088847437 := ⟨r6,81,360,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1725 265450083615010885 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1701 1725 49450 5103 419175) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1725 265450083615010885 32879701924817546 [⟨20,100000000,214914178088847437⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1701 1725 49450 5103 419175) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1701 1725 49450 5103 419175) 20 214914178088847437 := ⟨r6,81,360,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1725 265450083615010885 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1701 1725 49450 5103 419175) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1725 265450083615010885 49326928322216221 [⟨20,100000000,214914178088847437⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1701 1725 49450 5103 419175) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 1701 1725 49450 5103 419175 265450083615010885 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨646875,119953808441957082,145811057648426629⟩,⟨553725,88472219659939889,177292646430443822⟩,⟨476100,47133136328001577,218631729762382134⟩,⟨439875,11016793792769609,254748072297614102⟩,⟨419175,314782475372826,265450083615010885⟩]
theorem gate : doorsSemantic d0 1701 1725 49450 5103 stops := ⟨f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨456816683139136978945,348225997640666113,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 1701 1725 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1725 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[8585],[28639,28361],[46649,46545,42666],[57603,57535,55095,44643],[63782,63726,61759,53968,40746]],[(0,419175),(419175,20700),(439875,27049),(466924,20700),(487624,27049),(514673,20700),(535373,27049),(562422,20700),(583122,36225),(619347,11524),(630871,27049),(657920,68449),(726369,27049),(753418,47749),(801167,95498),(896665,238745),(1135410,2130934133)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1701 1725 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1701 1725 49450 5103 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1701to1725
