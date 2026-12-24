import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1651to1675
theorem fp : FracPrice 1651 49400 4953 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,620000,591643,591643⟩
def g1 : Grid := ⟨4000,1240,2927,⟨1303852221,5999010828480,2105695556100,65504217085100352⟩,13212379851264⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,6859,3435998,3477265⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 1651 1675 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4000 1312 817 620000 76086923841660462336 := approveClipFast 4000 1312 817 620000 0 1070 3087 76086923841660462336 (by decide +kernel)
theorem e1 : Band.Earn 4000 1312 817 6859 653770019705876352 := approveClipFast 4000 1312 817 6859 0 1070 3087 653770019705876352 (by decide +kernel)
theorem e2 : Band.Earn 4000 1240 620 620000 79102528159802035536 := approveClipFast 4000 1240 620 620000 100 760 3289 79102528159802035536 (by decide +kernel)
theorem e3 : Band.Earn 4000 1240 620 6859 695483842869266976 := approveClipFast 4000 1240 620 6859 100 760 3289 695483842869266976 (by decide +kernel)
def r0 : Suite := ⟨⟨4000,1312,620000,6859,10,790,382,643,817,620,1240,5⟩,782,790,647,14,13,0,8627,168711,4378805,439032,4304824,431615,43275,⟨1972,6,667,48,43,70,9,120,23,12,405,117⟩,⟨19667,6,667,82,395,205,18,313,77,39,802,239⟩,4000,1312,1568,172⟩
theorem ts0 : SoundFracSemi r0 1675 49400 4953 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 1651 1675 49400 4953 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 1651 1675 g0 g1 g0loss 76086923841660462336 653770019705876352 79102528159802035536 695483842869266976 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 1651 1675 49400 4953 738675) 28 121376545430843044 := ⟨r0,147,408,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1770,726⟩) 1675 140843030069389741 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 1651 1675 49400 4953 738675) := schedule (strip auxSeed0 empty ⟨1770,726⟩) 1675 140843030069389741 6235048015002090 [⟨28,100000000,121376545430843044⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 1651 1675 49400 4953 738675) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1651 1675 49400 4953 738675) 28 121376545430843044 := ⟨r0,147,408,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1675 140843030069389741 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1651 1675 49400 4953 738675) := schedule (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1675 140843030069389741 12475693018871357 [⟨28,100000000,121376545430843044⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1651 1675 49400 4953 738675) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1651 1675 49400 4953 738675) 28 121376545430843044 := ⟨r0,147,408,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1675 140843030069389741 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1651 1675 49400 4953 738675) := schedule (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1675 140843030069389741 18716338022740625 [⟨28,100000000,121376545430843044⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1651 1675 49400 4953 738675) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 1651 1675 49400 4953 738675 140843030069389741 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched0_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched0_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched0_2))⟩
def auxSeed2 : Seed := ⟨g0,5286,3142356,3179354⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 1651 1675 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 4000 1312 777 620000 78474764424113335872 := approveClipFast 4000 1312 777 620000 0 940 3127 78474764424113335872 (by decide +kernel)
theorem e8 : Band.Earn 4000 1312 777 5286 478621847931293376 := approveClipFast 4000 1312 777 5286 0 940 3127 478621847931293376 (by decide +kernel)
theorem e9 : Band.Earn 4000 1240 620 5286 494332263199117296 := approveClipFast 4000 1240 620 5286 100 760 3289 494332263199117296 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,620000,5286,10,760,372,641,777,620,1240,6⟩,752,760,645,11,10,0,8859,173322,3200375,320879,3192798,320120,32096,⟨2698,6,667,59,48,74,11,114,31,3005600520015,423,137⟩,⟨26909,6,667,97,442,273,19,392,84,42,971,276⟩,4000,1312,1611,177⟩
theorem ts2 : SoundFracSemi r2 1675 49400 4953 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 1651 1675 49400 4953 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 1651 1675 g0 g1 g0loss 78474764424113335872 478621847931293376 79102528159802035536 494332263199117296 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1651 1675 49400 4953 597975) 24 125553598459492260 := ⟨r2,119,388,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 1675 155697489195549077 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1651 1675 49400 4953 597975) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 1675 155697489195549077 9732261506424702 [⟨24,100000000,125553598459492260⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1651 1675 49400 4953 597975) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1651 1675 49400 4953 597975) 24 125553598459492260 := ⟨r2,119,388,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1675 155697489195549077 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1651 1675 49400 4953 597975) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1675 155697489195549077 19473259330384226 [⟨24,100000000,125553598459492260⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1651 1675 49400 4953 597975) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1651 1675 49400 4953 597975) 24 125553598459492260 := ⟨r2,119,388,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1675 155697489195549077 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1651 1675 49400 4953 597975) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1675 155697489195549077 29214257154343750 [⟨24,100000000,125553598459492260⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1651 1675 49400 4953 597975) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 1651 1675 49400 4953 597975 155697489195549077 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def auxSeed4 : Seed := ⟨g0,4640,2964104,2998511⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 1651 1675 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e13 : Band.Earn 4000 1312 757 620000 79598216742703902936 := approveClipFast 4000 1312 757 620000 0 940 3147 79598216742703902936 (by decide +kernel)
theorem e14 : Band.Earn 4000 1312 757 4640 404084161871124696 := approveClipFast 4000 1312 757 4640 0 940 3147 404084161871124696 (by decide +kernel)
theorem e15 : Band.Earn 4000 1240 620 4640 411723286424217936 := approveClipFast 4000 1240 620 4640 100 760 3289 411723286424217936 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,620000,4640,10,742,364,640,757,620,1240,6⟩,734,742,644,9,9,0,9071,177539,2580319,258711,2580319,261386,26207,⟨3347,6,667,71,49,88,11,132,31,3005600630015,507,161⟩,⟨33375,6,667,108,495,297,20,444,88,44,1089,302⟩,4964,1578,1681,184⟩
theorem ts4 : SoundFracSemi r4 1675 49400 4953 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 1651 1675 49400 4953 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 1651 1675 g0 g1 g0loss 79598216742703902936 404084161871124696 79102528159802035536 411723286424217936 g0ok g1ok g0lossok fp e13 e14 e2 e15 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1651 1675 49400 4953 512550) 22 157653984605321789 := ⟨r4,102,378,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 1675 196223731099225324 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1651 1675 49400 4953 512550) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 1675 196223731099225324 12498281091303195 [⟨22,100000000,157653984605321789⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1651 1675 49400 4953 512550) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1651 1675 49400 4953 512550) 22 157653984605321789 := ⟨r4,102,378,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1675 196223731099225324 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1651 1675 49400 4953 512550) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1675 196223731099225324 25007781461104096 [⟨22,100000000,157653984605321789⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1651 1675 49400 4953 512550) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1651 1675 49400 4953 512550) 22 157653984605321789 := ⟨r4,102,378,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1675 196223731099225324 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1651 1675 49400 4953 512550) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1675 196223731099225324 37517281830904997 [⟨22,100000000,157653984605321789⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1651 1675 49400 4953 512550) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 1651 1675 49400 4953 512550 196223731099225324 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4188,2806691,2838810⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 1651 1675 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e16 : Band.Earn 4000 1312 725 620000 81299095287480535032 := approveClipFast 4000 1312 725 620000 0 940 3179 81299095287480535032 (by decide +kernel)
theorem e17 : Band.Earn 4000 1312 725 4188 356001136323719544 := approveClipFast 4000 1312 725 4188 0 940 3179 356001136323719544 (by decide +kernel)
theorem e18 : Band.Earn 4000 1240 620 4188 353922578216393616 := approveClipFast 4000 1240 620 4188 100 760 3289 353922578216393616 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,620000,4188,10,726,364,639,725,620,1240,6⟩,718,726,643,8,7,0,9024,176622,2033647,203899,2033647,209305,20985,⟨4246,6,667,79,56,92,12,146,35,4006400710017,569,179⟩,⟨42346,6,667,126,496,305,22,489,98,48,1242,348⟩,5717,1800,1799,196⟩
theorem ts5 : SoundFracSemi r5 1675 49400 4953 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 1651 1675 49400 4953 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 1651 1675 g0 g1 g0loss 81299095287480535032 356001136323719544 79102528159802035536 353922578216393616 g0ok g1ok g0lossok fp e16 e17 e2 e18 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 1651 1675 49400 4953 437175) 20 200327483375433207 := ⟨r5,87,362,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 1675 250825724690687728 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 1651 1675 49400 4953 437175) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 1675 250825724690687728 16420104312480938 [⟨20,100000000,200327483375433207⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 1651 1675 49400 4953 437175) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1651 1675 49400 4953 437175) 20 200327483375433207 := ⟨r5,87,362,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1675 250825724690687728 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1651 1675 49400 4953 437175) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1675 250825724690687728 32854948389726113 [⟨20,100000000,200327483375433207⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1651 1675 49400 4953 437175) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1651 1675 49400 4953 437175) 20 200327483375433207 := ⟨r5,87,362,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1675 250825724690687728 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1651 1675 49400 4953 437175) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1675 250825724690687728 49289792466971287 [⟨20,100000000,200327483375433207⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1651 1675 49400 4953 437175) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 1651 1675 49400 4953 437175 250825724690687728 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4108,2775223,2806885⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 1651 1675 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 719 620000 81604862580409901208 := approveClipFast 4000 1312 719 620000 0 940 3185 81604862580409901208 (by decide +kernel)
theorem e20 : Band.Earn 4000 1312 719 4108 347270760502335000 := approveClipFast 4000 1312 719 4108 0 940 3185 347270760502335000 (by decide +kernel)
theorem e21 : Band.Earn 4000 1240 620 4108 343692364374300816 := approveClipFast 4000 1240 620 4108 100 760 3289 343692364374300816 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,620000,4108,10,723,364,639,719,620,1240,6⟩,715,723,643,8,7,0,9024,176622,1933154,193824,1933154,199649,20017,⟨4467,6,667,79,59,97,12,149,35,4006700710017,572,181⟩,⟨44547,6,667,128,524,320,22,502,100,48,1267,354⟩,5759,1824,1827,199⟩
theorem ts6 : SoundFracSemi r6 1675 49400 4953 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1651 1675 49400 4953 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1651 1675 g0 g1 g0loss 81604862580409901208 347270760502335000 79102528159802035536 343692364374300816 g0ok g1ok g0lossok fp e19 e20 e2 e21 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1651 1675 49400 4953 422100) 20 208438688170718362 := ⟨r6,84,359,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 1675 258936929485972883 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1651 1675 49400 4953 422100) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 1675 258936929485972883 16420104312480938 [⟨20,100000000,208438688170718362⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1651 1675 49400 4953 422100) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1651 1675 49400 4953 422100) 20 208438688170718362 := ⟨r6,84,359,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1675 258936929485972883 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1651 1675 49400 4953 422100) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1675 258936929485972883 32854948389726113 [⟨20,100000000,208438688170718362⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1651 1675 49400 4953 422100) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1651 1675 49400 4953 422100) 20 208438688170718362 := ⟨r6,84,359,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1675 258936929485972883 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1651 1675 49400 4953 422100) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1675 258936929485972883 49289792466971287 [⟨20,100000000,208438688170718362⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1651 1675 49400 4953 422100) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 1651 1675 49400 4953 422100 258936929485972883 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨738675,124921836020993970,140843030069389741⟩,⟨597975,110067376894834634,155697489195549077⟩,⟨512550,69541134991158387,196223731099225324⟩,⟨437175,14939141399695983,250825724690687728⟩,⟨422100,6827936604410828,258936929485972883⟩]
theorem gate : doorsSemantic d0 1651 1675 49400 4953 stops := ⟨f0,f2,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨456472767983753478145,347963867186867713,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 1651 1675 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1675 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[24387],[31734,25843],[53155,51346,49018],[61988,60674,59034,44358],[64671,63466,61972,49252,31674]],[(0,422100),(422100,47749),(469849,47749),(517598,47749),(565347,47749),(613096,47749),(660845,47749),(708594,47749),(756343,47749),(804092,95498),(899590,238745),(1138335,2130930057)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1651 1675 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1651 1675 49400 4953 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1651to1675
