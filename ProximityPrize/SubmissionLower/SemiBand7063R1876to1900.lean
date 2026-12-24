import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1876to1900
theorem fp : FracPrice 1876 49625 5628 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,700000,591617,591617⟩
def g1 : Grid := ⟨4000,1240,2927,⟨1303852221,5999010828480,2105695556100,65504217085100352⟩,13212379851264⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1240 620 700000 89332742001894835536 := approveClipFast 4000 1240 620 700000 100 760 3289 89332742001894835536 (by decide +kernel)
def auxSeed2 : Seed := ⟨g0,5599,3570546,3608584⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 1876 1900 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 4000 1312 771 700000 89011424712499713288 := approveClipFast 4000 1312 771 700000 0 940 3133 89011424712499713288 (by decide +kernel)
theorem e8 : Band.Earn 4000 1312 771 5599 521121695857344144 := approveClipFast 4000 1312 771 5599 0 940 3133 521121695857344144 (by decide +kernel)
theorem e9 : Band.Earn 4000 1240 620 5599 534357974856305376 := approveClipFast 4000 1240 620 5599 100 760 3289 534357974856305376 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,700000,5599,9,754,369,640,771,620,1240,6⟩,747,754,643,12,11,0,9066,174334,3429718,388966,3408155,386520,43835,⟨2518,6,667,55,48,65,11,113,29,3005200520015,422,131⟩,⟨22198,6,667,89,386,258,17,346,74,37,877,250⟩,4000,1312,1505,165⟩
theorem ts2 : SoundFracSemi r2 1900 49625 5628 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 1876 1900 49625 5628 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 1876 1900 g0 g1 g0loss 89011424712499713288 521121695857344144 89332742001894835536 534357974856305376 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1876 1900 49625 5628 649800) 28 124622491329639520 := ⟨r2,114,385,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 1900 144153720947205715 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1876 1900 49625 5628 649800) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 1900 144153720947205715 6256201156485708 [⟨28,100000000,124622491329639520⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1876 1900 49625 5628 649800) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1876 1900 49625 5628 649800) 28 124622491329639520 := ⟨r2,114,385,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1900 144153720947205715 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1876 1900 49625 5628 649800) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1900 144153720947205715 12518018290288579 [⟨28,100000000,124622491329639520⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1876 1900 49625 5628 649800) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1876 1900 49625 5628 649800) 28 124622491329639520 := ⟨r2,114,385,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1900 144153720947205715 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1876 1900 49625 5628 649800) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1900 144153720947205715 18779835424091450 [⟨28,100000000,124622491329639520⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1876 1900 49625 5628 649800) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 1876 1900 49625 5628 649800 144153720947205715 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,4916,3379718,3415315⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 1876 1900 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 749 700000 90386549482222646352 := approveClipFast 4000 1312 749 700000 0 940 3155 90386549482222646352 (by decide +kernel)
theorem e11 : Band.Earn 4000 1312 749 4916 442695020662827216 := approveClipFast 4000 1312 749 4916 0 940 3155 442695020662827216 (by decide +kernel)
theorem e12 : Band.Earn 4000 1240 620 4916 447017524179438096 := approveClipFast 4000 1240 620 4916 100 760 3289 447017524179438096 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,700000,4916,9,737,363,639,749,620,1240,6⟩,730,737,642,10,9,0,9217,177262,2767947,313914,2767947,315542,35785,⟨3120,6,667,65,50,79,11,130,29,3005700580015,475,149⟩,⟨27506,6,667,101,405,259,19,393,79,40,996,279⟩,4585,1440,1570,172⟩
theorem ts3 : SoundFracSemi r3 1900 49625 5628 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 1876 1900 49625 5628 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 1876 1900 g0 g1 g0loss 90386549482222646352 442695020662827216 89332742001894835536 447017524179438096 g0ok g1ok g0lossok fp e10 e11 e2 e12 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1876 1900 49625 5628 558600) 25 145849478847912850 := ⟨r3,98,374,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 1900 172788201429904943 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1876 1900 49625 5628 558600) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 1900 172788201429904943 8681297792758872 [⟨25,100000000,145849478847912850⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1876 1900 49625 5628 558600) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1876 1900 49625 5628 558600) 25 145849478847912850 := ⟨r3,98,374,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1900 172788201429904943 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1876 1900 49625 5628 558600) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1900 172788201429904943 17370388488953582 [⟨25,100000000,145849478847912850⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1876 1900 49625 5628 558600) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1876 1900 49625 5628 558600) 25 145849478847912850 := ⟨r3,98,374,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1900 172788201429904943 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1876 1900 49625 5628 558600) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1900 172788201429904943 26059479185148291 [⟨25,100000000,145849478847912850⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1876 1900 49625 5628 558600) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 1876 1900 49625 5628 558600 172788201429904943 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4442,3212797,3246259⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 1876 1900 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e13 : Band.Earn 4000 1312 731 700000 91464470163532802016 := approveClipFast 4000 1312 731 700000 0 940 3173 91464470163532802016 (by decide +kernel)
theorem e14 : Band.Earn 4000 1312 731 4442 387414540815499504 := approveClipFast 4000 1312 731 4442 0 940 3173 387414540815499504 (by decide +kernel)
theorem e15 : Band.Earn 4000 1240 620 4442 386403507165038256 := approveClipFast 4000 1240 620 4442 100 760 3289 386403507165038256 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,700000,4442,9,722,357,638,731,620,1240,6⟩,715,722,641,9,8,0,9367,180179,2238154,253830,2238154,258627,29331,⟨3858,6,667,71,57,84,12,140,33,3006300650017,527,163⟩,⟨34016,6,667,112,455,292,20,437,88,44,1106,310⟩,5195,1608,1660,181⟩
theorem ts4 : SoundFracSemi r4 1900 49625 5628 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 1876 1900 49625 5628 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 1876 1900 g0 g1 g0loss 91464470163532802016 387414540815499504 89332742001894835536 386403507165038256 g0ok g1ok g0lossok fp e13 e14 e2 e15 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1876 1900 49625 5628 478800) 23 177750388455073408 := ⟨r4,84,365,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 1900 211872101914112775 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1876 1900 49625 5628 478800) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 1900 211872101914112775 11037506510816691 [⟨23,100000000,177750388455073408⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1876 1900 49625 5628 478800) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1876 1900 49625 5628 478800) 23 177750388455073408 := ⟨r4,84,365,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1900 211872101914112775 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1876 1900 49625 5628 478800) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1900 211872101914112775 22084921012865173 [⟨23,100000000,177750388455073408⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1876 1900 49625 5628 478800) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1876 1900 49625 5628 478800) 23 177750388455073408 := ⟨r4,84,365,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1900 211872101914112775 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1876 1900 49625 5628 478800) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1900 211872101914112775 33132335514913655 [⟨23,100000000,177750388455073408⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1876 1900 49625 5628 478800) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 1876 1900 49625 5628 478800 211872101914112775 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed6 : Seed := ⟨g0,4156,3093668,3125606⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 1876 1900 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 709 700000 92724718742084354760 := approveClipFast 4000 1312 709 700000 0 940 3195 92724718742084354760 (by decide +kernel)
theorem e20 : Band.Earn 4000 1312 709 4156 356571276708943944 := approveClipFast 4000 1312 709 4156 0 940 3195 356571276708943944 (by decide +kernel)
theorem e21 : Band.Earn 4000 1240 620 4156 349830492679556496 := approveClipFast 4000 1240 620 4156 100 760 3289 349830492679556496 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,700000,4156,9,711,357,637,709,620,1240,6⟩,704,711,640,8,7,0,9320,179260,1858933,210822,1858933,217637,24682,⟨4645,6,667,79,62,100,12,153,36,4007000710018,576,181⟩,⟨40956,6,667,124,487,295,22,479,97,47,1220,343⟩,5810,1826,1762,192⟩
theorem ts6 : SoundFracSemi r6 1900 49625 5628 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1876 1900 49625 5628 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1876 1900 g0 g1 g0loss 92724718742084354760 356571276708943944 89332742001894835536 349830492679556496 g0ok g1ok g0lossok fp e19 e20 e2 e21 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1876 1900 49625 5628 421800) 22 219887418062093458 := ⟨r6,74,354,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 1900 258586429782954370 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1876 1900 49625 5628 421800) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 1900 258586429782954370 12540682995440941 [⟨22,100000000,219887418062093458⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1876 1900 49625 5628 421800) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1876 1900 49625 5628 421800) 22 219887418062093458 := ⟨r6,74,354,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1900 258586429782954370 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1876 1900 49625 5628 421800) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1900 258586429782954370 25092623332115406 [⟨22,100000000,219887418062093458⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1876 1900 49625 5628 421800) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1876 1900 49625 5628 421800) 22 219887418062093458 := ⟨r6,74,354,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1900 258586429782954370 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1876 1900 49625 5628 421800) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1900 258586429782954370 37644563668789872 [⟨22,100000000,219887418062093458⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1876 1900 49625 5628 421800) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 1876 1900 49625 5628 421800 258586429782954370 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨649800,121611145143177996,144153720947205715⟩,⟨558600,92976664660478768,172788201429904943⟩,⟨478800,53892764176270936,211872101914112775⟩,⟨421800,7178436307429341,258586429782954370⟩]
theorem gate : doorsSemantic d0 1876 1900 49625 5628 stops := ⟨f2,f3,f4,f6,trivial⟩
def ticket : Ticket := ⟨458021406105119391745,349144231608640513,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 1876 1900 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1900 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[24773],[48749,46469],[58517,56964,43772],[64019,62729,52624,39436]],[(0,421800),(421800,47749),(469549,9251),(478800,38498),(517298,9251),(526549,38498),(565047,47749),(612796,47749),(660545,47749),(708294,57000),(765294,38498),(803792,95498),(899290,238745),(1138035,2130934433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1876 1900 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1876 1900 49625 5628 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1876to1900
