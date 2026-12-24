import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan3176to3200
theorem fp : FracPrice 3176 50925 9528 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3970,1308,2918,⟨1423075925,6549626073600,2420016771570,69763010411118048⟩,14303777682300⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 68928842572289280
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1100000,588265,588265⟩
def g1 : Grid := ⟨3970,1160,2893,⟨1144669351,5189254365190,1732058666100,57180471531052128⟩,11524004042712⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,5632,5627024,5665056⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 3176 3200 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 3970 1308 721 1100000 141207922512765005904 := approveClipFast 3970 1308 721 1100000 30 933 3154 141207922512765005904 (by decide +kernel)
theorem e1 : Band.Earn 3970 1308 721 5632 535311135370227024 := approveClipFast 3970 1308 721 5632 30 933 3154 535311135370227024 (by decide +kernel)
theorem e2 : Band.Earn 3970 1160 580 1100000 125586548032091103144 := approveClipFast 3970 1160 580 1100000 99 754 3305 125586548032091103144 (by decide +kernel)
theorem e3 : Band.Earn 3970 1160 580 5632 483673343192587944 := approveClipFast 3970 1160 580 5632 99 754 3305 483673343192587944 (by decide +kernel)
def r0 : Suite := ⟨⟨3970,1308,1100000,5632,6,708,348,624,721,580,1160,6⟩,701,702,626,14,14,1,18277,173107,3566645,667314,5507108,1030372,192781,⟨2386,6,662,48,54,71,10,120,26,3005800450013,387,115⟩,⟨12753,6,662,68,282,150,17,235,71,36,640,205⟩,5556,1652,1145,97⟩
theorem ts0 : SoundFracSemi r0 3200 50925 9528 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 3176 3200 50925 9528 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 3176 3200 g0 g1 g0loss 141207922512765005904 535311135370227024 125586548032091103144 483673343192587944 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1759,722⟩) 3176 3200 50925 9528 806400) 43 94738482465244391 := ⟨r0,84,360,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1759,722⟩) 3200 101319048366132139 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1759,722⟩) 3176 3200 50925 9528 806400) := schedule (strip auxSeed0 empty ⟨1759,722⟩) 3200 101319048366132139 1800618431855261 [⟨43,100000000,94738482465244391⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1759,722⟩) 3176 3200 50925 9528 806400) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1759,722⟩ ⟨2864,1046⟩) 3176 3200 50925 9528 806400) 43 94738482465244391 := ⟨r0,84,360,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1759,722⟩ ⟨2864,1046⟩) 3200 101319048366132139 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1759,722⟩ ⟨2864,1046⟩) 3176 3200 50925 9528 806400) := schedule (strip auxSeed0 ⟨1759,722⟩ ⟨2864,1046⟩) 3200 101319048366132139 3601236863075553 [⟨43,100000000,94738482465244391⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1759,722⟩ ⟨2864,1046⟩) 3176 3200 50925 9528 806400) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2864,1046⟩ (finish auxSeed0)) 3176 3200 50925 9528 806400) 43 94738482465244391 := ⟨r0,84,360,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2864,1046⟩ (finish auxSeed0)) 3200 101319048366132139 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2864,1046⟩ (finish auxSeed0)) 3176 3200 50925 9528 806400) := schedule (strip auxSeed0 ⟨2864,1046⟩ (finish auxSeed0)) 3200 101319048366132139 5403484813238125 [⟨43,100000000,94738482465244391⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2864,1046⟩ (finish auxSeed0)) 3176 3200 50925 9528 806400) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 3176 3200 50925 9528 806400 101319048366132139 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched0_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched0_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched0_2))⟩
def g2 : Grid := ⟨3970,1194,2899,⟨1206555896,5489027399830,1877808719280,59996385921239664⟩,12142280062848⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5169,5423215,5459707⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 3176 3200 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 3970 1308 675 1100000 145755386608313405592 := approveClipFast 3970 1308 675 1100000 74 933 3200 145755386608313405592 (by decide +kernel)
theorem e5 : Band.Earn 3970 1308 675 5169 495043976730986352 := approveClipFast 3970 1308 675 5169 74 933 3200 495043976730986352 (by decide +kernel)
theorem e6 : Band.Earn 3970 1194 597 1100000 130764386243764472040 := approveClipFast 3970 1194 597 1100000 99 754 3286 130764386243764472040 (by decide +kernel)
theorem e7 : Band.Earn 3970 1194 597 5169 448032749867776080 := approveClipFast 3970 1194 597 5169 99 754 3286 448032749867776080 (by decide +kernel)
def r1 : Suite := ⟨⟨3970,1308,1100000,5169,6,698,361,625,675,597,1194,6⟩,690,692,627,12,11,1,17516,165873,2762317,516826,5018598,938973,175680,⟨3081,6,662,56,59,92,10,133,28,4006500520014,442,133⟩,⟨16466,6,662,80,292,191,17,285,69,35,762,227⟩,7646,2302,1247,98⟩
theorem ts1 : SoundFracSemi r1 3200 50925 9528 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 3176 3200 50925 9528 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 3176 3200 g0 g2 g0loss 145755386608313405592 495043976730986352 130764386243764472040 448032749867776080 g0ok g2ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 3176 3200 50925 9528 700800) 43 123864580333372283 := ⟨r1,73,337,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1759,722⟩) 3200 130445146234260031 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 3176 3200 50925 9528 700800) := schedule (strip auxSeed1 empty ⟨1759,722⟩) 3200 130445146234260031 1800618431855261 [⟨43,100000000,123864580333372283⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 3176 3200 50925 9528 700800) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3176 3200 50925 9528 700800) 43 123864580333372283 := ⟨r1,73,337,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3200 130445146234260031 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3176 3200 50925 9528 700800) := schedule (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3200 130445146234260031 3601236863075553 [⟨43,100000000,123864580333372283⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3176 3200 50925 9528 700800) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3176 3200 50925 9528 700800) 43 123864580333372283 := ⟨r1,73,337,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3200 130445146234260031 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3176 3200 50925 9528 700800) := schedule (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3200 130445146234260031 5403484813238125 [⟨43,100000000,123864580333372283⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3176 3200 50925 9528 700800) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 3176 3200 50925 9528 700800 130445146234260031 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched1_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched1_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g0,4893,5283377,5318812⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 3176 3200 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e8 : Band.Earn 3970 1308 675 4893 458424759183879312 := approveClipFast 3970 1308 675 4893 74 933 3200 458424759183879312 (by decide +kernel)
theorem e9 : Band.Earn 3970 1194 597 4893 415180817867023920 := approveClipFast 3970 1194 597 4893 99 754 3286 415180817867023920 (by decide +kernel)
def r2 : Suite := ⟨⟨3970,1308,1100000,4893,6,690,353,624,675,597,1194,6⟩,686,690,626,11,11,0,17948,169983,2651465,496085,2651465,502857,94084,⟨3210,6,662,60,57,81,11,134,29,3006300550015,461,141⟩,⟨17154,6,662,81,304,199,17,289,70,35,772,230⟩,4431,1356,1238,131⟩
theorem ts2 : SoundFracSemi r2 3200 50925 9528 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 3176 3200 50925 9528 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 3176 3200 g0 g2 g0loss 145755386608313405592 458424759183879312 130764386243764472040 415180817867023920 g0ok g2ok g0lossok fp e4 e8 e6 e9 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1759,722⟩) 3176 3200 50925 9528 633600) 40 144267150669726729 := ⟨r2,66,337,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1759,722⟩) 3200 151414476422841725 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1759,722⟩) 3176 3200 50925 9528 633600) := schedule (strip auxSeed2 empty ⟨1759,722⟩) 3200 151414476422841725 2225502829314122 [⟨40,100000000,144267150669726729⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1759,722⟩) 3176 3200 50925 9528 633600) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3176 3200 50925 9528 633600) 40 144267150669726729 := ⟨r2,66,337,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3200 151414476422841725 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3176 3200 50925 9528 633600) := schedule (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3200 151414476422841725 4451005657843442 [⟨40,100000000,144267150669726729⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3176 3200 50925 9528 633600) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3176 3200 50925 9528 633600) 40 144267150669726729 := ⟨r2,66,337,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3200 151414476422841725 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3176 3200 50925 9528 633600) := schedule (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3200 151414476422841725 6678522516081840 [⟨40,100000000,144267150669726729⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3176 3200 50925 9528 633600) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 3176 3200 50925 9528 633600 151414476422841725 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched2_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched2_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,4713,5183356,5218035⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 3176 3200 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e10 : Band.Earn 3970 1308 687 1100000 144570880710297514872 := approveClipFast 3970 1308 687 1100000 74 933 3188 144570880710297514872 (by decide +kernel)
theorem e11 : Band.Earn 3970 1308 687 4713 429764834200937400 := approveClipFast 3970 1308 687 4713 99 933 3188 429764834200937400 (by decide +kernel)
theorem e12 : Band.Earn 3970 1194 597 4713 393755644823055120 := approveClipFast 3970 1194 597 4713 99 754 3286 393755644823055120 (by decide +kernel)
def r3 : Suite := ⟨⟨3970,1308,1100000,4713,6,685,342,624,687,597,1194,6⟩,681,685,626,11,10,0,18671,176857,2463588,460934,2463588,469628,87866,⟨3455,6,662,60,62,76,12,130,32,4006900550016,460,143⟩,⟨18463,6,662,86,299,213,17,307,71,35,820,241⟩,4426,1376,1261,134⟩
theorem ts3 : SoundFracSemi r3 3200 50925 9528 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 3176 3200 50925 9528 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 3176 3200 g0 g2 g0loss 144570880710297514872 429764834200937400 130764386243764472040 393755644823055120 g0ok g2ok g0lossok fp e10 e11 e6 e12 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 3176 3200 50925 9528 585600) 37 150297576345376850 := ⟨r3,61,343,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1759,722⟩) 3200 159203384261171119 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 3176 3200 50925 9528 585600) := schedule (strip auxSeed3 empty ⟨1759,722⟩) 3200 159203384261171119 2795303260299580 [⟨37,100000000,150297576345376850⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 3176 3200 50925 9528 585600) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3176 3200 50925 9528 585600) 37 150297576345376850 := ⟨r3,61,343,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3200 159203384261171119 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3176 3200 50925 9528 585600) := schedule (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3200 159203384261171119 5590606519613426 [⟨37,100000000,150297576345376850⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3176 3200 50925 9528 585600) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3176 3200 50925 9528 585600) 37 150297576345376850 := ⟨r3,61,343,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3200 159203384261171119 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3176 3200 50925 9528 585600) := schedule (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3200 159203384261171119 8388439465134795 [⟨37,100000000,150297576345376850⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3176 3200 50925 9528 585600) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 3176 3200 50925 9528 585600 159203384261171119 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched3_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched3_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4467,5033627,5067175⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 3176 3200 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e13 : Band.Earn 3970 1308 661 1100000 147177844177876086744 := approveClipFast 3970 1308 661 1100000 99 933 3214 147177844177876086744 (by decide +kernel)
theorem e14 : Band.Earn 3970 1308 661 4467 407020065485451624 := approveClipFast 3970 1308 661 4467 99 933 3214 407020065485451624 (by decide +kernel)
theorem e15 : Band.Earn 3970 1160 580 4467 350496158723956944 := approveClipFast 3970 1160 580 4467 99 754 3305 350496158723956944 (by decide +kernel)
def r4 : Suite := ⟨⟨3970,1308,1100000,4467,6,677,347,623,661,580,1160,6⟩,673,677,625,9,8,0,18248,172830,2053939,384289,2053939,395339,73967,⟨4144,6,662,71,62,90,12,147,33,4007000640017,528,165⟩,⟨22145,6,662,98,300,230,18,334,76,38,919,270⟩,5235,1636,1345,142⟩
theorem ts4 : SoundFracSemi r4 3200 50925 9528 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 3176 3200 50925 9528 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 3176 3200 g0 g1 g0loss 147177844177876086744 407020065485451624 125586548032091103144 350496158723956944 g0ok g1ok g0lossok fp e13 e14 e2 e15 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 3176 3200 50925 9528 518400) 37 194371067143105279 := ⟨r4,54,330,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1759,722⟩) 3200 203276875058899548 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 3176 3200 50925 9528 518400) := schedule (strip auxSeed4 empty ⟨1759,722⟩) 3200 203276875058899548 2795303260299580 [⟨37,100000000,194371067143105279⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 3176 3200 50925 9528 518400) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3176 3200 50925 9528 518400) 37 194371067143105279 := ⟨r4,54,330,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3200 203276875058899548 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3176 3200 50925 9528 518400) := schedule (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3200 203276875058899548 5590606519613426 [⟨37,100000000,194371067143105279⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3176 3200 50925 9528 518400) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3176 3200 50925 9528 518400) 37 194371067143105279 := ⟨r4,54,330,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3200 203276875058899548 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3176 3200 50925 9528 518400) := schedule (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3200 203276875058899548 8388439465134795 [⟨37,100000000,194371067143105279⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3176 3200 50925 9528 518400) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 3176 3200 50925 9528 518400 203276875058899548 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched4_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched4_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4303,4924300,4957021⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 3176 3200 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e16 : Band.Earn 3970 1308 673 1100000 145955048108712089040 := approveClipFast 3970 1308 673 1100000 99 933 3202 145955048108712089040 (by decide +kernel)
theorem e17 : Band.Earn 3970 1308 673 4303 380850380240768208 := approveClipFast 3970 1308 673 4303 99 933 3202 380850380240768208 (by decide +kernel)
theorem e18 : Band.Earn 3970 1194 597 4303 344953861778459520 := approveClipFast 3970 1194 597 4303 99 754 3286 344953861778459520 (by decide +kernel)
def r5 : Suite := ⟨⟨3970,1308,1100000,4303,6,672,336,624,673,597,1194,7⟩,668,672,626,8,7,0,19066,180606,1827225,341871,1827225,355187,66455,⟨4658,6,662,79,62,101,12,167,33,4006900720017,596,181⟩,⟨24892,6,662,108,296,235,19,346,83,41,991,297⟩,6072,1844,1399,147⟩
theorem ts5 : SoundFracSemi r5 3200 50925 9528 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 3176 3200 50925 9528 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 3176 3200 g0 g2 g0loss 145955048108712089040 380850380240768208 130764386243764472040 344953861778459520 g0ok g2ok g0lossok fp e16 e17 e6 e18 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 3176 3200 50925 9528 460800) 33 233263904421409037 := ⟨r5,48,336,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1759,722⟩) 3200 245575254259395326 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 3176 3200 50925 9528 460800) := schedule (strip auxSeed5 empty ⟨1759,722⟩) 3200 245575254259395326 3902500521554004 [⟨33,100000000,233263904421409037⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 3176 3200 50925 9528 460800) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3176 3200 50925 9528 460800) 33 233263904421409037 := ⟨r5,48,336,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3200 245575254259395326 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3176 3200 50925 9528 460800) := schedule (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3200 245575254259395326 7805001041731831 [⟨33,100000000,233263904421409037⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3176 3200 50925 9528 460800) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3176 3200 50925 9528 460800) 33 233263904421409037 := ⟨r5,48,336,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3200 245575254259395326 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3176 3200 50925 9528 460800) := schedule (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3200 245575254259395326 11711033236588552 [⟨33,100000000,233263904421409037⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3176 3200 50925 9528 460800) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 3176 3200 50925 9528 460800 245575254259395326 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched5_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched5_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4218,4864292,4896560⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 3176 3200 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e19 : Band.Earn 3970 1308 669 1100000 146366062771555992384 := approveClipFast 3970 1308 669 1100000 99 933 3206 146366062771555992384 (by decide +kernel)
theorem e20 : Band.Earn 3970 1308 669 4218 370934942809391712 := approveClipFast 3970 1308 669 4218 99 933 3206 370934942809391712 (by decide +kernel)
theorem e21 : Band.Earn 3970 1194 597 4218 334836418952140920 := approveClipFast 3970 1194 597 4218 99 754 3286 334836418952140920 (by decide +kernel)
def r6 : Suite := ⟨⟨3970,1308,1100000,4218,6,668,334,623,669,597,1194,7⟩,664,668,625,8,7,0,19101,180941,1682348,314765,1682348,329051,61565,⟨5059,6,662,79,68,109,12,175,33,4007500730017,610,183⟩,⟨27036,6,662,110,322,255,19,360,87,43,1017,305⟩,6244,1874,1444,152⟩
theorem ts6 : SoundFracSemi r6 3200 50925 9528 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 3176 3200 50925 9528 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 3176 3200 g0 g2 g0loss 146366062771555992384 370934942809391712 130764386243764472040 334836418952140920 g0ok g2ok g0lossok fp e19 e20 e6 e21 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 3176 3200 50925 9528 432000) 33 252471231418250543 := ⟨r6,45,334,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1759,722⟩) 3200 264782581256236832 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 3176 3200 50925 9528 432000) := schedule (strip auxSeed6 empty ⟨1759,722⟩) 3200 264782581256236832 3902500521554004 [⟨33,100000000,252471231418250543⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 3176 3200 50925 9528 432000) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3176 3200 50925 9528 432000) 33 252471231418250543 := ⟨r6,45,334,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3200 264782581256236832 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3176 3200 50925 9528 432000) := schedule (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3200 264782581256236832 7805001041731831 [⟨33,100000000,252471231418250543⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3176 3200 50925 9528 432000) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3176 3200 50925 9528 432000) 33 252471231418250543 := ⟨r6,45,334,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3200 264782581256236832 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3176 3200 50925 9528 432000) := schedule (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3200 264782581256236832 11711033236588552 [⟨33,100000000,252471231418250543⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3176 3200 50925 9528 432000) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 3176 3200 50925 9528 432000 264782581256236832 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched6_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched6_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched6_2))⟩
def stops : List Stop := [⟨806400,164513255514907572,101319048366132139⟩,⟨700800,135387157646779680,130445146234260031⟩,⟨633600,114417827458197986,151414476422841725⟩,⟨585600,106628919619868592,159203384261171119⟩,⟨518400,62555428822140163,203276875058899548⟩,⟨460800,20257049621644385,245575254259395326⟩,⟨432000,1049722624802879,264782581256236832⟩]
theorem gate : doorsSemantic d0 3176 3200 50925 9528 stops := ⟨f0,f1,f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨460290450276787216897,351945760357158913,1001120,[]⟩
theorem fit : fitAllPlus d0 g0loss 3176 3200 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 3200 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[12912],[35052,34432],[51159,50870,44872],[61162,60959,56996,45495],[62622,62429,58668,48045,25420],[66250,66077,62752,53833,39427,35461],[70713,70561,67671,60251,49847,47490,39595]],[(0,432000),(432000,28800),(460800,18949),(479749,28800),(508549,18949),(527498,28800),(556298,18949),(575247,10353),(585600,18447),(604047,18949),(622996,10604),(633600,37145),(670745,30055),(700800,17694),(718494,47749),(766243,40157),(806400,7592),(813992,40157),(854149,7592),(861741,190996),(1052737,2131003280)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 3176 3200 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 3176 3200 50925 9528 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan3176to3200
