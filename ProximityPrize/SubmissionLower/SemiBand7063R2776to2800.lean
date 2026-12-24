import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2776to2800
theorem fp : FracPrice 2776 50525 8328 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1000000,591441,591441⟩
def g1 : Grid := ⟨4000,1204,2921,⟨1235906991,5665608782370,1939561023330,62379792963978912⟩,12530697238620⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1204 602 1000000 122628285632459194272 := approveClipFast 4000 1204 602 1000000 100 760 3310 122628285632459194272 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5307,4885169,4922241⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 2776 2800 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 4000 1312 721 1000000 131730496122759112944 := approveClipFast 4000 1312 721 1000000 30 940 3183 131730496122759112944 (by decide +kernel)
theorem e5 : Band.Earn 4000 1312 721 5307 505369590580328832 := approveClipFast 4000 1312 721 5307 30 940 3183 505369590580328832 (by decide +kernel)
theorem e6 : Band.Earn 4000 1204 602 5307 477863693775326592 := approveClipFast 4000 1204 602 5307 100 760 3310 477863693775326592 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1312,1000000,5307,7,714,354,632,721,602,1204,6⟩,706,707,634,12,11,1,14467,176589,3033670,500037,4622805,761973,125595,⟨2847,6,667,56,54,74,11,114,31,3006200500015,411,133⟩,⟨17268,6,667,81,308,221,16,302,69,34,785,229⟩,5913,1914,1292,113⟩
theorem ts1 : SoundFracSemi r1 2800 50525 8328 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 2776 2800 50525 8328 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 2776 2800 g0 g1 g0loss 131730496122759112944 505369590580328832 122628285632459194272 477863693775326592 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2776 2800 50525 8328 688800) 37 117056380803589909 := ⟨r1,82,360,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1770,726⟩) 2800 126039503706111910 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2776 2800 50525 8328 688800) := schedule (strip auxSeed1 empty ⟨1770,726⟩) 2800 126039503706111910 2818465571462663 [⟨37,100000000,117056380803589909⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2776 2800 50525 8328 688800) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2776 2800 50525 8328 688800) 37 117056380803589909 := ⟨r1,82,360,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2800 126039503706111910 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2776 2800 50525 8328 688800) := schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2800 126039503706111910 5639461182852531 [⟨37,100000000,117056380803589909⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2776 2800 50525 8328 688800) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2776 2800 50525 8328 688800) 37 117056380803589909 := ⟨r1,82,360,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2800 126039503706111910 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2776 2800 50525 8328 688800) := schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2800 126039503706111910 8460456794242399 [⟨37,100000000,117056380803589909⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2776 2800 50525 8328 688800) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 2776 2800 50525 8328 688800 126039503706111910 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched1_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched1_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g0,5060,4780498,4816665⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 2776 2800 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 4000 1312 717 1000000 132083133897047891760 := approveClipFast 4000 1312 717 1000000 30 940 3187 132083133897047891760 (by decide +kernel)
theorem e8 : Band.Earn 4000 1312 717 5060 474386199687349200 := approveClipFast 4000 1312 717 5060 30 940 3187 474386199687349200 (by decide +kernel)
theorem e9 : Band.Earn 4000 1204 602 5060 447531566959459872 := approveClipFast 4000 1204 602 5060 100 760 3310 447531566959459872 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,1000000,5060,7,707,349,631,717,602,1204,6⟩,699,700,633,11,10,1,14651,178838,2744593,452389,4219248,695455,114631,⟨3146,6,667,60,56,80,11,133,29,3006300540015,454,141⟩,⟨19086,6,667,87,307,220,17,324,72,36,843,244⟩,6689,2078,1327,116⟩
theorem ts2 : SoundFracSemi r2 2800 50525 8328 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 2776 2800 50525 8328 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 2776 2800 g0 g1 g0loss 132083133897047891760 474386199687349200 122628285632459194272 447531566959459872 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2776 2800 50525 8328 638400) 35 132224381948828600 := ⟨r2,76,358,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 2800 142736128378284058 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2776 2800 50525 8328 638400) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 2800 142736128378284058 3314790012802195 [⟨35,100000000,132224381948828600⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2776 2800 50525 8328 638400) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2776 2800 50525 8328 638400) 35 132224381948828600 := ⟨r2,76,358,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2800 142736128378284058 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2776 2800 50525 8328 638400) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2800 142736128378284058 6632555598968709 [⟨35,100000000,132224381948828600⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2776 2800 50525 8328 638400) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2776 2800 50525 8328 638400) 35 132224381948828600 := ⟨r2,76,358,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2800 142736128378284058 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2776 2800 50525 8328 638400) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2800 142736128378284058 9950321185135222 [⟨35,100000000,132224381948828600⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2776 2800 50525 8328 638400) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 2776 2800 50525 8328 638400 142736128378284058 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,4695,4605665,4640320⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 2776 2800 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 701 1000000 133534353858641246880 := approveClipFast 4000 1312 701 1000000 75 940 3203 133534353858641246880 (by decide +kernel)
theorem e11 : Band.Earn 4000 1312 701 4695 432189718590709440 := approveClipFast 4000 1312 701 4695 75 940 3203 432189718590709440 (by decide +kernel)
theorem e12 : Band.Earn 4000 1204 602 4695 402708788466377472 := approveClipFast 4000 1204 602 4695 100 760 3310 402708788466377472 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,1000000,4695,7,697,347,631,701,602,1204,6⟩,692,697,633,10,9,0,14754,180101,2402857,396061,2402857,433013,71373,⟨3594,6,667,65,59,79,12,135,32,4006600590016,486,153⟩,⟨21801,6,667,94,321,227,18,336,74,37,897,260⟩,4728,1490,1366,142⟩
theorem ts3 : SoundFracSemi r3 2800 50525 8328 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 2776 2800 50525 8328 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 2776 2800 g0 g1 g0loss 133534353858641246880 432189718590709440 122628285632459194272 402708788466377472 g0ok g1ok g0lossok fp e10 e11 e2 e12 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2776 2800 50525 8328 554400) 33 163939463251385730 := ⟨r3,66,350,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 2800 176357374677149148 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2776 2800 50525 8328 554400) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 2800 176357374677149148 3934837238889152 [⟨33,100000000,163939463251385730⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2776 2800 50525 8328 554400) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2776 2800 50525 8328 554400) 33 163939463251385730 := ⟨r3,66,350,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2800 176357374677149148 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2776 2800 50525 8328 554400) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2800 176357374677149148 7873206646282416 [⟨33,100000000,163939463251385730⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2776 2800 50525 8328 554400) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2776 2800 50525 8328 554400) 33 163939463251385730 := ⟨r3,66,350,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2800 176357374677149148 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2776 2800 50525 8328 554400) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2800 176357374677149148 11811576053675680 [⟨33,100000000,163939463251385730⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2776 2800 50525 8328 554400) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 2776 2800 50525 8328 554400 176357374677149148 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed5 : Seed := ⟨g0,4380,4431362,4464511⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 2776 2800 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e16 : Band.Earn 4000 1312 691 1000000 134472300878312131392 := approveClipFast 4000 1312 691 1000000 75 940 3213 134472300878312131392 (by decide +kernel)
theorem e17 : Band.Earn 4000 1312 691 4380 393669200393809632 := approveClipFast 4000 1312 691 4380 75 940 3213 393669200393809632 (by decide +kernel)
theorem e18 : Band.Earn 4000 1204 602 4380 364026116616183072 := approveClipFast 4000 1204 602 4380 100 760 3310 364026116616183072 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,1000000,4380,7,686,341,630,691,602,1204,6⟩,682,686,632,8,8,0,14988,182971,1995710,328951,1802399,297088,48968,⟨4327,6,667,79,57,94,12,156,32,4006400720016,585,179⟩,⟨26248,6,667,103,353,248,19,359,84,42,974,288⟩,5352,1638,1448,166⟩
theorem ts5 : SoundFracSemi r5 2800 50525 8328 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 2776 2800 50525 8328 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 2776 2800 g0 g1 g0loss 134472300878312131392 393669200393809632 122628285632459194272 364026116616183072 g0ok g1ok g0lossok fp e16 e17 e2 e18 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2776 2800 50525 8328 470400) 30 221099125950294365 := ⟨r5,56,345,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 2800 237371005900218538 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2776 2800 50525 8328 470400) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 2800 237371005900218538 5191327677395832 [⟨30,100000000,221099125950294365⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2776 2800 50525 8328 470400) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2776 2800 50525 8328 470400) 30 221099125950294365 := ⟨r5,56,345,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2800 237371005900218538 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2776 2800 50525 8328 470400) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2800 237371005900218538 10387315431690244 [⟨30,100000000,221099125950294365⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2776 2800 50525 8328 470400) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2776 2800 50525 8328 470400) 30 221099125950294365 := ⟨r5,56,345,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2800 237371005900218538 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2776 2800 50525 8328 470400) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2800 237371005900218538 15583303185984657 [⟨30,100000000,221099125950294365⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2776 2800 50525 8328 470400) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 2776 2800 50525 8328 470400 237371005900218538 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4237,4343683,4376073⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2776 2800 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 681 1000000 135390796056421589304 := approveClipFast 4000 1312 681 1000000 75 940 3223 135390796056421589304 (by decide +kernel)
theorem e20 : Band.Earn 4000 1312 681 4237 377820523256619960 := approveClipFast 4000 1312 681 4237 75 940 3223 377820523256619960 (by decide +kernel)
theorem e21 : Band.Earn 4000 1204 602 4237 346465411617523392 := approveClipFast 4000 1204 602 4237 100 760 3310 346465411617523392 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,1000000,4237,7,681,341,630,681,602,1204,6⟩,677,681,632,8,7,0,14988,182971,1764577,290853,1606079,264728,43635,⟨4894,6,667,79,65,105,12,164,35,4007300720017,593,183⟩,⟨29686,6,667,113,352,255,20,384,89,43,1059,313⟩,5493,1696,1514,174⟩
theorem ts6 : SoundFracSemi r6 2800 50525 8328 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2776 2800 50525 8328 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2776 2800 g0 g1 g0loss 135390796056421589304 377820523256619960 122628285632459194272 346465411617523392 g0ok g1ok g0lossok fp e19 e20 e2 e21 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2776 2800 50525 8328 428400) 29 245808634439909020 := ⟨r6,51,340,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 2800 263723761435328888 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2776 2800 50525 8328 428400) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 2800 263723761435328888 5727957142122193 [⟨29,100000000,245808634439909020⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2776 2800 50525 8328 428400) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2776 2800 50525 8328 428400) 29 245808634439909020 := ⟨r6,51,340,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2800 263723761435328888 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2776 2800 50525 8328 428400) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2800 263723761435328888 11461056075017928 [⟨29,100000000,245808634439909020⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2776 2800 50525 8328 428400) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2776 2800 50525 8328 428400) 29 245808634439909020 := ⟨r6,51,340,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2800 263723761435328888 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2776 2800 50525 8328 428400) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2800 263723761435328888 17194155007913663 [⟨29,100000000,245808634439909020⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2776 2800 50525 8328 428400) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2776 2800 50525 8328 428400 263723761435328888 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨688800,139725362384271801,126039503706111910⟩,⟨638400,123028737712099653,142736128378284058⟩,⟨554400,89407491413234563,176357374677149148⟩,⟨470400,28393860190165173,237371005900218538⟩,⟨428400,2041104655054823,263723761435328888⟩]
theorem gate : doorsSemantic d0 2776 2800 50525 8328 stops := ⟨f1,f2,f3,f5,f6,trivial⟩
def ticket : Ticket := ⟨464242185159901446145,353885679058931713,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 2776 2800 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2800 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[16132],[39147,38179],[57495,57053,50589],[63979,63622,58600,41430],[66762,66434,61875,47426,32756]],[(0,428400),(428400,47749),(476149,47749),(523898,30502),(554400,17247),(571647,30502),(602149,17247),(619396,30502),(649898,17247),(667145,30502),(697647,17247),(714894,30502),(745396,17247),(762643,47749),(810392,47749),(858141,238745),(1096886,2130964182)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2776 2800 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2776 2800 50525 8328 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2776to2800
