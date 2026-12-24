import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1726to1750
theorem fp : FracPrice 1726 49475 5178 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,620000,591395,591395⟩
def g1 : Grid := ⟨4000,1240,2927,⟨1303852221,5999010828480,2105695556100,65504217085100352⟩,13212379851264⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,6739,3546587,3587598⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 1726 1750 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4000 1312 777 620000 78474764424113335872 := approveClipFast 4000 1312 777 620000 0 940 3127 78474764424113335872 (by decide +kernel)
theorem e1 : Band.Earn 4000 1312 777 6739 662981395888867968 := approveClipFast 4000 1312 777 6739 0 940 3127 662981395888867968 (by decide +kernel)
theorem e2 : Band.Earn 4000 1240 620 620000 79102528159802035536 := approveClipFast 4000 1240 620 620000 100 760 3289 79102528159802035536 (by decide +kernel)
theorem e3 : Band.Earn 4000 1240 620 6739 680138522106127776 := approveClipFast 4000 1240 620 6739 100 760 3289 680138522106127776 (by decide +kernel)
def r0 : Suite := ⟨⟨4000,1312,620000,6739,10,783,395,642,777,620,1240,6⟩,775,783,646,14,13,0,8883,159448,4103327,429449,4103327,442369,46297,⟨2105,6,667,48,47,72,10,110,28,14,395,122⟩,⟨20106,7,656,77,425,251,17,339,74,37,875,226⟩,4000,1312,1572,165⟩
theorem ts0 : SoundFracSemi r0 1750 49475 5178 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 1726 1750 49475 5178 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 1726 1750 g0 g1 g0loss 78474764424113335872 662981395888867968 79102528159802035536 680138522106127776 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 1726 1750 49475 5178 740250) 31 124988250766294063 := ⟨r0,141,388,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1770,726⟩) 1750 139588506459689207 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 1726 1750 49475 5178 740250) := schedule (strip auxSeed0 empty ⟨1770,726⟩) 1750 139588506459689207 4645949003593568 [⟨31,100000000,124988250766294063⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 1726 1750 49475 5178 740250) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1726 1750 49475 5178 740250) 31 124988250766294063 := ⟨r0,141,388,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1750 139588506459689207 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1726 1750 49475 5178 740250) := schedule (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1750 139588506459689207 9296068516345690 [⟨31,100000000,124988250766294063⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1726 1750 49475 5178 740250) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1726 1750 49475 5178 740250) 31 124988250766294063 := ⟨r0,141,388,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1750 139588506459689207 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1726 1750 49475 5178 740250) := schedule (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1750 139588506459689207 13946188029097811 [⟨31,100000000,124988250766294063⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1726 1750 49475 5178 740250) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 1726 1750 49475 5178 740250 139588506459689207 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched0_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched0_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched0_2))⟩
def auxSeed2 : Seed := ⟨g0,5257,3250591,3287487⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 1726 1750 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e6 : Band.Earn 4000 1312 779 620000 78359848425511755696 := approveClipFast 4000 1312 779 620000 0 940 3125 78359848425511755696 (by decide +kernel)
theorem e7 : Band.Earn 4000 1312 779 5257 474070354025172984 := approveClipFast 4000 1312 779 5257 0 940 3125 474070354025172984 (by decide +kernel)
theorem e8 : Band.Earn 4000 1240 620 5257 490623810681358656 := approveClipFast 4000 1240 620 5257 100 760 3289 490623810681358656 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,620000,5257,10,755,366,641,779,620,1240,6⟩,747,755,644,11,10,0,7846,177174,3161094,330836,3161094,345820,36193,⟨2732,6,667,59,49,61,12,110,32,3005700520016,419,139⟩,⟨26099,6,667,96,427,225,20,357,85,41,930,275⟩,4000,1316,1582,166⟩
theorem ts2 : SoundFracSemi r2 1750 49475 5178 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 1726 1750 49475 5178 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 1726 1750 g0 g1 g0loss 78359848425511755696 474070354025172984 79102528159802035536 490623810681358656 g0ok g1ok g0lossok fp e6 e7 e2 e8 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1726 1750 49475 5178 598500) 24 126067503268320761 := ⟨r2,114,389,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 1750 156244972231915066 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1726 1750 49475 5178 598500) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 1750 156244972231915066 9743261244784258 [⟨24,100000000,126067503268320761⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1726 1750 49475 5178 598500) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1726 1750 49475 5178 598500) 24 126067503268320761 := ⟨r2,114,389,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1750 156244972231915066 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1726 1750 49475 5178 598500) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1750 156244972231915066 19495268681191395 [⟨24,100000000,126067503268320761⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1726 1750 49475 5178 598500) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1726 1750 49475 5178 598500) 24 126067503268320761 := ⟨r2,114,389,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1750 156244972231915066 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1726 1750 49475 5178 598500) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1750 156244972231915066 29247276117598532 [⟨24,100000000,126067503268320761⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1726 1750 49475 5178 598500) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 1726 1750 49475 5178 598500 156244972231915066 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def auxSeed4 : Seed := ⟨g0,4650,3074905,3109358⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 1726 1750 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e12 : Band.Earn 4000 1312 743 620000 80363081886444710856 := approveClipFast 4000 1312 743 620000 30 940 3161 80363081886444710856 (by decide +kernel)
theorem e13 : Band.Earn 4000 1312 743 4650 410483966703866856 := approveClipFast 4000 1312 743 4650 30 940 3161 410483966703866856 (by decide +kernel)
theorem e14 : Band.Earn 4000 1240 620 4650 413002063154479536 := approveClipFast 4000 1240 620 4650 100 760 3289 413002063154479536 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,620000,4650,10,738,367,640,743,620,1240,6⟩,730,738,643,9,9,0,7778,175616,2499594,261604,2499594,277206,29012,⟨3455,6,667,71,51,76,12,130,32,3005800630016,508,161⟩,⟨33006,6,667,108,481,260,21,421,89,44,1066,303⟩,4976,1578,1673,175⟩
theorem ts4 : SoundFracSemi r4 1750 49475 5178 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 1726 1750 49475 5178 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 1726 1750 g0 g1 g0loss 80363081886444710856 410483966703866856 79102528159802035536 413002063154479536 g0ok g1ok g0lossok fp e12 e13 e2 e14 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1726 1750 49475 5178 514500) 23 162997726833760090 := ⟨r4,98,371,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 1750 197043520952224138 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1726 1750 49475 5178 514500) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 1750 197043520952224138 11012619860369939 [⟨23,100000000,162997726833760090⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1726 1750 49475 5178 514500) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1726 1750 49475 5178 514500) 23 162997726833760090 := ⟨r4,98,371,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1750 197043520952224138 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1726 1750 49475 5178 514500) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1750 197043520952224138 22035125372078671 [⟨23,100000000,162997726833760090⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1726 1750 49475 5178 514500) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1726 1750 49475 5178 514500) 23 162997726833760090 := ⟨r4,98,371,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1750 197043520952224138 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1726 1750 49475 5178 514500) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1750 197043520952224138 33057630883787403 [⟨23,100000000,162997726833760090⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1726 1750 49475 5178 514500) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 1726 1750 49475 5178 514500 197043520952224138 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4224,2921460,2953779⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 1726 1750 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e15 : Band.Earn 4000 1312 737 620000 80705792957607307296 := approveClipFast 4000 1312 737 620000 30 940 3167 80705792957607307296 (by decide +kernel)
theorem e16 : Band.Earn 4000 1312 737 4224 357169870468456992 := approveClipFast 4000 1312 737 4224 30 940 3167 357169870468456992 (by decide +kernel)
theorem e17 : Band.Earn 4000 1240 620 4224 358526174445335376 := approveClipFast 4000 1240 620 4224 100 760 3289 358526174445335376 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,620000,4224,10,723,355,639,737,620,1240,6⟩,716,723,642,8,7,0,8075,182381,2086443,218364,1961398,205277,21484,⟨4139,6,667,79,55,90,12,146,33,3006200710017,569,179⟩,⟨39541,6,667,123,466,310,21,470,95,47,1205,339⟩,5376,1692,1745,195⟩
theorem ts5 : SoundFracSemi r5 1750 49475 5178 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 1726 1750 49475 5178 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 1726 1750 g0 g1 g0loss 80705792957607307296 357169870468456992 79102528159802035536 358526174445335376 g0ok g1ok g0lossok fp e15 e16 e2 e17 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 1726 1750 49475 5178 441000) 20 199382768531446732 := ⟨r5,84,368,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 1750 249937511482006996 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 1726 1750 49475 5178 441000) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 1750 249937511482006996 16438662881951628 [⟨20,100000000,199382768531446732⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 1726 1750 49475 5178 441000) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1726 1750 49475 5178 441000) 20 199382768531446732 := ⟨r5,84,368,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1750 249937511482006996 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1726 1750 49475 5178 441000) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1750 249937511482006996 32892082188059123 [⟨20,100000000,199382768531446732⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1726 1750 49475 5178 441000) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1726 1750 49475 5178 441000) 20 199382768531446732 := ⟨r5,84,368,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1750 249937511482006996 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1726 1750 49475 5178 441000) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1750 249937511482006996 49345501494166619 [⟨20,100000000,199382768531446732⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1726 1750 49475 5178 441000) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 1726 1750 49475 5178 441000 249937511482006996 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4143,2888714,2920578⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 1726 1750 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e18 : Band.Earn 4000 1312 733 620000 80931901419348619968 := approveClipFast 4000 1312 733 620000 30 940 3171 80931901419348619968 (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 733 4143 347916669510130488 := approveClipFast 4000 1312 733 4143 30 940 3171 347916669510130488 (by decide +kernel)
theorem e20 : Band.Earn 4000 1240 620 4143 348168082930216416 := approveClipFast 4000 1240 620 4143 100 760 3289 348168082930216416 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,620000,4143,10,720,354,639,733,620,1240,6⟩,713,720,642,8,7,0,8103,183021,1985807,207832,1873357,196063,20519,⟨4348,6,667,79,58,94,12,149,34,4006400720017,578,179⟩,⟨41545,6,667,125,489,299,22,482,97,47,1229,345⟩,5492,1702,1772,198⟩
theorem ts6 : SoundFracSemi r6 1750 49475 5178 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1726 1750 49475 5178 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1726 1750 g0 g1 g0loss 80931901419348619968 347916669510130488 79102528159802035536 348168082930216416 g0ok g1ok g0lossok fp e18 e19 e2 e20 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1726 1750 49475 5178 425250) 20 206671983998430414 := ⟨r6,81,366,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 1750 257226726948990678 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1726 1750 49475 5178 425250) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 1750 257226726948990678 16438662881951628 [⟨20,100000000,206671983998430414⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1726 1750 49475 5178 425250) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1726 1750 49475 5178 425250) 20 206671983998430414 := ⟨r6,81,366,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1750 257226726948990678 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1726 1750 49475 5178 425250) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1750 257226726948990678 32892082188059123 [⟨20,100000000,206671983998430414⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1726 1750 49475 5178 425250) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1726 1750 49475 5178 425250) 20 206671983998430414 := ⟨r6,81,366,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1750 257226726948990678 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1726 1750 49475 5178 425250) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1750 257226726948990678 49345501494166619 [⟨20,100000000,206671983998430414⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1726 1750 49475 5178 425250) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 1726 1750 49475 5178 425250 257226726948990678 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨740250,126176359630694504,139588506459689207⟩,⟨598500,109519893858468645,156244972231915066⟩,⟨514500,68721345138159573,197043520952224138⟩,⟨441000,15827354608376715,249937511482006996⟩,⟨425250,8538139141393033,257226726948990678⟩]
theorem gate : doorsSemantic d0 1726 1750 49475 5178 stops := ⟨f0,f2,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨456988689284549689345,348357099885645313,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 1726 1750 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1750 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[26283],[32344,24920],[52924,50624,48481],[61861,60203,58712,44441],[64863,63360,62018,49843,32903]],[(0,425250),(425250,47749),(472999,47749),(520748,47749),(568497,47749),(616246,47749),(663995,47749),(711744,47749),(759493,47749),(807242,47749),(854991,47749),(902740,238745),(1141485,2130927432)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1726 1750 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1726 1750 49475 5178 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1726to1750
