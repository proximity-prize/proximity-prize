import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2101to2125
theorem fp : FracPrice 2101 49850 6303 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,780000,591596,591596⟩
def g1 : Grid := ⟨4000,1240,2927,⟨1303852221,5999010828480,2105695556100,65504217085100352⟩,13212379851264⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1240 620 780000 99562955843987635536 := approveClipFast 4000 1240 620 780000 100 760 3289 99562955843987635536 (by decide +kernel)
def auxSeed2 : Seed := ⟨g0,5425,3877821,3915296⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 2101 2125 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 4000 1312 749 780000 100738547739878966352 := approveClipFast 4000 1312 749 780000 0 940 3155 100738547739878966352 (by decide +kernel)
theorem e8 : Band.Earn 4000 1312 749 5425 508559609577165552 := approveClipFast 4000 1312 749 5425 0 940 3155 508559609577165552 (by decide +kernel)
theorem e9 : Band.Earn 4000 1240 620 5425 512107259749753536 := approveClipFast 4000 1240 620 5425 100 760 3289 512107259749753536 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,780000,5425,8,739,365,638,749,620,1240,6⟩,731,731,641,11,11,1,11317,175068,3149797,398258,3980254,503260,63631,⟨2742,6,667,59,49,70,11,117,29,3005700520015,426,137⟩,⟨21681,6,667,88,380,225,18,334,75,37,859,249⟩,5104,1642,1464,142⟩
theorem ts2 : SoundFracSemi r2 2125 49850 6303 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 2101 2125 49850 6303 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 2101 2125 g0 g1 g0loss 100738547739878966352 508559609577165552 99562955843987635536 512107259749753536 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2101 2125 49850 6303 643875) 30 123315655966639351 := ⟨r2,101,374,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 2125 139427501314994179 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2101 2125 49850 6303 643875) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 2125 139427501314994179 5139111398385192 [⟨30,100000000,123315655966639351⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2101 2125 49850 6303 643875) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2101 2125 49850 6303 643875) 30 123315655966639351 := ⟨r2,101,374,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2125 139427501314994179 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2101 2125 49850 6303 643875) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2125 139427501314994179 10282836000905257 [⟨30,100000000,123315655966639351⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2101 2125 49850 6303 643875) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2101 2125 49850 6303 643875) 30 123315655966639351 := ⟨r2,101,374,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2125 139427501314994179 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2101 2125 49850 6303 643875) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2125 139427501314994179 15426560603425323 [⟨30,100000000,123315655966639351⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2101 2125 49850 6303 643875) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 2101 2125 49850 6303 643875 139427501314994179 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def auxSeed4 : Seed := ⟨g0,4854,3691067,3726409⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 2101 2125 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e13 : Band.Earn 4000 1312 735 780000 101676887619777219240 := approveClipFast 4000 1312 735 780000 0 940 3169 101676887619777219240 (by decide +kernel)
theorem e14 : Band.Earn 4000 1312 735 4854 439895473988700456 := approveClipFast 4000 1312 735 4854 0 940 3169 439895473988700456 (by decide +kernel)
theorem e15 : Band.Earn 4000 1240 620 4854 439089108451816176 := approveClipFast 4000 1240 620 4854 100 760 3289 439089108451816176 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,780000,4854,8,724,357,637,735,620,1240,6⟩,718,724,640,10,9,0,11585,179260,2658164,336096,2590205,327503,41409,⟨3249,6,667,65,53,82,11,134,29,3005900590015,485,149⟩,⟨25690,6,667,99,375,222,20,355,83,41,946,279⟩,4576,1406,1508,168⟩
theorem ts4 : SoundFracSemi r4 2125 49850 6303 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 2101 2125 49850 6303 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 2101 2125 g0 g1 g0loss 101676887619777219240 439895473988700456 99562955843987635536 439089108451816176 g0ok g1ok g0lossok fp e13 e14 e2 e15 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2101 2125 49850 6303 554625) 27 152039814249183883 := ⟨r4,87,367,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 2125 173766415291360270 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2101 2125 49850 6303 554625) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 2125 173766415291360270 6974274219628883 [⟨27,100000000,152039814249183883⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2101 2125 49850 6303 554625) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2101 2125 49850 6303 554625) 27 152039814249183883 := ⟨r4,87,367,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2125 173766415291360270 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2101 2125 49850 6303 554625) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2125 173766415291360270 13954809006148347 [⟨27,100000000,152039814249183883⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2101 2125 49850 6303 554625) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2101 2125 49850 6303 554625) 27 152039814249183883 := ⟨r4,87,367,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2125 173766415291360270 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2101 2125 49850 6303 554625) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2125 173766415291360270 20935343792667811 [⟨27,100000000,152039814249183883⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2101 2125 49850 6303 554625) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 2101 2125 49850 6303 554625 173766415291360270 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4452,3530858,3564370⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 2101 2125 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e16 : Band.Earn 4000 1312 699 780000 103959463610464970112 := approveClipFast 4000 1312 699 780000 0 940 3205 103959463610464970112 (by decide +kernel)
theorem e17 : Band.Earn 4000 1312 699 4452 399005895856914720 := approveClipFast 4000 1312 699 4452 0 940 3205 399005895856914720 (by decide +kernel)
theorem e18 : Band.Earn 4000 1240 620 4452 387682283895299856 := approveClipFast 4000 1240 620 4452 100 760 3289 387682283895299856 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,780000,4452,8,711,362,636,699,620,1240,6⟩,705,711,639,9,8,0,11322,175157,2118508,267862,2088191,264029,33383,⟨4076,6,667,72,60,89,12,141,34,4006700650017,528,167⟩,⟨32234,6,667,110,431,276,20,411,89,44,1068,307⟩,5148,1630,1618,180⟩
theorem ts5 : SoundFracSemi r5 2125 49850 6303 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 2101 2125 49850 6303 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 2101 2125 g0 g1 g0loss 103959463610464970112 399005895856914720 99562955843987635536 387682283895299856 g0ok g1ok g0lossok fp e16 e17 e2 e18 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2101 2125 49850 6303 478125) 26 191514809785862835 := ⟨r5,75,349,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 2125 215697303032330786 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2101 2125 49850 6303 478125) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 2125 215697303032330786 7778248624157559 [⟨26,100000000,191514809785862835⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2101 2125 49850 6303 478125) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2101 2125 49850 6303 478125) 26 191514809785862835 := ⟨r5,75,349,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2125 215697303032330786 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2101 2125 49850 6303 478125) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2125 215697303032330786 15563479515468603 [⟨26,100000000,191514809785862835⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2101 2125 49850 6303 478125) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2101 2125 49850 6303 478125) 26 191514809785862835 := ⟨r5,75,349,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2125 215697303032330786 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2101 2125 49850 6303 478125) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2125 215697303032330786 23348710406779647 [⟨26,100000000,191514809785862835⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2101 2125 49850 6303 478125) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 2101 2125 49850 6303 478125 215697303032330786 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4219,3424028,3456320⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2101 2125 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 703 780000 103925920659333392304 := approveClipFast 4000 1312 703 780000 30 940 3201 103925920659333392304 (by decide +kernel)
theorem e20 : Band.Earn 4000 1312 703 4219 367633655148104064 := approveClipFast 4000 1312 703 4219 30 940 3201 367633655148104064 (by decide +kernel)
theorem e21 : Band.Earn 4000 1240 620 4219 357886786080204576 := approveClipFast 4000 1240 620 4219 100 760 3289 357886786080204576 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,780000,4219,8,703,352,636,703,620,1240,6⟩,697,703,639,8,7,0,11731,181526,1866154,235955,1858077,234934,29704,⟨4627,6,667,79,62,100,12,166,32,4006800730016,601,181⟩,⟨36593,6,667,120,432,287,21,454,91,45,1171,329⟩,6078,1832,1678,186⟩
theorem ts6 : SoundFracSemi r6 2125 49850 6303 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2101 2125 49850 6303 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2101 2125 g0 g1 g0loss 103925920659333392304 367633655148104064 99562955843987635536 357886786080204576 g0ok g1ok g0lossok fp e19 e20 e2 e21 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2101 2125 49850 6303 427125) 24 227013110971414961 := ⟨r6,67,351,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 2125 257358755561083705 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2101 2125 49850 6303 427125) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 2125 257358755561083705 9798353130834767 [⟨24,100000000,227013110971414961⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2101 2125 49850 6303 427125) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2101 2125 49850 6303 427125) 24 227013110971414961 := ⟨r6,67,351,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2125 257358755561083705 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2101 2125 49850 6303 427125) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2125 257358755561083705 19605501907389985 [⟨24,100000000,227013110971414961⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2101 2125 49850 6303 427125) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2101 2125 49850 6303 427125) 24 227013110971414961 := ⟨r6,67,351,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2125 257358755561083705 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2101 2125 49850 6303 427125) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2125 257358755561083705 29412650683945202 [⟨24,100000000,227013110971414961⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2101 2125 49850 6303 427125) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2101 2125 49850 6303 427125 257358755561083705 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨643875,126337364775389532,139427501314994179⟩,⟨554625,91998450799023441,173766415291360270⟩,⟨478125,50067563058052925,215697303032330786⟩,⟨427125,8406110529300006,257358755561083705⟩]
theorem gate : doorsSemantic d0 2101 2125 49850 6303 stops := ⟨f2,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨459572666883417145345,350326595006733313,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 2101 2125 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2125 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[26096],[47507,44669],[58245,56406,44766],[64768,63293,54701,41866]],[(0,427125),(427125,47749),(474874,3251),(478125,44498),(522623,47749),(570372,47749),(618121,47749),(665870,51000),(716870,47749),(764619,47749),(812368,47749),(860117,92247),(952364,190996),(1143360,2130923183)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2101 2125 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2101 2125 49850 6303 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2101to2125
