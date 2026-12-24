import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2276to2300
theorem fp : FracPrice 2276 50025 6828 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,840000,591568,591568⟩
def g1 : Grid := ⟨4000,1240,2927,⟨1303852221,5999010828480,2105695556100,65504217085100352⟩,13212379851264⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1240 620 840000 107231281340424751080 := approveClipFast 4000 1240 620 840000 110 720 3289 107231281340424751080 (by decide +kernel)
def auxSeed2 : Seed := ⟨g0,5339,4123374,4160557⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 2276 2300 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e6 : Band.Earn 4000 1312 727 840000 110173856952390878160 := approveClipFast 4000 1312 727 840000 35 890 3177 110173856952390878160 (by decide +kernel)
theorem e7 : Band.Earn 4000 1312 727 5339 507134573482683168 := approveClipFast 4000 1312 727 5339 35 890 3177 507134573482683168 (by decide +kernel)
theorem e8 : Band.Earn 4000 1240 620 5339 501009534233034840 := approveClipFast 4000 1240 620 5339 110 720 3289 501009534233034840 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,840000,5339,8,730,367,637,727,620,1240,6⟩,722,722,640,11,11,1,13022,172880,2982805,407128,3833563,523249,71419,⟨2895,6,667,60,51,65,12,115,32,3005800540016,436,139⟩,⟨21208,6,667,87,377,171,21,389,61,30,908,233⟩,5334,1702,1437,138⟩
theorem ts2 : SoundFracSemi r2 2300 50025 6828 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 2276 2300 50025 6828 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 2276 2300 g0 g1 g0loss 110173856952390878160 507134573482683168 107231281340424751080 501009534233034840 g0ok g1ok g0lossok fp e6 e7 e2 e8 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2276 2300 50025 6828 641700) 32 129823956340414156 := ⟨r2,93,363,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 2300 143275253728124972 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2276 2300 50025 6828 641700) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 2300 143275253728124972 4271414138326614 [⟨32,100000000,129823956340414156⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2276 2300 50025 6828 641700) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2276 2300 50025 6828 641700) 32 129823956340414156 := ⟨r2,93,363,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2300 143275253728124972 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2276 2300 50025 6828 641700) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2300 143275253728124972 8546662578702192 [⟨32,100000000,129823956340414156⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2276 2300 50025 6828 641700) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2276 2300 50025 6828 641700) 32 129823956340414156 := ⟨r2,93,363,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2300 143275253728124972 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2276 2300 50025 6828 641700) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2300 143275253728124972 12821911019077770 [⟨32,100000000,129823956340414156⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2276 2300 50025 6828 641700) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 2276 2300 50025 6828 641700 143275253728124972 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def auxSeed4 : Seed := ⟨g0,4647,3863150,3897589⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 2276 2300 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e13 : Band.Earn 4000 1312 703 840000 111999019303547208648 := approveClipFast 4000 1312 703 840000 50 890 3201 111999019303547208648 (by decide +kernel)
theorem e14 : Band.Earn 4000 1312 703 4647 425270996852826168 := approveClipFast 4000 1312 703 4647 50 890 3201 425270996852826168 (by decide +kernel)
theorem e15 : Band.Earn 4000 1240 620 4647 412521695350081560 := approveClipFast 4000 1240 620 4647 110 720 3289 412521695350081560 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,840000,4647,8,711,360,636,703,620,1240,6⟩,705,711,639,9,9,0,13288,176431,2300065,313939,2300065,334325,45632,⟨3754,6,667,71,56,82,12,139,33,4006400630017,514,163⟩,⟨27503,6,667,101,404,187,23,457,66,33,1060,266⟩,5057,1604,1527,162⟩
theorem ts4 : SoundFracSemi r4 2300 50025 6828 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 2276 2300 50025 6828 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 2276 2300 g0 g1 g0loss 111999019303547208648 425270996852826168 107231281340424751080 412521695350081560 g0ok g1ok g0lossok fp e13 e14 e2 e15 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2276 2300 50025 6828 517500) 29 179096248744208463 := ⟨r4,75,351,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 2300 196880578781003393 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2276 2300 50025 6828 517500) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 2300 196880578781003393 5685252218112723 [⟨29,100000000,179096248744208463⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2276 2300 50025 6828 517500) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2276 2300 50025 6828 517500) 29 179096248744208463 := ⟨r4,75,351,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2300 196880578781003393 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2276 2300 50025 6828 517500) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2300 196880578781003393 11375607892252617 [⟨29,100000000,179096248744208463⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2276 2300 50025 6828 517500) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2276 2300 50025 6828 517500) 29 179096248744208463 := ⟨r4,75,351,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2300 196880578781003393 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2276 2300 50025 6828 517500) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2300 196880578781003393 17065963566392512 [⟨29,100000000,179096248744208463⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2276 2300 50025 6828 517500) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 2276 2300 50025 6828 517500 196880578781003393 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4306,3704163,3736926⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 2276 2300 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e16 : Band.Earn 4000 1312 703 4306 379725403346149608 := approveClipFast 4000 1312 703 4306 50 890 3201 379725403346149608 (by decide +kernel)
theorem e17 : Band.Earn 4000 1240 620 4306 368917138906314120 := approveClipFast 4000 1240 620 4306 110 720 3289 368917138906314120 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,840000,4306,8,699,348,635,703,620,1240,6⟩,694,699,638,8,7,0,13790,183149,1943013,265205,1762966,240630,32844,⟨4444,6,667,79,59,96,12,151,35,4006700710017,574,181⟩,⟨32557,6,667,116,384,204,24,496,72,35,1189,302⟩,5258,1658,1599,185⟩
theorem ts5 : SoundFracSemi r5 2300 50025 6828 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 2276 2300 50025 6828 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 2276 2300 g0 g1 g0loss 111999019303547208648 379725403346149608 107231281340424751080 368917138906314120 g0ok g1ok g0lossok fp e13 e16 e2 e17 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2276 2300 50025 6828 441600) 26 222265507824702375 := ⟨r5,64,351,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 2300 246510514575594691 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2276 2300 50025 6828 441600) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 2300 246510514575594691 7798699887671773 [⟨26,100000000,222265507824702375⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2276 2300 50025 6828 441600) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2276 2300 50025 6828 441600) 26 222265507824702375 := ⟨r5,64,351,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2300 246510514575594691 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2276 2300 50025 6828 441600) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2300 246510514575594691 15604400400895223 [⟨26,100000000,222265507824702375⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2276 2300 50025 6828 441600) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2276 2300 50025 6828 441600) 26 222265507824702375 := ⟨r5,64,351,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2300 246510514575594691 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2276 2300 50025 6828 441600) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2300 246510514575594691 23410100914118672 [⟨26,100000000,222265507824702375⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2276 2300 50025 6828 441600) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 2276 2300 50025 6828 441600 246510514575594691 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4222,3661058,3693366⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2276 2300 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e18 : Band.Earn 4000 1312 703 4222 368505960957408168 := approveClipFast 4000 1312 703 4222 50 890 3201 368505960957408168 (by decide +kernel)
theorem e19 : Band.Earn 4000 1240 620 4222 358175840544799560 := approveClipFast 4000 1240 620 4222 110 720 3289 358175840544799560 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,840000,4222,8,696,345,635,703,620,1240,6⟩,691,696,637,8,7,0,10397,185057,1836717,250696,1673481,228416,31176,⟨4701,6,667,79,63,101,12,153,36,4007000720018,582,181⟩,⟨34442,6,667,118,406,201,25,509,74,36,1214,308⟩,5364,1670,1628,188⟩
theorem ts6 : SoundFracSemi r6 2300 50025 6828 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2276 2300 50025 6828 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2276 2300 g0 g1 g0loss 111999019303547208648 368505960957408168 107231281340424751080 358175840544799560 g0ok g1ok g0lossok fp e13 e18 e2 e19 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2276 2300 50025 6828 420900) 25 231754943577512288 := ⟨r6,61,351,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 2300 258853442055786472 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2276 2300 50025 6828 420900) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 2300 258853442055786472 8733603202608301 [⟨25,100000000,231754943577512288⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2276 2300 50025 6828 420900) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2276 2300 50025 6828 420900) 25 231754943577512288 := ⟨r6,61,351,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2300 258853442055786472 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2276 2300 50025 6828 420900) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2300 258853442055786472 17475046261425846 [⟨25,100000000,231754943577512288⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2276 2300 50025 6828 420900) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2276 2300 50025 6828 420900) 25 231754943577512288 := ⟨r6,61,351,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2300 258853442055786472 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2276 2300 50025 6828 420900) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2300 258853442055786472 26216489320243390 [⟨25,100000000,231754943577512288⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2276 2300 50025 6828 420900) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2276 2300 50025 6828 420900 258853442055786472 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨641700,122489612362258739,143275253728124972⟩,⟨517500,68884287309380318,196880578781003393⟩,⟨441600,19254351514789020,246510514575594691⟩,⟨420900,6911424034597239,258853442055786472⟩]
theorem gate : doorsSemantic d0 2276 2300 50025 6828 stops := ⟨f2,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨460781016239231238145,351247592991347713,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 2276 2300 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2300 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[24410],[34448,29668],[52820,50982,47326],[64045,62812,60482,48564]],[(0,420900),(420900,47749),(468649,48851),(517500,47749),(565249,47749),(612998,28702),(641700,19047),(660747,28702),(689449,19047),(708496,28702),(737198,19047),(756245,28702),(784947,19047),(803994,95498),(899492,237643),(1137135,2130927233)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2276 2300 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2276 2300 50025 6828 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2276to2300
