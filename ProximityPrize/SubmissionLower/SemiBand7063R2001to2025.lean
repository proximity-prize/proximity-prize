import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2001to2025
theorem fp : FracPrice 2001 49750 6003 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,780000,591859,591859⟩
def g1 : Grid := ⟨4000,1240,2927,⟨1303852221,5999010828480,2105695556100,65504217085100352⟩,13212379851264⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1240 620 780000 99562955843987635536 := approveClipFast 4000 1240 620 780000 100 760 3289 99562955843987635536 (by decide +kernel)
def auxSeed2 : Seed := ⟨g0,5475,3735483,3773124⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 2001 2025 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e6 : Band.Earn 4000 1312 765 780000 99631111769878227264 := approveClipFast 4000 1312 765 780000 0 940 3139 99631111769878227264 (by decide +kernel)
theorem e7 : Band.Earn 4000 1312 765 5475 508007571277925664 := approveClipFast 4000 1312 765 5475 0 940 3139 508007571277925664 (by decide +kernel)
theorem e8 : Band.Earn 4000 1240 620 5475 518501143401061536 := approveClipFast 4000 1240 620 5475 100 760 3289 518501143401061536 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,780000,5475,9,745,363,639,765,620,1240,6⟩,738,745,642,12,11,0,10431,177262,3306175,398934,3306175,423999,51161,⟨2612,6,667,55,50,69,11,109,31,3005400520015,418,133⟩,⟨21644,6,667,88,379,225,18,337,74,37,862,248⟩,4000,1312,1470,159⟩
theorem ts2 : SoundFracSemi r2 2025 49750 6003 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 2001 2025 49750 6003 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 2001 2025 g0 g1 g0loss 99631111769878227264 508007571277925664 99562955843987635536 518501143401061536 g0ok g1ok g0lossok fp e6 e7 e2 e8 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2001 2025 49750 6003 643950) 28 125513032239022700 := ⟨r2,106,382,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 2025 145080278667806801 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2001 2025 49750 6003 643950) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 2025 145080278667806801 6267968380987422 [⟨28,100000000,125513032239022700⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2001 2025 49750 6003 643950) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2001 2025 49750 6003 643950) 28 125513032239022700 := ⟨r2,106,382,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2025 145080278667806801 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2001 2025 49750 6003 643950) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2025 145080278667806801 12541563302326063 [⟨28,100000000,125513032239022700⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2001 2025 49750 6003 643950) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2001 2025 49750 6003 643950) 28 125513032239022700 := ⟨r2,106,382,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2025 145080278667806801 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2001 2025 49750 6003 643950) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2025 145080278667806801 18815158223664705 [⟨28,100000000,125513032239022700⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2001 2025 49750 6003 643950) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 2001 2025 49750 6003 643950 145080278667806801 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,4857,3544853,3580207⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 2001 2025 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e9 : Band.Earn 4000 1312 735 780000 101725709254395400656 := approveClipFast 4000 1312 735 780000 30 940 3169 101725709254395400656 (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 735 4857 440555668526320704 := approveClipFast 4000 1312 735 4857 30 940 3169 440555668526320704 (by decide +kernel)
theorem e11 : Band.Earn 4000 1240 620 4857 439472741470894656 := approveClipFast 4000 1240 620 4857 100 760 3289 439472741470894656 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,780000,4857,9,729,362,638,735,620,1240,6⟩,722,729,641,10,9,0,10414,176985,2634708,317912,2634708,342202,41291,⟨3278,6,667,65,53,83,11,135,29,3005900590015,486,149⟩,⟨27160,6,667,100,406,234,20,370,84,41,967,282⟩,4706,1444,1551,168⟩
theorem ts3 : SoundFracSemi r3 2025 49750 6003 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 2001 2025 49750 6003 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 2001 2025 g0 g1 g0loss 101725709254395400656 440555668526320704 99562955843987635536 439472741470894656 g0ok g1ok g0lossok fp e9 e10 e2 e11 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2001 2025 49750 6003 552825) 26 152675277926055628 := ⟨r3,91,367,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 2025 176822086021945698 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2001 2025 49750 6003 552825) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 2025 176822086021945698 7766574243961907 [⟨26,100000000,152675277926055628⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2001 2025 49750 6003 552825) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2001 2025 49750 6003 552825) 26 152675277926055628 := ⟨r3,91,367,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2025 176822086021945698 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2001 2025 49750 6003 552825) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2025 176822086021945698 15540120275386392 [⟨26,100000000,152675277926055628⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2001 2025 49750 6003 552825) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2001 2025 49750 6003 552825) 26 152675277926055628 := ⟨r3,91,367,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2025 176822086021945698 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2001 2025 49750 6003 552825) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2025 176822086021945698 23313666306810877 [⟨26,100000000,152675277926055628⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2001 2025 49750 6003 552825) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 2001 2025 49750 6003 552825 176822086021945698 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed5 : Seed := ⟨g0,4424,3379566,3412937⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 2001 2025 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e14 : Band.Earn 4000 1312 727 780000 102289973279981212728 := approveClipFast 4000 1312 727 780000 30 940 3177 102289973279981212728 (by decide +kernel)
theorem e15 : Band.Earn 4000 1312 727 4424 386793818708564664 := approveClipFast 4000 1312 727 4424 30 940 3177 386793818708564664 (by decide +kernel)
theorem e16 : Band.Earn 4000 1240 620 4424 384101709050567376 := approveClipFast 4000 1240 620 4424 100 760 3289 384101709050567376 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,780000,4424,9,715,352,637,727,620,1240,6⟩,709,715,640,9,8,0,10734,182449,2199235,265367,2063474,248985,30043,⟨3927,6,667,71,58,99,11,144,32,4006500650016,534,163⟩,⟨32538,6,667,111,428,257,21,422,87,44,1085,307⟩,4949,1512,1620,189⟩
theorem ts5 : SoundFracSemi r5 2025 49750 6003 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 2001 2025 49750 6003 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 2001 2025 g0 g1 g0loss 102289973279981212728 386793818708564664 99562955843987635536 384101709050567376 g0ok g1ok g0lossok fp e14 e15 e2 e16 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2001 2025 49750 6003 473850) 24 183890546000044622 := ⟨r5,78,363,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 2025 214191297395023042 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2001 2025 49750 6003 473850) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 2025 214191297395023042 9783646774009742 [⟨24,100000000,183890546000044622⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2001 2025 49750 6003 473850) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2001 2025 49750 6003 473850) 24 183890546000044622 := ⟨r5,78,363,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2025 214191297395023042 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2001 2025 49750 6003 473850) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2025 214191297395023042 19576075992347543 [⟨24,100000000,183890546000044622⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2001 2025 49750 6003 473850) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2001 2025 49750 6003 473850) 24 183890546000044622 := ⟨r5,78,363,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2025 214191297395023042 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2001 2025 49750 6003 473850) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2025 214191297395023042 29368505210685344 [⟨24,100000000,183890546000044622⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2001 2025 49750 6003 473850) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 2001 2025 49750 6003 473850 214191297395023042 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4194,3277893,3310045⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2001 2025 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e17 : Band.Earn 4000 1312 715 780000 103118579104934328840 := approveClipFast 4000 1312 715 780000 30 940 3189 103118579104934328840 (by decide +kernel)
theorem e18 : Band.Earn 4000 1312 715 4194 360478118095643016 := approveClipFast 4000 1312 715 4194 30 940 3189 360478118095643016 (by decide +kernel)
theorem e19 : Band.Earn 4000 1240 620 4194 354689844254550576 := approveClipFast 4000 1240 620 4194 100 760 3289 354689844254550576 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,780000,4194,9,706,349,636,715,620,1240,6⟩,700,706,639,8,7,0,10791,183437,1897665,228978,1798337,216993,26183,⟨4550,6,667,79,61,98,12,163,32,4006600730016,598,179⟩,⟨37708,6,667,121,446,296,21,461,92,46,1184,332⟩,5742,1720,1698,197⟩
theorem ts6 : SoundFracSemi r6 2025 49750 6003 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2001 2025 49750 6003 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2001 2025 g0 g1 g0loss 103118579104934328840 360478118095643016 99562955843987635536 354689844254550576 g0ok g1ok g0lossok fp e17 e18 e2 e19 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2001 2025 49750 6003 425250) 22 222323328886587303 := ⟨r6,70,357,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 2025 261094249214831679 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2001 2025 49750 6003 425250) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 2025 261094249214831679 12564270637289572 [⟨22,100000000,222323328886587303⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2001 2025 49750 6003 425250) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2001 2025 49750 6003 425250) 22 222323328886587303 := ⟨r6,70,357,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2025 261094249214831679 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2001 2025 49750 6003 425250) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2025 261094249214831679 25139819789630176 [⟨22,100000000,222323328886587303⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2001 2025 49750 6003 425250) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2001 2025 49750 6003 425250) 22 222323328886587303 := ⟨r6,70,357,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2025 261094249214831679 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2001 2025 49750 6003 425250) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2025 261094249214831679 37715368941970781 [⟨22,100000000,222323328886587303⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2001 2025 49750 6003 425250) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2001 2025 49750 6003 425250 261094249214831679 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨643950,120684587422576910,145080278667806801⟩,⟨552825,88942780068438013,176822086021945698⟩,⟨473850,51573568695360669,214191297395023042⟩,⟨425250,4670616875552032,261094249214831679⟩]
theorem gate : doorsSemantic d0 2001 2025 49750 6003 stops := ⟨f2,f3,f5,f6,trivial⟩
def ticket : Ticket := ⟨458882893863811743745,349800853375936513,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 2001 2025 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2025 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[21420],[48005,46502],[57619,56587,43092],[63816,62978,52951,40797]],[(0,425250),(425250,48600),(473850,47749),(521599,47749),(569348,47749),(617097,47749),(664846,47749),(712595,47749),(760344,47749),(808093,47749),(855842,47749),(903591,47749),(951340,190145),(1141485,2130925133)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2001 2025 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2001 2025 49750 6003 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2001to2025
