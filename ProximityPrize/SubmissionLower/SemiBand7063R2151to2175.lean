import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2151to2175
theorem fp : FracPrice 2151 49900 6453 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,840000,591873,591873⟩
def g1 : Grid := ⟨4000,1240,2927,⟨1303852221,5999010828480,2105695556100,65504217085100352⟩,13212379851264⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1240 620 840000 107231281340424751080 := approveClipFast 4000 1240 620 840000 110 720 3289 107231281340424751080 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5706,4035939,4074307⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 2151 2175 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 4000 1312 761 840000 107611287961729982976 := approveClipFast 4000 1312 761 840000 0 1040 3143 107611287961729982976 (by decide +kernel)
theorem e5 : Band.Earn 4000 1312 761 5706 538895670153505920 := approveClipFast 4000 1312 761 5706 0 1040 3143 538895670153505920 (by decide +kernel)
theorem e6 : Band.Earn 4000 1240 620 5706 547938778264890120 := approveClipFast 4000 1240 620 5706 110 720 3289 547938778264890120 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1312,840000,5706,8,743,363,638,761,620,1240,6⟩,735,735,641,12,12,1,11921,176346,3432116,443836,4332274,560243,72449,⟨2516,6,667,55,48,47,14,126,24,3005400500010,426,127⟩,⟨19454,6,667,83,365,182,20,385,60,30,880,224⟩,5069,1512,1422,142⟩
theorem ts1 : SoundFracSemi r1 2175 49900 6453 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 2151 2175 49900 6453 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 2151 2175 g0 g1 g0loss 107611287961729982976 538895670153505920 107231281340424751080 547938778264890120 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2151 2175 49900 6453 685125) 31 114776214539416100 := ⟨r1,105,380,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1770,726⟩) 2175 129467795946940522 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2151 2175 49900 6453 685125) := schedule (strip auxSeed1 empty ⟨1770,726⟩) 2175 129467795946940522 4675727105719599 [⟨31,100000000,114776214539416100⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2151 2175 49900 6453 685125) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2151 2175 49900 6453 685125) 31 114776214539416100 := ⟨r1,105,380,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2175 129467795946940522 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2151 2175 49900 6453 685125) := schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2175 129467795946940522 9355651451379244 [⟨31,100000000,114776214539416100⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2151 2175 49900 6453 685125) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2151 2175 49900 6453 685125) 31 114776214539416100 := ⟨r1,105,380,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2175 129467795946940522 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2151 2175 49900 6453 685125) := schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2175 129467795946940522 14035575797038889 [⟨31,100000000,114776214539416100⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2151 2175 49900 6453 685125) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 2151 2175 49900 6453 685125 129467795946940522 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched1_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched1_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched1_2))⟩
def g2 : Grid := ⟨4000,1220,2923,⟨1265931511,5812716233090,2012371239450,63762102039975456⟩,12824852143932⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
theorem e9 : Band.Earn 4000 1220 610 840000 104867761900684811904 := approveClipFast 4000 1220 610 840000 110 720 3301 104867761900684811904 (by decide +kernel)
def auxSeed3 : Seed := ⟨g0,5067,3841057,3877251⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 2151 2175 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e11 : Band.Earn 4000 1312 743 840000 108963273330403540344 := approveClipFast 4000 1312 743 840000 20 890 3161 108963273330403540344 (by decide +kernel)
theorem e12 : Band.Earn 4000 1312 743 5067 464783709032275104 := approveClipFast 4000 1312 743 5067 20 890 3161 464783709032275104 (by decide +kernel)
theorem e13 : Band.Earn 4000 1220 610 5067 456315084438879024 := approveClipFast 4000 1220 610 5067 110 720 3301 456315084438879024 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,840000,5067,8,728,357,637,743,610,1220,6⟩,722,728,640,11,10,0,12117,179260,2899004,374895,2879281,372344,48151,⟨2979,6,667,60,52,55,14,137,26,3005800550010,464,139⟩,⟨23032,6,667,92,375,197,21,430,63,31,979,245⟩,4414,1324,1459,165⟩
theorem ts3 : SoundFracSemi r3 2175 49900 6453 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 2151 2175 49900 6453 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 2151 2175 g0 g2 g0loss 108963273330403540344 464783709032275104 104867761900684811904 456315084438879024 g0ok g2ok g0lossok fp e11 e12 e9 e13 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2151 2175 49900 6453 593775) 28 137805454906623039 := ⟨r3,91,371,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 2175 157415966179959109 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2151 2175 49900 6453 593775) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 2175 157415966179959109 6282103645094912 [⟨28,100000000,137805454906623039⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2151 2175 49900 6453 593775) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2151 2175 49900 6453 593775) 28 137805454906623039 := ⟨r3,91,371,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2175 157415966179959109 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2151 2175 49900 6453 593775) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2175 157415966179959109 12569846519283081 [⟨28,100000000,137805454906623039⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2151 2175 49900 6453 593775) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2151 2175 49900 6453 593775) 28 137805454906623039 := ⟨r3,91,371,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2175 157415966179959109 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2151 2175 49900 6453 593775) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2175 157415966179959109 18857589393471249 [⟨28,100000000,137805454906623039⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2151 2175 49900 6453 593775) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 2151 2175 49900 6453 593775 157415966179959109 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4607,3667307,3701562⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 2151 2175 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e14 : Band.Earn 4000 1312 723 840000 110451902700831468768 := approveClipFast 4000 1312 723 840000 20 890 3181 110451902700831468768 (by decide +kernel)
theorem e15 : Band.Earn 4000 1312 723 4607 412321759351194528 := approveClipFast 4000 1312 723 4607 20 890 3181 412321759351194528 (by decide +kernel)
theorem e16 : Band.Earn 4000 1240 620 4607 407406791368407960 := approveClipFast 4000 1240 620 4607 110 720 3289 407406791368407960 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,840000,4607,8,714,353,636,723,620,1240,6⟩,708,714,639,9,8,0,12226,180889,2344584,303198,2344584,304881,39426,⟨3683,6,667,71,54,81,12,137,32,3006100640016,518,163⟩,⟨28478,6,667,106,379,297,18,418,77,38,1051,287⟩,5100,1606,1547,174⟩
theorem ts4 : SoundFracSemi r4 2175 49900 6453 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 2151 2175 49900 6453 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 2151 2175 g0 g1 g0loss 110451902700831468768 412321759351194528 107231281340424751080 407406791368407960 g0ok g1ok g0lossok fp e14 e15 e2 e16 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2151 2175 49900 6453 508950) 26 174998039798734018 := ⟨r4,78,361,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 2175 199198385671022816 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2151 2175 49900 6453 508950) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 2175 199198385671022816 7784089102282163 [⟨26,100000000,174998039798734018⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2151 2175 49900 6453 508950) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2151 2175 49900 6453 508950) 26 174998039798734018 := ⟨r4,78,361,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2175 199198385671022816 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2151 2175 49900 6453 508950) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2175 199198385671022816 15575165714514812 [⟨26,100000000,174998039798734018⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2151 2175 49900 6453 508950) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2151 2175 49900 6453 508950) 26 174998039798734018 := ⟨r4,78,361,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2175 199198385671022816 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2151 2175 49900 6453 508950) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2175 199198385671022816 23366242326747462 [⟨26,100000000,174998039798734018⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2151 2175 49900 6453 508950) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 2151 2175 49900 6453 508950 199198385671022816 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed6 : Seed := ⟨g0,4216,3489815,3522090⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2151 2175 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 4000 1312 695 840000 112429757143822590792 := approveClipFast 4000 1312 695 840000 20 890 3209 112429757143822590792 (by decide +kernel)
theorem e21 : Band.Earn 4000 1312 695 4216 369681288742154376 := approveClipFast 4000 1312 695 4216 20 890 3209 369681288742154376 (by decide +kernel)
theorem e22 : Band.Earn 4000 1240 620 4216 357408604947548520 := approveClipFast 4000 1240 620 4216 110 720 3289 357408604947548520 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,840000,4216,8,701,354,636,695,620,1240,6⟩,695,701,639,8,7,0,12183,180252,1812332,234368,1812332,239849,31016,⟨4765,6,667,79,64,91,13,155,36,4007000730017,590,181⟩,⟨36841,6,667,120,437,314,20,472,87,42,1189,325⟩,5977,1834,1683,189⟩
theorem ts6 : SoundFracSemi r6 2175 49900 6453 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2151 2175 49900 6453 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2151 2175 g0 g1 g0loss 112429757143822590792 369681288742154376 107231281340424751080 357408604947548520 g0ok g1ok g0lossok fp e20 e21 e2 e22 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2151 2175 49900 6453 424125) 25 231459264442659564 := ⟨r6,65,347,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 2175 258507781400494246 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2151 2175 49900 6453 424125) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 2175 258507781400494246 8717240885310640 [⟨25,100000000,231459264442659564⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2151 2175 49900 6453 424125) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2151 2175 49900 6453 424125) 25 231459264442659564 := ⟨r6,65,347,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2175 258507781400494246 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2151 2175 49900 6453 424125) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2175 258507781400494246 17442306938939181 [⟨25,100000000,231459264442659564⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2151 2175 49900 6453 424125) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2151 2175 49900 6453 424125) 25 231459264442659564 := ⟨r6,65,347,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2175 258507781400494246 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2151 2175 49900 6453 424125) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2175 258507781400494246 26167372992567723 [⟨25,100000000,231459264442659564⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2151 2175 49900 6453 424125) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2151 2175 49900 6453 424125 258507781400494246 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨685125,136297070143443189,129467795946940522⟩,⟨593775,108348899910424602,157415966179959109⟩,⟨508950,66566480419360895,199198385671022816⟩,⟨424125,7257084689889465,258507781400494246⟩]
theorem gate : doorsSemantic d0 2151 2175 49900 6453 stops := ⟨f1,f3,f4,f6,trivial⟩
def ticket : Ticket := ⟨459917747664103686145,350589613894451713,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 2151 2175 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2175 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[24830],[52251,50269],[61508,60097,44701],[66417,65212,53070,39062]],[(0,424125),(424125,47749),(471874,37076),(508950,10673),(519623,37076),(556699,10673),(567372,37076),(604448,10673),(615121,37076),(652197,10673),(662870,26403),(689273,10673),(699946,10673),(710619,37076),(747695,10673),(758368,37076),(795444,10673),(806117,47749),(853866,47749),(901615,47749),(949364,143247),(1092611,2130971581)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2151 2175 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2151 2175 49900 6453 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2151to2175
