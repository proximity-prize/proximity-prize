import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1751to1775
theorem fp : FracPrice 1751 49500 5253 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,620000,591312,591312⟩
def g1 : Grid := ⟨4000,1240,2927,⟨1303852221,5999010828480,2105695556100,65504217085100352⟩,13212379851264⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1240 620 620000 79102528159802035536 := approveClipFast 4000 1240 620 620000 100 760 3289 79102528159802035536 (by decide +kernel)
def auxSeed2 : Seed := ⟨g0,5272,3292909,3329858⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 1751 1775 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e6 : Band.Earn 4000 1312 773 620000 78703191952350000264 := approveClipFast 4000 1312 773 620000 0 940 3131 78703191952350000264 (by decide +kernel)
theorem e7 : Band.Earn 4000 1312 773 5272 478585488205922184 := approveClipFast 4000 1312 773 5272 0 940 3131 478585488205922184 (by decide +kernel)
theorem e8 : Band.Earn 4000 1240 620 5272 492541975776751056 := approveClipFast 4000 1240 620 5272 100 760 3289 492541975776751056 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,620000,5272,10,753,367,640,773,620,1240,6⟩,745,753,643,11,10,0,7993,175616,3141089,333336,3141089,353485,37512,⟨2749,6,667,59,49,86,10,126,28,3005600530014,441,137⟩,⟨25903,6,667,96,420,273,18,387,77,38,960,267⟩,4192,1312,1578,163⟩
theorem ts2 : SoundFracSemi r2 1775 49500 5253 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 1751 1775 49500 5253 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 1751 1775 g0 g1 g0loss 78703191952350000264 478585488205922184 79102528159802035536 492541975776751056 g0ok g1ok g0lossok fp e6 e7 e2 e8 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1751 1775 49500 5253 601725) 25 128786057747261073 := ⟨r2,113,386,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 1775 155674948780744861 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1751 1775 49500 5253 601725) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 1775 155674948780744861 8664984571373108 [⟨25,100000000,128786057747261073⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1751 1775 49500 5253 601725) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1751 1775 49500 5253 601725) 25 128786057747261073 := ⟨r2,113,386,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1775 155674948780744861 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1751 1775 49500 5253 601725) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1775 155674948780744861 17337747402362428 [⟨25,100000000,128786057747261073⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1751 1775 49500 5253 601725) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1751 1775 49500 5253 601725) 25 128786057747261073 := ⟨r2,113,386,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1775 155674948780744861 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1751 1775 49500 5253 601725) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1775 155674948780744861 26010510233351749 [⟨25,100000000,128786057747261073⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1751 1775 49500 5253 601725) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 1751 1775 49500 5253 601725 155674948780744861 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,4663,3115096,3149608⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 1751 1775 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e9 : Band.Earn 4000 1312 751 620000 79926164503224925752 := approveClipFast 4000 1312 751 620000 0 940 3153 79926164503224925752 (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 751 4663 409232700562860504 := approveClipFast 4000 1312 751 4663 0 940 3153 409232700562860504 (by decide +kernel)
theorem e11 : Band.Earn 4000 1240 620 4663 414664472903819616 := approveClipFast 4000 1240 620 4663 100 760 3289 414664472903819616 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,620000,4663,10,736,361,639,751,620,1240,6⟩,729,736,642,9,9,0,8125,178542,2565315,272234,2414657,256246,27193,⟨3366,6,667,71,49,90,11,135,31,3005700630015,510,161⟩,⟨31717,6,667,106,469,274,20,421,86,43,1054,296⟩,4705,1486,1642,181⟩
theorem ts3 : SoundFracSemi r3 1775 49500 5253 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 1751 1775 49500 5253 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 1751 1775 g0 g1 g0loss 79926164503224925752 409232700562860504 79102528159802035536 414664472903819616 g0ok g1ok g0lossok fp e9 e10 e2 e11 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1751 1775 49500 5253 516525) 23 161806768868509824 := ⟨r3,97,375,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 1775 195865210259708647 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1751 1775 49500 5253 516525) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 1775 195865210259708647 11016765684783980 [⟨23,100000000,161806768868509824⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1751 1775 49500 5253 516525) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1751 1775 49500 5253 516525) 23 161806768868509824 := ⟨r3,97,375,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1775 195865210259708647 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1751 1775 49500 5253 516525) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1775 195865210259708647 22043420742471212 [⟨23,100000000,161806768868509824⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1751 1775 49500 5253 516525) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1751 1775 49500 5253 516525) 23 161806768868509824 := ⟨r3,97,375,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1775 195865210259708647 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1751 1775 49500 5253 516525) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1775 195865210259708647 33070075800158444 [⟨23,100000000,161806768868509824⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1751 1775 49500 5253 516525) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 1751 1775 49500 5253 516525 195865210259708647 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed5 : Seed := ⟨g0,4234,2959139,2991513⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 1751 1775 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e15 : Band.Earn 4000 1312 731 620000 80989190675959682016 := approveClipFast 4000 1312 731 620000 0 940 3173 80989190675959682016 (by decide +kernel)
theorem e16 : Band.Earn 4000 1312 731 4234 360494878008136248 := approveClipFast 4000 1312 731 4234 30 940 3173 360494878008136248 (by decide +kernel)
theorem e17 : Band.Earn 4000 1240 620 4234 359804951175596976 := approveClipFast 4000 1240 620 4234 100 760 3289 359804951175596976 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,620000,4234,10,722,357,639,731,620,1240,6⟩,715,722,642,8,7,0,8241,181101,2067419,219397,1973196,209398,22221,⟨4177,6,667,79,55,91,12,153,32,3006000730016,588,177⟩,⟨39355,6,667,123,462,308,21,476,93,46,1211,337⟩,5660,1704,1743,192⟩
theorem ts5 : SoundFracSemi r5 1775 49500 5253 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 1751 1775 49500 5253 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 1751 1775 g0 g1 g0loss 80989190675959682016 360494878008136248 79102528159802035536 359804951175596976 g0ok g1ok g0lossok fp e15 e16 e2 e17 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 1751 1775 49500 5253 441975) 21 202647965036394532 := ⟨r5,83,365,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 1775 246708469461619799 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 1751 1775 49500 5253 441975) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 1775 246708469461619799 14302758154249975 [⟨21,100000000,202647965036394532⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 1751 1775 49500 5253 441975) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1751 1775 49500 5253 441975) 21 202647965036394532 := ⟨r5,83,365,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1775 246708469461619799 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1751 1775 49500 5253 441975) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1775 246708469461619799 28618355404200041 [⟨21,100000000,202647965036394532⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1751 1775 49500 5253 441975) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1751 1775 49500 5253 441975) 21 202647965036394532 := ⟨r5,83,365,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1775 246708469461619799 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1751 1775 49500 5253 441975) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1775 246708469461619799 42933952654150106 [⟨21,100000000,202647965036394532⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1751 1775 49500 5253 441975) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 1751 1775 49500 5253 441975 246708469461619799 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4126,2914768,2946534⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 1751 1775 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e18 : Band.Earn 4000 1312 723 620000 81401476897381864824 := approveClipFast 4000 1312 723 620000 0 940 3181 81401476897381864824 (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 723 4126 348926069303777520 := approveClipFast 4000 1312 723 4126 30 940 3181 348926069303777520 (by decide +kernel)
theorem e20 : Band.Earn 4000 1240 620 4126 345994162488771696 := approveClipFast 4000 1240 620 4126 100 760 3289 345994162488771696 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,620000,4126,10,717,356,638,723,620,1240,6⟩,710,717,641,8,7,0,8228,180818,1923343,204107,1844787,195771,20775,⟨4490,6,667,79,60,97,12,157,33,4006500730016,592,179⟩,⟨42303,6,667,125,507,330,21,494,96,47,1241,344⟩,5740,1736,1784,196⟩
theorem ts6 : SoundFracSemi r6 1775 49500 5253 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1751 1775 49500 5253 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1751 1775 g0 g1 g0loss 81401476897381864824 348926069303777520 79102528159802035536 345994162488771696 g0ok g1ok g0lossok fp e18 e19 e2 e20 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1751 1775 49500 5253 420675) 20 213954475591045398 := ⟨r6,79,361,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 1775 264528059511964046 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1751 1775 49500 5253 420675) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 1775 264528059511964046 16444851401193579 [⟨20,100000000,213954475591045398⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1751 1775 49500 5253 420675) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1751 1775 49500 5253 420675) 20 213954475591045398 := ⟨r6,79,361,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1775 264528059511964046 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1751 1775 49500 5253 420675) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1775 264528059511964046 32904464781764608 [⟨20,100000000,213954475591045398⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1751 1775 49500 5253 420675) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1751 1775 49500 5253 420675) 20 213954475591045398 := ⟨r6,79,361,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1775 264528059511964046 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1751 1775 49500 5253 420675) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1775 264528059511964046 49364078162335637 [⟨20,100000000,213954475591045398⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1751 1775 49500 5253 420675) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 1751 1775 49500 5253 420675 264528059511964046 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨601725,110089917309638850,155674948780744861⟩,⟨516525,69899655830675064,195865210259708647⟩,⟨441975,19056396628763912,246708469461619799⟩,⟨420675,1236806578419665,264528059511964046⟩]
theorem gate : doorsSemantic d0 1751 1775 49500 5253 stops := ⟨f2,f3,f5,f6,trivial⟩
def ticket : Ticket := ⟨457160727808443039745,348488226809344513,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 1751 1775 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1775 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[13684],[34420,33653],[53220,52902,47837],[61961,61727,58142,44212]],[(0,420675),(420675,21300),(441975,26449),(468424,47749),(516173,352),(516525,47397),(563922,352),(564274,47397),(611671,47749),(659420,47749),(707169,48101),(755270,47749),(803019,47749),(850768,47749),(898517,68697),(967214,47749),(1014963,26449),(1041412,143247),(1184659,2130887483)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1751 1775 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1751 1775 49500 5253 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1751to1775
