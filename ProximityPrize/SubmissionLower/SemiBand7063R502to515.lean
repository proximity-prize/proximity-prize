import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan502to515
theorem fp : FracPrice 502 48251 1506 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,110440,589064,589064⟩
def g1 : Grid := ⟨5294,1742,3891,⟨3363938816,20642318956128,7619460840576,293240915070726720⟩,45090673730784⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 289746221598723696
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,5824,1736904,1760772⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 502 515 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 5294 1742 1412 110440 30675701992278783600 := approveClipFast 5294 1742 1412 110440 0 2764 3755 30675701992278783600 (by decide +kernel)
theorem e1 : Band.Earn 5294 1742 1412 5824 987642405848714760 := approveClipFast 5294 1742 1412 5824 0 2273 3755 987642405848714760 (by decide +kernel)
theorem e2 : Band.Earn 5294 1742 923 110440 44830329295595038776 := approveClipFast 5294 1742 923 110440 119 1297 4244 44830329295595038776 (by decide +kernel)
theorem e3 : Band.Earn 5294 1742 923 5824 1606517326605002040 := approveClipFast 5294 1742 923 5824 119 1297 4244 1606517326605002040 (by decide +kernel)
def r0 : Suite := ⟨⟨5294,1742,110440,5824,33,1334,632,983,1412,923,1742,4⟩,1310,1334,989,10,10,0,2407,346333,9065823,282960,8005946,249879,7799,⟨2221,6,883,82,27,58,11,113,24,2002800800058,590,182⟩,⟨71151,6,883,154,842,312,32,855,108,54,1776,414⟩,5294,1742,2387,213⟩
theorem ts0 : SoundFracSemi r0 515 48251 1506 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 502 515 48251 1506 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 502 515 g1 g1 g1loss 30675701992278783600 987642405848714760 44830329295595038776 1606517326605002040 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨647,214⟩) 502 515 48251 1506 559290) 14 128192838122067079 := ⟨r0,351,702,t0,by decide +kernel⟩
def r1 : Suite := ⟨⟨5294,1742,110440,5824,33,1334,630,972,1412,923,1742,4⟩,1310,1334,979,11,10,0,2662,333705,9398394,293340,8280339,258444,8066,⟨2143,6,883,76,28,56,11,109,23,56,562,173⟩,⟨68634,6,883,151,843,312,32,855,108,54,1758,408⟩,5294,1742,2344,209⟩
theorem ts1 : SoundFracSemi r1 515 48251 1506 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 502 515 48251 1506 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 502 515 g1 g1 g1loss 30675701992278783600 987642405848714760 44830329295595038776 1606517326605002040 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨647,214⟩) 502 515 48251 1506 559290) 13 123996423275736655 := ⟨r1,362,724,t1,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨647,214⟩) 515 200621528909374722 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨647,214⟩) 502 515 48251 1506 559290) := schedule (strip auxSeed0 empty ⟨647,214⟩) 515 200621528909374722 5484384064979674 [⟨14,6675925,128192838122067079⟩,⟨13,100000000,123996423275736655⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨647,214⟩) 502 515 48251 1506 559290) (by decide +kernel) ⟨leaf0_0_0,leaf0_0_1,trivial⟩
def g2 : Grid := ⟨4647,1528,3415,⟨2273013900,12242196927000,4515967732920,152701257370697424⟩,26739998459100⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 150883668979684824
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e4 : Band.Earn 4647 1528 1256 110440 17818003137302962848 := approveClipFast 4647 1528 1256 110440 0 2477 3279 17818003137302962848 (by decide +kernel)
theorem e5 : Band.Earn 4647 1528 1256 5824 590923433083433760 := approveClipFast 4647 1528 1256 5824 0 2477 3279 590923433083433760 (by decide +kernel)
theorem e6 : Band.Earn 4647 1528 810 110440 26652763732604309424 := approveClipFast 4647 1528 810 110440 104 1139 3725 26652763732604309424 (by decide +kernel)
theorem e7 : Band.Earn 4647 1528 810 5824 1010997300346757424 := approveClipFast 4647 1528 810 5824 104 1139 3725 1010997300346757424 (by decide +kernel)
def r2 : Suite := ⟨⟨4647,1528,110440,5824,33,1188,561,869,1256,810,1528,4⟩,1164,1188,875,9,9,0,1873,268803,6463389,201733,5787564,180640,5638,⟨2104,6,775,80,26,55,11,108,23,2003000710055,531,169⟩,⟨67411,6,775,150,813,312,32,855,108,54,1752,406⟩,4687,1528,2481,219⟩
theorem ts2 : SoundFracSemi r2 515 48251 1506 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 502 515 48251 1506 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 502 515 g2 g2 g2loss 17818003137302962848 590923433083433760 26652763732604309424 1010997300346757424 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨647,214⟩ ⟨1294,426⟩) 502 515 48251 1506 559290) 16 120517638669189624 := ⟨r2,319,638,t2,by decide +kernel⟩
def r3 : Suite := ⟨⟨4647,1528,110440,5824,33,1188,561,826,1256,810,1528,4⟩,1164,1188,834,11,10,0,1996,219960,7405386,231135,6567610,204986,6398,⟨1837,6,775,67,28,59,10,104,22,59,503,154⟩,⟨58836,6,775,140,764,312,32,855,108,54,1692,386⟩,4647,1528,2317,205⟩
theorem ts3 : SoundFracSemi r3 515 48251 1506 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 502 515 48251 1506 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 502 515 g2 g2 g2loss 17818003137302962848 590923433083433760 26652763732604309424 1010997300346757424 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨647,214⟩ ⟨1294,426⟩) 502 515 48251 1506 559290) 13 106256448064024438 := ⟨r3,362,724,t3,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨647,214⟩ ⟨1294,426⟩) 515 200621528909374722 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨647,214⟩ ⟨1294,426⟩) 502 515 48251 1506 559290) := schedule (strip auxSeed0 ⟨647,214⟩ ⟨1294,426⟩) 515 200621528909374722 21309315043756928 [⟨16,17802226,120517638669189624⟩,⟨13,100000000,106256448064024438⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨647,214⟩ ⟨1294,426⟩) 502 515 48251 1506 559290) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
theorem e8 : Band.Earn 4000 1316 1094 110440 9616761334686248424 := approveClipFast 4000 1316 1094 110440 0 2170 2810 9616761334686248424 (by decide +kernel)
theorem e9 : Band.Earn 4000 1316 1094 5824 344282361394819176 := approveClipFast 4000 1316 1094 5824 0 2170 2810 344282361394819176 (by decide +kernel)
theorem e10 : Band.Earn 4000 1316 697 110440 14687952088837983336 := approveClipFast 4000 1316 697 110440 90 979 3207 14687952088837983336 (by decide +kernel)
theorem e11 : Band.Earn 4000 1316 697 5824 587881917776113704 := approveClipFast 4000 1316 697 5824 90 979 3207 587881917776113704 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1316,110440,5824,33,1036,556,796,1094,697,1316,4⟩,1012,1036,803,7,6,0,1545,192057,3111704,97121,2907101,90735,2832,⟨2791,6,667,86,33,62,12,125,26,3003700770062,584,183⟩,⟨89392,6,667,173,927,308,33,872,111,55,1907,455⟩,5492,1722,3079,265⟩
theorem ts4 : SoundFracSemi r4 515 48251 1506 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 502 515 48251 1506 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 502 515 g0 g0 g0loss 9616761334686248424 344282361394819176 14687952088837983336 587881917776113704 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1294,426⟩ (finish auxSeed0)) 502 515 48251 1506 559290) 21 190750525529013741 := ⟨r4,240,480,t4,by decide +kernel⟩
def r5 : Suite := ⟨⟨4000,1316,110440,5824,33,1036,490,701,1094,697,1316,4⟩,1012,1036,710,10,9,0,1521,148809,5128400,160066,4615522,144058,4496,⟨1693,6,667,63,27,59,10,104,22,2002900600059,461,140⟩,⟨54239,6,667,134,763,312,32,855,108,54,1656,374⟩,4000,1316,2398,210⟩
theorem ts5 : SoundFracSemi r5 515 48251 1506 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 502 515 48251 1506 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 502 515 g0 g0 g0loss 9616761334686248424 344282361394819176 14687952088837983336 587881917776113704 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1294,426⟩ (finish auxSeed0)) 502 515 48251 1506 559290) 15 97280530440411018 := ⟨r5,335,670,t5,by decide +kernel⟩
def r6 : Suite := ⟨⟨4000,1316,110440,5824,33,1036,490,688,1094,697,1316,4⟩,1012,1036,697,10,9,0,1405,137097,5342743,166756,4794610,149648,4670,⟨1625,6,667,63,26,59,10,104,22,2002700600059,461,140⟩,⟨52063,6,667,132,701,312,32,855,108,54,1644,370⟩,4000,1316,2349,206⟩
theorem ts6 : SoundFracSemi r6 515 48251 1506 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 502 515 48251 1506 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 502 515 g0 g0 g0loss 9616761334686248424 344282361394819176 14687952088837983336 587881917776113704 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1294,426⟩ (finish auxSeed0)) 502 515 48251 1506 559290) 14 93847082031156750 := ⟨r6,348,696,t6,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨1294,426⟩ (finish auxSeed0)) 515 200621528909374722 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1294,426⟩ (finish auxSeed0)) 502 515 48251 1506 559290) := schedule (strip auxSeed0 ⟨1294,426⟩ (finish auxSeed0)) 515 200621528909374722 98220703369737315 [⟨21,27797190,190750525529013741⟩,⟨15,32616055,97280530440411018⟩,⟨14,100000000,93847082031156750⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1294,426⟩ (finish auxSeed0)) 502 515 48251 1506 559290) (by decide +kernel) ⟨leaf0_2_0,leaf0_2_1,leaf0_2_2,trivial⟩
theorem f0 : windowSemantic d0 502 515 48251 1506 559290 200621528909374722 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨647,214⟩ sched0_0 (WindowCoverSemantic.more ⟨647,214⟩ ⟨1294,426⟩ sched0_1 (WindowCoverSemantic.last ⟨1294,426⟩ sched0_2))⟩
def auxSeed1 : Seed := ⟨g1,5824,1736904,1760772⟩
theorem auxSeed1s : SafePlus auxSeed1 g1loss 502 515 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r7 : Suite := ⟨⟨5294,1742,110440,5824,33,1334,632,1071,1412,923,1742,4⟩,1310,1334,1076,8,7,0,2792,471632,6626383,206821,5998981,187238,5844,⟨3039,6,883,100,30,68,12,130,28,3003400900068,667,211⟩,⟨97345,6,883,184,864,317,34,907,116,57,2008,482⟩,6309,1996,2792,246⟩
theorem ts7 : SoundFracSemi r7 515 48251 1506 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 502 515 48251 1506 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 502 515 g1 g1 g1loss 30675701992278783600 987642405848714760 44830329295595038776 1606517326605002040 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨647,214⟩) 502 515 48251 1506 406335) 14 191270319067086028 := ⟨r7,263,702,t7,by decide +kernel⟩
def r8 : Suite := ⟨⟨5294,1742,110440,5824,33,1334,630,1071,1412,923,1742,4⟩,1310,1334,1076,8,7,0,2805,473776,6645929,207431,6016072,187772,5860,⟨3030,6,883,100,30,67,12,130,28,3003400900067,667,211⟩,⟨97058,6,883,183,879,316,34,906,116,57,2001,480⟩,6309,1996,2788,246⟩
theorem ts8 : SoundFracSemi r8 515 48251 1506 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 502 515 48251 1506 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 502 515 g1 g1 g1loss 30675701992278783600 987642405848714760 44830329295595038776 1606517326605002040 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨647,214⟩) 502 515 48251 1506 406335) 13 190722723396462871 := ⟨r8,263,704,t8,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨647,214⟩) 515 240631438066716387 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨647,214⟩) 502 515 48251 1506 406335) := schedule (strip auxSeed1 empty ⟨647,214⟩) 515 240631438066716387 5484384064979674 [⟨14,6675925,191270319067086028⟩,⟨13,100000000,190722723396462871⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨647,214⟩) 502 515 48251 1506 406335) (by decide +kernel) ⟨leaf1_0_0,leaf1_0_1,trivial⟩
def r9 : Suite := ⟨⟨4647,1528,110440,5824,33,1188,612,925,1256,810,1528,4⟩,1164,1188,931,8,7,0,2025,290734,4793736,149621,4383586,136819,4270,⟨2837,6,775,89,32,63,12,127,27,3003700790063,598,189⟩,⟨90890,6,775,175,911,313,33,877,112,56,1924,460⟩,5543,1752,2881,252⟩
theorem ts9 : SoundFracSemi r9 515 48251 1506 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 502 515 48251 1506 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 502 515 g2 g2 g2loss 17818003137302962848 590923433083433760 26652763732604309424 1010997300346757424 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨647,214⟩ ⟨1294,426⟩) 502 515 48251 1506 406335) 18 177639211664910247 := ⟨r9,263,576,t9,by decide +kernel⟩
def r10 : Suite := ⟨⟨4647,1528,110440,5824,33,1188,580,925,1256,810,1528,4⟩,1164,1188,930,8,7,0,1902,320363,5071614,158294,4627102,144420,4507,⟨2682,6,775,89,30,60,12,121,26,3003400800060,598,189⟩,⟨85910,6,775,171,856,297,33,856,109,55,1879,449⟩,5530,1748,2801,245⟩
theorem ts10 : SoundFracSemi r10 515 48251 1506 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t10 : PreparedSemantic r10 502 515 48251 1506 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r10 502 515 g2 g2 g2loss 17818003137302962848 590923433083433760 26652763732604309424 1010997300346757424 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts10.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨647,214⟩ ⟨1294,426⟩) 502 515 48251 1506 406335) 17 167892333302960664 := ⟨r10,263,608,t10,by decide +kernel⟩
def r11 : Suite := ⟨⟨4647,1528,110440,5824,33,1188,561,925,1256,810,1528,4⟩,1164,1188,930,8,7,0,2005,337956,5236604,163443,4771690,148932,4648,⟨2597,6,775,88,30,59,12,119,26,3003300790059,590,187⟩,⟨83204,6,775,168,851,312,32,855,108,54,1860,442⟩,5432,1722,2756,241⟩
theorem ts11 : SoundFracSemi r11 515 48251 1506 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t11 : PreparedSemantic r11 502 515 48251 1506 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r11 502 515 g2 g2 g2loss 17818003137302962848 590923433083433760 26652763732604309424 1010997300346757424 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts11.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨647,214⟩ ⟨1294,426⟩) 502 515 48251 1506 406335) 16 160773150416697584 := ⟨r11,263,627,t11,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨647,214⟩ ⟨1294,426⟩) 515 240631438066716387 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨647,214⟩ ⟨1294,426⟩) 502 515 48251 1506 406335) := schedule (strip auxSeed1 ⟨647,214⟩ ⟨1294,426⟩) 515 240631438066716387 15263546407636359 [⟨18,5267775,177639211664910247⟩,⟨17,10561466,167892333302960664⟩,⟨16,100000000,160773150416697584⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨647,214⟩ ⟨1294,426⟩) 502 515 48251 1506 406335) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,leaf1_1_2,trivial⟩
theorem leaf1_2_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1294,426⟩ (finish auxSeed1)) 502 515 48251 1506 406335) 21 190750525529013741 := ⟨r4,240,480,t4,by decide +kernel⟩
def r12 : Suite := ⟨⟨4000,1316,110440,5824,33,1036,490,773,1094,697,1316,4⟩,1012,1036,779,8,7,0,1535,219794,3941267,123014,3623645,113100,3530,⟨2203,6,667,76,29,57,11,112,23,3003300680057,517,163⟩,⟨70576,6,667,154,808,312,32,855,108,54,1776,414⟩,4653,1468,2735,237⟩
theorem ts12 : SoundFracSemi r12 515 48251 1506 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t12 : PreparedSemantic r12 502 515 48251 1506 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r12 502 515 g0 g0 g0loss 9616761334686248424 344282361394819176 14687952088837983336 587881917776113704 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts12.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1294,426⟩ (finish auxSeed1)) 502 515 48251 1506 406335) 18 135061346653697643 := ⟨r12,263,546,t12,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨1294,426⟩ (finish auxSeed1)) 515 240631438066716387 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1294,426⟩ (finish auxSeed1)) 502 515 48251 1506 406335) := schedule (strip auxSeed1 ⟨1294,426⟩ (finish auxSeed1)) 515 240631438066716387 98220703369737315 [⟨21,13710624,190750525529013741⟩,⟨18,100000000,135061346653697643⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1294,426⟩ (finish auxSeed1)) 502 515 48251 1506 406335) (by decide +kernel) ⟨leaf1_2_0,leaf1_2_1,trivial⟩
theorem f1 : windowSemantic d0 502 515 48251 1506 406335 240631438066716387 := ⟨auxSeed1,g1loss,g1ok,g1lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨647,214⟩ sched1_0 (WindowCoverSemantic.more ⟨647,214⟩ ⟨1294,426⟩ sched1_1 (WindowCoverSemantic.last ⟨1294,426⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g1,5824,1736904,1760772⟩
theorem auxSeed2s : SafePlus auxSeed2 g1loss 502 515 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r13 : Suite := ⟨⟨5294,1742,110440,5824,33,1334,632,1092,1412,923,1742,4⟩,1310,1334,1096,7,6,0,2477,503822,6044244,188651,5520047,172290,5377,⟨3331,6,883,113,29,73,12,134,29,3003301020071,743,237⟩,⟨106720,6,883,196,845,329,35,945,122,59,2118,512⟩,7346,2344,2924,257⟩
theorem ts13 : SoundFracSemi r13 515 48251 1506 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t13 : PreparedSemantic r13 502 515 48251 1506 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r13 502 515 g1 g1 g1loss 30675701992278783600 987642405848714760 44830329295595038776 1606517326605002040 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts13.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨647,214⟩) 502 515 48251 1506 373890) 14 234780827978568556 := ⟨r13,242,702,t13,by decide +kernel⟩
def r14 : Suite := ⟨⟨5294,1742,110440,5824,33,1334,630,1092,1412,923,1742,4⟩,1310,1334,1096,7,6,0,2487,506008,6062072,189208,5535772,172781,5392,⟨3322,6,883,113,29,73,12,134,29,2003201030071,749,235⟩,⟨106406,6,883,196,840,328,35,944,122,59,2117,512⟩,7406,2324,2919,256⟩
theorem ts14 : SoundFracSemi r14 515 48251 1506 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t14 : PreparedSemantic r14 502 515 48251 1506 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r14 502 515 g1 g1 g1loss 30675701992278783600 987642405848714760 44830329295595038776 1606517326605002040 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts14.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨647,214⟩) 502 515 48251 1506 373890) 13 233786802666670964 := ⟨r14,242,704,t14,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨647,214⟩) 515 257060060547099170 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨647,214⟩) 502 515 48251 1506 373890) := schedule (strip auxSeed2 empty ⟨647,214⟩) 515 257060060547099170 5484384064979674 [⟨14,6675925,234780827978568556⟩,⟨13,100000000,233786802666670964⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨647,214⟩) 502 515 48251 1506 373890) (by decide +kernel) ⟨leaf2_0_0,leaf2_0_1,trivial⟩
def r15 : Suite := ⟨⟨4647,1528,110440,5824,33,1188,580,946,1256,810,1528,4⟩,1164,1188,951,7,6,0,2062,347514,4626064,144387,4257693,132890,4147,⟨2940,6,775,99,30,66,12,127,27,3003300890066,658,209⟩,⟨94185,6,775,181,849,307,34,892,114,56,1975,474⟩,6306,2004,2933,255⟩
theorem ts15 : SoundFracSemi r15 515 48251 1506 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t15 : PreparedSemantic r15 502 515 48251 1506 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r15 502 515 g2 g2 g2loss 17818003137302962848 590923433083433760 26652763732604309424 1010997300346757424 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts15.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨647,214⟩ ⟨1294,426⟩) 502 515 48251 1506 373890) 17 202308837947521066 := ⟨r15,242,608,t15,by decide +kernel⟩
def r16 : Suite := ⟨⟨4647,1528,110440,5824,33,1188,561,946,1256,810,1528,4⟩,1164,1188,951,7,6,0,2167,365505,4776559,149084,4390737,137042,4277,⟨2848,6,775,99,29,64,12,127,26,2003200890064,658,207⟩,⟨91217,6,775,179,818,314,33,878,112,56,1949,468⟩,6290,1980,2886,251⟩
theorem ts16 : SoundFracSemi r16 515 48251 1506 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t16 : PreparedSemantic r16 502 515 48251 1506 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r16 502 515 g2 g2 g2loss 17818003137302962848 590923433083433760 26652763732604309424 1010997300346757424 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts16.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨647,214⟩ ⟨1294,426⟩) 502 515 48251 1506 373890) 16 194877035385712137 := ⟨r16,242,627,t16,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨647,214⟩ ⟨1294,426⟩) 515 257060060547099170 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨647,214⟩ ⟨1294,426⟩) 502 515 48251 1506 373890) := schedule (strip auxSeed2 ⟨647,214⟩ ⟨1294,426⟩) 515 257060060547099170 17951417148487275 [⟨17,5560970,202308837947521066⟩,⟨16,100000000,194877035385712137⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨647,214⟩ ⟨1294,426⟩) 502 515 48251 1506 373890) (by decide +kernel) ⟨leaf2_1_0,leaf2_1_1,trivial⟩
def r17 : Suite := ⟨⟨4000,1316,110440,5824,33,1036,588,812,1094,697,1316,4⟩,1012,1036,819,6,6,0,1474,182906,2679074,83618,2532453,79042,2467,⟨3241,6,667,98,33,72,12,133,29,3003700880070,658,207⟩,⟨103827,6,667,186,1027,321,35,933,120,58,2046,490⟩,6468,2036,3318,284⟩
theorem ts17 : SoundFracSemi r17 515 48251 1506 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t17 : PreparedSemantic r17 502 515 48251 1506 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r17 502 515 g0 g0 g0loss 9616761334686248424 344282361394819176 14687952088837983336 587881917776113704 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts17.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1294,426⟩ (finish auxSeed2)) 502 515 48251 1506 373890) 22 249826198663574819 := ⟨r17,224,448,t17,by decide +kernel⟩
def r18 : Suite := ⟨⟨4000,1316,110440,5824,33,1036,490,794,1094,697,1316,4⟩,1012,1036,799,7,6,0,1443,242450,3595020,112207,3334347,104070,3248,⟨2415,6,667,86,28,63,11,116,25,2003100780063,581,181⟩,⟨77374,6,667,163,792,312,32,855,108,54,1830,432⟩,5413,1688,2864,247⟩
theorem ts18 : SoundFracSemi r18 515 48251 1506 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t18 : PreparedSemantic r18 502 515 48251 1506 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r18 502 515 g0 g0 g0loss 9616761334686248424 344282361394819176 14687952088837983336 587881917776113704 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts18.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1294,426⟩ (finish auxSeed2)) 502 515 48251 1506 373890) 18 163752420717760132 := ⟨r18,242,546,t18,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨1294,426⟩ (finish auxSeed2)) 515 257060060547099170 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1294,426⟩ (finish auxSeed2)) 502 515 48251 1506 373890) := schedule (strip auxSeed2 ⟨1294,426⟩ (finish auxSeed2)) 515 257060060547099170 85958251786057609 [⟨22,17540168,249826198663574819⟩,⟨18,100000000,163752420717760132⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1294,426⟩ (finish auxSeed2)) 502 515 48251 1506 373890) (by decide +kernel) ⟨leaf2_2_0,leaf2_2_1,trivial⟩
theorem f2 : windowSemantic d0 502 515 48251 1506 373890 257060060547099170 := ⟨auxSeed2,g1loss,g1ok,g1lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨647,214⟩ sched2_0 (WindowCoverSemantic.more ⟨647,214⟩ ⟨1294,426⟩ sched2_1 (WindowCoverSemantic.last ⟨1294,426⟩ sched2_2))⟩
def stops : List Stop := [⟨559290,65117574498800989,200621528909374722⟩,⟨406335,25107665341459324,240631438066716387⟩,⟨373890,8679042861076541,257060060547099170⟩]
theorem gate : doorsSemantic d0 502 515 48251 1506 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨450999505489906685089,342747225648624169,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 502 515 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 515 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[26546],[37931,32897],[52209,49766,44347]],[(0,373890),(373890,32445),(406335,15304),(421639,32445),(454084,15304),(469388,32445),(501833,15304),(517137,32445),(549582,9708),(559290,5596),(564886,32445),(597331,9708),(607039,5596),(612635,32445),(645080,9708),(654788,5596),(660384,32445),(692829,9708),(702537,5596),(708133,32445),(740578,9708),(750286,5596),(755882,32445),(788327,9708),(798035,5596),(803631,32445),(836076,9708),(845784,5596),(851380,32445),(883825,9708),(893533,5596),(899129,32445),(931574,9708),(941282,5596),(946878,32445),(979323,9708),(989031,5596),(994627,32445),(1027072,9708),(1036780,5596),(1042376,32445),(1074821,9708),(1084529,5596),(1090125,32445),(1122570,9708),(1132278,5596),(1137874,32445),(1170319,9708),(1180027,5596),(1185623,32445),(1218068,9708),(1227776,5596),(1233372,32445),(1265817,9708),(1275525,5596),(1281121,32445),(1313566,9708),(1323274,5596),(1328870,32445),(1361315,9708),(1371023,5596),(1376619,32445),(1409064,9708),(1418772,5596),(1424368,32445),(1456813,9708),(1466521,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 502 515 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 502 515 48251 1506 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan502to515
