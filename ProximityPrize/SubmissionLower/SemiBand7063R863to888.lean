import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan863to888
theorem fp : FracPrice 863 48612 2589 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,189860,589036,589036⟩
def g1 : Grid := ⟨4570,1504,3359,⟨2165407371,11470714921950,4234476524400,140674084620970272⟩,25058493900036⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 138996386231559816
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,4850,2028305,2066954⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 863 888 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4570 1504 1001 189860 37454785406327718864 := approveClipFast 4570 1504 1001 189860 21 1732 3459 37454785406327718864 (by decide +kernel)
theorem e1 : Band.Earn 4570 1504 1001 4850 590477309924586624 := approveClipFast 4570 1504 1001 4850 21 1732 3459 590477309924586624 (by decide +kernel)
theorem e2 : Band.Earn 4570 1504 752 189860 44404353860938961400 := approveClipFast 4570 1504 752 189860 120 985 3708 44404353860938961400 (by decide +kernel)
theorem e3 : Band.Earn 4570 1504 752 4850 758356860387810600 := approveClipFast 4570 1504 752 4850 120 985 3708 758356860387810600 (by decide +kernel)
def r0 : Suite := ⟨⟨4570,1504,189860,4850,19,954,456,743,1001,752,1504,5⟩,940,954,747,11,10,0,3083,214250,4776480,254387,4267669,227289,12105,⟨2713,6,762,67,42,61,12,122,26,61,521,158⟩,⟨50925,6,762,130,724,312,32,855,108,54,1632,366⟩,4570,1504,1983,176⟩
theorem ts0 : SoundFracSemi r0 888 48612 2589 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 863 888 48612 2589 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 863 888 g1 g1 g1loss 37454785406327718864 590477309924586624 44404353860938961400 758356860387810600 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨570,188⟩) 863 888 48612 2589 564768) 15 128506639146190259 := ⟨r0,211,498,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨570,188⟩) 888 175700704853825514 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨570,188⟩) 863 888 48612 2589 564768) := schedule (strip auxSeed0 empty ⟨570,188⟩) 888 175700704853825514 3026649952828441 [⟨15,100000000,128506639146190259⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨570,188⟩) 863 888 48612 2589 564768) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
theorem e4 : Band.Earn 4000 1316 896 189860 21618619454691728640 := approveClipFast 4000 1316 896 189860 10 1576 3008 21618619454691728640 (by decide +kernel)
theorem e5 : Band.Earn 4000 1316 896 4850 364537370598612480 := approveClipFast 4000 1316 896 4850 10 1576 3008 364537370598612480 (by decide +kernel)
theorem e6 : Band.Earn 4000 1316 658 189860 26091087591141798048 := approveClipFast 4000 1316 658 189860 105 862 3246 26091087591141798048 (by decide +kernel)
theorem e7 : Band.Earn 4000 1316 658 4850 473371573853019168 := approveClipFast 4000 1316 658 4850 105 862 3246 473371573853019168 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1316,189860,4850,19,853,483,668,896,658,1316,5⟩,839,853,674,9,8,0,2557,124421,2722464,144994,2486173,132409,7051,⟨3189,6,667,70,47,71,12,133,28,3005300630070,508,157⟩,⟨59877,6,667,141,786,312,32,855,108,54,1698,388⟩,4521,1398,2299,201⟩
theorem ts1 : SoundFracSemi r1 888 48612 2589 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 863 888 48612 2589 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 863 888 g0 g0 g0loss 21618619454691728640 364537370598612480 26091087591141798048 473371573853019168 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨570,188⟩ (finish auxSeed0)) 863 888 48612 2589 564768) 22 158226445682217776 := ⟨r1,185,370,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨4000,1316,189860,4850,19,853,407,652,896,658,1316,5⟩,839,853,657,10,9,0,2796,160621,3612316,192386,3255654,173391,9234,⟨2404,6,667,64,39,62,11,116,25,3004300580062,461,141⟩,⟨45127,6,667,123,646,312,32,855,108,54,1590,352⟩,4000,1316,1995,176⟩
theorem ts2 : SoundFracSemi r2 888 48612 2589 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 863 888 48612 2589 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 863 888 g0 g0 g0loss 21618619454691728640 364537370598612480 26091087591141798048 473371573853019168 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨570,188⟩ (finish auxSeed0)) 863 888 48612 2589 564768) 17 113344710641072793 := ⟨r2,201,446,t2,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨570,188⟩ (finish auxSeed0)) 888 175700704853825514 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨570,188⟩ (finish auxSeed0)) 863 888 48612 2589 564768) := schedule (strip auxSeed0 ⟨570,188⟩ (finish auxSeed0)) 888 175700704853825514 55624286572718028 [⟨22,22018607,158226445682217776⟩,⟨17,100000000,113344710641072793⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨570,188⟩ (finish auxSeed0)) 863 888 48612 2589 564768) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
theorem f0 : windowSemantic d0 863 888 48612 2589 564768 175700704853825514 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨570,188⟩ sched0_0 (WindowCoverSemantic.last ⟨570,188⟩ sched0_1)⟩
def auxSeed1 : Seed := ⟨g1,4850,2028305,2066954⟩
theorem auxSeed1s : SafePlus auxSeed1 g1loss 863 888 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r3 : Suite := ⟨⟨4570,1504,189860,4850,19,954,456,799,1001,752,1504,5⟩,940,954,802,8,7,0,3149,275172,3419425,182113,3135583,166996,8893,⟨3789,6,762,88,44,74,13,144,31,3005000790074,615,193⟩,⟨71135,6,762,157,742,312,32,855,108,54,1794,420⟩,5762,1810,2344,206⟩
theorem ts3 : SoundFracSemi r3 888 48612 2589 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 863 888 48612 2589 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 863 888 g1 g1 g1loss 37454785406327718864 590477309924586624 44404353860938961400 758356860387810600 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨570,188⟩) 863 888 48612 2589 412920) 15 203372535912057431 := ⟨r3,155,498,t3,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨570,188⟩) 888 234659890632832409 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨570,188⟩) 863 888 48612 2589 412920) := schedule (strip auxSeed1 empty ⟨570,188⟩) 888 234659890632832409 3026649952828441 [⟨15,100000000,203372535912057431⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨570,188⟩) 863 888 48612 2589 412920) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def r4 : Suite := ⟨⟨4000,1316,189860,4850,19,853,483,698,896,658,1316,5⟩,839,853,703,7,7,0,2633,150968,2245133,119572,2083239,110950,5909,⟨3867,6,667,87,46,75,13,145,31,3005200780075,610,191⟩,⟨72608,6,667,156,829,312,32,855,108,54,1788,418⟩,5769,1808,2532,220⟩
theorem ts4 : SoundFracSemi r4 888 48612 2589 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 863 888 48612 2589 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 863 888 g0 g0 g0loss 21618619454691728640 364537370598612480 26091087591141798048 473371573853019168 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨570,188⟩ (finish auxSeed1)) 863 888 48612 2589 412920) 22 228574105445967645 := ⟨r4,155,370,t4,by decide +kernel⟩
def r5 : Suite := ⟨⟨4000,1316,189860,4850,19,853,464,698,896,658,1316,5⟩,839,853,702,8,7,0,2370,164248,2364926,125952,2190190,116646,6212,⟨3672,6,667,78,49,72,13,142,30,3005400710072,568,173⟩,⟨68930,6,667,152,806,312,32,855,108,54,1764,410⟩,5250,1600,2467,215⟩
theorem ts5 : SoundFracSemi r5 888 48612 2589 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 863 888 48612 2589 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 863 888 g0 g0 g0loss 21618619454691728640 364537370598612480 26091087591141798048 473371573853019168 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨570,188⟩ (finish auxSeed1)) 863 888 48612 2589 412920) 21 199291548203901118 := ⟨r5,155,389,t5,by decide +kernel⟩
def r6 : Suite := ⟨⟨4000,1316,189860,4850,19,853,408,698,896,658,1316,5⟩,839,853,702,8,7,0,2927,203388,2717921,144752,2505340,133430,7106,⟨3195,6,667,78,42,71,12,133,28,3004700700070,550,171⟩,⟨59978,6,667,143,709,312,32,855,108,54,1710,392⟩,5032,1566,2301,200⟩
theorem ts6 : SoundFracSemi r6 888 48612 2589 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 863 888 48612 2589 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 863 888 g0 g0 g0loss 21618619454691728640 364537370598612480 26091087591141798048 473371573853019168 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨570,188⟩ (finish auxSeed1)) 863 888 48612 2589 412920) 18 170044746864123197 := ⟨r6,155,445,t6,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨570,188⟩ (finish auxSeed1)) 888 234659890632832409 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨570,188⟩ (finish auxSeed1)) 863 888 48612 2589 412920) := schedule (strip auxSeed1 ⟨570,188⟩ (finish auxSeed1)) 888 234659890632832409 55624286572718028 [⟨22,4350452,228574105445967645⟩,⟨21,17540168,199291548203901118⟩,⟨18,100000000,170044746864123197⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨570,188⟩ (finish auxSeed1)) 863 888 48612 2589 412920) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,leaf1_1_2,trivial⟩
theorem f1 : windowSemantic d0 863 888 48612 2589 412920 234659890632832409 := ⟨auxSeed1,g1loss,g1ok,g1lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨570,188⟩ sched1_0 (WindowCoverSemantic.last ⟨570,188⟩ sched1_1)⟩
def auxSeed2 : Seed := ⟨g1,4850,2028305,2066954⟩
theorem auxSeed2s : SafePlus auxSeed2 g1loss 863 888 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r7 : Suite := ⟨⟨4570,1504,189860,4850,19,954,456,811,1001,752,1504,5⟩,940,954,814,7,6,0,3307,289043,3128627,166625,2892994,154076,8205,⟨4141,6,762,99,43,80,13,150,32,3004800890076,681,213⟩,⟨77747,6,762,168,710,312,32,855,108,54,1860,442⟩,6622,2072,2450,214⟩
theorem ts7 : SoundFracSemi r7 888 48612 2589 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 863 888 48612 2589 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 863 888 g1 g1 g1loss 37454785406327718864 590477309924586624 44404353860938961400 758356860387810600 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨570,188⟩) 863 888 48612 2589 380952) 15 245323120565203855 := ⟨r7,143,498,t7,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨570,188⟩) 888 265643674739037955 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨570,188⟩) 863 888 48612 2589 380952) := schedule (strip auxSeed2 empty ⟨570,188⟩) 888 265643674739037955 3026649952828441 [⟨15,100000000,245323120565203855⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨570,188⟩) 863 888 48612 2589 380952) (by decide +kernel) ⟨leaf2_0_0,trivial⟩
def r8 : Suite := ⟨⟨4000,1316,189860,4850,19,853,483,710,896,658,1316,5⟩,839,853,715,7,6,0,2824,162091,2054200,109403,1922066,102366,5451,⟨4227,6,667,87,50,81,13,153,32,3005600790077,624,193⟩,⟨79357,6,667,165,804,312,32,855,108,54,1842,436⟩,5979,1850,2647,229⟩
theorem ts8 : SoundFracSemi r8 888 48612 2589 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 863 888 48612 2589 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 863 888 g0 g0 g0loss 21618619454691728640 364537370598612480 26091087591141798048 473371573853019168 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨570,188⟩ (finish auxSeed2)) 863 888 48612 2589 380952) 22 253211909564308746 := ⟨r8,143,370,t8,by decide +kernel⟩
def r9 : Suite := ⟨⟨4000,1316,189860,4850,19,853,407,710,896,658,1316,5⟩,839,853,713,7,6,0,2476,216122,2492550,132749,2316704,123384,6571,⟨3484,6,667,87,41,68,13,139,29,3004600780068,604,189⟩,⟨65401,6,667,152,683,312,32,855,108,54,1764,410⟩,5707,1786,2403,209⟩
theorem ts9 : SoundFracSemi r9 888 48612 2589 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 863 888 48612 2589 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 863 888 g0 g0 g0loss 21618619454691728640 364537370598612480 26091087591141798048 473371573853019168 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨570,188⟩ (finish auxSeed2)) 863 888 48612 2589 380952) 17 203287680526285234 := ⟨r9,143,446,t9,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨570,188⟩ (finish auxSeed2)) 888 265643674739037955 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨570,188⟩ (finish auxSeed2)) 863 888 48612 2589 380952) := schedule (strip auxSeed2 ⟨570,188⟩ (finish auxSeed2)) 888 265643674739037955 55624286572718028 [⟨22,22018607,253211909564308746⟩,⟨17,100000000,203287680526285234⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨570,188⟩ (finish auxSeed2)) 863 888 48612 2589 380952) (by decide +kernel) ⟨leaf2_1_0,leaf2_1_1,trivial⟩
theorem f2 : windowSemantic d0 863 888 48612 2589 380952 265643674739037955 := ⟨auxSeed2,g1loss,g1ok,g1lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨570,188⟩ sched2_0 (WindowCoverSemantic.last ⟨570,188⟩ sched2_1)⟩
def stops : List Stop := [⟨564768,90038398554350197,175700704853825514⟩,⟨412920,31079212775343302,234659890632832409⟩,⟨380952,95428669137756,265643674739037955⟩]
theorem gate : doorsSemantic d0 863 888 48612 2589 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨453559835806880261761,344692765403163361,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 863 888 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 888 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[5704],[40669,40627],[58083,58062,50404]],[(0,380952),(380952,31968),(412920,15781),(428701,31968),(460669,15781),(476450,31968),(508418,15781),(524199,31968),(556167,8601),(564768,7180),(571948,31968),(603916,8601),(612517,7180),(619697,31968),(651665,8601),(660266,7180),(667446,31968),(699414,8601),(708015,7180),(715195,31968),(747163,8601),(755764,7180),(762944,31968),(794912,8601),(803513,7180),(810693,31968),(842661,8601),(851262,7180),(858442,31968),(890410,8601),(899011,7180),(906191,31968),(938159,8601),(946760,7180),(953940,31968),(985908,8601),(994509,7180),(1001689,31968),(1033657,8601),(1042258,7180),(1049438,31968),(1081406,8601),(1090007,7180),(1097187,31968),(1129155,8601),(1137756,7180),(1144936,31968),(1176904,8601),(1185505,7180),(1192685,31968),(1224653,8601),(1233254,7180),(1240434,31968),(1272402,8601),(1281003,7180),(1288183,31968),(1320151,8601),(1328752,7180),(1335932,31968),(1367900,8601),(1376501,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 863 888 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 863 888 48612 2589 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan863to888
