import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan993to1018
theorem fp : FracPrice 993 48742 2979 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,218460,589071,589071⟩
def g1 : Grid := ⟨4320,1422,3175,⟨1830067840,9164239351008,3383535554736,106238616506503488⟩,20015284843380⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 104971159284357216
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,4700,2128986,2166162⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 993 1018 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4320 1422 913 218460 35436194093231837496 := approveClipFast 4320 1422 913 218460 33 1537 3303 35436194093231837496 (by decide +kernel)
theorem e1 : Band.Earn 4320 1422 913 4700 483592395467772216 := approveClipFast 4320 1422 913 4700 33 1537 3303 483592395467772216 (by decide +kernel)
theorem e2 : Band.Earn 4320 1422 711 218460 40878916459530448176 := approveClipFast 4320 1422 711 218460 114 931 3505 40878916459530448176 (by decide +kernel)
theorem e3 : Band.Earn 4320 1422 711 4700 594400499750024496 := approveClipFast 4320 1422 711 4700 114 931 3505 594400499750024496 (by decide +kernel)
def r0 : Suite := ⟨⟨4320,1422,218460,4700,17,875,423,706,913,711,1422,5⟩,863,875,710,10,9,0,3806,200767,3645637,222813,3247401,198473,12130,⟨3003,6,720,69,45,67,12,130,28,3005100620067,499,155⟩,⟨49129,6,720,129,652,312,32,855,108,54,1626,364⟩,4320,1422,1972,175⟩
theorem ts0 : SoundFracSemi r0 1018 48742 2979 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 993 1018 48742 2979 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 993 1018 g1 g1 g1loss 35436194093231837496 483592395467772216 40878916459530448176 594400499750024496 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨320,106⟩) 993 1018 48742 2979 516126) 16 138104913337672905 := ⟨r0,169,452,t0,by decide +kernel⟩
def r1 : Suite := ⟨⟨4320,1422,218460,4700,17,875,421,706,913,711,1422,5⟩,863,875,710,10,9,0,3832,202181,3662207,223825,3261769,199351,12183,⟨2990,6,720,69,45,67,12,129,27,3005100620067,498,155⟩,⟨48907,6,720,128,676,312,32,855,108,54,1620,362⟩,4320,1422,1967,175⟩
theorem ts1 : SoundFracSemi r1 1018 48742 2979 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 993 1018 48742 2979 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 993 1018 g1 g1 g1loss 35436194093231837496 483592395467772216 40878916459530448176 594400499750024496 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨320,106⟩) 993 1018 48742 2979 516126) 15 137491836774999555 := ⟨r1,169,454,t1,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨320,106⟩) 1018 175961234824347531 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨320,106⟩) 993 1018 48742 2979 516126) := schedule (strip auxSeed0 empty ⟨320,106⟩) 1018 175961234824347531 766230095829885 [⟨16,5888760,138104913337672905⟩,⟨15,100000000,137491836774999555⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨320,106⟩) 993 1018 48742 2979 516126) (by decide +kernel) ⟨leaf0_0_0,leaf0_0_1,trivial⟩
theorem e4 : Band.Earn 4000 1316 857 218460 25783525525464382752 := approveClipFast 4000 1316 857 218460 26 1459 3047 25783525525464382752 (by decide +kernel)
theorem e5 : Band.Earn 4000 1316 857 4700 365316059279361312 := approveClipFast 4000 1316 857 4700 26 1459 3047 365316059279361312 (by decide +kernel)
theorem e6 : Band.Earn 4000 1316 658 218460 30051233951308594848 := approveClipFast 4000 1316 658 218460 105 862 3246 30051233951308594848 (by decide +kernel)
theorem e7 : Band.Earn 4000 1316 658 4700 452601575460535968 := approveClipFast 4000 1316 658 4700 105 862 3246 452601575460535968 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1316,218460,4700,17,820,482,652,857,658,1316,5⟩,808,820,658,9,9,0,3029,111651,2513088,153594,2262477,138277,8451,⟨3455,6,667,71,51,68,13,138,29,3005700640068,519,161⟩,⟨56525,6,667,137,762,312,32,855,108,54,1674,380⟩,4578,1420,2199,194⟩
theorem ts2 : SoundFracSemi r2 1018 48742 2979 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 993 1018 48742 2979 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 993 1018 g0 g0 g0loss 25783525525464382752 365316059279361312 30051233951308594848 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨320,106⟩ (finish auxSeed0)) 993 1018 48742 2979 516126) 23 170129148487402962 := ⟨r2,168,338,t2,by decide +kernel⟩
def r3 : Suite := ⟨⟨4000,1316,218460,4700,17,820,466,652,857,658,1316,5⟩,808,820,657,9,9,0,2813,122098,2636405,161131,2369556,144821,8851,⟨3294,6,667,71,48,73,12,133,29,3005400640071,514,159⟩,⟨53881,6,667,134,728,312,32,855,108,54,1656,374⟩,4516,1398,2147,190⟩
theorem ts3 : SoundFracSemi r3 1018 48742 2979 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 993 1018 48742 2979 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 993 1018 g0 g0 g0loss 25783525525464382752 365316059279361312 30051233951308594848 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨320,106⟩ (finish auxSeed0)) 993 1018 48742 2979 516126) 22 160552643869027372 := ⟨r3,168,354,t3,by decide +kernel⟩
def r4 : Suite := ⟨⟨4000,1316,218460,4700,17,820,400,652,857,658,1316,5⟩,808,820,656,10,9,0,3137,165192,3145086,192220,2811125,171809,10500,⟨2761,6,667,64,45,62,12,124,26,3005000580062,469,145⟩,⟨45166,6,667,123,649,312,32,855,108,54,1590,352⟩,4021,1316,1965,174⟩
theorem ts4 : SoundFracSemi r4 1018 48742 2979 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 993 1018 48742 2979 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 993 1018 g0 g0 g0loss 25783525525464382752 365316059279361312 30051233951308594848 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨320,106⟩ (finish auxSeed0)) 993 1018 48742 2979 516126) 18 127027135308340000 := ⟨r4,168,420,t4,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨320,106⟩ (finish auxSeed0)) 1018 175961234824347531 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨320,106⟩ (finish auxSeed0)) 993 1018 48742 2979 516126) := schedule (strip auxSeed0 ⟨320,106⟩ (finish auxSeed0)) 1018 175961234824347531 41449943277339684 [⟨23,4168982,170129148487402962⟩,⟨22,21081349,160552643869027372⟩,⟨18,100000000,127027135308340000⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨320,106⟩ (finish auxSeed0)) 993 1018 48742 2979 516126) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,leaf0_1_2,trivial⟩
theorem f0 : windowSemantic d0 993 1018 48742 2979 516126 175961234824347531 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨320,106⟩ sched0_0 (WindowCoverSemantic.last ⟨320,106⟩ sched0_1)⟩
def auxSeed1 : Seed := ⟨g1,4700,2128986,2166162⟩
theorem auxSeed1s : SafePlus auxSeed1 g1loss 993 1018 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r5 : Suite := ⟨⟨4320,1422,218460,4700,17,875,423,740,913,711,1422,5⟩,863,875,743,8,7,0,3553,235614,2856566,174586,2594409,158564,9691,⟨3833,6,720,84,47,74,13,145,31,3005300750074,592,185⟩,⟨62701,6,720,148,684,312,32,855,108,54,1740,402⟩,5439,1700,2228,196⟩
theorem ts5 : SoundFracSemi r5 1018 48742 2979 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 993 1018 48742 2979 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 993 1018 g1 g1 g1loss 35436194093231837496 483592395467772216 40878916459530448176 594400499750024496 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨320,106⟩) 993 1018 48742 2979 412290) 16 200503006184389347 := ⟨r5,135,452,t5,by decide +kernel⟩
def r6 : Suite := ⟨⟨4320,1422,218460,4700,17,875,421,740,913,711,1422,5⟩,863,875,743,8,7,0,3575,237096,2869549,175380,2605887,159265,9733,⟨3815,6,720,84,47,74,13,145,31,3005300750074,592,185⟩,⟨62417,6,720,148,676,312,32,855,108,54,1740,402⟩,5439,1700,2223,196⟩
theorem ts6 : SoundFracSemi r6 1018 48742 2979 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 993 1018 48742 2979 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 993 1018 g1 g1 g1loss 35436194093231837496 483592395467772216 40878916459530448176 594400499750024496 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨320,106⟩) 993 1018 48742 2979 412290) 15 199615827795735255 := ⟨r6,135,454,t6,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨320,106⟩) 1018 233106629011061738 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨320,106⟩) 993 1018 48742 2979 412290) := schedule (strip auxSeed1 empty ⟨320,106⟩) 1018 233106629011061738 766230095829885 [⟨16,5888760,200503006184389347⟩,⟨15,100000000,199615827795735255⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨320,106⟩) 993 1018 48742 2979 412290) (by decide +kernel) ⟨leaf1_0_0,leaf1_0_1,trivial⟩
def r7 : Suite := ⟨⟨4000,1316,218460,4700,17,820,466,685,857,658,1316,5⟩,808,820,689,8,7,0,2870,150904,2079009,127064,1904344,116389,7113,⟨4176,6,667,79,55,81,13,151,32,3006000730077,586,177⟩,⟨68327,6,667,151,819,312,32,855,108,54,1758,408⟩,5396,1630,2418,212⟩
theorem ts7 : SoundFracSemi r7 1018 48742 2979 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 993 1018 48742 2979 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 993 1018 g0 g0 g0loss 25783525525464382752 365316059279361312 30051233951308594848 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨320,106⟩ (finish auxSeed1)) 993 1018 48742 2979 412290) 22 225671272728331622 := ⟨r7,135,354,t7,by decide +kernel⟩
def r8 : Suite := ⟨⟨4000,1316,218460,4700,17,820,393,685,857,658,1316,5⟩,808,820,688,8,7,0,3033,200977,2522571,154173,2296870,140379,8579,⟨3442,6,667,78,46,67,13,138,29,3005100700067,555,173⟩,⟨56313,6,667,139,675,312,32,855,108,54,1686,384⟩,5030,1568,2194,193⟩
theorem ts8 : SoundFracSemi r8 1018 48742 2979 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 993 1018 48742 2979 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 993 1018 g0 g0 g0loss 25783525525464382752 365316059279361312 30051233951308594848 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨320,106⟩ (finish auxSeed1)) 993 1018 48742 2979 412290) 17 179531728561389229 := ⟨r8,135,427,t8,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨320,106⟩ (finish auxSeed1)) 1018 233106629011061738 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨320,106⟩ (finish auxSeed1)) 993 1018 48742 2979 412290) := schedule (strip auxSeed1 ⟨320,106⟩ (finish auxSeed1)) 1018 233106629011061738 47094930210071816 [⟨22,22018607,225671272728331622⟩,⟨17,100000000,179531728561389229⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨320,106⟩ (finish auxSeed1)) 993 1018 48742 2979 412290) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
theorem f1 : windowSemantic d0 993 1018 48742 2979 412290 233106629011061738 := ⟨auxSeed1,g1loss,g1ok,g1lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨320,106⟩ sched1_0 (WindowCoverSemantic.last ⟨320,106⟩ sched1_1)⟩
def auxSeed2 : Seed := ⟨g1,4700,2128986,2166162⟩
theorem auxSeed2s : SafePlus auxSeed2 g1loss 993 1018 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r9 : Suite := ⟨⟨4320,1422,218460,4700,17,875,421,746,913,711,1422,5⟩,863,875,749,7,6,0,3671,243497,2729669,166831,2490143,152191,9301,⟨4011,6,720,94,44,78,13,150,31,3004900850076,660,203⟩,⟨65615,6,720,156,629,312,32,855,108,54,1788,418⟩,6262,1928,2279,201⟩
theorem ts9 : SoundFracSemi r9 1018 48742 2979 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 993 1018 48742 2979 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 993 1018 g1 g1 g1loss 35436194093231837496 483592395467772216 40878916459530448176 594400499750024496 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨320,106⟩) 993 1018 48742 2979 393966) 15 231614849935471566 := ⟨r9,129,454,t9,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨320,106⟩) 1018 263400497997995385 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨320,106⟩) 993 1018 48742 2979 393966) := schedule (strip auxSeed2 empty ⟨320,106⟩) 1018 263400497997995385 919064565627985 [⟨15,100000000,231614849935471566⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨320,106⟩) 993 1018 48742 2979 393966) (by decide +kernel) ⟨leaf2_0_0,trivial⟩
def r10 : Suite := ⟨⟨4000,1316,218460,4700,17,820,466,691,857,658,1316,5⟩,808,820,695,7,6,0,2973,156376,1977665,120870,1819761,111219,6797,⟨4390,6,667,88,52,75,14,156,33,3005800790075,627,195⟩,⟨71828,6,667,158,741,312,32,855,108,54,1800,422⟩,5923,1842,2479,217⟩
theorem ts10 : SoundFracSemi r10 1018 48742 2979 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t10 : PreparedSemantic r10 993 1018 48742 2979 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r10 993 1018 g0 g0 g0loss 25783525525464382752 365316059279361312 30051233951308594848 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts10.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨320,106⟩ (finish auxSeed2)) 993 1018 48742 2979 393966) 22 257490475586342228 := ⟨r10,129,354,t10,by decide +kernel⟩
def r11 : Suite := ⟨⟨4000,1316,218460,4700,17,820,449,691,857,658,1316,5⟩,808,820,695,7,6,0,3193,168139,2075951,126877,1907134,116559,7123,⟨4183,6,667,87,50,81,13,151,32,3005400800077,628,191⟩,⟨68427,6,667,155,707,312,32,855,108,54,1782,416⟩,5909,1798,2419,212⟩
theorem ts11 : SoundFracSemi r11 1018 48742 2979 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t11 : PreparedSemantic r11 993 1018 48742 2979 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r11 993 1018 g0 g0 g0loss 25783525525464382752 365316059279361312 30051233951308594848 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts11.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨320,106⟩ (finish auxSeed2)) 993 1018 48742 2979 393966) 21 242688186881524755 := ⟨r11,129,371,t11,by decide +kernel⟩
def r12 : Suite := ⟨⟨4000,1316,218460,4700,17,820,393,691,857,658,1316,5⟩,808,820,694,7,6,0,3121,206887,2399604,146658,2194852,134144,8198,⟨3619,6,667,87,43,71,13,140,30,3004800780071,605,189⟩,⟨59198,6,667,147,612,312,32,855,108,54,1734,400⟩,5630,1760,2250,197⟩
theorem ts12 : SoundFracSemi r12 1018 48742 2979 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t12 : PreparedSemantic r12 993 1018 48742 2979 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r12 993 1018 g0 g0 g0loss 25783525525464382752 365316059279361312 30051233951308594848 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts12.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨320,106⟩ (finish auxSeed2)) 993 1018 48742 2979 393966) 17 205354184201413318 := ⟨r12,129,427,t12,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨320,106⟩ (finish auxSeed2)) 1018 263400497997995385 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨320,106⟩ (finish auxSeed2)) 993 1018 48742 2979 393966) := schedule (strip auxSeed2 ⟨320,106⟩ (finish auxSeed2)) 1018 263400497997995385 47094930210071816 [⟨22,4350452,257490475586342228⟩,⟨21,22018607,242688186881524755⟩,⟨17,100000000,205354184201413318⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨320,106⟩ (finish auxSeed2)) 993 1018 48742 2979 393966) (by decide +kernel) ⟨leaf2_1_0,leaf2_1_1,leaf2_1_2,trivial⟩
theorem f2 : windowSemantic d0 993 1018 48742 2979 393966 263400497997995385 := ⟨auxSeed2,g1loss,g1ok,g1lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨320,106⟩ sched2_0 (WindowCoverSemantic.last ⟨320,106⟩ sched2_1)⟩
def stops : List Stop := [⟨516126,89777868583828180,175961234824347531⟩,⟨412290,32632474397113973,233106629011061738⟩,⟨393966,2338605410180326,263400497997995385⟩]
theorem gate : doorsSemantic d0 993 1018 48742 2979 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨454453879239384927841,345372129713577241,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 993 1018 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1018 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[17014],[41312,40294],[57988,57478,49847]],[(0,393966),(393966,18324),(412290,29425),(441715,18324),(460039,29425),(489464,18324),(507788,8338),(516126,21087),(537213,18324),(555537,8338),(563875,21087),(584962,18324),(603286,8338),(611624,21087),(632711,18324),(651035,8338),(659373,21087),(680460,18324),(698784,8338),(707122,21087),(728209,18324),(746533,8338),(754871,21087),(775958,18324),(794282,8338),(802620,21087),(823707,18324),(842031,8338),(850369,21087),(871456,18324),(889780,8338),(898118,21087),(919205,18324),(937529,8338),(945867,21087),(966954,18324),(985278,8338),(993616,21087),(1014703,18324),(1033027,8338),(1041365,21087),(1062452,18324),(1080776,8338),(1089114,21087),(1110201,18324),(1128525,8338),(1136863,21087),(1157950,18324),(1176274,8338),(1184612,21087),(1205699,18324),(1224023,8338),(1232361,21087),(1253448,18324),(1271772,8338),(1280110,21087),(1301197,18324),(1319521,8338),(1327859,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 993 1018 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 993 1018 48742 2979 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan993to1018
