import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan603to628
theorem fp : FracPrice 603 48352 1809 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,132660,588919,588919⟩
def g1 : Grid := ⟨5090,1674,3741,⟨2987345976,17623808610870,6502379646960,240755107653259248⟩,38502269628300⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 237889252703208984
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,5370,1814508,1857363⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 603 628 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 5090 1674 1252 132660 35602196676259173624 := approveClipFast 5090 1674 1252 132660 0 2341 3716 35602196676259173624 (by decide +kernel)
theorem e1 : Band.Earn 5090 1674 1252 5370 874120673895516000 := approveClipFast 5090 1674 1252 5370 0 1955 3716 874120673895516000 (by decide +kernel)
theorem e2 : Band.Earn 5090 1674 837 132660 47442118966815787776 := approveClipFast 5090 1674 837 132660 134 1096 4131 47442118966815787776 (by decide +kernel)
theorem e3 : Band.Earn 5090 1674 837 5370 1286730802261253376 := approveClipFast 5090 1674 837 5370 134 1096 4131 1286730802261253376 (by decide +kernel)
def r0 : Suite := ⟨⟨5090,1674,132660,5370,27,1183,559,881,1252,837,1674,5⟩,1163,1183,887,11,10,0,2850,284857,7413379,277357,6552942,245166,9172,⟨2412,6,849,73,34,62,11,116,25,62,551,169⟩,⟨64456,6,849,147,778,312,32,855,108,54,1734,400⟩,5090,1674,2225,198⟩
theorem ts0 : SoundFracSemi r0 628 48352 1809 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 603 628 48352 1809 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 603 628 g1 g1 g1loss 35602196676259173624 874120673895516000 47442118966815787776 1286730802261253376 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨545,178⟩) 603 628 48352 1809 568968) 14 128079487979981822 := ⟨r0,302,624,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨545,178⟩) 628 191732156852114597 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨545,178⟩) 603 628 48352 1809 568968) := schedule (strip auxSeed0 empty ⟨545,178⟩) 628 191732156852114597 3664599076612843 [⟨14,100000000,128079487979981822⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨545,178⟩) 603 628 48352 1809 568968) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
def g2 : Grid := ⟨4545,1496,3341,⟨2130681798,11225245163314,4144383493712,136905247640474376⟩,24527663640900⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 135272122263702456
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e4 : Band.Earn 4545 1496 1136 132660 22258515291764023656 := approveClipFast 4545 1496 1136 132660 0 2144 3300 22258515291764023656 (by decide +kernel)
theorem e5 : Band.Earn 4545 1496 1136 5370 563503072539938616 := approveClipFast 4545 1496 1136 5370 0 2144 3300 563503072539938616 (by decide +kernel)
theorem e6 : Band.Earn 4545 1496 748 132660 30248084184808065912 := approveClipFast 4545 1496 748 132660 120 980 3688 30248084184808065912 (by decide +kernel)
theorem e7 : Band.Earn 4545 1496 748 5370 864157651486719912 := approveClipFast 4545 1496 748 5370 120 980 3688 864157651486719912 (by decide +kernel)
def r1 : Suite := ⟨⟨4545,1496,132660,5370,27,1073,507,786,1136,748,1496,4⟩,1053,1073,792,10,9,0,2212,220337,5745039,214939,5124958,191740,7173,⟨2219,6,758,71,32,58,11,113,24,3003300680058,518,158⟩,⟨59304,6,758,141,745,312,32,855,108,54,1698,388⟩,4545,1496,2258,200⟩
theorem ts1 : SoundFracSemi r1 628 48352 1809 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 603 628 48352 1809 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 603 628 g2 g2 g2loss 22258515291764023656 563503072539938616 30248084184808065912 864157651486719912 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨545,178⟩ ⟨1090,358⟩) 603 628 48352 1809 568968) 16 117175527200701608 := ⟨r1,287,574,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨4545,1496,132660,5370,27,1073,507,771,1136,748,1496,4⟩,1053,1073,778,11,10,0,2361,204559,6067674,227010,5391191,201701,7546,⟨2101,6,758,66,32,55,11,108,23,55,501,153⟩,⟨56151,6,758,137,734,312,32,855,108,54,1674,380⟩,4545,1496,2197,195⟩
theorem ts2 : SoundFracSemi r2 628 48352 1809 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 603 628 48352 1809 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 603 628 g2 g2 g2loss 22258515291764023656 563503072539938616 30248084184808065912 864157651486719912 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨545,178⟩ ⟨1090,358⟩) 603 628 48352 1809 568968) 14 111525615865148127 := ⟨r2,302,604,t2,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨545,178⟩ ⟨1090,358⟩) 628 191732156852114597 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨545,178⟩ ⟨1090,358⟩) 603 628 48352 1809 568968) := schedule (strip auxSeed0 ⟨545,178⟩ ⟨1090,358⟩) 628 191732156852114597 13373499262094088 [⟨16,11813220,117175527200701608⟩,⟨14,100000000,111525615865148127⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨545,178⟩ ⟨1090,358⟩) 603 628 48352 1809 568968) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
theorem e8 : Band.Earn 4000 1316 1014 132660 13116155170190668344 := approveClipFast 4000 1316 1014 132660 0 1930 2890 13116155170190668344 (by decide +kernel)
theorem e9 : Band.Earn 4000 1316 1014 5370 354322236095371224 := approveClipFast 4000 1316 1014 5370 0 1930 2890 354322236095371224 (by decide +kernel)
theorem e10 : Band.Earn 4000 1316 658 132660 18170794870808204448 := approveClipFast 4000 1316 658 132660 105 862 3246 18170794870808204448 (by decide +kernel)
theorem e11 : Band.Earn 4000 1316 658 5370 545374234946960928 := approveClipFast 4000 1316 658 5370 105 862 3246 545374234946960928 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1316,132660,5370,27,958,517,738,1014,658,1316,4⟩,938,958,744,8,7,0,1655,164041,2956203,110600,2733185,102257,3825,⟨2937,6,667,77,39,65,12,127,27,3004300700065,544,167⟩,⟨78498,6,667,162,873,312,32,855,108,54,1824,430⟩,4968,1526,2770,240⟩
theorem ts3 : SoundFracSemi r3 628 48352 1809 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 603 628 48352 1809 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 603 628 g0 g0 g0loss 13116155170190668344 354322236095371224 18170794870808204448 545374234946960928 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1090,358⟩ (finish auxSeed0)) 603 628 48352 1809 568968) 21 171090788250376635 := ⟨r3,220,441,t3,by decide +kernel⟩
def r4 : Suite := ⟨⟨4000,1316,132660,5370,27,958,453,656,1014,658,1316,4⟩,938,958,664,10,10,0,1765,134014,4801179,179627,4294647,160676,6011,⟨1809,6,667,63,29,59,10,104,22,2003000610059,467,142⟩,⟨48333,6,667,127,683,312,32,855,108,54,1614,360⟩,4000,1316,2173,191⟩
theorem ts4 : SoundFracSemi r4 628 48352 1809 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 603 628 48352 1809 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 603 628 g0 g0 g0loss 13116155170190668344 354322236095371224 18170794870808204448 545374234946960928 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1090,358⟩ (finish auxSeed0)) 603 628 48352 1809 568968) 14 96154418084943127 := ⟨r4,302,604,t4,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨1090,358⟩ (finish auxSeed0)) 628 191732156852114597 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1090,358⟩ (finish auxSeed0)) 603 628 48352 1809 568968) := schedule (strip auxSeed0 ⟨1090,358⟩ (finish auxSeed0)) 628 191732156852114597 87365834910028445 [⟨21,32616055,171090788250376635⟩,⟨14,100000000,96154418084943127⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1090,358⟩ (finish auxSeed0)) 603 628 48352 1809 568968) (by decide +kernel) ⟨leaf0_2_0,leaf0_2_1,trivial⟩
theorem f0 : windowSemantic d0 603 628 48352 1809 568968 191732156852114597 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨545,178⟩ sched0_0 (WindowCoverSemantic.more ⟨545,178⟩ ⟨1090,358⟩ sched0_1 (WindowCoverSemantic.last ⟨1090,358⟩ sched0_2))⟩
def auxSeed1 : Seed := ⟨g1,5370,1814508,1857363⟩
theorem auxSeed1s : SafePlus auxSeed1 g1loss 603 628 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r5 : Suite := ⟨⟨5090,1674,132660,5370,27,1183,559,963,1252,837,1674,5⟩,1163,1183,967,8,7,0,2761,390380,5258480,196736,4775610,178670,6684,⟨3400,6,849,97,35,67,13,136,29,3004000870067,655,207⟩,⟨90869,6,849,177,851,313,33,877,112,56,1936,464⟩,6185,1956,2642,233⟩
theorem ts5 : SoundFracSemi r5 628 48352 1809 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 603 628 48352 1809 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 603 628 g1 g1 g1loss 35602196676259173624 874120673895516000 47442118966815787776 1286730802261253376 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨545,178⟩) 603 628 48352 1809 414480) 14 199344244129713868 := ⟨r5,220,624,t5,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨545,178⟩) 628 230107733650461500 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨545,178⟩) 603 628 48352 1809 414480) := schedule (strip auxSeed1 empty ⟨545,178⟩) 628 230107733650461500 3664599076612843 [⟨14,100000000,199344244129713868⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨545,178⟩) 603 628 48352 1809 414480) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def r6 : Suite := ⟨⟨4545,1496,132660,5370,27,1073,525,853,1136,748,1496,4⟩,1053,1073,858,8,7,0,2399,280937,4162056,155715,3804010,142319,5324,⟨3063,6,758,87,36,68,12,130,28,3004000780068,595,187⟩,⟨81859,6,758,167,833,312,32,855,108,54,1854,440⟩,5504,1730,2653,232⟩
theorem ts6 : SoundFracSemi r6 628 48352 1809 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 603 628 48352 1809 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 603 628 g2 g2 g2loss 22258515291764023656 563503072539938616 30248084184808065912 864157651486719912 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨545,178⟩ ⟨1090,358⟩) 603 628 48352 1809 414480) 17 177899265374829088 := ⟨r6,220,548,t6,by decide +kernel⟩
def r7 : Suite := ⟨⟨4545,1496,132660,5370,27,1073,507,853,1136,748,1496,4⟩,1053,1073,858,8,7,0,2529,296308,4303940,161023,3928956,146994,5499,⟨2962,6,758,87,34,66,12,128,27,3003900780066,593,187⟩,⟨79161,6,758,164,826,312,32,855,108,54,1836,434⟩,5476,1728,2609,228⟩
theorem ts7 : SoundFracSemi r7 628 48352 1809 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 603 628 48352 1809 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 603 628 g2 g2 g2loss 22258515291764023656 563503072539938616 30248084184808065912 864157651486719912 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨545,178⟩ ⟨1090,358⟩) 603 628 48352 1809 414480) 16 171829959579243092 := ⟨r7,220,566,t7,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨545,178⟩ ⟨1090,358⟩) 628 230107733650461500 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨545,178⟩ ⟨1090,358⟩) 603 628 48352 1809 414480) := schedule (strip auxSeed1 ⟨545,178⟩ ⟨1090,358⟩) 628 230107733650461500 11266118291266847 [⟨17,5560970,177899265374829088⟩,⟨16,100000000,171829959579243092⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨545,178⟩ ⟨1090,358⟩) 603 628 48352 1809 414480) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
def r8 : Suite := ⟨⟨4000,1316,132660,5370,27,958,543,751,1014,658,1316,4⟩,938,958,758,7,6,0,1825,157152,2593444,97028,2420134,90544,3387,⟨3348,6,667,87,39,74,12,135,29,3004400780071,600,189⟩,⟨89478,6,667,173,932,308,33,872,111,55,1907,455⟩,5681,1790,2958,255⟩
theorem ts8 : SoundFracSemi r8 628 48352 1809 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 603 628 48352 1809 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 603 628 g0 g0 g0loss 13116155170190668344 354322236095371224 18170794870808204448 545374234946960928 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1090,358⟩ (finish auxSeed1)) 603 628 48352 1809 414480) 22 216859025519869751 := ⟨r8,207,415,t8,by decide +kernel⟩
def r9 : Suite := ⟨⟨4000,1316,132660,5370,27,958,453,738,1014,658,1316,4⟩,938,958,743,8,7,0,1810,211332,3405587,127413,3129824,117096,4380,⟨2550,6,667,77,34,66,11,118,26,3003700700065,535,165⟩,⟨68139,6,667,151,807,312,32,855,108,54,1758,408⟩,4841,1494,2581,224⟩
theorem ts9 : SoundFracSemi r9 628 48352 1809 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 603 628 48352 1809 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 603 628 g0 g0 g0loss 13116155170190668344 354322236095371224 18170794870808204448 545374234946960928 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1090,358⟩ (finish auxSeed1)) 603 628 48352 1809 414480) 18 146540327708160911 := ⟨r9,220,505,t9,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨1090,358⟩ (finish auxSeed1)) 628 230107733650461500 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1090,358⟩ (finish auxSeed1)) 603 628 48352 1809 414480) := schedule (strip auxSeed1 ⟨1090,358⟩ (finish auxSeed1)) 628 230107733650461500 76458569090324886 [⟨22,17540168,216859025519869751⟩,⟨18,100000000,146540327708160911⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1090,358⟩ (finish auxSeed1)) 603 628 48352 1809 414480) (by decide +kernel) ⟨leaf1_2_0,leaf1_2_1,trivial⟩
theorem f1 : windowSemantic d0 603 628 48352 1809 414480 230107733650461500 := ⟨auxSeed1,g1loss,g1ok,g1lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨545,178⟩ sched1_0 (WindowCoverSemantic.more ⟨545,178⟩ ⟨1090,358⟩ sched1_1 (WindowCoverSemantic.last ⟨1090,358⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g1,5370,1814508,1857363⟩
theorem auxSeed2s : SafePlus auxSeed2 g1loss 603 628 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r10 : Suite := ⟨⟨5090,1674,132660,5370,27,1183,559,981,1252,837,1674,5⟩,1163,1183,985,7,6,0,2936,415344,4787705,179123,4385056,164058,6137,⟨3734,6,849,109,34,73,13,144,31,3003900980073,729,231⟩,⟨99804,6,849,190,810,325,34,919,118,57,2056,496⟩,7179,2276,2769,243⟩
theorem ts10 : SoundFracSemi r10 628 48352 1809 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t10 : PreparedSemantic r10 603 628 48352 1809 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r10 603 628 g1 g1 g1loss 35602196676259173624 874120673895516000 47442118966815787776 1286730802261253376 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts10.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨545,178⟩) 603 628 48352 1809 380568) 14 244057455564228614 := ⟨r10,202,624,t10,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨545,178⟩) 628 259690612135688970 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨545,178⟩) 603 628 48352 1809 380568) := schedule (strip auxSeed2 empty ⟨545,178⟩) 628 259690612135688970 3664599076612843 [⟨14,100000000,244057455564228614⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨545,178⟩) 603 628 48352 1809 380568) (by decide +kernel) ⟨leaf2_0_0,trivial⟩
def r11 : Suite := ⟨⟨4545,1496,132660,5370,27,1073,525,871,1136,748,1496,4⟩,1053,1073,875,7,6,0,2143,302553,3789440,141774,3492915,130680,4889,⟨3364,6,758,98,35,66,13,135,29,3003900880066,660,209⟩,⟨89909,6,758,177,826,310,33,874,111,55,1933,463⟩,6341,2008,2781,242⟩
theorem ts11 : SoundFracSemi r11 628 48352 1809 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t11 : PreparedSemantic r11 603 628 48352 1809 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r11 603 628 g2 g2 g2loss 22258515291764023656 563503072539938616 30248084184808065912 864157651486719912 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts11.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨545,178⟩ ⟨1090,358⟩) 603 628 48352 1809 380568) 17 216875642198570676 := ⟨r11,202,548,t11,by decide +kernel⟩
def r12 : Suite := ⟨⟨4545,1496,132660,5370,27,1073,507,871,1136,748,1496,4⟩,1053,1073,875,7,6,0,2253,318248,3918622,146607,3607642,134973,5049,⟨3253,6,758,97,34,72,12,133,29,3003800870071,652,207⟩,⟨86945,6,758,175,794,300,33,860,109,55,1907,457⟩,6237,1980,2734,239⟩
theorem ts12 : SoundFracSemi r12 628 48352 1809 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t12 : PreparedSemantic r12 603 628 48352 1809 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r12 603 628 g2 g2 g2loss 22258515291764023656 563503072539938616 30248084184808065912 864157651486719912 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts12.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨545,178⟩ ⟨1090,358⟩) 603 628 48352 1809 380568) 16 207457473473760381 := ⟨r12,202,566,t12,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨545,178⟩ ⟨1090,358⟩) 628 259690612135688970 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨545,178⟩ ⟨1090,358⟩) 603 628 48352 1809 380568) := schedule (strip auxSeed2 ⟨545,178⟩ ⟨1090,358⟩) 628 259690612135688970 11266118291266847 [⟨17,5560970,216875642198570676⟩,⟨16,100000000,207457473473760381⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨545,178⟩ ⟨1090,358⟩) 603 628 48352 1809 380568) (by decide +kernel) ⟨leaf2_1_0,leaf2_1_1,trivial⟩
def r13 : Suite := ⟨⟨4000,1316,132660,5370,27,958,543,756,1014,658,1316,4⟩,938,958,763,7,6,0,1880,161981,2525326,94480,2361705,88358,3305,⟨3438,6,667,87,40,67,13,138,29,3004500780067,603,189⟩,⟨91891,6,667,175,963,316,33,884,112,56,1931,460⟩,5725,1796,2997,259⟩
theorem ts13 : SoundFracSemi r13 628 48352 1809 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t13 : PreparedSemantic r13 603 628 48352 1809 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r13 603 628 g0 g0 g0loss 13116155170190668344 354322236095371224 18170794870808204448 545374234946960928 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts13.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1090,358⟩ (finish auxSeed2)) 603 628 48352 1809 380568) 22 223071847004653785 := ⟨r13,202,415,t13,by decide +kernel⟩
def r14 : Suite := ⟨⟨4000,1316,132660,5370,27,958,453,756,1014,658,1316,4⟩,938,958,761,7,6,0,1968,230104,3100695,116006,2873864,107520,4022,⟨2800,6,667,86,33,63,12,126,26,3003700770063,585,183⟩,⟨74840,6,667,161,763,312,32,855,108,54,1818,428⟩,5461,1710,2705,234⟩
theorem ts14 : SoundFracSemi r14 628 48352 1809 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t14 : PreparedSemantic r14 603 628 48352 1809 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r14 603 628 g0 g0 g0loss 13116155170190668344 354322236095371224 18170794870808204448 545374234946960928 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts14.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1090,358⟩ (finish auxSeed2)) 603 628 48352 1809 380568) 18 176123206193388381 := ⟨r14,202,505,t14,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨1090,358⟩ (finish auxSeed2)) 628 259690612135688970 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1090,358⟩ (finish auxSeed2)) 603 628 48352 1809 380568) := schedule (strip auxSeed2 ⟨1090,358⟩ (finish auxSeed2)) 628 259690612135688970 76458569090324886 [⟨22,17540168,223071847004653785⟩,⟨18,100000000,176123206193388381⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1090,358⟩ (finish auxSeed2)) 603 628 48352 1809 380568) (by decide +kernel) ⟨leaf2_2_0,leaf2_2_1,trivial⟩
theorem f2 : windowSemantic d0 603 628 48352 1809 380568 259690612135688970 := ⟨auxSeed2,g1loss,g1ok,g1lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨545,178⟩ sched2_0 (WindowCoverSemantic.more ⟨545,178⟩ ⟨1090,358⟩ sched2_1 (WindowCoverSemantic.last ⟨1090,358⟩ sched2_2))⟩
def stops : List Stop := [⟨568968,74006946556061114,191732156852114597⟩,⟨414480,35631369757714211,230107733650461500⟩,⟨380568,6048491272486741,259690612135688970⟩]
theorem gate : doorsSemantic d0 603 628 48352 1809 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨451774389943644667201,343336043622589201,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 603 628 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 628 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[23494],[42632,40054],[54464,52931,43706]],[(0,380568),(380568,33912),(414480,13837),(428317,33912),(462229,13837),(476066,33912),(509978,13837),(523815,33912),(557727,11241),(568968,2596),(571564,33912),(605476,11241),(616717,2596),(619313,33912),(653225,11241),(664466,2596),(667062,33912),(700974,11241),(712215,2596),(714811,33912),(748723,11241),(759964,2596),(762560,33912),(796472,11241),(807713,2596),(810309,33912),(844221,11241),(855462,2596),(858058,33912),(891970,11241),(903211,2596),(905807,33912),(939719,11241),(950960,2596),(953556,33912),(987468,11241),(998709,2596),(1001305,33912),(1035217,11241),(1046458,2596),(1049054,33912),(1082966,11241),(1094207,2596),(1096803,33912),(1130715,11241),(1141956,2596),(1144552,33912),(1178464,11241),(1189705,2596),(1192301,33912),(1226213,11241),(1237454,2596),(1240050,33912),(1273962,11241),(1285203,2596),(1287799,33912),(1321711,11241),(1332952,2596),(1335548,33912),(1369460,11241),(1380701,2596),(1383297,33912),(1417209,11241),(1428450,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 603 628 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 603 628 48352 1809 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan603to628
