import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan655to680
theorem fp : FracPrice 655 48404 1965 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,144100,588950,588950⟩
def g1 : Grid := ⟨5070,1668,3726,⟨2954142325,17360235952900,6406988328190,236199964470078336⟩,37915093268532⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 233386103913202008
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,5440,1909702,1952909⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 655 680 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 5070 1668 1217 144100 39291838564374698400 := approveClipFast 5070 1668 1217 144100 0 2242 3731 39291838564374698400 (by decide +kernel)
theorem e1 : Band.Earn 5070 1668 1217 5440 905826632413014720 := approveClipFast 5070 1668 1217 5440 0 2039 3731 905826632413014720 (by decide +kernel)
theorem e2 : Band.Earn 5070 1668 834 144100 50810251173695655480 := approveClipFast 5070 1668 834 144100 133 1093 4114 50810251173695655480 (by decide +kernel)
theorem e3 : Band.Earn 5070 1668 834 5440 1294727132303579160 := approveClipFast 5070 1668 834 5440 133 1093 4114 1294727132303579160 (by decide +kernel)
def r0 : Suite := ⟨⟨5070,1668,144100,5440,25,1151,550,890,1217,834,1668,5⟩,1133,1151,895,10,9,0,3053,303800,6517638,264588,5654600,229553,9318,⟨2713,6,845,80,34,61,12,122,26,3003600770061,581,178⟩,⟨66815,6,845,150,779,312,32,855,108,54,1752,406⟩,5070,1668,2284,206⟩
theorem ts0 : SoundFracSemi r0 680 48404 1965 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 655 680 48404 1965 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 655 680 g1 g1 g1loss 39291838564374698400 905826632413014720 50810251173695655480 1294727132303579160 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨535,176⟩) 655 680 48404 1965 532440) 15 148364376672167886 := ⟨r0,261,601,t0,by decide +kernel⟩
def r1 : Suite := ⟨⟨5070,1668,144100,5440,25,1151,545,890,1217,834,1668,5⟩,1133,1151,895,10,9,0,3097,308255,6573533,266857,5701641,231462,9396,⟨2690,6,845,80,34,60,12,121,26,3003600770060,580,178⟩,⟨66247,6,845,150,754,312,32,855,108,54,1752,406⟩,5070,1668,2275,205⟩
theorem ts1 : SoundFracSemi r1 680 48404 1965 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 655 680 48404 1965 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 655 680 g1 g1 g1loss 39291838564374698400 905826632413014720 50810251173695655480 1294727132303579160 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨535,176⟩) 655 680 48404 1965 532440) 14 147129503718249430 := ⟨r1,261,606,t1,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨535,176⟩) 680 193139816746037064 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨535,176⟩) 655 680 48404 1965 532440) := schedule (strip auxSeed0 empty ⟨535,176⟩) 680 193139816746037064 2943170103765792 [⟨15,6257659,148364376672167886⟩,⟨14,100000000,147129503718249430⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨535,176⟩) 655 680 48404 1965 532440) (by decide +kernel) ⟨leaf0_0_0,leaf0_0_1,trivial⟩
def g2 : Grid := ⟨4535,1492,3333,⟨2114854110,11116648973898,4102654606476,135301007115457704⟩,24282781454364⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 133688493957727920
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e4 : Band.Earn 4535 1492 1106 144100 24734551092707302056 := approveClipFast 4535 1492 1106 144100 0 2057 3320 24734551092707302056 (by decide +kernel)
theorem e5 : Band.Earn 4535 1492 1106 5440 595051173870093576 := approveClipFast 4535 1492 1106 5440 0 2057 3320 595051173870093576 (by decide +kernel)
theorem e6 : Band.Earn 4535 1492 746 144100 32581106226427891608 := approveClipFast 4535 1492 746 144100 119 977 3680 32581106226427891608 (by decide +kernel)
theorem e7 : Band.Earn 4535 1492 746 5440 872897612039193528 := approveClipFast 4535 1492 746 5440 119 977 3680 872897612039193528 (by decide +kernel)
def r2 : Suite := ⟨⟨4535,1492,144100,5440,25,1045,517,784,1106,746,1492,5⟩,1027,1045,790,10,9,0,2488,210358,5168167,209805,4510309,183099,7433,⟨2449,6,756,71,35,63,11,117,25,3003600690063,528,161⟩,⟨60303,6,756,142,760,312,32,855,108,54,1704,390⟩,4535,1492,2295,205⟩
theorem ts2 : SoundFracSemi r2 680 48404 1965 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 655 680 48404 1965 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 655 680 g2 g2 g2loss 24734551092707302056 595051173870093576 32581106226427891608 872897612039193528 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨535,176⟩ ⟨1070,352⟩) 655 680 48404 1965 532440) 18 133668667465639934 := ⟨r2,261,528,t2,by decide +kernel⟩
def r3 : Suite := ⟨⟨4535,1492,144100,5440,25,1045,494,784,1106,746,1492,5⟩,1027,1045,789,10,9,0,2301,228412,5401228,219267,4706770,191075,7756,⟨2343,6,756,71,34,61,11,114,24,3003500690061,525,160⟩,⟨57701,6,756,139,738,312,32,855,108,54,1686,384⟩,4535,1492,2245,201⟩
theorem ts3 : SoundFracSemi r3 680 48404 1965 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 655 680 48404 1965 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 655 680 g2 g2 g2loss 24734551092707302056 595051173870093576 32581106226427891608 872897612039193528 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨535,176⟩ ⟨1070,352⟩) 655 680 48404 1965 532440) 17 128014768736676918 := ⟨r3,261,551,t3,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨535,176⟩ ⟨1070,352⟩) 680 193139816746037064 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨535,176⟩ ⟨1070,352⟩) 655 680 48404 1965 532440) := schedule (strip auxSeed0 ⟨535,176⟩ ⟨1070,352⟩) 680 193139816746037064 9101740207267202 [⟨18,5267775,133668667465639934⟩,⟨17,100000000,128014768736676918⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨535,176⟩ ⟨1070,352⟩) 655 680 48404 1965 532440) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
theorem e8 : Band.Earn 4000 1316 990 144100 14729399384485849272 := approveClipFast 4000 1316 990 144100 0 1858 2914 14729399384485849272 (by decide +kernel)
theorem e9 : Band.Earn 4000 1316 990 5440 376446680470856952 := approveClipFast 4000 1316 990 5440 0 1858 2914 376446680470856952 (by decide +kernel)
theorem e10 : Band.Earn 4000 1316 658 144100 19754853414874923168 := approveClipFast 4000 1316 658 144100 105 862 3246 19754853414874923168 (by decide +kernel)
theorem e11 : Band.Earn 4000 1316 658 5440 555066900863453088 := approveClipFast 4000 1316 658 5440 105 862 3246 555066900863453088 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1316,144100,5440,25,935,506,721,990,658,1316,5⟩,917,935,727,8,7,0,1853,155936,3001602,121852,2688841,109155,4431,⟨2893,6,667,77,38,65,12,125,27,3004300690065,539,167⟩,⟨71249,6,667,154,849,312,32,855,108,54,1776,414⟩,4765,1478,2656,234⟩
theorem ts4 : SoundFracSemi r4 680 48404 1965 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 655 680 48404 1965 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 655 680 g0 g0 g0loss 14729399384485849272 376446680470856952 19754853414874923168 555066900863453088 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1070,352⟩ (finish auxSeed0)) 655 680 48404 1965 532440) 22 171217225391950716 := ⟨r4,214,429,t4,by decide +kernel⟩
def r5 : Suite := ⟨⟨4000,1316,144100,5440,25,935,442,674,990,658,1316,5⟩,917,935,680,10,9,0,1867,157259,4297957,174479,3768058,152967,6209,⟨2020,6,667,63,33,53,11,106,23,3003300620053,475,145⟩,⟨49759,6,667,129,687,312,32,855,108,54,1626,364⟩,4000,1316,2219,197⟩
theorem ts5 : SoundFracSemi r5 680 48404 1965 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 655 680 48404 1965 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 655 680 g0 g0 g0loss 14729399384485849272 376446680470856952 19754853414874923168 555066900863453088 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1070,352⟩ (finish auxSeed0)) 655 680 48404 1965 532440) 18 110384030820535002 := ⟨r5,261,522,t5,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨1070,352⟩ (finish auxSeed0)) 680 193139816746037064 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1070,352⟩ (finish auxSeed0)) 655 680 48404 1965 532440) := schedule (strip auxSeed0 ⟨1070,352⟩ (finish auxSeed0)) 680 193139816746037064 75667744132954384 [⟨22,17540168,171217225391950716⟩,⟨18,100000000,110384030820535002⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1070,352⟩ (finish auxSeed0)) 655 680 48404 1965 532440) (by decide +kernel) ⟨leaf0_2_0,leaf0_2_1,trivial⟩
theorem f0 : windowSemantic d0 655 680 48404 1965 532440 193139816746037064 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨535,176⟩ sched0_0 (WindowCoverSemantic.more ⟨535,176⟩ ⟨1070,352⟩ sched0_1 (WindowCoverSemantic.last ⟨1070,352⟩ sched0_2))⟩
def g3 : Grid := ⟨4850,1596,3565,⟨2587439253,14545931034544,5369357597282,189314306530394976⟩,31781035895736⟩
theorem g3ok : Ready g3 := Ready.ok _ (by decide +kernel)
def g3loss : ℤ := 187057630475398368
theorem g3lossok : GoodLoss g3 g3loss := checkLossFull_ok _ _ g3ok (by decide +kernel)
def auxSeed1 : Seed := ⟨g3,5110,1810026,1850829⟩
theorem auxSeed1s : SafePlus auxSeed1 g3loss 655 680 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e12 : Band.Earn 4850 1596 1159 144100 33115696885423564056 := approveClipFast 4850 1596 1159 144100 0 2128 3574 33115696885423564056 (by decide +kernel)
theorem e13 : Band.Earn 4850 1596 1159 5110 713841217802043408 := approveClipFast 4850 1596 1159 5110 0 1857 3574 713841217802043408 (by decide +kernel)
theorem e14 : Band.Earn 4850 1596 798 144100 42591241483316972568 := approveClipFast 4850 1596 798 144100 128 1045 3935 42591241483316972568 (by decide +kernel)
theorem e15 : Band.Earn 4850 1596 798 5110 1009517870012957928 := approveClipFast 4850 1596 798 5110 128 1045 3935 1009517870012957928 (by decide +kernel)
def r6 : Suite := ⟨⟨4850,1596,144100,5110,25,1096,522,910,1159,798,1596,5⟩,1078,1096,914,7,6,0,2952,354343,4091681,166105,3667136,148870,6043,⟨3784,6,809,104,37,74,13,144,31,3004100930074,699,221⟩,⟨93206,6,809,183,792,321,33,889,114,56,1984,478⟩,6645,2102,2674,237⟩
theorem ts6 : SoundFracSemi r6 680 48404 1965 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 655 680 48404 1965 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 655 680 g3 g3 g3loss 33115696885423564056 713841217802043408 42591241483316972568 1009517870012957928 g3ok g3ok g3lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨850,280⟩) 655 680 48404 1965 379440) 14 234651525716715349 := ⟨r6,186,574,t6,by decide +kernel⟩
def r7 : Suite := ⟨⟨4850,1596,144100,5110,25,1096,519,910,1159,798,1596,5⟩,1078,1096,914,7,6,0,2975,357076,4113757,167001,3686301,149648,6075,⟨3764,6,809,104,37,73,13,144,31,3004100930073,699,221⟩,⟨92706,6,809,182,798,319,33,887,113,56,1976,475⟩,6644,2102,2667,237⟩
theorem ts7 : SoundFracSemi r7 680 48404 1965 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 655 680 48404 1965 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 655 680 g3 g3 g3loss 33115696885423564056 713841217802043408 42591241483316972568 1009517870012957928 g3ok g3ok g3lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨850,280⟩) 655 680 48404 1965 379440) 13 233413660736822109 := ⟨r7,186,577,t7,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨850,280⟩) 680 253051437320285427 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨850,280⟩) 655 680 48404 1965 379440) := schedule (strip auxSeed1 empty ⟨850,280⟩) 680 253051437320285427 9471943034491308 [⟨14,6675925,234651525716715349⟩,⟨13,100000000,233413660736822109⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨850,280⟩) 655 680 48404 1965 379440) (by decide +kernel) ⟨leaf1_0_0,leaf1_0_1,trivial⟩
theorem e16 : Band.Earn 4000 1316 981 144100 14900314830323717592 := approveClipFast 4000 1316 981 144100 0 1831 2923 14900314830323717592 (by decide +kernel)
theorem e17 : Band.Earn 4000 1316 981 5110 347515489483593912 := approveClipFast 4000 1316 981 5110 0 1831 2923 347515489483593912 (by decide +kernel)
theorem e18 : Band.Earn 4000 1316 658 5110 509372904399990048 := approveClipFast 4000 1316 658 5110 105 862 3246 509372904399990048 (by decide +kernel)
def r8 : Suite := ⟨⟨4000,1316,144100,5110,25,927,548,741,981,658,1316,5⟩,909,927,748,7,6,0,1972,143933,2240458,90953,2048226,83149,3375,⟨3876,6,667,87,46,75,13,145,31,3005200780075,610,191⟩,⟨95454,6,667,179,949,311,34,901,115,56,1972,471⟩,5680,1780,2980,261⟩
theorem ts8 : SoundFracSemi r8 680 48404 1965 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 655 680 48404 1965 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 655 680 g0 g0 g0loss 14900314830323717592 347515489483593912 19754853414874923168 509372904399990048 g0ok g0ok g0lossok fp e16 e17 e10 e18 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ (finish auxSeed1)) 655 680 48404 1965 379440) 22 242805644606550264 := ⟨r8,186,379,t8,by decide +kernel⟩
def r9 : Suite := ⟨⟨4000,1316,144100,5110,25,927,438,741,981,658,1316,5⟩,909,927,745,7,6,0,1884,225545,2922800,118653,2642402,107270,4354,⟨2971,6,667,86,35,66,12,128,27,3003900770066,587,185⟩,⟨73170,6,667,159,758,312,32,855,108,54,1806,424⟩,5355,1688,2609,229⟩
theorem ts9 : SoundFracSemi r9 680 48404 1965 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 655 680 48404 1965 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 655 680 g0 g0 g0loss 14900314830323717592 347515489483593912 19754853414874923168 509372904399990048 g0ok g0ok g0lossok fp e16 e17 e10 e18 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ (finish auxSeed1)) 655 680 48404 1965 379440) 17 179746753259508998 := ⟨r9,186,489,t9,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨850,280⟩ (finish auxSeed1)) 680 253051437320285427 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ (finish auxSeed1)) 655 680 48404 1965 379440) := schedule (strip auxSeed1 ⟨850,280⟩ (finish auxSeed1)) 680 253051437320285427 66267098172585934 [⟨22,22018607,242805644606550264⟩,⟨17,100000000,179746753259508998⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ (finish auxSeed1)) 655 680 48404 1965 379440) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
theorem f1 : windowSemantic d0 655 680 48404 1965 379440 253051437320285427 := ⟨auxSeed1,g3loss,g3ok,g3lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨850,280⟩ sched1_0 (WindowCoverSemantic.last ⟨850,280⟩ sched1_1)⟩
def stops : List Stop := [⟨532440,72599286662138647,193139816746037064⟩,⟨379440,12687666087890284,253051437320285427⟩]
theorem gate : doorsSemantic d0 655 680 48404 1965 stops := ⟨f0,f1,trivial⟩
def ticket : Ticket := ⟨452131197409435920769,343607173915743649,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 655 680 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 680 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[30137],[54100,50729]],[(0,379440),(379440,47749),(427189,47749),(474938,47749),(522687,9753),(532440,37996),(570436,9753),(580189,37996),(618185,9753),(627938,37996),(665934,9753),(675687,37996),(713683,9753),(723436,37996),(761432,9753),(771185,37996),(809181,9753),(818934,37996),(856930,9753),(866683,37996),(904679,9753),(914432,37996),(952428,9753),(962181,37996),(1000177,9753),(1009930,37996),(1047926,9753),(1057679,37996),(1095675,9753),(1105428,37996),(1143424,9753),(1153177,37996),(1191173,9753),(1200926,37996),(1238922,9753),(1248675,37996),(1286671,9753),(1296424,37996),(1334420,9753),(1344173,37996),(1382169,9753),(1391922,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 655 680 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 655 680 48404 1965 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan655to680
