import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan733to758
theorem fp : FracPrice 733 48482 2199 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,161260,588988,588988⟩
def g1 : Grid := ⟨4830,1590,3550,⟨2557274176,14317755806360,5286747032000,185557389901023072⟩,31272683861448⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 183343784142540696
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,5110,1932928,1973689⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 733 758 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4830 1590 1114 161260 37945975726067870160 := approveClipFast 4830 1590 1114 161260 0 1998 3600 37945975726067870160 (by decide +kernel)
theorem e1 : Band.Earn 4830 1590 1114 5110 734438193790597200 := approveClipFast 4830 1590 1114 5110 0 1871 3600 734438193790597200 (by decide +kernel)
theorem e2 : Band.Earn 4830 1590 795 161260 46967739401190348720 := approveClipFast 4830 1590 795 161260 127 1041 3919 46967739401190348720 (by decide +kernel)
theorem e3 : Band.Earn 4830 1590 795 5110 995537895376860720 := approveClipFast 4830 1590 795 5110 127 1041 3919 995537895376860720 (by decide +kernel)
def r0 : Suite := ⟨⟨4830,1590,161260,5110,23,1056,509,829,1114,795,1590,5⟩,1040,1056,834,10,9,0,3346,266403,5286351,239773,4586785,208043,9436,⟨2895,6,805,76,39,65,12,125,27,3004100720065,554,169⟩,⟨63816,6,805,146,787,312,32,855,108,54,1728,398⟩,4830,1590,2216,200⟩
theorem ts0 : SoundFracSemi r0 758 48482 2199 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 733 758 48482 2199 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 733 758 g1 g1 g1loss 37945975726067870160 734438193790597200 46967739401190348720 995537895376860720 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨830,274⟩) 733 758 48482 2199 516198) 15 148633201225873847 := ⟨r0,227,547,t0,by decide +kernel⟩
def r1 : Suite := ⟨⟨4830,1590,161260,5110,23,1056,501,829,1114,795,1590,5⟩,1040,1056,834,10,9,0,3428,273042,5365989,243385,4653863,211085,9574,⟨2852,6,805,76,38,64,12,128,27,3004100720064,557,169⟩,⟨62869,6,805,145,776,312,32,855,108,54,1722,396⟩,4830,1590,2200,198⟩
theorem ts1 : SoundFracSemi r1 758 48482 2199 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 733 758 48482 2199 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 733 758 g1 g1 g1loss 37945975726067870160 734438193790597200 46967739401190348720 995537895376860720 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨830,274⟩) 733 758 48482 2199 516198) 14 146473212722290264 := ⟨r1,227,555,t1,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨830,274⟩) 758 187830201709217428 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨830,274⟩) 733 758 48482 2199 516198) := schedule (strip auxSeed0 empty ⟨830,274⟩) 758 187830201709217428 7277433278954657 [⟨15,6257659,148633201225873847⟩,⟨14,100000000,146473212722290264⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨830,274⟩) 733 758 48482 2199 516198) (by decide +kernel) ⟨leaf0_0_0,leaf0_0_1,trivial⟩
theorem e4 : Band.Earn 4000 1316 948 161260 17377913471150765160 := approveClipFast 4000 1316 948 161260 0 1732 2956 17377913471150765160 (by decide +kernel)
theorem e5 : Band.Earn 4000 1316 948 5110 366476133774971160 := approveClipFast 4000 1316 948 5110 0 1732 2956 366476133774971160 (by decide +kernel)
theorem e6 : Band.Earn 4000 1316 658 161260 22130941230975001248 := approveClipFast 4000 1316 658 161260 105 862 3246 22130941230975001248 (by decide +kernel)
theorem e7 : Band.Earn 4000 1316 658 5110 509372904399990048 := approveClipFast 4000 1316 658 5110 105 862 3246 509372904399990048 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1316,161260,5110,23,898,505,702,948,658,1316,5⟩,882,898,708,8,7,0,2070,139180,2715640,123173,2419894,109759,4978,⟨3197,6,667,78,42,71,12,133,28,3004700700070,550,171⟩,⟨70485,6,667,154,804,312,32,855,108,54,1776,414⟩,4862,1512,2560,227⟩
theorem ts2 : SoundFracSemi r2 758 48482 2199 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 733 758 48482 2199 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 733 758 g0 g0 g0loss 17377913471150765160 366476133774971160 22130941230975001248 509372904399990048 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨830,274⟩ (finish auxSeed0)) 733 758 48482 2199 516198) 22 181423519840987190 := ⟨r2,196,393,t2,by decide +kernel⟩
def r3 : Suite := ⟨⟨4000,1316,161260,5110,23,898,460,679,948,658,1316,5⟩,882,898,685,9,8,0,2219,149585,3428057,155486,3013350,136676,6199,⟨2533,6,667,70,37,65,11,118,26,3004200620065,490,153⟩,⟨55837,6,667,137,715,312,32,855,108,54,1674,380⟩,4168,1316,2279,203⟩
theorem ts3 : SoundFracSemi r3 758 48482 2199 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 733 758 48482 2199 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 733 758 g0 g0 g0loss 17377913471150765160 366476133774971160 22130941230975001248 509372904399990048 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨830,274⟩ (finish auxSeed0)) 733 758 48482 2199 516198) 20 130833454882732442 := ⟨r3,219,438,t3,by decide +kernel⟩
def r4 : Suite := ⟨⟨4000,1316,161260,5110,23,898,425,671,948,658,1316,5⟩,882,898,676,10,9,0,2094,165967,3858608,175015,3372963,152987,6939,⟨2250,6,667,64,36,59,11,110,24,3003800610059,473,144⟩,⟨49607,6,667,129,678,312,32,855,108,54,1626,364⟩,4000,1316,2148,192⟩
theorem ts4 : SoundFracSemi r4 758 48482 2199 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 733 758 48482 2199 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 733 758 g0 g0 g0loss 17377913471150765160 366476133774971160 22130941230975001248 509372904399990048 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨830,274⟩ (finish auxSeed0)) 733 758 48482 2199 516198) 18 115431914678487303 := ⟨r4,227,473,t4,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨830,274⟩ (finish auxSeed0)) 758 187830201709217428 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨830,274⟩ (finish auxSeed0)) 733 758 48482 2199 516198) := schedule (strip auxSeed0 ⟨830,274⟩ (finish auxSeed0)) 758 187830201709217428 65571418162544861 [⟨22,8715808,181423519840987190⟩,⟨20,17540168,130833454882732442⟩,⟨18,100000000,115431914678487303⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨830,274⟩ (finish auxSeed0)) 733 758 48482 2199 516198) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,leaf0_1_2,trivial⟩
theorem f0 : windowSemantic d0 733 758 48482 2199 516198 187830201709217428 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨830,274⟩ sched0_0 (WindowCoverSemantic.last ⟨830,274⟩ sched0_1)⟩
def auxSeed1 : Seed := ⟨g1,5110,1932928,1973689⟩
theorem auxSeed1s : SafePlus auxSeed1 g1loss 733 758 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r5 : Suite := ⟨⟨4830,1590,161260,5110,23,1056,509,882,1114,795,1590,5⟩,1040,1056,886,7,6,0,3436,330208,3958798,179559,3516085,159479,7233,⟨3866,6,805,104,38,75,13,145,31,3004200930075,700,221⟩,⟨85217,6,805,177,728,312,32,855,108,54,1914,460⟩,6598,2084,2561,228⟩
theorem ts5 : SoundFracSemi r5 758 48482 2199 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 733 758 48482 2199 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 733 758 g1 g1 g1loss 37945975726067870160 734438193790597200 46967739401190348720 995537895376860720 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨830,274⟩) 733 758 48482 2199 395676) 15 240875758298675475 := ⟨r5,174,547,t5,by decide +kernel⟩
def r6 : Suite := ⟨⟨4830,1590,161260,5110,23,1056,501,882,1114,795,1590,5⟩,1040,1056,886,7,6,0,3509,337272,4018436,182264,3567504,161811,7339,⟨3808,6,805,104,37,74,13,145,31,3004200930074,700,221⟩,⟨83952,6,805,176,719,312,32,855,108,54,1908,458⟩,6595,2084,2542,227⟩
theorem ts6 : SoundFracSemi r6 758 48482 2199 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 733 758 48482 2199 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 733 758 g1 g1 g1loss 37945975726067870160 734438193790597200 46967739401190348720 995537895376860720 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨830,274⟩) 733 758 48482 2199 395676) 14 237352315213312008 := ⟨r6,174,555,t6,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨830,274⟩) 758 253359171965204324 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨830,274⟩) 733 758 48482 2199 395676) := schedule (strip auxSeed1 empty ⟨830,274⟩) 758 253359171965204324 7277433278954657 [⟨15,6257659,240875758298675475⟩,⟨14,100000000,237352315213312008⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨830,274⟩) 733 758 48482 2199 395676) (by decide +kernel) ⟨leaf1_0_0,leaf1_0_1,trivial⟩
def r7 : Suite := ⟨⟨4000,1316,161260,5110,23,898,527,724,948,658,1316,5⟩,882,898,730,7,6,0,2134,143535,2244724,101814,2028090,91988,4172,⟨3868,6,667,87,46,75,13,145,31,3005200780075,610,191⟩,⟨85272,6,667,170,864,312,32,855,108,54,1872,446⟩,5615,1758,2816,248⟩
theorem ts7 : SoundFracSemi r7 758 48482 2199 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 733 758 48482 2199 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 733 758 g0 g0 g0loss 17377913471150765160 366476133774971160 22130941230975001248 509372904399990048 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨830,274⟩ (finish auxSeed1)) 733 758 48482 2199 395676) 23 242498739178665560 := ⟨r7,174,371,t7,by decide +kernel⟩
def r8 : Suite := ⟨⟨4000,1316,161260,5110,23,898,505,724,948,658,1316,5⟩,882,898,729,7,6,0,2015,159484,2383815,108122,2148339,97442,4419,⟨3642,6,667,87,43,71,13,141,30,3004800780071,606,189⟩,⟨80297,6,667,165,837,312,32,855,108,54,1842,436⟩,5552,1732,2733,241⟩
theorem ts8 : SoundFracSemi r8 758 48482 2199 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 733 758 48482 2199 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 733 758 g0 g0 g0loss 17377913471150765160 366476133774971160 22130941230975001248 509372904399990048 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨830,274⟩ (finish auxSeed1)) 733 758 48482 2199 395676) 22 226395256796464396 := ⟨r8,174,393,t8,by decide +kernel⟩
def r9 : Suite := ⟨⟨4000,1316,161260,5110,23,898,425,724,948,658,1316,5⟩,882,898,728,7,6,0,2269,217478,2889601,131063,2585607,117275,5319,⟨3005,6,667,86,35,67,12,130,28,3004000770067,589,185⟩,⟨66242,6,667,153,687,312,32,855,108,54,1770,412⟩,5323,1672,2482,219⟩
theorem ts9 : SoundFracSemi r9 758 48482 2199 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 733 758 48482 2199 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 733 758 g0 g0 g0loss 17377913471150765160 366476133774971160 22130941230975001248 509372904399990048 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨830,274⟩ (finish auxSeed1)) 733 758 48482 2199 395676) 18 182304509340395947 := ⟨r9,174,473,t9,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨830,274⟩ (finish auxSeed1)) 758 253359171965204324 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨830,274⟩ (finish auxSeed1)) 733 758 48482 2199 395676) := schedule (strip auxSeed1 ⟨830,274⟩ (finish auxSeed1)) 758 253359171965204324 57711765392338203 [⟨23,4168982,242498739178665560⟩,⟨22,21081349,226395256796464396⟩,⟨18,100000000,182304509340395947⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨830,274⟩ (finish auxSeed1)) 733 758 48482 2199 395676) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,leaf1_1_2,trivial⟩
theorem f1 : windowSemantic d0 733 758 48482 2199 395676 253359171965204324 := ⟨auxSeed1,g1loss,g1ok,g1lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨830,274⟩ sched1_0 (WindowCoverSemantic.last ⟨830,274⟩ sched1_1)⟩
def stops : List Stop := [⟨516198,77908901698958283,187830201709217428⟩,⟨395676,12379931442971387,253359171965204324⟩]
theorem gate : doorsSemantic d0 733 758 48482 2199 stops := ⟨f0,f1,trivial⟩
def ticket : Ticket := ⟨452666672708300174881,344014070039500681,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 733 758 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 758 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[29877],[55372,52255]],[(0,395676),(395676,47749),(443425,47749),(491174,25024),(516198,22725),(538923,25024),(563947,22725),(586672,25024),(611696,22725),(634421,25024),(659445,22725),(682170,25024),(707194,22725),(729919,25024),(754943,22725),(777668,25024),(802692,22725),(825417,25024),(850441,22725),(873166,25024),(898190,22725),(920915,25024),(945939,22725),(968664,25024),(993688,22725),(1016413,25024),(1041437,22725),(1064162,25024),(1089186,22725),(1111911,25024),(1136935,22725),(1159660,25024),(1184684,22725),(1207409,25024),(1232433,22725),(1255158,25024),(1280182,22725),(1302907,25024),(1327931,22725),(1350656,25024),(1375680,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 733 758 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 733 758 48482 2199 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan733to758
