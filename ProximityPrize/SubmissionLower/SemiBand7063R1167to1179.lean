import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1167to1179
theorem fp : FracPrice 1167 48916 3501 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,256740,589210,589210⟩
def g1 : Grid := ⟨4220,1388,3102,⟨1703629175,8332748321350,3074511778030,94386015319466112⟩,18210767689620⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 93261714432889392
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,4800,2380430,2398375⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 1167 1179 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4220 1388 866 256740 38715552562303993104 := approveClipFast 4220 1388 866 256740 42 1425 3253 38715552562303993104 (by decide +kernel)
theorem e1 : Band.Earn 4220 1388 866 4800 474704037013883184 := approveClipFast 4220 1388 866 4800 42 1425 3253 474704037013883184 (by decide +kernel)
theorem e2 : Band.Earn 4220 1388 694 256740 43757074865768850288 := approveClipFast 4220 1388 694 256740 111 909 3425 43757074865768850288 (by decide +kernel)
theorem e3 : Band.Earn 4220 1388 694 4800 564040392965772048 := approveClipFast 4220 1388 694 4800 111 909 3425 564040392965772048 (by decide +kernel)
def r0 : Suite := ⟨⟨4220,1388,256740,4800,14,833,402,687,866,694,1388,5⟩,823,833,690,10,9,0,4077,196748,3392164,242782,2969035,212498,15208,⟨3004,6,704,68,46,67,12,130,28,3005200610067,493,153⟩,⟨41970,6,704,120,580,312,32,855,108,54,1572,346⟩,4220,1388,1864,167⟩
theorem ts0 : SoundFracSemi r0 1179 48916 3501 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 1167 1179 48916 3501 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 1167 1179 g1 g1 g1loss 38715552562303993104 474704037013883184 43757074865768850288 564040392965772048 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨220,72⟩) 1167 1179 48916 3501 558846) 17 143444218384953130 := ⟨r0,146,431,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨220,72⟩) 1179 174733849294791154 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨220,72⟩) 1167 1179 48916 3501 558846) := schedule (strip auxSeed0 empty ⟨220,72⟩) 1179 174733849294791154 292731026520146 [⟨17,100000000,143444218384953130⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨220,72⟩) 1167 1179 48916 3501 558846) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
theorem e4 : Band.Earn 4000 1316 828 256740 31099037853572586720 := approveClipFast 4000 1316 828 256740 37 1372 3076 31099037853572586720 (by decide +kernel)
theorem e5 : Band.Earn 4000 1316 828 4800 390842677851373440 := approveClipFast 4000 1316 828 4800 37 1372 3076 390842677851373440 (by decide +kernel)
theorem e6 : Band.Earn 4000 1316 658 256740 35351737541070307488 := approveClipFast 4000 1316 658 256740 105 862 3246 35351737541070307488 (by decide +kernel)
theorem e7 : Band.Earn 4000 1316 658 4800 466448241055524768 := approveClipFast 4000 1316 658 4800 105 862 3246 466448241055524768 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1316,256740,4800,14,797,453,652,828,658,1316,5⟩,787,797,656,10,9,0,3420,130586,2556387,182964,2253164,161262,11541,⟨3397,6,667,65,55,67,13,136,29,3006200590067,487,151⟩,⟨47451,6,667,126,669,312,32,855,108,54,1608,358⟩,4151,1316,2036,182⟩
theorem ts1 : SoundFracSemi r1 1179 48916 3501 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 1167 1179 48916 3501 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 1167 1179 g0 g0 g0loss 31099037853572586720 390842677851373440 35351737541070307488 466448241055524768 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨220,72⟩ (finish auxSeed0)) 1167 1179 48916 3501 558846) 24 163299448070616395 := ⟨r1,145,344,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨4000,1316,256740,4800,14,797,384,652,828,658,1316,5⟩,787,797,655,10,9,0,3643,175639,3082870,220646,2703761,193512,13850,⟨2817,6,667,64,46,63,12,126,26,3005100580063,471,145⟩,⟨39348,6,667,116,566,312,32,855,108,54,1548,338⟩,4000,1316,1853,166⟩
theorem ts2 : SoundFracSemi r2 1179 48916 3501 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 1167 1179 48916 3501 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 1167 1179 g0 g0 g0loss 31099037853572586720 390842677851373440 35351737541070307488 466448241055524768 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨220,72⟩ (finish auxSeed0)) 1167 1179 48916 3501 558846) 19 134392607688106149 := ⟨r2,145,413,t2,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨220,72⟩ (finish auxSeed0)) 1179 174733849294791154 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨220,72⟩ (finish auxSeed0)) 1167 1179 48916 3501 558846) := schedule (strip auxSeed0 ⟨220,72⟩ (finish auxSeed0)) 1179 174733849294791154 34219274936795623 [⟨24,20221098,163299448070616395⟩,⟨19,100000000,134392607688106149⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨220,72⟩ (finish auxSeed0)) 1167 1179 48916 3501 558846) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
theorem f0 : windowSemantic d0 1167 1179 48916 3501 558846 174733849294791154 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨220,72⟩ sched0_0 (WindowCoverSemantic.last ⟨220,72⟩ sched0_1)⟩
def auxSeed1 : Seed := ⟨g1,4800,2380430,2398375⟩
theorem auxSeed1s : SafePlus auxSeed1 g1loss 1167 1179 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r3 : Suite := ⟨⟨4220,1388,256740,4800,14,833,402,718,866,694,1388,5⟩,823,833,721,8,7,0,4718,227900,2624568,187844,2342850,167681,12001,⟨3883,6,704,82,49,75,13,145,31,3005400750075,592,181⟩,⟨54245,6,704,139,611,312,32,855,108,54,1686,384⟩,5336,1632,2119,188⟩
theorem ts3 : SoundFracSemi r3 1179 48916 3501 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 1167 1179 48916 3501 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 1167 1179 g1 g1 g1loss 38715552562303993104 474704037013883184 43757074865768850288 564040392965772048 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨220,72⟩) 1167 1179 48916 3501 406755) 17 209575807241809633 := ⟨r3,115,431,t3,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨220,72⟩) 1179 238233981811111257 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨220,72⟩) 1167 1179 48916 3501 406755) := schedule (strip auxSeed1 empty ⟨220,72⟩) 1179 238233981811111257 292731026520146 [⟨17,100000000,209575807241809633⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨220,72⟩) 1167 1179 48916 3501 406755) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def r4 : Suite := ⟨⟨4000,1316,256740,4800,14,797,439,682,828,658,1316,5⟩,787,797,685,8,7,0,3459,166635,2075747,148564,1862802,133323,9542,⟨4183,6,667,79,55,81,13,151,32,3006000730077,586,177⟩,⟨58439,6,667,142,678,312,32,855,108,54,1704,390⟩,5289,1598,2259,200⟩
theorem ts4 : SoundFracSemi r4 1179 48916 3501 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 1167 1179 48916 3501 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 1167 1179 g0 g0 g0loss 31099037853572586720 390842677851373440 35351737541070307488 466448241055524768 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨220,72⟩ (finish auxSeed1)) 1167 1179 48916 3501 406755) 23 231538868106806687 := ⟨r4,115,358,t4,by decide +kernel⟩
def r5 : Suite := ⟨⟨4000,1316,256740,4800,14,797,384,682,828,658,1316,5⟩,787,797,685,8,7,0,4230,204196,2402835,171974,2148165,153747,11003,⟨3614,6,667,78,48,71,13,140,30,3005400700071,557,173⟩,⟨50484,6,667,134,591,312,32,855,108,54,1656,374⟩,4962,1542,2100,186⟩
theorem ts5 : SoundFracSemi r5 1179 48916 3501 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 1167 1179 48916 3501 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 1167 1179 g0 g0 g0loss 31099037853572586720 390842677851373440 35351737541070307488 466448241055524768 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨220,72⟩ (finish auxSeed1)) 1167 1179 48916 3501 406755) 19 193434630094387991 := ⟨r5,115,413,t5,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨220,72⟩ (finish auxSeed1)) 1179 238233981811111257 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨220,72⟩ (finish auxSeed1)) 1167 1179 48916 3501 406755) := schedule (strip auxSeed1 ⟨220,72⟩ (finish auxSeed1)) 1179 238233981811111257 38677385046833884 [⟨23,16798554,231538868106806687⟩,⟨19,100000000,193434630094387991⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨220,72⟩ (finish auxSeed1)) 1167 1179 48916 3501 406755) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
theorem f1 : windowSemantic d0 1167 1179 48916 3501 406755 238233981811111257 := ⟨auxSeed1,g1loss,g1ok,g1lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨220,72⟩ sched1_0 (WindowCoverSemantic.last ⟨220,72⟩ sched1_1)⟩
def stops : List Stop := [⟨558846,91005254113384557,174733849294791154⟩,⟨406755,27505121597064454,238233981811111257⟩]
theorem gate : doorsSemantic d0 1167 1179 48916 3501 stops := ⟨f0,f1,trivial⟩
def ticket : Ticket := ⟨455562337896466164001,346214423525949001,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 1167 1179 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1179 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[38978],[58205,51597]],[(0,406755),(406755,47749),(454504,47749),(502253,47749),(550002,8844),(558846,38905),(597751,8844),(606595,38905),(645500,8844),(654344,38905),(693249,8844),(702093,38905),(740998,8844),(749842,38905),(788747,8844),(797591,38905),(836496,8844),(845340,38905),(884245,8844),(893089,38905),(931994,8844),(940838,38905),(979743,8844),(988587,38905),(1027492,8844),(1036336,38905),(1075241,8844),(1084085,38905),(1122990,8844),(1131834,38905),(1170739,8844),(1179583,38905),(1218488,8844),(1227332,38905),(1266237,8844),(1275081,38905),(1313986,8844),(1322830,38905),(1361735,8844),(1370579,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1167 1179 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1167 1179 48916 3501 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1167to1179
