import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1351to1375
theorem fp : FracPrice 1351 49100 4053 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,420000,590470,590470⟩
def g1 : Grid := ⟨4000,1276,2933,⟨1373183523,6341037574554,2280210678702,68679467117232480⟩,13909470669600⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,6500,2875564,2916038⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 1351 1375 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4000 1312 845 420000 50274035988201752040 := approveClipFast 4000 1312 845 420000 0 1070 3059 50274035988201752040 (by decide +kernel)
theorem e1 : Band.Earn 4000 1312 845 6500 592996168332968040 := approveClipFast 4000 1312 845 6500 0 1070 3059 592996168332968040 (by decide +kernel)
theorem e2 : Band.Earn 4000 1276 638 420000 55635157359472014288 := approveClipFast 4000 1276 638 420000 100 760 3269 55635157359472014288 (by decide +kernel)
theorem e3 : Band.Earn 4000 1276 638 6500 674485883653374288 := approveClipFast 4000 1276 638 6500 100 760 3269 674485883653374288 (by decide +kernel)
def r0 : Suite := ⟨⟨4000,1312,420000,6500,13,810,392,648,845,638,1276,5⟩,799,810,652,13,12,0,5775,166776,4054088,334648,4054088,370267,30564,⟨2130,6,667,51,44,76,10,114,28,14,417,128⟩,⟨25802,6,667,93,483,264,20,409,85,42,964,269⟩,4000,1312,1749,164⟩
theorem ts0 : SoundFracSemi r0 1375 49100 4053 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 1351 1375 49100 4053 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 1351 1375 g0 g1 g0loss 50274035988201752040 592996168332968040 55635157359472014288 674485883653374288 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 1351 1375 49100 4053 668250) 24 121689274264061846 := ⟨r0,162,418,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1770,726⟩) 1375 151699041748893380 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 1351 1375 49100 4053 668250) := schedule (strip auxSeed0 empty ⟨1770,726⟩) 1375 151699041748893380 9688324682488299 [⟨24,100000000,121689274264061846⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 1351 1375 49100 4053 668250) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1351 1375 49100 4053 668250) 24 121689274264061846 := ⟨r0,162,418,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1375 151699041748893380 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1351 1375 49100 4053 668250) := schedule (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1375 151699041748893380 19385346241930715 [⟨24,100000000,121689274264061846⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1351 1375 49100 4053 668250) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1351 1375 49100 4053 668250) 24 121689274264061846 := ⟨r0,162,418,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1375 151699041748893380 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1351 1375 49100 4053 668250) := schedule (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1375 151699041748893380 29082367801373131 [⟨24,100000000,121689274264061846⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1351 1375 49100 4053 668250) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 1351 1375 49100 4053 668250 151699041748893380 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched0_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched0_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched0_2))⟩
def auxSeed2 : Seed := ⟨g0,5700,2755975,2794325⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 1351 1375 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 4000 1312 829 420000 50971671809361386712 := approveClipFast 4000 1312 829 420000 0 1070 3075 50971671809361386712 (by decide +kernel)
theorem e8 : Band.Earn 4000 1312 829 5700 505131173577415512 := approveClipFast 4000 1312 829 5700 0 1070 3075 505131173577415512 (by decide +kernel)
theorem e9 : Band.Earn 4000 1276 638 5700 568153266529662288 := approveClipFast 4000 1276 638 5700 100 760 3269 568153266529662288 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,420000,5700,13,795,382,669,829,638,1276,5⟩,784,795,672,10,9,0,5311,192940,2992559,247023,2992559,279287,23053,⟨2886,6,667,64,47,74,11,119,30,3005300580015,464,145⟩,⟨34954,6,667,110,517,275,21,436,91,44,1093,309⟩,4450,1392,1907,178⟩
theorem ts2 : SoundFracSemi r2 1375 49100 4053 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 1351 1375 49100 4053 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 1351 1375 g0 g1 g0loss 50971671809361386712 505131173577415512 55635157359472014288 568153266529662288 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1351 1375 49100 4053 519750) 22 152337333453063799 := ⟨r2,126,413,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 1375 190735066843689885 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1351 1375 49100 4053 519750) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 1375 190735066843689885 12441856921499110 [⟨22,100000000,152337333453063799⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1351 1375 49100 4053 519750) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1351 1375 49100 4053 519750) 22 152337333453063799 := ⟨r2,126,413,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1375 190735066843689885 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1351 1375 49100 4053 519750) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1375 190735066843689885 24894882471452899 [⟨22,100000000,152337333453063799⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1351 1375 49100 4053 519750) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1351 1375 49100 4053 519750) 22 152337333453063799 := ⟨r2,126,413,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1375 190735066843689885 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1351 1375 49100 4053 519750) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1375 190735066843689885 37347908021406688 [⟨22,100000000,152337333453063799⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1351 1375 49100 4053 519750) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 1351 1375 49100 4053 519750 190735066843689885 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
theorem e10 : Band.Earn 4000 1312 815 420000 51565281941185247448 := approveClipFast 4000 1312 815 420000 0 1070 3089 51565281941185247448 (by decide +kernel)
theorem e11 : Band.Earn 4000 1312 815 5250 456725579632823448 := approveClipFast 4000 1312 815 5250 0 1070 3089 456725579632823448 (by decide +kernel)
theorem e12 : Band.Earn 4000 1276 638 5250 508341169397574288 := approveClipFast 4000 1276 638 5250 100 760 3269 508341169397574288 (by decide +kernel)
def auxSeed4 : Seed := ⟨g0,5250,2672693,2709564⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 1351 1375 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,420000,5250,13,785,380,679,815,638,1276,5⟩,774,785,682,8,7,0,5613,203979,2394268,197636,2394268,227697,18795,⟨3607,6,667,78,48,79,12,132,33,3005500690016,543,175⟩,⟨43688,6,667,127,516,291,23,488,101,48,1247,353⟩,5403,1742,2046,190⟩
theorem ts4 : SoundFracSemi r4 1375 49100 4053 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 1351 1375 49100 4053 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 1351 1375 g0 g1 g0loss 51565281941185247448 456725579632823448 55635157359472014288 508341169397574288 g0ok g1ok g0lossok fp e10 e11 e2 e12 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1351 1375 49100 4053 437250) 21 205892627040782037 := ⟨r4,106,405,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 1375 249691138489892990 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1351 1375 49100 4053 437250) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 1375 249691138489892990 14216761191198316 [⟨21,100000000,205892627040782037⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1351 1375 49100 4053 437250) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1351 1375 49100 4053 437250) 21 205892627040782037 := ⟨r4,106,405,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1375 249691138489892990 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1351 1375 49100 4053 437250) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1375 249691138489892990 28446284281570945 [⟨21,100000000,205892627040782037⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1351 1375 49100 4053 437250) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1351 1375 49100 4053 437250) 21 205892627040782037 := ⟨r4,106,405,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1375 249691138489892990 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1351 1375 49100 4053 437250) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1375 249691138489892990 42675807371943574 [⟨21,100000000,205892627040782037⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1351 1375 49100 4053 437250) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 1351 1375 49100 4053 437250 249691138489892990 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed6 : Seed := ⟨g0,5250,2672693,2709564⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 1351 1375 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,420000,5250,13,785,380,685,815,638,1276,5⟩,774,785,688,8,7,0,5775,209895,2243233,185169,2243233,214823,17732,⟨3850,6,667,78,51,84,12,135,34,3005800700017,552,175⟩,⟨46630,6,667,130,549,310,23,504,105,49,1281,363⟩,5504,1746,2114,195⟩
theorem ts6 : SoundFracSemi r6 1375 49100 4053 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1351 1375 49100 4053 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1351 1375 g0 g1 g0loss 51565281941185247448 456725579632823448 55635157359472014288 508341169397574288 g0ok g1ok g0lossok fp e10 e11 e2 e12 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1351 1375 49100 4053 412500) 21 221187981706548520 := ⟨r6,100,405,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 1375 264986493155659473 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1351 1375 49100 4053 412500) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 1375 264986493155659473 14216761191198316 [⟨21,100000000,221187981706548520⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1351 1375 49100 4053 412500) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1351 1375 49100 4053 412500) 21 221187981706548520 := ⟨r6,100,405,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1375 264986493155659473 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1351 1375 49100 4053 412500) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1375 264986493155659473 28446284281570945 [⟨21,100000000,221187981706548520⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1351 1375 49100 4053 412500) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1351 1375 49100 4053 412500) 21 221187981706548520 := ⟨r6,100,405,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1375 264986493155659473 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1351 1375 49100 4053 412500) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1375 264986493155659473 42675807371943574 [⟨21,100000000,221187981706548520⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1351 1375 49100 4053 412500) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 1351 1375 49100 4053 412500 264986493155659473 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨668250,114065824341490331,151699041748893380⟩,⟨519750,75029799246693826,190735066843689885⟩,⟨437250,16073727600490721,249691138489892990⟩,⟨412500,778372934724238,264986493155659473⟩]
theorem gate : doorsSemantic d0 1351 1375 49100 4053 stops := ⟨f0,f2,f4,f6,trivial⟩
def ticket : Ticket := ⟨454411996843826233345,346393157476557313,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 1351 1375 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1375 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[11716],[32574,32035],[54607,54417,50371],[62828,62684,59714,43871]],[(0,412500),(412500,47749),(460249,47749),(507998,11752),(519750,35997),(555747,24750),(580497,22999),(603496,24750),(628246,22999),(651245,17005),(668250,30744),(698994,24750),(723744,22999),(746743,24750),(771493,22999),(794492,47749),(842241,286494),(1128735,2130956930)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1351 1375 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1351 1375 49100 4053 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1351to1375
