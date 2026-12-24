import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1251to1275
theorem fp : FracPrice 1251 49000 3753 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,320000,589013,589013⟩
def g1 : Grid := ⟨4000,1276,2933,⟨1373183523,6341037574554,2280210678702,68679467117232480⟩,13909470669600⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,6500,2706920,2747394⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 1251 1275 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4000 1312 859 320000 37781613606355020144 := approveClipFast 4000 1312 859 320000 0 1070 3045 37781613606355020144 (by decide +kernel)
theorem e1 : Band.Earn 4000 1312 859 6500 584403951563856144 := approveClipFast 4000 1312 859 6500 0 1070 3045 584403951563856144 (by decide +kernel)
theorem e2 : Band.Earn 4000 1276 638 320000 42343580219008014288 := approveClipFast 4000 1276 638 320000 100 760 3269 42343580219008014288 (by decide +kernel)
theorem e3 : Band.Earn 4000 1276 638 6500 674485883653374288 := approveClipFast 4000 1276 638 6500 100 760 3269 674485883653374288 (by decide +kernel)
def r0 : Suite := ⟨⟨4000,1312,320000,6500,14,821,401,647,859,638,1276,5⟩,809,821,651,13,12,0,4773,160039,4096685,313772,4096685,350548,26849,⟨2108,6,667,51,43,70,11,110,31,15,413,131⟩,⟨27518,6,667,96,501,305,20,451,89,44,1024,279⟩,4000,1312,1806,153⟩
theorem ts0 : SoundFracSemi r0 1275 49000 3753 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 1251 1275 49000 3753 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 1251 1275 g0 g1 g0loss 37781613606355020144 584403951563856144 42343580219008014288 674485883653374288 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 1251 1275 49000 3753 665550) 23 120317957754590530 := ⟨r0,174,420,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1770,726⟩) 1275 154123905943871688 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 1251 1275 49000 3753 665550) := schedule (strip auxSeed0 empty ⟨1770,726⟩) 1275 154123905943871688 10933997446694871 [⟨23,100000000,120317957754590530⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 1251 1275 49000 3753 665550) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1251 1275 49000 3753 665550) 23 120317957754590530 := ⟨r0,174,420,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1275 154123905943871688 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1251 1275 49000 3753 665550) := schedule (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1275 154123905943871688 21877809968082937 [⟨23,100000000,120317957754590530⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1251 1275 49000 3753 665550) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1251 1275 49000 3753 665550) 23 120317957754590530 := ⟨r0,174,420,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1275 154123905943871688 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1251 1275 49000 3753 665550) := schedule (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1275 154123905943871688 32821622489471002 [⟨23,100000000,120317957754590530⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1251 1275 49000 3753 665550) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 1251 1275 49000 3753 665550 154123905943871688 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched0_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched0_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched0_2))⟩
theorem e4 : Band.Earn 4000 1312 835 320000 38593129253521452048 := approveClipFast 4000 1312 835 320000 0 1070 3069 38593129253521452048 (by decide +kernel)
theorem e5 : Band.Earn 4000 1312 835 5450 471762827703718848 := approveClipFast 4000 1312 835 5450 0 1070 3069 471762827703718848 (by decide +kernel)
theorem e6 : Band.Earn 4000 1276 638 5450 534924323678502288 := approveClipFast 4000 1276 638 5450 100 760 3269 534924323678502288 (by decide +kernel)
def auxSeed2 : Seed := ⟨g0,5450,2554912,2592470⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 1251 1275 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,320000,5450,14,801,395,666,835,638,1276,5⟩,789,801,669,10,9,0,4301,181405,2929784,224397,2929784,256530,19648,⟨2948,6,667,64,48,66,12,113,32,3005600560016,449,147⟩,⟨38478,6,667,115,552,302,21,467,93,46,1154,321⟩,4295,1408,1956,165⟩
theorem ts2 : SoundFracSemi r2 1275 49000 3753 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 1251 1275 49000 3753 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 1251 1275 g0 g1 g0loss 38593129253521452048 471762827703718848 42343580219008014288 534924323678502288 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1251 1275 49000 3753 516375) 21 147770878988467674 := ⟨r2,135,406,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 1275 191504015638654196 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1251 1275 49000 3753 516375) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 1275 191504015638654196 14195302470239472 [⟨21,100000000,147770878988467674⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1251 1275 49000 3753 516375) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1251 1275 49000 3753 516375) 21 147770878988467674 := ⟨r2,135,406,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1275 191504015638654196 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1251 1275 49000 3753 516375) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1275 191504015638654196 28403347576895052 [⟨21,100000000,147770878988467674⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1251 1275 49000 3753 516375) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1251 1275 49000 3753 516375) 21 147770878988467674 := ⟨r2,135,406,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1275 191504015638654196 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1251 1275 49000 3753 516375) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1275 191504015638654196 42611392683550633 [⟨21,100000000,147770878988467674⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1251 1275 49000 3753 516375) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 1251 1275 49000 3753 516375 191504015638654196 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def auxSeed4 : Seed := ⟨g0,5250,2519065,2555936⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 1251 1275 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 829 320000 38790513075162986712 := approveClipFast 4000 1312 829 320000 0 1070 3075 38790513075162986712 (by decide +kernel)
theorem e11 : Band.Earn 4000 1312 829 5250 450315959273522712 := approveClipFast 4000 1312 829 5250 0 1070 3075 450315959273522712 (by decide +kernel)
theorem e12 : Band.Earn 4000 1276 638 5250 508341169397574288 := approveClipFast 4000 1276 638 5250 100 760 3269 508341169397574288 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,320000,5250,14,796,386,682,829,638,1276,5⟩,784,796,685,8,7,0,4805,202830,2438919,186801,2438919,217411,16651,⟨3541,6,667,78,47,78,12,124,35,3005500680017,532,175⟩,⟨46222,6,667,129,553,331,22,513,101,48,1284,357⟩,5278,1736,2104,176⟩
theorem ts4 : SoundFracSemi r4 1275 49000 3753 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 1251 1275 49000 3753 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 1251 1275 g0 g1 g0loss 38790513075162986712 450315959273522712 42343580219008014288 508341169397574288 g0ok g1ok g0lossok fp e10 e11 e2 e12 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1251 1275 49000 3753 436050) 20 200101780470884955 := ⟨r4,114,410,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 1275 250299218717333895 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1251 1275 49000 3753 436050) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 1275 250299218717333895 16321302311101382 [⟨20,100000000,200101780470884955⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1251 1275 49000 3753 436050) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1251 1275 49000 3753 436050) 20 200101780470884955 := ⟨r4,114,410,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1275 250299218717333895 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1251 1275 49000 3753 436050) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1275 250299218717333895 32657255695797270 [⟨20,100000000,200101780470884955⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1251 1275 49000 3753 436050) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1251 1275 49000 3753 436050) 20 200101780470884955 := ⟨r4,114,410,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1275 250299218717333895 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1251 1275 49000 3753 436050) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1275 250299218717333895 48993209080493158 [⟨20,100000000,200101780470884955⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1251 1275 49000 3753 436050) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 1251 1275 49000 3753 436050 250299218717333895 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed6 : Seed := ⟨g0,5250,2519065,2555936⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 1251 1275 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,320000,5250,14,796,386,688,829,638,1276,5⟩,784,796,691,8,7,0,4945,208746,2295532,175819,2295532,205974,15775,⟨3762,6,667,78,50,73,13,127,36,3005700700017,544,175⟩,⟨49109,6,667,132,585,326,23,529,104,49,1318,366⟩,5412,1742,2169,181⟩
theorem ts6 : SoundFracSemi r6 1275 49000 3753 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1251 1275 49000 3753 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1251 1275 g0 g1 g0loss 38790513075162986712 450315959273522712 42343580219008014288 508341169397574288 g0ok g1ok g0lossok fp e10 e11 e2 e12 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1251 1275 49000 3753 413100) 20 214537408405295283 := ⟨r6,108,410,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 1275 264734846651744223 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1251 1275 49000 3753 413100) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 1275 264734846651744223 16321302311101382 [⟨20,100000000,214537408405295283⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1251 1275 49000 3753 413100) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1251 1275 49000 3753 413100) 20 214537408405295283 := ⟨r6,108,410,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1275 264734846651744223 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1251 1275 49000 3753 413100) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1275 264734846651744223 32657255695797270 [⟨20,100000000,214537408405295283⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1251 1275 49000 3753 413100) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1251 1275 49000 3753 413100) 20 214537408405295283 := ⟨r6,108,410,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1275 264734846651744223 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1251 1275 49000 3753 413100) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1275 264734846651744223 48993209080493158 [⟨20,100000000,214537408405295283⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1251 1275 49000 3753 413100) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 1251 1275 49000 3753 413100 264734846651744223 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨665550,111640960146512023,154123905943871688⟩,⟨516375,74260850451729515,191504015638654196⟩,⟨436050,15465647373049816,250299218717333895⟩,⟨413100,1030019438639488,264734846651744223⟩]
theorem gate : doorsSemantic d0 1251 1275 49000 3753 stops := ⟨f0,f2,f4,f6,trivial⟩
def ticket : Ticket := ⟨453726109241897631745,345870377292160513,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 1251 1275 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1275 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[12893],[32171,31434],[54447,54193,50350],[62409,62216,59371,43260]],[(0,413100),(413100,47749),(460849,47749),(508598,7777),(516375,39972),(556347,7777),(564124,39972),(604096,47749),(651845,22950),(674795,24799),(699594,22950),(722544,24799),(747343,22950),(770293,47749),(818042,72548),(890590,238745),(1129335,2130952955)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1251 1275 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1251 1275 49000 3753 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1251to1275
