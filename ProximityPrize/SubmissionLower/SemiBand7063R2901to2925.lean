import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2901to2925
theorem fp : FracPrice 2901 50650 8703 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3970,1308,2918,⟨1423075925,6549626073600,2420016771570,69763010411118048⟩,14303777682300⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 68928842572289280
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1050000,588514,588514⟩
def g1 : Grid := ⟨3970,1202,2900,⟨1221301480,5560679682278,1913153982096,60665526600563472⟩,12285666646212⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 3970 1202 601 1050000 125972177796908892648 := approveClipFast 3970 1202 601 1050000 99 754 3281 125972177796908892648 (by decide +kernel)
def g2 : Grid := ⟨3970,1184,2897,⟨1188221971,5400059187110,1834192122960,59163467595955296⟩,11956696197264⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5246,5038318,5075085⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 2901 2925 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 3970 1308 717 1050000 135147265472026236528 := approveClipFast 3970 1308 717 1050000 30 933 3158 135147265472026236528 (by decide +kernel)
theorem e5 : Band.Earn 3970 1308 717 5246 487345214194594128 := approveClipFast 3970 1308 717 5246 30 933 3158 487345214194594128 (by decide +kernel)
theorem e6 : Band.Earn 3970 1184 592 1050000 123361833148725330144 := approveClipFast 3970 1184 592 1050000 99 754 3292 123361833148725330144 (by decide +kernel)
theorem e7 : Band.Earn 3970 1184 592 5246 452024539126617744 := approveClipFast 3970 1184 592 5246 99 754 3292 452024539126617744 (by decide +kernel)
def r1 : Suite := ⟨⟨3970,1308,1050000,5246,6,705,347,626,717,592,1184,6⟩,697,699,628,12,11,1,15629,175542,2976731,511480,5192872,892271,153315,⟨2859,6,662,55,56,87,10,127,28,3006200500014,424,131⟩,⟨16638,6,662,80,298,228,16,310,70,35,787,228⟩,6999,2164,1263,103⟩
theorem ts1 : SoundFracSemi r1 2925 50650 8703 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 2901 2925 50650 8703 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 2901 2925 g0 g2 g0loss 135147265472026236528 487345214194594128 123361833148725330144 452024539126617744 g0ok g2ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 2901 2925 50650 8703 693225) 37 114448265943415625 := ⟨r1,79,358,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1759,722⟩) 2925 123318863849073931 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 2901 2925 50650 8703 693225) := schedule (strip auxSeed1 empty ⟨1759,722⟩) 2925 123318863849073931 2783865498298929 [⟨37,100000000,114448265943415625⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 2901 2925 50650 8703 693225) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 2901 2925 50650 8703 693225) 37 114448265943415625 := ⟨r1,79,358,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 2925 123318863849073931 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 2901 2925 50650 8703 693225) := schedule (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 2925 123318863849073931 5567730995616157 [⟨37,100000000,114448265943415625⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 2901 2925 50650 8703 693225) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 2901 2925 50650 8703 693225) 37 114448265943415625 := ⟨r1,79,358,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 2925 123318863849073931 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 2901 2925 50650 8703 693225) := schedule (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 2925 123318863849073931 8354115828225075 [⟨37,100000000,114448265943415625⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 2901 2925 50650 8703 693225) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 2901 2925 50650 8703 693225 123318863849073931 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched1_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched1_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g0,4983,4920556,4956348⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 2901 2925 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e8 : Band.Earn 3970 1308 707 1050000 136049671294874557920 := approveClipFast 3970 1308 707 1050000 30 933 3168 136049671294874557920 (by decide +kernel)
theorem e9 : Band.Earn 3970 1308 707 4983 457294195140298200 := approveClipFast 3970 1308 707 4983 30 933 3168 457294195140298200 (by decide +kernel)
theorem e10 : Band.Earn 3970 1202 601 4983 429729821478087840 := approveClipFast 3970 1202 601 4983 99 754 3281 429729821478087840 (by decide +kernel)
def r2 : Suite := ⟨⟨3970,1308,1050000,4983,6,699,346,627,707,601,1202,6⟩,694,699,629,12,11,0,15766,177078,2780998,477848,2780998,524629,90145,⟨3060,6,662,56,59,78,11,131,29,4006600510015,434,135⟩,⟨17809,6,662,82,316,211,17,297,75,37,786,237⟩,4126,1308,1274,132⟩
theorem ts2 : SoundFracSemi r2 2925 50650 8703 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 2901 2925 50650 8703 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 2901 2925 g0 g1 g0loss 136049671294874557920 457294195140298200 125972177796908892648 429729821478087840 g0ok g1ok g0lossok fp e8 e9 e2 e10 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1759,722⟩) 2901 2925 50650 8703 631800) 36 134896473882075182 := ⟨r2,72,353,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1759,722⟩) 2925 144481381062463639 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1759,722⟩) 2901 2925 50650 8703 631800) := schedule (strip auxSeed2 empty ⟨1759,722⟩) 2925 144481381062463639 3015739790785518 [⟨36,100000000,134896473882075182⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1759,722⟩) 2901 2925 50650 8703 631800) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 2901 2925 50650 8703 631800) 36 134896473882075182 := ⟨r2,72,353,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 2925 144481381062463639 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 2901 2925 50650 8703 631800) := schedule (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 2925 144481381062463639 6031479580507567 [⟨36,100000000,134896473882075182⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 2901 2925 50650 8703 631800) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 2901 2925 50650 8703 631800) 36 134896473882075182 := ⟨r2,72,353,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 2925 144481381062463639 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 2901 2925 50650 8703 631800) := schedule (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 2925 144481381062463639 9049948546509907 [⟨36,100000000,134896473882075182⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 2901 2925 50650 8703 631800) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 2901 2925 50650 8703 631800 144481381062463639 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched2_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched2_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,4761,4811028,4845914⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 2901 2925 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e11 : Band.Earn 3970 1308 695 1050000 137220981275263845168 := approveClipFast 3970 1308 695 1050000 74 933 3180 137220981275263845168 (by decide +kernel)
theorem e12 : Band.Earn 3970 1308 695 4761 433236389196105288 := approveClipFast 3970 1308 695 4761 74 933 3180 433236389196105288 (by decide +kernel)
theorem e13 : Band.Earn 3970 1202 601 4761 403059993666152112 := approveClipFast 3970 1202 601 4761 99 754 3281 403059993666152112 (by decide +kernel)
def r3 : Suite := ⟨⟨3970,1308,1050000,4761,6,692,345,626,695,601,1202,6⟩,688,692,628,10,10,0,15741,176796,2517898,432641,2340066,402084,69088,⟨3380,6,662,65,55,105,10,151,28,3006000600014,508,149⟩,⟨19670,6,662,87,324,250,17,338,74,37,857,246⟩,4609,1352,1308,148⟩
theorem ts3 : SoundFracSemi r3 2925 50650 8703 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 2901 2925 50650 8703 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 2901 2925 g0 g1 g0loss 137220981275263845168 433236389196105288 125972177796908892648 403059993666152112 g0ok g1ok g0lossok fp e11 e12 e2 e13 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 2901 2925 50650 8703 579150) 35 160700693685468926 := ⟨r3,66,347,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1759,722⟩) 2925 171080751121357378 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 2901 2925 50650 8703 579150) := schedule (strip auxSeed3 empty ⟨1759,722⟩) 2925 171080751121357378 3274096956932846 [⟨35,100000000,160700693685468926⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 2901 2925 50650 8703 579150) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 2901 2925 50650 8703 579150) 35 160700693685468926 := ⟨r3,66,347,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 2925 171080751121357378 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 2901 2925 50650 8703 579150) := schedule (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 2925 171080751121357378 6548193912711115 [⟨35,100000000,160700693685468926⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 2901 2925 50650 8703 579150) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 2901 2925 50650 8703 579150) 35 160700693685468926 := ⟨r3,66,347,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 2925 171080751121357378 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 2901 2925 50650 8703 579150) := schedule (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 2925 171080751121357378 9825253852159772 [⟨35,100000000,160700693685468926⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 2901 2925 50650 8703 579150) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 2901 2925 50650 8703 579150 171080751121357378 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched3_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched3_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4511,4674783,4708542⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 2901 2925 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e14 : Band.Earn 3970 1308 689 1050000 137799577322565241824 := approveClipFast 3970 1308 689 1050000 74 933 3186 137799577322565241824 (by decide +kernel)
theorem e15 : Band.Earn 3970 1308 689 4511 402713842219502112 := approveClipFast 3970 1308 689 4511 74 933 3186 402713842219502112 (by decide +kernel)
theorem e16 : Band.Earn 3970 1184 592 4511 365555658100026744 := approveClipFast 3970 1184 592 4511 99 754 3292 365555658100026744 (by decide +kernel)
def r4 : Suite := ⟨⟨3970,1308,1050000,4511,6,685,341,626,689,592,1184,6⟩,681,685,628,9,9,0,15963,179304,2192003,376643,2055700,353223,60693,⟨3883,6,662,71,58,101,11,150,31,4006500640015,534,163⟩,⟨22594,6,662,94,341,229,19,343,81,40,904,267⟩,4962,1516,1365,154⟩
theorem ts4 : SoundFracSemi r4 2925 50650 8703 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 2901 2925 50650 8703 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 2901 2925 g0 g2 g0loss 137799577322565241824 402713842219502112 123361833148725330144 365555658100026744 g0ok g2ok g0lossok fp e14 e15 e6 e16 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 2901 2925 50650 8703 517725) 33 186365369382185050 := ⟨r4,59,344,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1759,722⟩) 2925 198627693065468872 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 2901 2925 50650 8703 517725) := schedule (strip auxSeed4 empty ⟨1759,722⟩) 2925 198627693065468872 3886532353517679 [⟨33,100000000,186365369382185050⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 2901 2925 50650 8703 517725) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 2901 2925 50650 8703 517725) 33 186365369382185050 := ⟨r4,59,344,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 2925 198627693065468872 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 2901 2925 50650 8703 517725) := schedule (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 2925 198627693065468872 7773064705664812 [⟨33,100000000,186365369382185050⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 2901 2925 50650 8703 517725) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 2901 2925 50650 8703 517725) 33 186365369382185050 := ⟨r4,59,344,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 2925 198627693065468872 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 2901 2925 50650 8703 517725) := schedule (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 2925 198627693065468872 11663114281660043 [⟨33,100000000,186365369382185050⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 2901 2925 50650 8703 517725) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 2901 2925 50650 8703 517725 198627693065468872 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched4_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched4_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4358,4583692,4616697⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 2901 2925 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e17 : Band.Earn 3970 1308 683 1050000 138370924331738161056 := approveClipFast 3970 1308 683 1050000 74 933 3192 138370924331738161056 (by decide +kernel)
theorem e18 : Band.Earn 3970 1308 683 4358 384694080911205552 := approveClipFast 3970 1308 683 4358 74 933 3192 384694080911205552 (by decide +kernel)
theorem e19 : Band.Earn 3970 1184 592 4358 347556013478164944 := approveClipFast 3970 1184 592 4358 99 754 3292 347556013478164944 (by decide +kernel)
def r5 : Suite := ⟨⟨3970,1308,1050000,4358,6,679,338,625,683,592,1184,6⟩,675,679,627,8,8,0,16049,180269,1958098,336452,1849031,317712,54591,⟨4346,6,662,78,58,115,11,166,32,4006500710016,592,177⟩,⟨25293,6,662,102,340,261,19,380,83,41,989,285⟩,5669,1696,1420,160⟩
theorem ts5 : SoundFracSemi r5 2925 50650 8703 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 2901 2925 50650 8703 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 2901 2925 g0 g2 g0loss 138370924331738161056 384694080911205552 123361833148725330144 347556013478164944 g0ok g2ok g0lossok fp e17 e18 e6 e19 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 2901 2925 50650 8703 473850) 31 219748612799458667 := ⟨r5,54,341,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1759,722⟩) 2925 234389239857619500 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 2901 2925 50650 8703 473850) := schedule (strip auxSeed5 empty ⟨1759,722⟩) 2925 234389239857619500 4661751331257899 [⟨31,100000000,219748612799458667⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 2901 2925 50650 8703 473850) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 2901 2925 50650 8703 473850) 31 219748612799458667 := ⟨r5,54,341,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 2925 234389239857619500 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 2901 2925 50650 8703 473850) := schedule (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 2925 234389239857619500 9323502660871881 [⟨31,100000000,219748612799458667⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 2901 2925 50650 8703 473850) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 2901 2925 50650 8703 473850) 31 219748612799458667 := ⟨r5,54,341,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 2925 234389239857619500 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 2901 2925 50650 8703 473850) := schedule (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 2925 234389239857619500 13989472769969675 [⟨31,100000000,219748612799458667⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 2901 2925 50650 8703 473850) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 2901 2925 50650 8703 473850 234389239857619500 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched5_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched5_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4215,4492577,4524829⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2901 2925 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 3970 1308 675 1050000 139121470386011405592 := approveClipFast 3970 1308 675 1050000 74 933 3200 139121470386011405592 (by decide +kernel)
theorem e21 : Band.Earn 3970 1308 675 4215 368468855209464192 := approveClipFast 3970 1308 675 4215 74 933 3200 368468855209464192 (by decide +kernel)
theorem e22 : Band.Earn 3970 1184 592 4215 330732816217209144 := approveClipFast 3970 1184 592 4215 99 754 3292 330732816217209144 (by decide +kernel)
def r6 : Suite := ⟨⟨3970,1308,1050000,4215,6,674,337,625,675,592,1184,6⟩,670,674,627,8,7,0,16104,180895,1728853,297062,1646242,282867,48604,⟨4923,6,662,79,66,106,12,171,33,4007100740017,612,181⟩,⟨28647,6,662,111,345,246,20,388,84,42,1051,304⟩,5954,1762,1486,167⟩
theorem ts6 : SoundFracSemi r6 2925 50650 8703 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2901 2925 50650 8703 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2901 2925 g0 g2 g0loss 139121470386011405592 368468855209464192 123361833148725330144 330732816217209144 g0ok g2ok g0lossok fp e20 e21 e6 e22 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 2901 2925 50650 8703 429975) 30 246793414522620268 := ⟨r6,49,337,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1759,722⟩) 2925 262861382452740877 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 2901 2925 50650 8703 429975) := schedule (strip auxSeed6 empty ⟨1759,722⟩) 2925 262861382452740877 5127597852460772 [⟨30,100000000,246793414522620268⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 2901 2925 50650 8703 429975) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 2901 2925 50650 8703 429975) 30 246793414522620268 := ⟨r6,49,337,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 2925 262861382452740877 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 2901 2925 50650 8703 429975) := schedule (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 2925 262861382452740877 10255195703113349 [⟨30,100000000,246793414522620268⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 2901 2925 50650 8703 429975) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 2901 2925 50650 8703 429975) 30 246793414522620268 := ⟨r6,49,337,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 2925 262861382452740877 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 2901 2925 50650 8703 429975) := schedule (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 2925 262861382452740877 15387433913811766 [⟨30,100000000,246793414522620268⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 2901 2925 50650 8703 429975) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2901 2925 50650 8703 429975 262861382452740877 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched6_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched6_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched6_2))⟩
def stops : List Stop := [⟨693225,142513440031965780,123318863849073931⟩,⟨631800,121350922818576072,144481381062463639⟩,⟨579150,94751552759682333,171080751121357378⟩,⟨517725,67204610815570839,198627693065468872⟩,⟨473850,31443064023420211,234389239857619500⟩,⟨429975,2970921428298834,262861382452740877⟩]
theorem gate : doorsSemantic d0 2901 2925 50650 8703 stops := ⟨f1,f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨458407043672498407297,350505847051127713,1001120,[]⟩
theorem fit : fitAllPlus d0 g0loss 2901 2925 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2925 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[18392],[40681,39349],[52475,51686,42475],[58872,58247,51436,38915],[63955,63427,57847,48811,38461],[67489,67015,62088,54514,46801,35620]],[(0,429975),(429975,47749),(477724,47749),(525473,47749),(573222,5928),(579150,41821),(620971,58578),(679549,36920),(716469,47749),(764218,47749),(811967,95498),(907465,190996),(1098461,2130956007)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2901 2925 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2901 2925 50650 8703 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2901to2925
