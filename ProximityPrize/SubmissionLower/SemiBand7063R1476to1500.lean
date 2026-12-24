import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1476to1500
theorem fp : FracPrice 1476 49225 4428 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,520000,591268,591268⟩
def g1 : Grid := ⟨4000,1276,2933,⟨1373183523,6341037574554,2280210678702,68679467117232480⟩,13909470669600⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1276 638 520000 68926734499936014288 := approveClipFast 4000 1276 638 520000 100 760 3269 68926734499936014288 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5700,2955715,2994065⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 1476 1500 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 4000 1312 813 520000 63991462043002956480 := approveClipFast 4000 1312 813 520000 0 1070 3091 63991462043002956480 (by decide +kernel)
theorem e5 : Band.Earn 4000 1312 813 5700 513171214911708480 := approveClipFast 4000 1312 813 5700 0 1070 3091 513171214911708480 (by decide +kernel)
theorem e6 : Band.Earn 4000 1276 638 5700 568153266529662288 := approveClipFast 4000 1276 638 5700 100 760 3269 568153266529662288 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1312,520000,5700,12,783,383,645,813,638,1276,5⟩,773,783,649,12,11,0,6985,169881,3472543,312370,3472543,346192,31141,⟨2487,6,667,55,48,64,11,109,29,3005100520015,418,131⟩,⟨27642,6,667,97,477,260,19,394,80,39,973,272⟩,4000,1312,1695,170⟩
theorem ts1 : SoundFracSemi r1 1500 49225 4428 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 1476 1500 49225 4428 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 1476 1500 g0 g1 g0loss 63991462043002956480 513171214911708480 68926734499936014288 568153266529662288 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1476 1500 49225 4428 621000) 24 124413067300265711 := ⟨r1,138,400,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1770,726⟩) 1500 154478682594983539 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1476 1500 49225 4428 621000) := schedule (strip auxSeed1 empty ⟨1770,726⟩) 1500 154478682594983539 9706619611725335 [⟨24,100000000,124413067300265711⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1476 1500 49225 4428 621000) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1476 1500 49225 4428 621000) 24 124413067300265711 := ⟨r1,138,400,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1500 154478682594983539 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1476 1500 49225 4428 621000) := schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1500 154478682594983539 19421952523135618 [⟨24,100000000,124413067300265711⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1476 1500 49225 4428 621000) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1476 1500 49225 4428 621000) 24 124413067300265711 := ⟨r1,138,400,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1500 154478682594983539 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1476 1500 49225 4428 621000) := schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1500 154478682594983539 29137285434545902 [⟨24,100000000,124413067300265711⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1476 1500 49225 4428 621000) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 1476 1500 49225 4428 621000 154478682594983539 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched1_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched1_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched1_2))⟩
theorem e7 : Band.Earn 4000 1312 801 520000 64603806539535489960 := approveClipFast 4000 1312 801 520000 0 1070 3103 64603806539535489960 (by decide +kernel)
theorem e8 : Band.Earn 4000 1312 801 5250 462988152173505960 := approveClipFast 4000 1312 801 5250 0 1070 3103 462988152173505960 (by decide +kernel)
theorem e9 : Band.Earn 4000 1276 638 5250 508341169397574288 := approveClipFast 4000 1276 638 5250 100 760 3269 508341169397574288 (by decide +kernel)
def auxSeed3 : Seed := ⟨g0,5250,2864728,2901598⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 1476 1500 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,520000,5250,12,773,382,666,801,638,1276,5⟩,763,773,670,9,8,0,7807,190075,2539603,228448,2539603,259062,23303,⟨3400,6,667,71,50,75,12,121,35,3005700630017,496,161⟩,⟨37796,6,667,116,509,296,21,450,95,46,1143,325⟩,4841,1572,1903,190⟩
theorem ts3 : SoundFracSemi r3 1500 49225 4428 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 1476 1500 49225 4428 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 1476 1500 g0 g1 g0loss 64603806539535489960 462988152173505960 68926734499936014288 508341169397574288 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1476 1500 49225 4428 481500) 23 179149956983906693 := ⟨r3,107,391,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 1500 213069409290300787 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1476 1500 49225 4428 481500) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 1500 213069409290300787 10971204530758707 [⟨23,100000000,179149956983906693⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1476 1500 49225 4428 481500) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1476 1500 49225 4428 481500) 23 179149956983906693 := ⟨r3,107,391,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1500 213069409290300787 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1476 1500 49225 4428 481500) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1500 213069409290300787 21952257535734522 [⟨23,100000000,179149956983906693⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1476 1500 49225 4428 481500) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1476 1500 49225 4428 481500) 23 179149956983906693 := ⟨r3,107,391,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1500 213069409290300787 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1476 1500 49225 4428 481500) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1500 213069409290300787 32933310540710338 [⟨23,100000000,179149956983906693⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1476 1500 49225 4428 481500) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 1476 1500 49225 4428 481500 213069409290300787 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed6 : Seed := ⟨g0,5250,2864728,2901598⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 1476 1500 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,520000,5250,12,773,373,681,801,638,1276,5⟩,763,773,684,8,7,0,6885,210716,2198073,197726,2198073,228052,20514,⟨3929,6,667,78,52,76,13,128,37,3006100680018,533,177⟩,⟨43668,6,667,127,515,314,22,484,102,48,1243,354⟩,5300,1760,2045,202⟩
theorem ts6 : SoundFracSemi r6 1500 49225 4428 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1476 1500 49225 4428 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1476 1500 g0 g1 g0loss 64603806539535489960 462988152173505960 68926734499936014288 508341169397574288 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1476 1500 49225 4428 414000) 22 224047169193857359 := ⟨r6,92,400,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 1500 262516527414645476 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1476 1500 49225 4428 414000) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 1500 262516527414645476 12465351478031426 [⟨22,100000000,224047169193857359⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1476 1500 49225 4428 414000) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1476 1500 49225 4428 414000) 22 224047169193857359 := ⟨r6,92,400,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1500 262516527414645476 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1476 1500 49225 4428 414000) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1500 262516527414645476 24941892674775543 [⟨22,100000000,224047169193857359⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1476 1500 49225 4428 414000) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1476 1500 49225 4428 414000) 22 224047169193857359 := ⟨r6,92,400,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1500 262516527414645476 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1476 1500 49225 4428 414000) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1500 262516527414645476 37418433871519660 [⟨22,100000000,224047169193857359⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1476 1500 49225 4428 414000) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 1476 1500 49225 4428 414000 262516527414645476 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨621000,111286183495400172,154478682594983539⟩,⟨481500,52695456800082924,213069409290300787⟩,⟨414000,3248338675738235,262516527414645476⟩]
theorem gate : doorsSemantic d0 1476 1500 49225 4428 stops := ⟨f1,f3,f6,trivial⟩
def ticket : Ticket := ⟨455270084862051385345,347047187978253313,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 1476 1500 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1500 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[19000],[48481,47458],[62272,61658,50234]],[(0,414000),(414000,47749),(461749,19751),(481500,27998),(509498,19751),(529249,27998),(557247,19751),(576998,27998),(604996,19751),(624747,27998),(652745,19751),(672496,27998),(700494,19751),(720245,27998),(748243,19751),(767994,47749),(815743,27998),(843741,95498),(939239,190996),(1130235,2130961182)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1476 1500 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1476 1500 49225 4428 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1476to1500
