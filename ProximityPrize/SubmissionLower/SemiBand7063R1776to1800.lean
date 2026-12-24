import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1776to1800
theorem fp : FracPrice 1776 49525 5328 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,620000,591230,591230⟩
def g1 : Grid := ⟨4000,1240,2927,⟨1303852221,5999010828480,2105695556100,65504217085100352⟩,13212379851264⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1240 620 620000 79102528159802035536 := approveClipFast 4000 1240 620 620000 100 760 3289 79102528159802035536 (by decide +kernel)
def auxSeed2 : Seed := ⟨g0,5286,3335055,3372053⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 1776 1800 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e6 : Band.Earn 4000 1312 761 620000 79377258704866279920 := approveClipFast 4000 1312 761 620000 0 940 3143 79377258704866279920 (by decide +kernel)
theorem e7 : Band.Earn 4000 1312 761 5286 485526827225852784 := approveClipFast 4000 1312 761 5286 0 940 3143 485526827225852784 (by decide +kernel)
theorem e8 : Band.Earn 4000 1240 620 5286 494332263199117296 := approveClipFast 4000 1240 620 5286 100 760 3289 494332263199117296 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,620000,5286,10,752,372,640,761,620,1240,6⟩,744,752,643,11,10,0,8067,172411,3098497,333342,3098497,358858,38606,⟨2787,6,667,60,49,74,11,114,31,3005600530015,429,139⟩,⟨25903,6,667,96,420,271,18,384,77,38,957,267⟩,4071,1320,1580,161⟩
theorem ts2 : SoundFracSemi r2 1800 49525 5328 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 1776 1800 49525 5328 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 1776 1800 g0 g1 g0loss 79377258704866279920 485526827225852784 79102528159802035536 494332263199117296 g0ok g1ok g0lossok fp e6 e7 e2 e8 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1776 1800 49525 5328 604800) 26 130066921565199614 := ⟨r2,112,380,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 1800 154133536064975556 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1776 1800 49525 5328 604800) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 1800 154133536064975556 7740338946782772 [⟨26,100000000,130066921565199614⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1776 1800 49525 5328 604800) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1776 1800 49525 5328 604800) 26 130066921565199614 := ⟨r2,112,380,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1800 154133536064975556 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1776 1800 49525 5328 604800) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1800 154133536064975556 15487626130501182 [⟨26,100000000,130066921565199614⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1776 1800 49525 5328 604800) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1776 1800 49525 5328 604800) 26 130066921565199614 := ⟨r2,112,380,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1800 154133536064975556 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1776 1800 49525 5328 604800) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1800 154133536064975556 23234913314219593 [⟨26,100000000,130066921565199614⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1776 1800 49525 5328 604800) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 1776 1800 49525 5328 604800 154133536064975556 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def auxSeed4 : Seed := ⟨g0,4417,3064096,3097433⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 1776 1800 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e12 : Band.Earn 4000 1312 741 620000 80463460971564143784 := approveClipFast 4000 1312 741 620000 0 940 3163 80463460971564143784 (by decide +kernel)
theorem e13 : Band.Earn 4000 1312 741 4417 380823639875274312 := approveClipFast 4000 1312 741 4417 0 940 3163 380823639875274312 (by decide +kernel)
theorem e14 : Band.Earn 4000 1240 620 4417 383206565339384256 := approveClipFast 4000 1240 620 4417 100 760 3289 383206565339384256 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,620000,4417,10,727,357,639,741,620,1240,6⟩,720,727,642,9,8,0,8470,181101,2279322,245214,2193316,235961,25385,⟨3789,6,667,71,56,83,12,139,32,3006300640016,520,163⟩,⟨35212,6,667,114,462,277,21,441,90,45,1122,316⟩,4922,1544,1684,183⟩
theorem ts4 : SoundFracSemi r4 1800 49525 5328 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 1776 1800 49525 5328 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 1776 1800 g0 g1 g0loss 80463460971564143784 380823639875274312 79102528159802035536 383206565339384256 g0ok g1ok g0lossok fp e12 e13 e2 e14 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1776 1800 49525 5328 475200) 22 173940115404880053 := ⟨r4,88,370,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 1800 212581648887357867 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1776 1800 49525 5328 475200) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 1800 212581648887357867 12521828839444833 [⟨22,100000000,173940115404880053⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1776 1800 49525 5328 475200) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1776 1800 49525 5328 475200) 22 173940115404880053 := ⟨r4,88,370,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1800 212581648887357867 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1776 1800 49525 5328 475200) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1800 212581648887357867 25054898095393669 [⟨22,100000000,173940115404880053⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1776 1800 49525 5328 475200) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1776 1800 49525 5328 475200) 22 173940115404880053 := ⟨r4,88,370,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1800 212581648887357867 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1776 1800 49525 5328 475200) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1800 212581648887357867 37587967351342505 [⟨22,100000000,173940115404880053⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1776 1800 49525 5328 475200) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 1776 1800 49525 5328 475200 212581648887357867 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed6 : Seed := ⟨g0,4134,2951271,2983083⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 1776 1800 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e18 : Band.Earn 4000 1312 715 620000 81806414227730794224 := approveClipFast 4000 1312 715 620000 0 940 3189 81806414227730794224 (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 715 4134 351887978067801120 := approveClipFast 4000 1312 715 4134 0 940 3189 351887978067801120 (by decide +kernel)
theorem e20 : Band.Earn 4000 1240 620 4134 347017183872980976 := approveClipFast 4000 1240 620 4134 100 760 3289 347017183872980976 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,620000,4134,10,716,359,638,715,620,1240,6⟩,709,716,641,8,7,0,8368,178902,1897166,204101,1847571,198765,21383,⟨4552,6,667,79,61,98,12,155,35,4006900710017,578,181⟩,⟨42304,6,667,125,507,304,22,494,96,47,1241,344⟩,5678,1778,1786,193⟩
theorem ts6 : SoundFracSemi r6 1800 49525 5328 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1776 1800 49525 5328 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1776 1800 g0 g1 g0loss 81806414227730794224 351887978067801120 79102528159802035536 347017183872980976 g0ok g1ok g0lossok fp e18 e19 e2 e20 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1776 1800 49525 5328 421200) 21 215643691758840560 := ⟨r6,78,357,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 1800 259720596977157604 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1776 1800 49525 5328 421200) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 1800 259720596977157604 14308141574899069 [⟨21,100000000,215643691758840560⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1776 1800 49525 5328 421200) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1776 1800 49525 5328 421200) 21 215643691758840560 := ⟨r6,78,357,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1800 259720596977157604 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1776 1800 49525 5328 421200) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1800 259720596977157604 28629127078010403 [⟨21,100000000,215643691758840560⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1776 1800 49525 5328 421200) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1776 1800 49525 5328 421200) 21 215643691758840560 := ⟨r6,78,357,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1800 259720596977157604 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1776 1800 49525 5328 421200) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1800 259720596977157604 42950112581121737 [⟨21,100000000,215643691758840560⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1776 1800 49525 5328 421200) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 1776 1800 49525 5328 421200 259720596977157604 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨604800,111631330025408155,154133536064975556⟩,⟨475200,53183217203025844,212581648887357867⟩,⟨421200,6044269113226107,259720596977157604⟩]
theorem gate : doorsSemantic d0 1776 1800 49525 5328 stops := ⟨f2,f4,f6,trivial⟩
def ticket : Ticket := ⟨457332798710817030145,348619378411763713,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 1776 1800 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1800 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[23391],[48557,46633],[62242,61093,50118]],[(0,421200),(421200,47749),(468949,6251),(475200,41498),(516698,6251),(522949,41498),(564447,6251),(570698,34102),(604800,7396),(612196,47749),(659945,47749),(707694,47749),(755443,47749),(803192,54000),(857192,41498),(898690,47749),(946439,47749),(994188,143247),(1137435,2130937782)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1776 1800 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1776 1800 49525 5328 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1776to1800
