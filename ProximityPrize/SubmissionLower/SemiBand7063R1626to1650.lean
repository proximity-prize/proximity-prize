import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1626to1650
theorem fp : FracPrice 1626 49375 4878 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,620000,591726,591726⟩
def g1 : Grid := ⟨4000,1240,2927,⟨1303852221,5999010828480,2105695556100,65504217085100352⟩,13212379851264⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1240 620 620000 79102528159802035536 := approveClipFast 4000 1240 620 620000 100 760 3289 79102528159802035536 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5700,3195403,3233754⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 1626 1650 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 4000 1312 799 620000 77184879360549167592 := approveClipFast 4000 1312 799 620000 0 940 3105 77184879360549167592 (by decide +kernel)
theorem e5 : Band.Earn 4000 1312 799 5700 520465935580060392 := approveClipFast 4000 1312 799 5700 0 940 3105 520465935580060392 (by decide +kernel)
theorem e6 : Band.Earn 4000 1240 620 5700 547273619831947536 := approveClipFast 4000 1240 620 5700 100 760 3289 547273619831947536 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1312,620000,5700,11,772,381,646,799,620,1240,6⟩,763,772,650,12,11,0,8533,172084,3371763,333113,3371763,367020,36259,⟨2561,6,667,55,49,66,11,111,29,3005300520015,420,131⟩,⟨25920,6,667,94,460,245,19,357,84,42,918,270⟩,4000,1312,1641,172⟩
theorem ts1 : SoundFracSemi r1 1650 49375 4878 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 1626 1650 49375 4878 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 1626 1650 g0 g1 g0loss 77184879360549167592 520465935580060392 79102528159802035536 547273619831947536 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1626 1650 49375 4878 623700) 26 128169381356147035 := ⟨r1,126,391,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1770,726⟩) 1650 152182608837502867 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1626 1650 49375 4878 623700) := schedule (strip auxSeed1 empty ⟨1770,726⟩) 1650 152182608837502867 7722873408864179 [⟨26,100000000,128169381356147035⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1626 1650 49375 4878 623700) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1626 1650 49375 4878 623700) 26 128169381356147035 := ⟨r1,126,391,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1650 152182608837502867 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1626 1650 49375 4878 623700) := schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1650 152182608837502867 15452679376449323 [⟨26,100000000,128169381356147035⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1626 1650 49375 4878 623700) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1626 1650 49375 4878 623700) 26 128169381356147035 := ⟨r1,126,391,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1650 152182608837502867 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1626 1650 49375 4878 623700) := schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1650 152182608837502867 23182485344034466 [⟨26,100000000,128169381356147035⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1626 1650 49375 4878 623700) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 1626 1650 49375 4878 623700 152182608837502867 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched1_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched1_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched1_2))⟩
theorem e7 : Band.Earn 4000 1312 773 620000 78703191952350000264 := approveClipFast 4000 1312 773 620000 0 940 3131 78703191952350000264 (by decide +kernel)
theorem e8 : Band.Earn 4000 1312 773 4850 424885666613496264 := approveClipFast 4000 1312 773 4850 0 940 3131 424885666613496264 (by decide +kernel)
theorem e9 : Band.Earn 4000 1240 620 4850 438577597759711536 := approveClipFast 4000 1240 620 4850 100 760 3289 438577597759711536 (by decide +kernel)
def auxSeed3 : Seed := ⟨g0,4850,2990460,3025786⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 1626 1650 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,620000,4850,11,751,371,653,773,620,1240,6⟩,742,751,657,9,8,0,9170,185063,2423728,239452,2423728,269943,26669,⟨3563,6,667,71,52,78,12,125,34,3006000630017,500,163⟩,⟨36059,6,667,114,486,308,20,455,89,43,1136,315⟩,4893,1596,1786,186⟩
theorem ts3 : SoundFracSemi r3 1650 49375 4878 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 1626 1650 49375 4878 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 1626 1650 g0 g1 g0loss 78703191952350000264 424885666613496264 79102528159802035536 438577597759711536 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1626 1650 49375 4878 485100) 23 175266929736231899 := ⟨r3,98,380,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 1650 209262158566534629 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1626 1650 49375 4878 485100) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 1650 209262158566534629 10996044365355443 [⟨23,100000000,175266929736231899⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1626 1650 49375 4878 485100) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1626 1650 49375 4878 485100) 23 175266929736231899 := ⟨r3,98,380,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1650 209262158566534629 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1626 1650 49375 4878 485100) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1650 209262158566534629 22001959502796008 [⟨23,100000000,175266929736231899⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1626 1650 49375 4878 485100) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1626 1650 49375 4878 485100) 23 175266929736231899 := ⟨r3,98,380,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1650 209262158566534629 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1626 1650 49375 4878 485100) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1650 209262158566534629 33007874640236574 [⟨23,100000000,175266929736231899⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1626 1650 49375 4878 485100) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 1626 1650 49375 4878 485100 209262158566534629 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed6 : Seed := ⟨g0,4650,2931352,2965805⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 1626 1650 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e13 : Band.Earn 4000 1312 765 620000 79154436811967187264 := approveClipFast 4000 1312 765 620000 0 940 3139 79154436811967187264 (by decide +kernel)
theorem e14 : Band.Earn 4000 1312 765 4650 402424716026196864 := approveClipFast 4000 1312 765 4650 0 940 3139 402424716026196864 (by decide +kernel)
theorem e15 : Band.Earn 4000 1240 620 4650 413002063154479536 := approveClipFast 4000 1240 620 4650 100 760 3289 413002063154479536 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,620000,4650,11,745,367,661,765,620,1240,6⟩,736,745,664,8,7,0,7699,195270,2015546,199125,2015546,228427,22567,⟨4284,6,667,79,57,93,12,144,35,4006400710017,567,179⟩,⟨43362,6,667,127,508,312,22,492,99,48,1251,351⟩,5694,1798,1918,199⟩
theorem ts6 : SoundFracSemi r6 1650 49375 4878 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1626 1650 49375 4878 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1626 1650 g0 g1 g0loss 79154436811967187264 402424716026196864 79102528159802035536 413002063154479536 g0ok g1ok g0lossok fp e13 e14 e2 e15 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1626 1650 49375 4878 415800) 22 223710413998023091 := ⟨r6,84,378,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 1650 262265811202132382 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1626 1650 49375 4878 415800) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 1650 262265811202132382 12493574201255333 [⟨22,100000000,223710413998023091⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1626 1650 49375 4878 415800) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1626 1650 49375 4878 415800) 22 223710413998023091 := ⟨r6,84,378,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1650 262265811202132382 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1626 1650 49375 4878 415800) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1650 262265811202132382 24998363455794527 [⟨22,100000000,223710413998023091⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1626 1650 49375 4878 415800) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1626 1650 49375 4878 415800) 22 223710413998023091 := ⟨r6,84,378,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1650 262265811202132382 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1626 1650 49375 4878 415800) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1650 262265811202132382 37503152710333722 [⟨22,100000000,223710413998023091⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1626 1650 49375 4878 415800) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 1626 1650 49375 4878 415800 262265811202132382 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨623700,113582257252880844,152182608837502867⟩,⟨485100,56502707523849082,209262158566534629⟩,⟨415800,3499054888251329,262265811202132382⟩]
theorem gate : doorsSemantic d0 1626 1650 49375 4878 stops := ⟨f1,f3,f6,trivial⟩
def ticket : Ticket := ⟨456300858973782687745,347832838978048513,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 1626 1650 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1650 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[19468],[49590,48539],[62652,61999,49759]],[(0,415800),(415800,47749),(463549,21551),(485100,26198),(511298,21551),(532849,26198),(559047,21551),(580598,26198),(606796,21551),(628347,26198),(654545,21551),(676096,26198),(702294,21551),(723845,26198),(750043,21551),(771594,26198),(797792,47749),(845541,47749),(893290,47749),(941039,190996),(1132035,2130914333)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1626 1650 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1626 1650 49375 4878 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1626to1650
