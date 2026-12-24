import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2801to2825
theorem fp : FracPrice 2801 50550 8403 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1000000,591390,591390⟩
def g1 : Grid := ⟨4000,1204,2921,⟨1235906991,5665608782370,1939561023330,62379792963978912⟩,12530697238620⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1204 602 1000000 122628285632459194272 := approveClipFast 4000 1204 602 1000000 100 760 3310 122628285632459194272 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5326,4931504,4968642⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 2801 2825 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 4000 1312 725 1000000 131374821430994703048 := approveClipFast 4000 1312 725 1000000 30 940 3179 131374821430994703048 (by decide +kernel)
theorem e5 : Band.Earn 4000 1312 725 5326 506167219251700632 := approveClipFast 4000 1312 725 5326 30 940 3179 506167219251700632 (by decide +kernel)
theorem e6 : Band.Earn 4000 1204 602 5326 480196934299624032 := approveClipFast 4000 1204 602 5326 100 760 3310 480196934299624032 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1312,1000000,5326,7,713,351,631,725,602,1204,6⟩,705,706,633,12,11,1,14797,177574,3070496,510413,4688588,779390,129559,⟨2813,6,667,56,53,72,11,112,31,3006100500015,409,133⟩,⟨16917,6,667,81,297,217,16,298,69,34,781,229⟩,5894,1918,1281,111⟩
theorem ts1 : SoundFracSemi r1 2825 50550 8403 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 2801 2825 50550 8403 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 2801 2825 g0 g1 g0loss 131374821430994703048 506167219251700632 122628285632459194272 480196934299624032 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2801 2825 50550 8403 694950) 37 115824961081455754 := ⟨r1,82,362,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1770,726⟩) 2825 124811325393204085 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2801 2825 50550 8403 694950) := schedule (strip auxSeed1 empty ⟨1770,726⟩) 2825 124811325393204085 2819518292419018 [⟨37,100000000,115824961081455754⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2801 2825 50550 8403 694950) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2801 2825 50550 8403 694950) 37 115824961081455754 := ⟨r1,82,362,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2825 124811325393204085 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2801 2825 50550 8403 694950) := schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2825 124811325393204085 5641567569756758 [⟨37,100000000,115824961081455754⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2801 2825 50550 8403 694950) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2801 2825 50550 8403 694950) 37 115824961081455754 := ⟨r1,82,362,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2825 124811325393204085 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2801 2825 50550 8403 694950) := schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2825 124811325393204085 8463616847094497 [⟨37,100000000,115824961081455754⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2801 2825 50550 8403 694950) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 2801 2825 50550 8403 694950 124811325393204085 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched1_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched1_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched1_2))⟩
def auxSeed3 : Seed := ⟨g0,4887,4737844,4773323⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 2801 2825 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 711 1000000 132606406273159694376 := approveClipFast 4000 1312 711 1000000 30 940 3193 132606406273159694376 (by decide +kernel)
theorem e11 : Band.Earn 4000 1312 711 4887 453791951598573144 := approveClipFast 4000 1312 711 4887 30 940 3193 453791951598573144 (by decide +kernel)
theorem e12 : Band.Earn 4000 1204 602 4887 426286797975067392 := approveClipFast 4000 1204 602 4887 100 760 3310 426286797975067392 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,1000000,4887,7,702,347,631,711,602,1204,6⟩,697,702,633,11,10,0,15007,180101,2676952,444993,2676952,487741,81078,⟨3226,6,667,60,57,82,11,133,29,4006400550015,460,141⟩,⟨19404,6,667,87,316,224,17,323,72,36,842,244⟩,4416,1354,1315,136⟩
theorem ts3 : SoundFracSemi r3 2825 50550 8403 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 2801 2825 50550 8403 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 2801 2825 g0 g1 g0loss 132606406273159694376 453791951598573144 122628285632459194272 426286797975067392 g0ok g1ok g0lossok fp e10 e11 e2 e12 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2801 2825 50550 8403 601725) 34 143876052400879501 := ⟨r3,71,355,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 2825 155291027619320134 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2801 2825 50550 8403 601725) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 2825 155291027619320134 3608457323419624 [⟨34,100000000,143876052400879501⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2801 2825 50550 8403 601725) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2801 2825 50550 8403 601725) 34 143876052400879501 := ⟨r3,71,355,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2825 155291027619320134 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2801 2825 50550 8403 601725) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2825 155291027619320134 7220153835281465 [⟨34,100000000,143876052400879501⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2801 2825 50550 8403 601725) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2801 2825 50550 8403 601725) 34 143876052400879501 := ⟨r3,71,355,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2825 155291027619320134 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2801 2825 50550 8403 601725) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2825 155291027619320134 10831850347143306 [⟨34,100000000,143876052400879501⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2801 2825 50550 8403 601725) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 2801 2825 50550 8403 601725 155291027619320134 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4546,4561611,4595580⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 2801 2825 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e13 : Band.Earn 4000 1312 697 1000000 133911871148734823304 := approveClipFast 4000 1312 697 1000000 75 940 3207 133911871148734823304 (by decide +kernel)
theorem e14 : Band.Earn 4000 1312 697 4546 413776103552898696 := approveClipFast 4000 1312 697 4546 75 940 3207 413776103552898696 (by decide +kernel)
theorem e15 : Band.Earn 4000 1204 602 4546 384411270670571232 := approveClipFast 4000 1204 602 4546 100 760 3310 384411270670571232 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,1000000,4546,7,691,343,630,697,602,1204,6⟩,687,691,632,9,9,0,15140,181709,2239766,372319,2027098,336967,56014,⟨3855,6,667,71,57,97,11,141,32,3006300650016,528,163⟩,⟨23191,6,667,95,347,241,18,334,80,40,901,268⟩,4726,1460,1386,158⟩
theorem ts4 : SoundFracSemi r4 2825 50550 8403 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 2801 2825 50550 8403 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 2801 2825 g0 g1 g0loss 133911871148734823304 413776103552898696 122628285632459194272 384411270670571232 g0ok g1ok g0lossok fp e13 e14 e2 e15 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2801 2825 50550 8403 516975) 32 186339110319190033 := ⟨r4,61,348,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 2825 199893806098338608 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2801 2825 50550 8403 516975) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 2825 199893806098338608 4305106373420607 [⟨32,100000000,186339110319190033⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2801 2825 50550 8403 516975) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2801 2825 50550 8403 516975) 32 186339110319190033 := ⟨r4,61,348,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2825 199893806098338608 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2801 2825 50550 8403 516975) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2825 199893806098338608 8614077293254662 [⟨32,100000000,186339110319190033⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2801 2825 50550 8403 516975) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2801 2825 50550 8403 516975) 32 186339110319190033 := ⟨r4,61,348,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2825 199893806098338608 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2801 2825 50550 8403 516975) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2825 199893806098338608 12923048213088717 [⟨32,100000000,186339110319190033⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2801 2825 50550 8403 516975) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 2801 2825 50550 8403 516975 199893806098338608 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4393,4473649,4506864⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 2801 2825 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e16 : Band.Earn 4000 1312 689 1000000 134657553899539093392 := approveClipFast 4000 1312 689 1000000 75 940 3215 134657553899539093392 (by decide +kernel)
theorem e17 : Band.Earn 4000 1312 689 4393 396135500989321872 := approveClipFast 4000 1312 689 4393 75 940 3215 396135500989321872 (by decide +kernel)
theorem e18 : Band.Earn 4000 1204 602 4393 365622544343333952 := approveClipFast 4000 1204 602 4393 100 760 3310 365622544343333952 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,1000000,4393,7,686,342,630,689,602,1204,6⟩,682,686,632,8,8,0,15193,182340,2004892,333276,1826285,303586,50465,⟨4307,6,667,79,57,93,12,148,34,3006300720017,577,179⟩,⟨25908,6,667,103,346,245,19,355,84,42,970,288⟩,5314,1650,1440,164⟩
theorem ts5 : SoundFracSemi r5 2825 50550 8403 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 2801 2825 50550 8403 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 2801 2825 g0 g1 g0loss 134657553899539093392 396135500989321872 122628285632459194272 365622544343333952 g0ok g1ok g0lossok fp e16 e17 e2 e18 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2801 2825 50550 8403 474600) 31 219075114774801617 := ⟨r5,56,344,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 2825 233906935134175274 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2801 2825 50550 8403 474600) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 2825 233906935134175274 4721454093677257 [⟨31,100000000,219075114774801617⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2801 2825 50550 8403 474600) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2801 2825 50550 8403 474600) 31 219075114774801617 := ⟨r5,56,344,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2825 233906935134175274 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2801 2825 50550 8403 474600) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2825 233906935134175274 9447146474844140 [⟨31,100000000,219075114774801617⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2801 2825 50550 8403 474600) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2801 2825 50550 8403 474600) 31 219075114774801617 := ⟨r5,56,344,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2825 233906935134175274 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2801 2825 50550 8403 474600) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2825 233906935134175274 14172838856011024 [⟨31,100000000,219075114774801617⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2801 2825 50550 8403 474600) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 2801 2825 50550 8403 474600 233906935134175274 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4249,4385076,4417532⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2801 2825 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 679 1000000 135572166922696931664 := approveClipFast 4000 1312 679 1000000 75 940 3225 135572166922696931664 (by decide +kernel)
theorem e20 : Band.Earn 4000 1312 679 4249 380124157353284304 := approveClipFast 4000 1312 679 4249 75 940 3225 380124157353284304 (by decide +kernel)
theorem e21 : Band.Earn 4000 1204 602 4249 347939037211816512 := approveClipFast 4000 1204 602 4249 100 760 3310 347939037211816512 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,1000000,4249,7,681,342,630,679,602,1204,6⟩,677,681,632,8,7,0,15193,182340,1772433,294634,1627148,270483,44962,⟨4872,6,667,79,65,105,12,158,36,4007300720018,587,183⟩,⟨29306,6,667,112,351,252,20,375,90,44,1044,312⟩,5476,1708,1507,171⟩
theorem ts6 : SoundFracSemi r6 2825 50550 8403 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2801 2825 50550 8403 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2801 2825 g0 g1 g0loss 135572166922696931664 380124157353284304 122628285632459194272 347939037211816512 g0ok g1ok g0lossok fp e19 e20 e2 e21 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2801 2825 50550 8403 432225) 30 243856563237344565 := ⟨r6,51,339,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 2825 260134385930272881 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2801 2825 50550 8403 432225) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 2825 260134385930272881 5193266682609391 [⟨30,100000000,243856563237344565⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2801 2825 50550 8403 432225) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2801 2825 50550 8403 432225) 30 243856563237344565 := ⟨r6,51,339,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2825 260134385930272881 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2801 2825 50550 8403 432225) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2825 260134385930272881 10391195182695874 [⟨30,100000000,243856563237344565⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2801 2825 50550 8403 432225) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2801 2825 50550 8403 432225) 30 243856563237344565 := ⟨r6,51,339,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2825 260134385930272881 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2801 2825 50550 8403 432225) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2825 260134385930272881 15589123682782358 [⟨30,100000000,243856563237344565⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2801 2825 50550 8403 432225) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2801 2825 50550 8403 432225 260134385930272881 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨694950,140953540697179626,124811325393204085⟩,⟨601725,110473838471063577,155291027619320134⟩,⟨516975,65871059992045103,199893806098338608⟩,⟨474600,31857930956208437,233906935134175274⟩,⟨432225,5630480160110830,260134385930272881⟩]
theorem gate : doorsSemantic d0 2801 2825 50550 8403 stops := ⟨f1,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨464415583579981676545,354017842488870913,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 2801 2825 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2825 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[22721],[40683,38113],[51898,50367,41586],[61707,60636,55065,45542],[66950,66043,61449,54223,40084]],[(0,432225),(432225,47749),(479974,47749),(527723,47749),(575472,26253),(601725,21496),(623221,47749),(670970,26253),(697223,21496),(718719,26253),(744972,21496),(766468,47749),(814217,95498),(909715,190996),(1100711,2130969158)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2801 2825 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2801 2825 50550 8403 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2801to2825
