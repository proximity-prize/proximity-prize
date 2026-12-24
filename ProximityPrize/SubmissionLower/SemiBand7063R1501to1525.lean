import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1501to1525
theorem fp : FracPrice 1501 49250 4503 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,520000,591169,591169⟩
def g1 : Grid := ⟨4000,1276,2933,⟨1373183523,6341037574554,2280210678702,68679467117232480⟩,13909470669600⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1276 638 520000 68926734499936014288 := approveClipFast 4000 1276 638 520000 100 760 3269 68926734499936014288 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5700,2995663,3034013⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 1501 1525 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 4000 1312 811 520000 64094508173638450800 := approveClipFast 4000 1312 811 520000 0 1070 3093 64094508173638450800 (by decide +kernel)
theorem e5 : Band.Earn 4000 1312 811 5700 514161181911027600 := approveClipFast 4000 1312 811 5700 0 1070 3093 514161181911027600 (by decide +kernel)
theorem e6 : Band.Earn 4000 1276 638 5700 568153266529662288 := approveClipFast 4000 1276 638 5700 100 760 3269 568153266529662288 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1312,520000,5700,11,781,379,645,811,638,1276,5⟩,772,781,649,12,11,0,7325,172464,3531833,322920,3531833,326981,29896,⟨2445,6,667,55,47,63,11,109,29,3005000520015,418,131⟩,⟨26739,6,667,95,481,252,19,387,78,39,954,266⟩,4000,1312,1667,174⟩
theorem ts1 : SoundFracSemi r1 1525 49250 4503 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 1501 1525 49250 4503 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 1501 1525 g0 g1 g0loss 64094508173638450800 514161181911027600 68926734499936014288 568153266529662288 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1501 1525 49250 4503 622200) 24 122427361637901577 := ⟨r1,136,402,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1770,726⟩) 1525 152504152816560819 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1501 1525 49250 4503 622200) := schedule (strip auxSeed1 empty ⟨1770,726⟩) 1525 152504152816560819 9710280668556136 [⟨24,100000000,122427361637901577⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1501 1525 49250 4503 622200) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1501 1525 49250 4503 622200) 24 122427361637901577 := ⟨r1,136,402,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1525 152504152816560819 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1501 1525 49250 4503 622200) := schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1525 152504152816560819 19429277923202438 [⟨24,100000000,122427361637901577⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1501 1525 49250 4503 622200) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1501 1525 49250 4503 622200) 24 122427361637901577 := ⟨r1,136,402,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1525 152504152816560819 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1501 1525 49250 4503 622200) := schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1525 152504152816560819 29148275177848739 [⟨24,100000000,122427361637901577⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1501 1525 49250 4503 622200) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 1501 1525 49250 4503 622200 152504152816560819 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched1_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched1_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched1_2))⟩
theorem e7 : Band.Earn 4000 1312 799 520000 64704480901502174280 := approveClipFast 4000 1312 799 520000 0 1070 3105 64704480901502174280 (by decide +kernel)
theorem e8 : Band.Earn 4000 1312 799 5250 463870759058990280 := approveClipFast 4000 1312 799 5250 0 1070 3105 463870759058990280 (by decide +kernel)
theorem e9 : Band.Earn 4000 1276 638 5250 508341169397574288 := approveClipFast 4000 1276 638 5250 100 760 3269 508341169397574288 (by decide +kernel)
def auxSeed3 : Seed := ⟨g0,5250,2903135,2940005⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 1501 1525 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,520000,5250,11,771,378,666,799,638,1276,5⟩,762,771,669,9,8,0,6510,192743,2581873,236064,2581873,244204,22327,⟨3345,6,667,71,49,74,12,119,34,3005600630017,494,161⟩,⟨36576,6,667,115,487,287,21,442,94,46,1129,322⟩,4820,1572,1872,194⟩
theorem ts3 : SoundFracSemi r3 1525 49250 4503 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 1501 1525 49250 4503 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 1501 1525 g0 g1 g0loss 64704480901502174280 463870759058990280 68926734499936014288 508341169397574288 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1501 1525 49250 4503 480375) 23 176108469557946802 := ⟨r3,105,393,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 1525 210040545334297890 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1501 1525 49250 4503 480375) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 1525 210040545334297890 10975342552531079 [⟨23,100000000,176108469557946802⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1501 1525 49250 4503 480375) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1501 1525 49250 4503 480375) 23 176108469557946802 := ⟨r3,105,393,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1525 210040545334297890 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1501 1525 49250 4503 480375) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1525 210040545334297890 21960537293839561 [⟨23,100000000,176108469557946802⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1501 1525 49250 4503 480375) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1501 1525 49250 4503 480375) 23 176108469557946802 := ⟨r3,105,393,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1525 210040545334297890 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1501 1525 49250 4503 480375) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1525 210040545334297890 32945732035148043 [⟨23,100000000,176108469557946802⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1501 1525 49250 4503 480375) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 1501 1525 49250 4503 480375 210040545334297890 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed6 : Seed := ⟨g0,5250,2903135,2940005⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 1501 1525 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,520000,5250,11,771,378,680,799,638,1276,5⟩,762,771,683,8,7,0,6966,206322,2208972,201969,2208972,211923,19376,⟨3909,6,667,78,52,76,13,128,37,3006100680018,533,177⟩,⟨42751,6,667,126,505,307,22,479,101,48,1232,351⟩,5300,1760,2024,208⟩
theorem ts6 : SoundFracSemi r6 1525 49250 4503 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1501 1525 49250 4503 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1501 1525 g0 g1 g0loss 64704480901502174280 463870759058990280 68926734499936014288 508341169397574288 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1501 1525 49250 4503 416325) 23 223121294449066664 := ⟨r6,91,393,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 1525 257053370225417752 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1501 1525 49250 4503 416325) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 1525 257053370225417752 10975342552531079 [⟨23,100000000,223121294449066664⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1501 1525 49250 4503 416325) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1501 1525 49250 4503 416325) 23 223121294449066664 := ⟨r6,91,393,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1525 257053370225417752 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1501 1525 49250 4503 416325) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1525 257053370225417752 21960537293839561 [⟨23,100000000,223121294449066664⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1501 1525 49250 4503 416325) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1501 1525 49250 4503 416325) 23 223121294449066664 := ⟨r6,91,393,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1525 257053370225417752 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1501 1525 49250 4503 416325) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1525 257053370225417752 32945732035148043 [⟨23,100000000,223121294449066664⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1501 1525 49250 4503 416325) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 1501 1525 49250 4503 416325 257053370225417752 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨622200,113260713273822892,152504152816560819⟩,⟨480375,55724320756085821,210040545334297890⟩,⟨416325,8711495864965959,257053370225417752⟩]
theorem gate : doorsSemantic d0 1501 1525 49250 4503 stops := ⟨f1,f3,f6,trivial⟩
def ticket : Ticket := ⟨455441799601138335745,347178068114752513,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 1501 1525 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1525 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[26491],[49391,46656],[62632,60976,49924]],[(0,416325),(416325,47749),(464074,47749),(511823,47749),(559572,47749),(607321,16301),(623622,31448),(655070,16301),(671371,31448),(702819,16301),(719120,47749),(766869,31448),(798317,47749),(846066,47749),(893815,238745),(1132560,2130912308)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1501 1525 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1501 1525 49250 4503 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1501to1525
