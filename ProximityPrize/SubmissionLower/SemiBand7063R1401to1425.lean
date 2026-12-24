import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1401to1425
theorem fp : FracPrice 1401 49150 4203 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,420000,590226,590226⟩
def g1 : Grid := ⟨4000,1276,2933,⟨1373183523,6341037574554,2280210678702,68679467117232480⟩,13909470669600⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,6500,2959886,3000360⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 1401 1425 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4000 1312 839 420000 50538055125624836184 := approveClipFast 4000 1312 839 420000 0 1070 3065 50538055125624836184 (by decide +kernel)
theorem e1 : Band.Earn 4000 1312 839 6500 596619758643692184 := approveClipFast 4000 1312 839 6500 0 1070 3065 596619758643692184 (by decide +kernel)
theorem e2 : Band.Earn 4000 1276 638 420000 55635157359472014288 := approveClipFast 4000 1276 638 420000 100 760 3269 55635157359472014288 (by decide +kernel)
theorem e3 : Band.Earn 4000 1276 638 6500 674485883653374288 := approveClipFast 4000 1276 638 6500 100 760 3269 674485883653374288 (by decide +kernel)
def r0 : Suite := ⟨⟨4000,1312,420000,6500,12,805,394,648,839,638,1276,5⟩,795,805,652,13,12,0,6150,165478,4009516,342868,4009516,357341,30557,⟨2154,6,667,51,44,79,9,115,25,12,418,125⟩,⟨25183,6,667,92,472,279,18,391,78,39,940,260⟩,4000,1312,1728,164⟩
theorem ts0 : SoundFracSemi r0 1425 49150 4203 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 1401 1425 49150 4203 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 1401 1425 g0 g1 g0loss 50538055125624836184 596619758643692184 55635157359472014288 674485883653374288 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 1401 1425 49150 4203 671175) 25 123044073022680519 := ⟨r0,157,411,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1770,726⟩) 1425 149793685048676663 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 1401 1425 49150 4203 671175) := schedule (strip auxSeed0 empty ⟨1770,726⟩) 1425 149793685048676663 8619389173446496 [⟨25,100000000,123044073022680519⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 1401 1425 49150 4203 671175) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1401 1425 49150 4203 671175) 25 123044073022680519 := ⟨r0,157,411,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1425 149793685048676663 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1401 1425 49150 4203 671175) := schedule (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1425 149793685048676663 17246515677083485 [⟨25,100000000,123044073022680519⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1401 1425 49150 4203 671175) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1401 1425 49150 4203 671175) 25 123044073022680519 := ⟨r0,157,411,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1425 149793685048676663 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1401 1425 49150 4203 671175) := schedule (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1425 149793685048676663 25873642180720475 [⟨25,100000000,123044073022680519⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1401 1425 49150 4203 671175) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 1401 1425 49150 4203 671175 149793685048676663 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched0_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched0_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched0_2))⟩
def auxSeed1 : Seed := ⟨g0,5450,2789651,2827210⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 1401 1425 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 4000 1312 815 420000 51565281941185247448 := approveClipFast 4000 1312 815 420000 0 1070 3089 51565281941185247448 (by decide +kernel)
theorem e5 : Band.Earn 4000 1312 815 5450 481371055877092248 := approveClipFast 4000 1312 815 5450 0 1070 3089 481371055877092248 (by decide +kernel)
theorem e6 : Band.Earn 4000 1276 638 5450 534924323678502288 := approveClipFast 4000 1276 638 5450 100 760 3269 534924323678502288 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1312,420000,5450,12,785,391,652,815,638,1276,5⟩,775,785,656,11,10,0,6356,171068,3132201,267846,3132201,283120,24210,⟨2757,6,667,59,49,81,10,123,27,3005600530013,438,137⟩,⟨32236,6,667,105,511,276,20,427,85,42,1054,293⟩,4156,1312,1790,170⟩
theorem ts1 : SoundFracSemi r1 1425 49150 4203 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 1401 1425 49150 4203 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 1401 1425 g0 g1 g0loss 51565281941185247448 481371055877092248 55635157359472014288 534924323678502288 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1401 1425 49150 4203 568575) 23 133051760698751141 := ⟨r1,133,394,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1770,726⟩) 1425 166933356876940921 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1401 1425 49150 4203 568575) := schedule (strip auxSeed1 empty ⟨1770,726⟩) 1425 166933356876940921 10958795147026592 [⟨23,100000000,133051760698751141⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1401 1425 49150 4203 568575) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1401 1425 49150 4203 568575) 23 133051760698751141 := ⟨r1,133,394,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1425 166933356876940921 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1401 1425 49150 4203 568575) := schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1425 166933356876940921 21927427628791908 [⟨23,100000000,133051760698751141⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1401 1425 49150 4203 568575) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1401 1425 49150 4203 568575) 23 133051760698751141 := ⟨r1,133,394,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1425 166933356876940921 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1401 1425 49150 4203 568575) := schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1425 166933356876940921 32896060110557224 [⟨23,100000000,133051760698751141⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1401 1425 49150 4203 568575) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 1401 1425 49150 4203 568575 166933356876940921 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched1_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched1_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched1_2))⟩
theorem e7 : Band.Earn 4000 1312 797 420000 52305487085730632616 := approveClipFast 4000 1312 797 420000 0 1070 3107 52305487085730632616 (by decide +kernel)
theorem e8 : Band.Earn 4000 1312 797 4850 414753254540471016 := approveClipFast 4000 1312 797 4850 0 1070 3107 414753254540471016 (by decide +kernel)
theorem e9 : Band.Earn 4000 1276 638 4850 455174860835718288 := approveClipFast 4000 1276 638 4850 100 760 3269 455174860835718288 (by decide +kernel)
def auxSeed3 : Seed := ⟨g0,4850,2659287,2694612⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 1401 1425 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,420000,4850,12,769,382,659,797,638,1276,6⟩,759,769,662,9,8,0,5421,183461,2448848,209410,2448848,225340,19269,⟨3526,6,667,71,52,77,12,124,35,3006100620017,496,163⟩,⟨41232,6,667,120,552,297,22,479,98,47,1196,336⟩,4846,1594,1910,180⟩
theorem ts3 : SoundFracSemi r3 1425 49150 4203 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 1401 1425 49150 4203 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 1401 1425 g0 g1 g0loss 52305487085730632616 414753254540471016 55635157359472014288 455174860835718288 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1401 1425 49150 4203 470250) 21 172619253282555965 := ⟨r3,110,387,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 1425 216450470647894756 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1401 1425 49150 4203 470250) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 1425 216450470647894756 14227496629648348 [⟨21,100000000,172619253282555965⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1401 1425 49150 4203 470250) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1401 1425 49150 4203 470250) 21 172619253282555965 := ⟨r3,110,387,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1425 216450470647894756 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1401 1425 49150 4203 470250) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1425 216450470647894756 28467764795306098 [⟨21,100000000,172619253282555965⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1401 1425 49150 4203 470250) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1401 1425 49150 4203 470250) 21 172619253282555965 := ⟨r3,110,387,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1425 216450470647894756 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1401 1425 49150 4203 470250) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1425 216450470647894756 42708032960963848 [⟨21,100000000,172619253282555965⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1401 1425 49150 4203 470250) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 1401 1425 49150 4203 470250 216450470647894756 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed6 : Seed := ⟨g0,4850,2659287,2694612⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 1401 1425 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,420000,4850,12,769,382,672,797,638,1276,6⟩,759,769,675,8,7,0,5784,195823,2130759,182209,2130759,198729,16994,⟨4053,6,667,78,54,78,13,132,37,3006200690018,543,177⟩,⟨47387,6,667,131,554,315,23,511,105,49,1294,365⟩,5411,1764,2048,192⟩
theorem ts6 : SoundFracSemi r6 1425 49150 4203 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1401 1425 49150 4203 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1401 1425 g0 g1 g0loss 52305487085730632616 414753254540471016 55635157359472014288 455174860835718288 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1401 1425 49150 4203 414675) 21 215004755654027214 := ⟨r6,97,387,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 1425 258835973019366005 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1401 1425 49150 4203 414675) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 1425 258835973019366005 14227496629648348 [⟨21,100000000,215004755654027214⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1401 1425 49150 4203 414675) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1401 1425 49150 4203 414675) 21 215004755654027214 := ⟨r6,97,387,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1425 258835973019366005 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1401 1425 49150 4203 414675) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1425 258835973019366005 28467764795306098 [⟨21,100000000,215004755654027214⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1401 1425 49150 4203 414675) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1401 1425 49150 4203 414675) 21 215004755654027214 := ⟨r6,97,387,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1425 258835973019366005 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1401 1425 49150 4203 414675) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1425 258835973019366005 42708032960963848 [⟨21,100000000,215004755654027214⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1401 1425 49150 4203 414675) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 1401 1425 49150 4203 414675 258835973019366005 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨671175,115971181041707048,149793685048676663⟩,⟨568575,98831509213442790,166933356876940921⟩,⟨470250,49314395442488955,216450470647894756⟩,⟨414675,6928893071017706,258835973019366005⟩]
theorem gate : doorsSemantic d0 1401 1425 49150 4203 stops := ⟨f0,f1,f3,f6,trivial⟩
def ticket : Ticket := ⟨454755134915674374145,346654695641075713,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 1401 1425 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1425 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[24539],[47434,45087],[59869,58430,47499],[63161,61872,52472,33275]],[(0,414675),(414675,47749),(462424,7826),(470250,39923),(510173,47749),(557922,10653),(568575,37096),(605671,47749),(653420,47749),(701169,95498),(796667,95498),(892165,238745),(1130910,2130908082)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1401 1425 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1401 1425 49150 4203 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1401to1425
