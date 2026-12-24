import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2476to2500
theorem fp : FracPrice 2476 50225 7428 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,950000,591787,591787⟩
def g1 : Grid := ⟨4000,1204,2921,⟨1235906991,5665608782370,1939561023330,62379792963978912⟩,12530697238620⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1204 602 950000 116488178989571194272 := approveClipFast 4000 1204 602 950000 100 760 3310 116488178989571194272 (by decide +kernel)
def auxSeed2 : Seed := ⟨g0,5226,4392126,4428911⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 2476 2500 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 4000 1312 733 950000 124111917181849819968 := approveClipFast 4000 1312 733 950000 30 940 3171 124111917181849819968 (by decide +kernel)
theorem e8 : Band.Earn 4000 1312 733 5226 489625630330702608 := approveClipFast 4000 1312 733 5226 30 940 3171 489625630330702608 (by decide +kernel)
theorem e9 : Band.Earn 4000 1204 602 5226 467916721013848032 := approveClipFast 4000 1204 602 5226 100 760 3310 467916721013848032 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,950000,5226,7,720,354,634,733,602,1204,6⟩,712,713,636,11,11,1,11769,178417,2942218,435137,4345489,642673,95047,⟨2935,6,667,60,52,87,10,127,28,3005900540014,448,139⟩,⟨19843,6,667,85,352,239,17,326,73,36,833,241⟩,6320,1962,1375,126⟩
theorem ts2 : SoundFracSemi r2 2500 50225 7428 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 2476 2500 50225 7428 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 2476 2500 g0 g1 g0loss 124111917181849819968 489625630330702608 116488178989571194272 467916721013848032 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2476 2500 50225 7428 645000) 33 126760867545378079 := ⟨r2,86,366,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 2500 139124684512197482 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2476 2500 50225 7428 645000) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 2500 139124684512197482 3917222301101600 [⟨33,100000000,126760867545378079⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2476 2500 50225 7428 645000) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2476 2500 50225 7428 645000) 33 126760867545378079 := ⟨r2,86,366,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2500 139124684512197482 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2476 2500 50225 7428 645000) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2500 139124684512197482 7837960958381496 [⟨33,100000000,126760867545378079⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2476 2500 50225 7428 645000) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2476 2500 50225 7428 645000) 33 126760867545378079 := ⟨r2,86,366,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2500 139124684512197482 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2476 2500 50225 7428 645000) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2500 139124684512197482 11758699615661392 [⟨33,100000000,126760867545378079⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2476 2500 50225 7428 645000) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 2476 2500 50225 7428 645000 139124684512197482 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def auxSeed4 : Seed := ⟨g0,4768,4205569,4240545⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 2476 2500 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e13 : Band.Earn 4000 1312 717 950000 125469230159266691760 := approveClipFast 4000 1312 717 950000 30 940 3187 125469230159266691760 (by decide +kernel)
theorem e14 : Band.Earn 4000 1312 717 4768 435761001858706992 := approveClipFast 4000 1312 717 4768 30 940 3187 435761001858706992 (by decide +kernel)
theorem e15 : Band.Earn 4000 1204 602 4768 411673344164993952 := approveClipFast 4000 1204 602 4768 100 760 3310 411673344164993952 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,950000,4768,7,708,350,634,717,602,1204,6⟩,703,708,636,10,9,0,11936,180956,2534140,374785,2463102,364279,53874,⟨3408,6,667,65,55,75,12,131,32,3006300580016,476,151⟩,⟨23038,6,667,95,343,247,18,342,80,40,909,268⟩,4481,1422,1415,161⟩
theorem ts4 : SoundFracSemi r4 2500 50225 7428 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 2476 2500 50225 7428 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 2476 2500 g0 g1 g0loss 125469230159266691760 435761001858706992 116488178989571194272 411673344164993952 g0ok g1ok g0lossok fp e13 e14 e2 e15 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2476 2500 50225 7428 555000) 30 156797562890374501 := ⟨r4,74,358,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 2500 172998216479392653 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2476 2500 50225 7428 555000) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 2500 172998216479392653 5168087856147739 [⟨30,100000000,156797562890374501⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2476 2500 50225 7428 555000) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2476 2500 50225 7428 555000) 30 156797562890374501 := ⟨r4,74,358,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2500 172998216479392653 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2476 2500 50225 7428 555000) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2500 172998216479392653 10340814927603180 [⟨30,100000000,156797562890374501⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2476 2500 50225 7428 555000) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2476 2500 50225 7428 555000) 30 156797562890374501 := ⟨r4,74,358,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2500 172998216479392653 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2476 2500 50225 7428 555000) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2500 172998216479392653 15513541999058620 [⟨30,100000000,156797562890374501⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2476 2500 50225 7428 555000) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 2476 2500 50225 7428 555000 172998216479392653 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4412,4033812,4067123⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 2476 2500 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e16 : Band.Earn 4000 1312 699 950000 126941132704252263768 := approveClipFast 4000 1312 699 950000 30 940 3205 126941132704252263768 (by decide +kernel)
theorem e17 : Band.Earn 4000 1312 699 4412 394724654477389656 := approveClipFast 4000 1312 699 4412 30 940 3205 394724654477389656 (by decide +kernel)
theorem e18 : Band.Earn 4000 1204 602 4412 367955784867631392 := approveClipFast 4000 1204 602 4412 100 760 3310 367955784867631392 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,950000,4412,7,696,347,633,699,602,1204,6⟩,691,696,635,9,8,0,12001,181939,2040669,301803,2009825,297242,43960,⟨4232,6,667,72,62,92,12,149,33,4007000650017,539,167⟩,⟨28609,6,667,106,382,246,20,384,85,42,1017,295⟩,5272,1634,1517,172⟩
theorem ts5 : SoundFracSemi r5 2500 50225 7428 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 2476 2500 50225 7428 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 2476 2500 g0 g1 g0loss 126941132704252263768 394724654477389656 116488178989571194272 367955784867631392 g0ok g1ok g0lossok fp e16 e17 e2 e18 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2476 2500 50225 7428 472500) 28 198870032477170187 := ⟨r5,63,349,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 2500 218574451425207472 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2476 2500 50225 7428 472500) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 2500 218574451425207472 6312784670240571 [⟨28,100000000,198870032477170187⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2476 2500 50225 7428 472500) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2476 2500 50225 7428 472500) 28 198870032477170187 := ⟨r5,63,349,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2500 218574451425207472 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2476 2500 50225 7428 472500) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2500 218574451425207472 12631236110878934 [⟨28,100000000,198870032477170187⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2476 2500 50225 7428 472500) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2476 2500 50225 7428 472500) 28 198870032477170187 := ⟨r5,63,349,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2500 218574451425207472 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2476 2500 50225 7428 472500) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2500 218574451425207472 18949687551517297 [⟨28,100000000,198870032477170187⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2476 2500 50225 7428 472500) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 2476 2500 50225 7428 472500 218574451425207472 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4240,3940496,3972903⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2476 2500 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 687 950000 127890202377822015456 := approveClipFast 4000 1312 687 950000 30 940 3217 127890202377822015456 (by decide +kernel)
theorem e20 : Band.Earn 4000 1312 687 4240 375455709414952416 := approveClipFast 4000 1312 687 4240 30 940 3217 375455709414952416 (by decide +kernel)
theorem e21 : Band.Earn 4000 1204 602 4240 346833818016096672 := approveClipFast 4000 1204 602 4240 100 760 3310 346833818016096672 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,950000,4240,7,690,347,633,687,602,1204,6⟩,685,690,635,8,7,0,12001,181939,1782212,263579,1771885,262052,38756,⟨4845,6,667,79,65,104,12,159,36,4007100730018,594,181⟩,⟨32758,6,667,116,388,258,21,414,90,44,1107,320⟩,5997,1828,1591,180⟩
theorem ts6 : SoundFracSemi r6 2500 50225 7428 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2476 2500 50225 7428 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2476 2500 g0 g1 g0loss 127890202377822015456 375455709414952416 116488178989571194272 346833818016096672 g0ok g1ok g0lossok fp e19 e20 e2 e21 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2476 2500 50225 7428 427500) 27 237924806208549488 := ⟨r6,57,343,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 2500 259771688751426474 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2476 2500 50225 7428 427500) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 2500 259771688751426474 7013598092314928 [⟨27,100000000,237924806208549488⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2476 2500 50225 7428 427500) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2476 2500 50225 7428 427500) 27 237924806208549488 := ⟨r6,57,343,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2500 259771688751426474 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2476 2500 50225 7428 427500) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2500 259771688751426474 14033492051212934 [⟨27,100000000,237924806208549488⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2476 2500 50225 7428 427500) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2476 2500 50225 7428 427500) 27 237924806208549488 := ⟨r6,57,343,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2500 259771688751426474 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2476 2500 50225 7428 427500) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2500 259771688751426474 21053386010110940 [⟨27,100000000,237924806208549488⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2476 2500 50225 7428 427500) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2476 2500 50225 7428 427500 259771688751426474 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨645000,126640181578186229,139124684512197482⟩,⟨555000,92766649610991058,172998216479392653⟩,⟨472500,47190414665176239,218574451425207472⟩,⟨427500,5993177338957237,259771688751426474⟩]
theorem gate : doorsSemantic d0 2476 2500 50225 7428 stops := ⟨f2,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨462163929640428601345,352301642839821313,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 2476 2500 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2500 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[23242],[46486,44418],[58297,57008,45947],[64698,63657,55350,41596]],[(0,427500),(427500,47749),(475249,47749),(522998,47749),(570747,47749),(618496,47749),(666245,47749),(713994,47749),(761743,47749),(809492,47749),(857241,95498),(952739,190996),(1143735,2130923933)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2476 2500 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2476 2500 50225 7428 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2476to2500
