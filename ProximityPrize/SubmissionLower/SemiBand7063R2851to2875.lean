import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2851to2875
theorem fp : FracPrice 2851 50600 8553 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1050000,591568,591568⟩
def g1 : Grid := ⟨4000,1204,2921,⟨1235906991,5665608782370,1939561023330,62379792963978912⟩,12530697238620⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,5545,5095542,5133410⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 2851 2875 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4000 1312 729 1050000 137576629777701324312 := approveClipFast 4000 1312 729 1050000 30 940 3175 137576629777701324312 (by decide +kernel)
theorem e1 : Band.Earn 4000 1312 729 5545 533180417788303992 := approveClipFast 4000 1312 729 5545 30 940 3175 533180417788303992 (by decide +kernel)
theorem e2 : Band.Earn 4000 1204 602 1050000 128768392275347194272 := approveClipFast 4000 1204 602 1050000 100 760 3310 128768392275347194272 (by decide +kernel)
theorem e3 : Band.Earn 4000 1204 602 5545 507090601395473472 := approveClipFast 4000 1204 602 5545 100 760 3310 507090601395473472 (by decide +kernel)
def r0 : Suite := ⟨⟨4000,1312,1050000,5545,6,717,353,631,729,602,1204,6⟩,709,711,633,13,12,1,15193,176310,3331235,563084,5723123,967388,163519,⟨2592,6,667,52,53,67,11,115,29,3006200460015,388,125⟩,⟨15334,6,667,76,293,198,16,277,68,34,730,218⟩,6231,2008,1245,103⟩
theorem ts0 : SoundFracSemi r0 2875 50600 8553 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 2851 2875 50600 8553 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 2851 2875 g0 g1 g0loss 137576629777701324312 533180417788303992 128768392275347194272 507090601395473472 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 2851 2875 50600 8553 741750) 39 103154175121967086 := ⟨r0,86,364,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1770,726⟩) 2875 110905241598930818 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 2851 2875 50600 8553 741750) := schedule (strip auxSeed0 empty ⟨1770,726⟩) 2875 110905241598930818 2419190154833847 [⟨39,100000000,103154175121967086⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 2851 2875 50600 8553 741750) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 2851 2875 50600 8553 741750) 39 103154175121967086 := ⟨r0,86,364,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 2875 110905241598930818 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 2851 2875 50600 8553 741750) := schedule (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 2875 110905241598930818 4840551933740453 [⟨39,100000000,103154175121967086⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 2851 2875 50600 8553 741750) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 2851 2875 50600 8553 741750) 39 103154175121967086 := ⟨r0,86,364,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 2875 110905241598930818 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 2851 2875 50600 8553 741750) := schedule (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 2875 110905241598930818 7261913712647059 [⟨39,100000000,103154175121967086⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 2851 2875 50600 8553 741750) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 2851 2875 50600 8553 741750 110905241598930818 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched0_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched0_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched0_2))⟩
def auxSeed1 : Seed := ⟨g0,5070,4898076,4934281⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 2851 2875 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 4000 1312 715 1050000 138880982678052408840 := approveClipFast 4000 1312 715 1050000 30 940 3189 138880982678052408840 (by decide +kernel)
theorem e5 : Band.Earn 4000 1312 715 5070 476507249688426120 := approveClipFast 4000 1312 715 5070 30 940 3189 476507249688426120 (by decide +kernel)
theorem e6 : Band.Earn 4000 1204 602 5070 448759588288037472 := approveClipFast 4000 1204 602 5070 100 760 3310 448759588288037472 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1312,1050000,5070,6,706,349,631,715,602,1204,6⟩,698,700,633,11,10,1,15411,178838,2762141,466889,4820656,814843,137734,⟨3126,6,667,60,55,79,11,132,29,3006300540015,453,141⟩,⟨18494,6,667,86,299,193,18,299,77,39,812,247⟩,7577,2360,1307,108⟩
theorem ts1 : SoundFracSemi r1 2875 50600 8553 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 2851 2875 50600 8553 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 2851 2875 g0 g1 g0loss 138880982678052408840 476507249688426120 128768392275347194272 448759588288037472 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2851 2875 50600 8553 646875) 36 128838509185332017 := ⟨r1,75,357,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1770,726⟩) 2875 138555539221100244 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2851 2875 50600 8553 646875) := schedule (strip auxSeed1 empty ⟨1770,726⟩) 2875 138555539221100244 3056643632348848 [⟨36,100000000,128838509185332017⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2851 2875 50600 8553 646875) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2851 2875 50600 8553 646875) 36 128838509185332017 := ⟨r1,75,357,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2875 138555539221100244 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2851 2875 50600 8553 646875) := schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2875 138555539221100244 6116031108905474 [⟨36,100000000,128838509185332017⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2851 2875 50600 8553 646875) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2851 2875 50600 8553 646875) 36 128838509185332017 := ⟨r1,75,357,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2875 138555539221100244 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2851 2875 50600 8553 646875) := schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2875 138555539221100244 9175418585462101 [⟨36,100000000,128838509185332017⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2851 2875 50600 8553 646875) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 2851 2875 50600 8553 646875 138555539221100244 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched1_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched1_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched1_2))⟩
def auxSeed3 : Seed := ⟨g0,4670,4700638,4735181⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 2851 2875 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 699 1050000 140419466507423994120 := approveClipFast 4000 1312 699 1050000 75 940 3205 140419466507423994120 (by decide +kernel)
theorem e11 : Band.Earn 4000 1312 699 4670 429627358504291320 := approveClipFast 4000 1312 699 4670 75 940 3205 429627358504291320 (by decide +kernel)
theorem e12 : Band.Earn 4000 1204 602 4670 399638735144933472 := approveClipFast 4000 1204 602 4670 100 760 3310 399638735144933472 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,1050000,4670,6,694,345,630,699,602,1204,6⟩,690,694,632,10,9,0,15549,180447,2420940,409215,2220163,375277,63433,⟨3567,6,667,65,58,78,12,135,32,4006400600016,492,151⟩,⟨21100,6,667,93,311,244,17,332,73,36,887,257⟩,4392,1348,1340,154⟩
theorem ts3 : SoundFracSemi r3 2875 50600 8553 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 2851 2875 50600 8553 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 2851 2875 g0 g1 g0loss 140419466507423994120 429627358504291320 128768392275347194272 399638735144933472 g0ok g1ok g0lossok fp e10 e11 e2 e12 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2851 2875 50600 8553 552000) 33 165149734528725307 := ⟨r3,64,349,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 2875 177581188531603725 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2851 2875 50600 8553 552000) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 2875 177581188531603725 3939247148111291 [⟨33,100000000,165149734528725307⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2851 2875 50600 8553 552000) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2851 2875 50600 8553 552000) 33 165149734528725307 := ⟨r3,64,349,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2875 177581188531603725 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2851 2875 50600 8553 552000) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2875 177581188531603725 7882030423351033 [⟨33,100000000,165149734528725307⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2851 2875 50600 8553 552000) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2851 2875 50600 8553 552000) 33 165149734528725307 := ⟨r3,64,349,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2875 177581188531603725 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2851 2875 50600 8553 552000) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2875 177581188531603725 11824813698590774 [⟨33,100000000,165149734528725307⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2851 2875 50600 8553 552000) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 2851 2875 50600 8553 552000 177581188531603725 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed5 : Seed := ⟨g0,4387,4539208,4572393⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 2851 2875 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e16 : Band.Earn 4000 1312 685 1050000 141786837850835413872 := approveClipFast 4000 1312 685 1050000 75 940 3219 141786837850835413872 (by decide +kernel)
theorem e17 : Band.Earn 4000 1312 685 4387 396747658731004560 := approveClipFast 4000 1312 685 4387 75 940 3219 396747658731004560 (by decide +kernel)
theorem e18 : Band.Earn 4000 1204 602 4387 364885731546187392 := approveClipFast 4000 1204 602 4387 100 760 3310 364885731546187392 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,1050000,4387,6,685,343,630,685,602,1204,6⟩,681,685,632,8,8,0,15657,181709,1997227,337594,1849048,312547,52830,⟨4324,6,667,79,57,94,12,149,34,4006400720017,578,179⟩,⟨25576,6,667,103,339,264,18,368,79,39,983,283⟩,5413,1678,1430,164⟩
theorem ts5 : SoundFracSemi r5 2875 50600 8553 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 2851 2875 50600 8553 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 2851 2875 g0 g1 g0loss 141786837850835413872 396747658731004560 128768392275347194272 364885731546187392 g0ok g1ok g0lossok fp e16 e17 e2 e18 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2851 2875 50600 8553 474375) 31 219168189550943726 := ⟨r5,55,342,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 2875 234010825788986846 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2851 2875 50600 8553 474375) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 2875 234010825788986846 4724980771159857 [⟨31,100000000,219168189550943726⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2851 2875 50600 8553 474375) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2851 2875 50600 8553 474375) 31 219168189550943726 := ⟨r5,55,342,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2875 234010825788986846 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2851 2875 50600 8553 474375) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2875 234010825788986846 9454202995586822 [⟨31,100000000,219168189550943726⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2851 2875 50600 8553 474375) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2851 2875 50600 8553 474375) 31 219168189550943726 := ⟨r5,55,342,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2875 234010825788986846 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2851 2875 50600 8553 474375) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2875 234010825788986846 14183425220013787 [⟨31,100000000,219168189550943726⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2851 2875 50600 8553 474375) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 2851 2875 50600 8553 474375 234010825788986846 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4244,4449452,4481881⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2851 2875 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 675 1050000 142739061566721765264 := approveClipFast 4000 1312 675 1050000 75 940 3229 142739061566721765264 (by decide +kernel)
theorem e20 : Band.Earn 4000 1312 675 4244 380789263359811440 := approveClipFast 4000 1312 675 4244 75 940 3229 380789263359811440 (by decide +kernel)
theorem e21 : Band.Earn 4000 1204 602 4244 347325026547527712 := approveClipFast 4000 1204 602 4244 100 760 3310 347325026547527712 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,1050000,4244,6,679,342,629,675,602,1204,6⟩,675,679,631,8,7,0,15632,181421,1763553,298096,1645345,278115,47010,⟨4896,6,667,79,66,105,12,158,36,4007300720018,587,183⟩,⟨28965,6,667,112,345,272,19,392,84,41,1061,306⟩,5566,1736,1497,172⟩
theorem ts6 : SoundFracSemi r6 2875 50600 8553 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2851 2875 50600 8553 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2851 2875 g0 g1 g0loss 142739061566721765264 380789263359811440 128768392275347194272 347325026547527712 g0ok g1ok g0lossok fp e19 e20 e2 e21 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2851 2875 50600 8553 431250) 30 244094354480900788 := ⟨r6,50,337,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 2875 260384065988881377 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2851 2875 50600 8553 431250) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 2875 260384065988881377 5197145779240918 [⟨30,100000000,244094354480900788⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2851 2875 50600 8553 431250) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2851 2875 50600 8553 431250) 30 244094354480900788 := ⟨r6,50,337,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2875 260384065988881377 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2851 2875 50600 8553 431250) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2875 260384065988881377 10398956858091000 [⟨30,100000000,244094354480900788⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2851 2875 50600 8553 431250) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2851 2875 50600 8553 431250) 30 244094354480900788 := ⟨r6,50,337,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2875 260384065988881377 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2851 2875 50600 8553 431250) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2875 260384065988881377 15600767936941082 [⟨30,100000000,244094354480900788⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2851 2875 50600 8553 431250) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2851 2875 50600 8553 431250 260384065988881377 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨741750,154859624491452893,110905241598930818⟩,⟨646875,127209326869283467,138555539221100244⟩,⟨552000,88183677558779986,177581188531603725⟩,⟨474375,31754040301396865,234010825788986846⟩,⟨431250,5380800101502334,260384065988881377⟩]
theorem gate : doorsSemantic d0 2851 2875 50600 8553 stops := ⟨f0,f1,f3,f5,f6,trivial⟩
def ticket : Ticket := ⟨464762477555584057345,354282243384909313,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 2851 2875 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2875 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[22371],[40628,38175],[57209,56016,49264],[64674,63745,58747,43537],[69073,68261,63968,52096,38785]],[(0,431250),(431250,47749),(478999,47749),(526748,25252),(552000,22497),(574497,25252),(599749,22497),(622246,25252),(647498,22497),(669995,47749),(717744,47749),(765493,47749),(813242,47749),(860991,238745),(1099736,2130969807)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2851 2875 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2851 2875 50600 8553 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2851to2875
