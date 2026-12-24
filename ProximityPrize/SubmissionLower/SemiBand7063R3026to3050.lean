import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan3026to3050
theorem fp : FracPrice 3026 50775 9078 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3970,1308,2918,⟨1423075925,6549626073600,2420016771570,69763010411118048⟩,14303777682300⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 68928842572289280
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1020000,588101,588101⟩
def g1 : Grid := ⟨3970,1198,2899,⟨1213920000,5524800540000,1895431034400,60330645158400960⟩,12208920415488⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 3970 1198 599 1020000 121805271308593408104 := approveClipFast 3970 1198 599 1020000 99 775 3286 121805271308593408104 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5219,5217771,5254442⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 3026 3050 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 3970 1308 703 1020000 132479086741132279824 := approveClipFast 3970 1308 703 1020000 26 927 3149 132479086741132279824 (by decide +kernel)
theorem e5 : Band.Earn 3970 1308 703 5219 489441573378776664 := approveClipFast 3970 1308 703 5219 26 927 3149 489441573378776664 (by decide +kernel)
theorem e6 : Band.Earn 3970 1198 599 5219 456002197908755328 := approveClipFast 3970 1198 599 5219 100 775 3286 456002197908755328 (by decide +kernel)
def r1 : Suite := ⟨⟨3970,1308,1020000,5219,6,702,351,626,703,599,1198,6⟩,695,696,628,12,11,1,16681,173034,2954355,528205,4552226,813886,145513,⟨2881,6,662,55,56,74,11,129,26,3006000520074,438,129⟩,⟨16111,6,662,79,290,170,18,300,61,30,771,217⟩,6402,1886,1240,104⟩
theorem ts1 : SoundFracSemi r1 3050 50775 9078 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 3026 3050 50775 9078 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 3026 3050 g0 g1 g0loss 132479086741132279824 489441573378776664 121805271308593408104 456002197908755328 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 3026 3050 50775 9078 695400) 40 117853169130645726 := ⟨r1,76,351,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1759,722⟩) 3050 124985166777085127 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 3026 3050 50775 9078 695400) := schedule (strip auxSeed1 empty ⟨1759,722⟩) 3050 124985166777085127 2220533461376797 [⟨40,100000000,117853169130645726⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 3026 3050 50775 9078 695400) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3026 3050 50775 9078 695400) 40 117853169130645726 := ⟨r1,76,351,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3050 124985166777085127 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3026 3050 50775 9078 695400) := schedule (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3050 124985166777085127 4441066921970545 [⟨40,100000000,117853169130645726⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3026 3050 50775 9078 695400) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3026 3050 50775 9078 695400) 40 117853169130645726 := ⟨r1,76,351,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3050 124985166777085127 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3026 3050 50775 9078 695400) := schedule (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3050 124985166777085127 6663609915107817 [⟨40,100000000,117853169130645726⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3026 3050 50775 9078 695400) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 3026 3050 50775 9078 695400 124985166777085127 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched1_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched1_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g0,4937,5084146,5119757⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 3026 3050 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 3970 1308 693 1020000 133381306741484913264 := approveClipFast 3970 1308 693 1020000 34 919 3157 133381306741484913264 (by decide +kernel)
theorem e8 : Band.Earn 3970 1308 693 4937 456754909509641304 := approveClipFast 3970 1308 693 4937 35 919 3157 456754909509641304 (by decide +kernel)
theorem e9 : Band.Earn 3970 1198 599 4937 422280177480192528 := approveClipFast 3970 1198 599 4937 100 775 3286 422280177480192528 (by decide +kernel)
def r2 : Suite := ⟨⟨3970,1308,1020000,4937,6,695,349,626,693,599,1198,6⟩,691,695,628,11,11,0,16801,174288,2752711,492153,2656381,474931,84912,⟨3092,6,662,60,55,79,11,133,27,3006100550079,460,141⟩,⟨17292,6,662,81,309,181,18,319,61,30,802,221⟩,4264,1308,1249,134⟩
theorem ts2 : SoundFracSemi r2 3050 50775 9078 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 3026 3050 50775 9078 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 3026 3050 g0 g1 g0loss 133381306741484913264 456754909509641304 121805271308593408104 422280177480192528 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1759,722⟩) 3026 3050 50775 9078 631350) 38 141295688790521774 := ⟨r2,69,346,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1759,722⟩) 3050 149537567664161054 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1759,722⟩) 3026 3050 50775 9078 631350) := schedule (strip auxSeed2 empty ⟨1759,722⟩) 3050 149537567664161054 2579972465677948 [⟨38,100000000,141295688790521774⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1759,722⟩) 3026 3050 50775 9078 631350) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3026 3050 50775 9078 631350) 38 141295688790521774 := ⟨r2,69,346,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3050 149537567664161054 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3026 3050 50775 9078 631350) := schedule (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3050 149537567664161054 5159944930446095 [⟨38,100000000,141295688790521774⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3026 3050 50775 9078 631350) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3026 3050 50775 9078 631350) 38 141295688790521774 := ⟨r2,69,346,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3050 149537567664161054 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3026 3050 50775 9078 631350) := schedule (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3050 149537567664161054 7742252211924440 [⟨38,100000000,141295688790521774⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3026 3050 50775 9078 631350) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 3026 3050 50775 9078 631350 149537567664161054 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched2_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched2_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,4719,4969904,5004610⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 3026 3050 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e10 : Band.Earn 3970 1308 683 1020000 134271145499568278832 := approveClipFast 3970 1308 683 1020000 40 913 3162 134271145499568278832 (by decide +kernel)
theorem e11 : Band.Earn 3970 1308 683 4719 431932145118015816 := approveClipFast 3970 1308 683 4719 41 913 3162 431932145118015816 (by decide +kernel)
theorem e12 : Band.Earn 3970 1198 599 4719 396211381546055328 := approveClipFast 3970 1198 599 4719 100 775 3286 396211381546055328 (by decide +kernel)
def r3 : Suite := ⟨⟨3970,1308,1020000,4719,6,688,347,625,683,599,1198,6⟩,684,688,627,10,10,0,16835,174636,2437726,435838,2367931,423359,75691,⟨3491,6,662,65,57,88,11,144,28,3006300600086,501,151⟩,⟨19526,6,662,87,320,187,19,338,65,32,857,237⟩,4750,1432,1298,139⟩
theorem ts3 : SoundFracSemi r3 3050 50775 9078 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 3026 3050 50775 9078 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 3026 3050 g0 g1 g0loss 134271145499568278832 431932145118015816 121805271308593408104 396211381546055328 g0ok g1ok g0lossok fp e10 e11 e2 e12 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 3026 3050 50775 9078 576450) 36 162813372870166323 := ⟨r3,63,341,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1759,722⟩) 3050 172415596481435291 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 3026 3050 50775 9078 576450) := schedule (strip auxSeed3 empty ⟨1759,722⟩) 3050 172415596481435291 3021368659142601 [⟨36,100000000,162813372870166323⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 3026 3050 50775 9078 576450) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3026 3050 50775 9078 576450) 36 162813372870166323 := ⟨r3,63,341,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3050 172415596481435291 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3026 3050 50775 9078 576450) := schedule (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3050 172415596481435291 6042737317219748 [⟨36,100000000,162813372870166323⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3026 3050 50775 9078 576450) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3026 3050 50775 9078 576450) 36 162813372870166323 := ⟨r3,63,341,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3050 172415596481435291 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3026 3050 50775 9078 576450) := schedule (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3050 172415596481435291 9066840245575698 [⟨36,100000000,162813372870166323⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3026 3050 50775 9078 576450) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 3026 3050 50775 9078 576450 172415596481435291 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched3_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched3_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched3_2))⟩
def g2 : Grid := ⟨3970,1188,2898,⟨1195542425,5435566736600,1851563574630,59496166231145952⟩,12032734213800⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed4 : Seed := ⟨g0,4507,4848210,4881950⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 3026 3050 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e13 : Band.Earn 3970 1308 679 1020000 134717785854685128864 := approveClipFast 3970 1308 679 1020000 56 898 3177 134717785854685128864 (by decide +kernel)
theorem e14 : Band.Earn 3970 1308 679 4507 405791340742883592 := approveClipFast 3970 1308 679 4507 57 898 3177 405791340742883592 (by decide +kernel)
theorem e15 : Band.Earn 3970 1188 594 1020000 120396562891854721704 := approveClipFast 3970 1188 594 1020000 99 769 3291 120396562891854721704 (by decide +kernel)
theorem e16 : Band.Earn 3970 1188 594 4507 366721056288947160 := approveClipFast 3970 1188 594 4507 99 769 3291 366721056288947160 (by decide +kernel)
def r4 : Suite := ⟨⟨3970,1308,1020000,4507,6,682,343,625,679,594,1188,6⟩,678,682,627,9,9,0,17075,177140,2158360,385890,2111811,377568,67504,⟨3943,6,662,71,59,86,12,147,31,4006500650086,534,163⟩,⟨22053,6,662,94,327,177,21,351,72,35,912,258⟩,5179,1582,1348,144⟩
theorem ts4 : SoundFracSemi r4 3050 50775 9078 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 3026 3050 50775 9078 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 3026 3050 g0 g2 g0loss 134717785854685128864 405791340742883592 120396562891854721704 366721056288947160 g0ok g2ok g0lossok fp e13 e14 e15 e16 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 3026 3050 50775 9078 521550) 34 187197284189508136 := ⟨r4,57,339,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1759,722⟩) 3050 198485588726521552 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 3026 3050 50775 9078 521550) := schedule (strip auxSeed4 empty ⟨1759,722⟩) 3050 198485588726521552 3569478406800004 [⟨34,100000000,187197284189508136⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 3026 3050 50775 9078 521550) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3026 3050 50775 9078 521550) 34 187197284189508136 := ⟨r4,57,339,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3050 198485588726521552 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3026 3050 50775 9078 521550) := schedule (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3050 198485588726521552 7138956812341269 [⟨34,100000000,187197284189508136⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3026 3050 50775 9078 521550) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3026 3050 50775 9078 521550) 34 187197284189508136 := ⟨r4,57,339,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3050 198485588726521552 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3026 3050 50775 9078 521550) := schedule (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3050 198485588726521552 10711665515082119 [⟨34,100000000,187197284189508136⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3026 3050 50775 9078 521550) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 3026 3050 50775 9078 521550 198485588726521552 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched4_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched4_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4307,4722424,4755167⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 3026 3050 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e17 : Band.Earn 3970 1308 671 1020000 135473234956515651600 := approveClipFast 3970 1308 671 1020000 67 887 3188 135473234956515651600 (by decide +kernel)
theorem e18 : Band.Earn 3970 1308 671 4307 382220579647516176 := approveClipFast 3970 1308 671 4307 68 887 3188 382220579647516176 (by decide +kernel)
theorem e19 : Band.Earn 3970 1198 599 4307 346943748863190528 := approveClipFast 3970 1198 599 4307 100 775 3286 346943748863190528 (by decide +kernel)
def r5 : Suite := ⟨⟨3970,1308,1020000,4307,6,675,340,625,671,599,1198,6⟩,671,675,627,8,7,0,17256,179018,1832617,327651,1812496,324054,57937,⟨4644,6,662,79,62,100,12,168,32,4006800730100,603,181⟩,⟨25973,6,662,109,309,177,23,384,77,38,1035,293⟩,6083,1826,1430,152⟩
theorem ts5 : SoundFracSemi r5 3050 50775 9078 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 3026 3050 50775 9078 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 3026 3050 g0 g1 g0loss 135473234956515651600 382220579647516176 121805271308593408104 346943748863190528 g0ok g1ok g0lossok fp e17 e18 e2 e19 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 3026 3050 50775 9078 457500) 33 234469434979894556 := ⟨r5,50,335,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1759,722⟩) 3050 246754030818679789 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 3026 3050 50775 9078 457500) := schedule (strip auxSeed5 empty ⟨1759,722⟩) 3050 246754030818679789 3893786553316461 [⟨33,100000000,234469434979894556⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 3026 3050 50775 9078 457500) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3026 3050 50775 9078 457500) 33 234469434979894556 := ⟨r5,50,335,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3050 246754030818679789 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3026 3050 50775 9078 457500) := schedule (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3050 246754030818679789 7787573105259819 [⟨33,100000000,234469434979894556⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3026 3050 50775 9078 457500) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3026 3050 50775 9078 457500) 33 234469434979894556 := ⟨r5,50,335,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3050 246754030818679789 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3026 3050 50775 9078 457500) := schedule (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3050 246754030818679789 11684883445937966 [⟨33,100000000,234469434979894556⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3026 3050 50775 9078 457500) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 3026 3050 50775 9078 457500 246754030818679789 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched5_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched5_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4222,4665358,4697648⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 3026 3050 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 3970 1308 669 1020000 135680088857528470320 := approveClipFast 3970 1308 669 1020000 74 880 3194 135680088857528470320 (by decide +kernel)
theorem e21 : Band.Earn 3970 1308 669 4222 371698449362499744 := approveClipFast 3970 1308 669 4222 75 880 3194 371698449362499744 (by decide +kernel)
theorem e22 : Band.Earn 3970 1198 599 4222 336779310081531528 := approveClipFast 3970 1198 599 4222 100 775 3286 336779310081531528 (by decide +kernel)
def r6 : Suite := ⟨⟨3970,1308,1020000,4222,6,672,338,625,669,599,1198,6⟩,668,672,627,8,7,0,17376,180269,1700679,304062,1691439,302410,54067,⟨5004,6,662,79,67,108,12,173,33,4007400730108,608,183⟩,⟨27988,6,662,111,333,177,24,387,82,41,1050,302⟩,6183,1862,1470,156⟩
theorem ts6 : SoundFracSemi r6 3050 50775 9078 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 3026 3050 50775 9078 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 3026 3050 g0 g1 g0loss 135680088857528470320 371698449362499744 121805271308593408104 336779310081531528 g0ok g1ok g0lossok fp e20 e21 e2 e22 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 3026 3050 50775 9078 430050) 32 249814819705886501 := ⟨r6,47,334,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1759,722⟩) 3050 263219146011352795 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 3026 3050 50775 9078 430050) := schedule (strip auxSeed6 empty ⟨1759,722⟩) 3050 263219146011352795 4258602184143089 [⟨32,100000000,249814819705886501⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 3026 3050 50775 9078 430050) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3026 3050 50775 9078 430050) 32 249814819705886501 := ⟨r6,47,334,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3050 263219146011352795 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3026 3050 50775 9078 430050) := schedule (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3050 263219146011352795 8517204366784426 [⟨32,100000000,249814819705886501⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3026 3050 50775 9078 430050) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3026 3050 50775 9078 430050) 32 249814819705886501 := ⟨r6,47,334,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3050 263219146011352795 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3026 3050 50775 9078 430050) := schedule (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3050 263219146011352795 12779660488052587 [⟨32,100000000,249814819705886501⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3026 3050 50775 9078 430050) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 3026 3050 50775 9078 430050 263219146011352795 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched6_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched6_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched6_2))⟩
def stops : List Stop := [⟨695400,140847137103954584,124985166777085127⟩,⟨631350,116294736216878657,149537567664161054⟩,⟨576450,93416707399604420,172415596481435291⟩,⟨521550,67346715154518159,198485588726521552⟩,⟨457500,19078273062359922,246754030818679789⟩,⟨430050,2613157869686916,263219146011352795⟩]
theorem gate : doorsSemantic d0 3026 3050 50775 9078 stops := ⟨f1,f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨459262658905177375297,351159987137273713,1001120,[]⟩
theorem fit : fitAllPlus d0 g0loss 3026 3050 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 3050 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[17601],[34380,32720],[52479,51788,46938],[58556,58003,54244,38178],[63011,62534,59343,47158,36541],[67182,66763,63989,54039,46663,37418]],[(0,430050),(430050,27450),(457500,20299),(477799,47749),(525548,47749),(573297,47749),(621046,10304),(631350,40598),(671948,44596),(716544,58053),(774597,37445),(812042,47749),(859791,47749),(907540,190996),(1098536,2130955482)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 3026 3050 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 3026 3050 50775 9078 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan3026to3050
