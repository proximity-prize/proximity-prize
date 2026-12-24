import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2976to3000
theorem fp : FracPrice 2976 50725 8928 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3970,1308,2918,⟨1423075925,6549626073600,2420016771570,69763010411118048⟩,14303777682300⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 68928842572289280
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1010000,588141,588141⟩
def g1 : Grid := ⟨3970,1188,2898,⟨1195542425,5435566736600,1851563574630,59496166231145952⟩,12032734213800⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 3970 1188 594 1010000 119214576981212641704 := approveClipFast 3970 1188 594 1010000 99 769 3291 119214576981212641704 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5254,5156699,5193494⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 2976 3000 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 3970 1308 715 1010000 130183677747872523792 := approveClipFast 3970 1308 715 1010000 40 913 3162 130183677747872523792 (by decide +kernel)
theorem e5 : Band.Earn 3970 1308 715 5254 489357066922158240 := approveClipFast 3970 1308 715 5254 41 913 3162 489357066922158240 (by decide +kernel)
theorem e6 : Band.Earn 3970 1188 594 5254 455015403813910536 := approveClipFast 3970 1188 594 5254 99 769 3291 455015403813910536 (by decide +kernel)
def r1 : Suite := ⟨⟨3970,1308,1010000,5254,6,704,347,626,715,594,1188,6⟩,697,698,628,12,12,1,16401,175542,3050514,536914,4667730,821557,144600,⟨2790,6,662,55,54,71,11,132,25,3005900510071,435,129⟩,⟨15850,6,662,77,301,167,18,304,59,30,763,211⟩,6309,1872,1234,104⟩
theorem ts1 : SoundFracSemi r1 3000 50725 8928 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 2976 3000 50725 8928 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 2976 3000 g0 g1 g0loss 130183677747872523792 489357066922158240 119214576981212641704 455015403813910536 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 2976 3000 50725 8928 702000) 38 114765915834072774 := ⟨r1,78,357,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1759,722⟩) 3000 123001870550045052 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 2976 3000 50725 8928 702000) := schedule (strip auxSeed1 empty ⟨1759,722⟩) 3000 123001870550045052 2578049312391080 [⟨38,100000000,114765915834072774⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 2976 3000 50725 8928 702000) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 2976 3000 50725 8928 702000) 38 114765915834072774 := ⟨r1,78,357,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3000 123001870550045052 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 2976 3000 50725 8928 702000) := schedule (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3000 123001870550045052 5156098623873038 [⟨38,100000000,114765915834072774⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 2976 3000 50725 8928 702000) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 2976 3000 50725 8928 702000) 38 114765915834072774 := ⟨r1,78,357,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3000 123001870550045052 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 2976 3000 50725 8928 702000) := schedule (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3000 123001870550045052 7736481011654980 [⟨38,100000000,114765915834072774⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 2976 3000 50725 8928 702000) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 2976 3000 50725 8928 702000 123001870550045052 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched1_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched1_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g0,4970,5026104,5061846⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 2976 3000 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 3970 1308 701 1010000 131419059202114164288 := approveClipFast 3970 1308 701 1010000 40 913 3162 131419059202114164288 (by decide +kernel)
theorem e8 : Band.Earn 3970 1308 701 4970 458184365557589304 := approveClipFast 3970 1308 701 4970 41 913 3162 458184365557589304 (by decide +kernel)
theorem e9 : Band.Earn 3970 1188 594 4970 421447003951675464 := approveClipFast 3970 1188 594 4970 99 769 3291 421447003951675464 (by decide +kernel)
def r2 : Suite := ⟨⟨3970,1308,1010000,4970,6,697,347,626,701,594,1188,6⟩,689,691,628,11,10,1,16401,175542,2614782,460222,4661258,820418,144400,⟨3255,6,662,60,58,83,11,143,27,4006400550083,470,141⟩,⟨18491,6,662,86,299,177,19,329,64,31,842,234⟩,8066,2420,1296,102⟩
theorem ts2 : SoundFracSemi r2 3000 50725 8928 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 2976 3000 50725 8928 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 2976 3000 g0 g1 g0loss 131419059202114164288 458184365557589304 119214576981212641704 421447003951675464 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1759,722⟩) 2976 3000 50725 8928 639000) 37 133595629856254483 := ⟨r2,71,350,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1759,722⟩) 3000 142475823332892482 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1759,722⟩) 2976 3000 50725 8928 639000) := schedule (strip auxSeed2 empty ⟨1759,722⟩) 3000 142475823332892482 2786982562358334 [⟨37,100000000,133595629856254483⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1759,722⟩) 2976 3000 50725 8928 639000) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 2976 3000 50725 8928 639000) 37 133595629856254483 := ⟨r2,71,350,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3000 142475823332892482 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 2976 3000 50725 8928 639000) := schedule (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3000 142475823332892482 5573965123733867 [⟨37,100000000,133595629856254483⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 2976 3000 50725 8928 639000) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 2976 3000 50725 8928 639000) 37 133595629856254483 := ⟨r2,71,350,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3000 142475823332892482 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 2976 3000 50725 8928 639000) := schedule (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3000 142475823332892482 8363469841273541 [⟨37,100000000,133595629856254483⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 2976 3000 50725 8928 639000) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 2976 3000 50725 8928 639000 142475823332892482 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched2_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched2_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,4750,4914207,4949047⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 2976 3000 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e10 : Band.Earn 3970 1308 687 1010000 132617324160994808376 := approveClipFast 3970 1308 687 1010000 40 913 3162 132617324160994808376 (by decide +kernel)
theorem e11 : Band.Earn 3970 1308 687 4750 434593853627821560 := approveClipFast 3970 1308 687 4750 41 913 3162 434593853627821560 (by decide +kernel)
theorem e12 : Band.Earn 3970 1188 594 4750 395443313917549704 := approveClipFast 3970 1188 594 4750 99 769 3291 395443313917549704 (by decide +kernel)
def r3 : Suite := ⟨⟨3970,1308,1010000,4750,6,690,347,625,687,594,1188,6⟩,686,690,627,11,10,0,16316,174636,2498698,439790,2384508,419692,73869,⟨3406,6,662,60,61,86,11,145,27,4006600560085,478,143⟩,⟨19350,6,662,87,315,185,19,335,65,32,854,237⟩,4405,1318,1296,140⟩
theorem ts3 : SoundFracSemi r3 3000 50725 8928 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 2976 3000 50725 8928 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 2976 3000 g0 g1 g0loss 132617324160994808376 434593853627821560 119214576981212641704 395443313917549704 g0ok g1ok g0lossok fp e10 e11 e2 e12 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 2976 3000 50725 8928 585000) 36 153329187442394622 := ⟨r3,65,343,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1759,722⟩) 3000 162924482543758045 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 2976 3000 50725 8928 585000) := schedule (strip auxSeed3 empty ⟨1759,722⟩) 3000 162924482543758045 3019116481979873 [⟨36,100000000,153329187442394622⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 2976 3000 50725 8928 585000) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 2976 3000 50725 8928 585000) 36 153329187442394622 := ⟨r3,65,343,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3000 162924482543758045 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 2976 3000 50725 8928 585000) := schedule (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3000 162924482543758045 6038232962895085 [⟨36,100000000,153329187442394622⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 2976 3000 50725 8928 585000) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 2976 3000 50725 8928 585000) 36 153329187442394622 := ⟨r3,65,343,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3000 162924482543758045 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 2976 3000 50725 8928 585000) := schedule (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3000 162924482543758045 9060081675919723 [⟨36,100000000,153329187442394622⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 2976 3000 50725 8928 585000) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 2976 3000 50725 8928 585000 162924482543758045 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched3_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched3_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched3_2))⟩
def g2 : Grid := ⟨3970,1206,2900,⟨1228700288,5596664692184,1930977724752,61001029108954464⟩,12352583209716⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed4 : Seed := ⟨g0,4543,4799029,4832939⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 2976 3000 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e13 : Band.Earn 3970 1308 683 1010000 133048627661390192136 := approveClipFast 3970 1308 683 1010000 56 898 3177 133048627661390192136 (by decide +kernel)
theorem e14 : Band.Earn 3970 1308 683 4543 409151739913882200 := approveClipFast 3970 1308 683 4543 57 898 3177 409151739913882200 (by decide +kernel)
theorem e15 : Band.Earn 3970 1206 603 1010000 121723731890737320312 := approveClipFast 3970 1206 603 1010000 100 782 3281 121723731890737320312 (by decide +kernel)
theorem e16 : Band.Earn 3970 1206 603 4543 378502526573101728 := approveClipFast 3970 1206 603 4543 101 782 3281 378502526573101728 (by decide +kernel)
def r4 : Suite := ⟨⟨3970,1308,1010000,4543,6,684,343,626,683,603,1206,6⟩,680,684,628,9,9,0,16634,178050,2179888,383677,2097089,369104,64965,⟨3904,6,662,71,58,85,12,150,31,4006500640085,534,163⟩,⟨22180,6,662,94,330,165,22,349,72,35,910,258⟩,5091,1554,1357,146⟩
theorem ts4 : SoundFracSemi r4 3000 50725 8928 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 2976 3000 50725 8928 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 2976 3000 g0 g2 g0loss 133048627661390192136 409151739913882200 121723731890737320312 378502526573101728 g0ok g2ok g0lossok fp e13 e14 e15 e16 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 2976 3000 50725 8928 522000) 34 187454537687076786 := ⟨r4,58,341,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1759,722⟩) 3000 198734667658123036 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 2976 3000 50725 8928 522000) := schedule (strip auxSeed4 empty ⟨1759,722⟩) 3000 198734667658123036 3566817659748723 [⟨34,100000000,187454537687076786⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 2976 3000 50725 8928 522000) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 2976 3000 50725 8928 522000) 34 187454537687076786 := ⟨r4,58,341,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3000 198734667658123036 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 2976 3000 50725 8928 522000) := schedule (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3000 198734667658123036 7133635318239644 [⟨34,100000000,187454537687076786⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 2976 3000 50725 8928 522000) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 2976 3000 50725 8928 522000) 34 187454537687076786 := ⟨r4,58,341,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3000 198734667658123036 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 2976 3000 50725 8928 522000) := schedule (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3000 198734667658123036 10703680866014268 [⟨34,100000000,187454537687076786⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 2976 3000 50725 8928 522000) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 2976 3000 50725 8928 522000 198734667658123036 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched4_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched4_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4305,4652916,4685648⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 2976 3000 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e17 : Band.Earn 3970 1308 671 1010000 134128183834983505104 := approveClipFast 3970 1308 671 1010000 64 890 3185 134128183834983505104 (by decide +kernel)
theorem e18 : Band.Earn 3970 1308 671 4305 381889431648447048 := approveClipFast 3970 1308 671 4305 65 890 3185 381889431648447048 (by decide +kernel)
theorem e19 : Band.Earn 3970 1188 594 4305 342844940893977144 := approveClipFast 3970 1188 594 4305 99 769 3291 342844940893977144 (by decide +kernel)
def r5 : Suite := ⟨⟨3970,1308,1010000,4305,6,676,341,625,671,594,1188,6⟩,672,676,627,8,7,0,16666,178392,1841837,324177,1790552,315151,55469,⟨4621,6,662,79,62,100,12,171,31,4006600740100,612,179⟩,⟨26251,6,662,109,314,179,23,384,77,38,1035,293⟩,6073,1778,1437,155⟩
theorem ts5 : SoundFracSemi r5 3000 50725 8928 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 2976 3000 50725 8928 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 2976 3000 g0 g1 g0loss 134128183834983505104 381889431648447048 119214576981212641704 342844940893977144 g0ok g1ok g0lossok fp e17 e18 e2 e19 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 2976 3000 50725 8928 459000) 32 234218216552085275 := ⟨r5,51,335,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1759,722⟩) 3000 247612803056804737 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 2976 3000 50725 8928 459000) := schedule (strip auxSeed5 empty ⟨1759,722⟩) 3000 247612803056804737 4255427753060258 [⟨32,100000000,234218216552085275⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 2976 3000 50725 8928 459000) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 2976 3000 50725 8928 459000) 32 234218216552085275 := ⟨r5,51,335,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3000 247612803056804737 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 2976 3000 50725 8928 459000) := schedule (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3000 247612803056804737 8510855504619883 [⟨32,100000000,234218216552085275⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 2976 3000 50725 8928 459000) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 2976 3000 50725 8928 459000) 32 234218216552085275 := ⟨r5,51,335,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3000 247612803056804737 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 2976 3000 50725 8928 459000) := schedule (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3000 247612803056804737 12770134322018024 [⟨32,100000000,234218216552085275⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 2976 3000 50725 8928 459000) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 2976 3000 50725 8928 459000 247612803056804737 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched5_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched5_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched5_2))⟩
def g3 : Grid := ⟨3970,1180,2896,⟨1180919061,5364658106880,1816920726450,58831395280518624⟩,11880886930992⟩
theorem g3ok : Ready g3 := Ready.ok _ (by decide +kernel)
def auxSeed6 : Seed := ⟨g0,4218,4595390,4627658⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2976 3000 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 3970 1308 663 1010000 134784070652992558392 := approveClipFast 3970 1308 663 1010000 60 894 3182 134784070652992558392 (by decide +kernel)
theorem e21 : Band.Earn 3970 1308 663 4218 372758791085982792 := approveClipFast 3970 1308 663 4218 61 894 3182 372758791085982792 (by decide +kernel)
theorem e22 : Band.Earn 3970 1180 590 1010000 118097336376140215104 := approveClipFast 3970 1180 590 1010000 98 762 3296 118097336376140215104 (by decide +kernel)
theorem e23 : Band.Earn 3970 1180 590 4218 329567183213470128 := approveClipFast 3970 1180 590 4218 99 762 3296 329567183213470128 (by decide +kernel)
def r6 : Suite := ⟨⟨3970,1308,1010000,4218,6,672,341,624,663,590,1180,6⟩,668,672,626,8,7,0,16581,177482,1693408,298053,1655343,291353,51280,⟨5026,6,662,79,67,108,12,175,33,4007400730108,610,183⟩,⟨28552,6,662,111,344,169,25,387,84,41,1050,304⟩,6099,1830,1484,160⟩
theorem ts6 : SoundFracSemi r6 3000 50725 8928 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2976 3000 50725 8928 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2976 3000 g0 g3 g0loss 134784070652992558392 372758791085982792 118097336376140215104 329567183213470128 g0ok g3ok g0lossok fp e20 e21 e22 e23 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 2976 3000 50725 8928 432000) 32 251817201940762273 := ⟨r6,48,331,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1759,722⟩) 3000 265211788445481735 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 2976 3000 50725 8928 432000) := schedule (strip auxSeed6 empty ⟨1759,722⟩) 3000 265211788445481735 4255427753060258 [⟨32,100000000,251817201940762273⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 2976 3000 50725 8928 432000) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 2976 3000 50725 8928 432000) 32 251817201940762273 := ⟨r6,48,331,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3000 265211788445481735 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 2976 3000 50725 8928 432000) := schedule (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3000 265211788445481735 8510855504619883 [⟨32,100000000,251817201940762273⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 2976 3000 50725 8928 432000) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 2976 3000 50725 8928 432000) 32 251817201940762273 := ⟨r6,48,331,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3000 265211788445481735 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 2976 3000 50725 8928 432000) := schedule (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3000 265211788445481735 12770134322018024 [⟨32,100000000,251817201940762273⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 2976 3000 50725 8928 432000) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2976 3000 50725 8928 432000 265211788445481735 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched6_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched6_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched6_2))⟩
def stops : List Stop := [⟨702000,142830433330994659,123001870550045052⟩,⟨639000,123356480548147229,142475823332892482⟩,⟨585000,102907821337281666,162924482543758045⟩,⟨522000,67097636222916675,198734667658123036⟩,⟨459000,18219500824234974,247612803056804737⟩,⟨432000,620515435557976,265211788445481735⟩]
theorem gate : doorsSemantic d0 2976 3000 50725 8928 stops := ⟨f1,f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨458920317076433508097,350898257910405313,1001120,[]⟩
theorem fit : fitAllPlus d0 g0loss 2976 3000 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 3000 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[10808],[33861,33469],[52427,52264,47148],[60499,60377,56679,42478],[64283,64174,60935,49422,35199],[67514,67416,64501,54597,44055,34626]],[(0,432000),(432000,27000),(459000,20749),(479749,27000),(506749,20749),(527498,27000),(554498,20749),(575247,27000),(602247,20749),(622996,27000),(649996,20749),(670745,31255),(702000,16494),(718494,31255),(749749,16494),(766243,47749),(813992,47749),(861741,47749),(909490,190996),(1100486,2130954931)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2976 3000 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2976 3000 50725 8928 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2976to3000
