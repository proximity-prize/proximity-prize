import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan439to445
theorem fp : FracPrice 439 48188 1317 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,96580,589178,589178⟩
def g1 : Grid := ⟨5483,1804,4030,⟨3736204038,23744847612318,8763941749948,349360007617273800⟩,51871725231012⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 345197468794166136
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,6013,1679804,1691188⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 439 445 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 5483 1804 1549 96580 27477243340817270472 := approveClipFast 5483 1804 1549 96580 0 3123 3802 27477243340817270472 (by decide +kernel)
theorem e1 : Band.Earn 5483 1804 1549 6013 1042469650892539656 := approveClipFast 5483 1804 1549 6013 0 2335 3802 1042469650892539656 (by decide +kernel)
theorem e2 : Band.Earn 5483 1804 1028 96580 43223103290756356848 := approveClipFast 5483 1804 1028 96580 94 1560 4323 43223103290756356848 (by decide +kernel)
theorem e3 : Band.Earn 5483 1804 1028 6013 1803135345180645456 := approveClipFast 5483 1804 1028 6013 94 1560 4323 1803135345180645456 (by decide +kernel)
def r0 : Suite := ⟨⟨5483,1804,96580,6013,37,1466,705,1128,1549,1028,1804,4⟩,1439,1466,1134,9,8,0,2544,478648,8980685,245446,7888930,215608,5892,⟨2491,6,914,93,27,64,11,117,25,2003000830064,612,195⟩,⟨91111,6,914,176,886,314,33,877,112,56,1930,462⟩,5486,1804,2697,241⟩
theorem ts0 : SoundFracSemi r0 445 48188 1317 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 439 445 48188 1317 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 439 445 g1 g1 g1loss 27477243340817270472 1042469650892539656 43223103290756356848 1803135345180645456 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨742,244⟩) 439 445 48188 1317 451230) 14 149142200562754945 := ⟨r0,338,761,t0,by decide +kernel⟩
def r1 : Suite := ⟨⟨5483,1804,96580,6013,37,1466,693,1128,1549,1028,1804,4⟩,1439,1466,1134,9,8,0,2615,492194,9127505,249458,8013326,219007,5985,⟨2451,6,914,93,26,63,11,117,25,2003000830063,612,195⟩,⟨89646,6,914,175,866,309,33,873,111,55,1920,459⟩,5483,1804,2675,239⟩
theorem ts1 : SoundFracSemi r1 445 48188 1317 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 439 445 48188 1317 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 439 445 g1 g1 g1loss 27477243340817270472 1042469650892539656 43223103290756356848 1803135345180645456 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨742,244⟩) 439 445 48188 1317 451230) 13 146779046998378813 := ⟨r1,338,773,t1,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨742,244⟩) 445 221161490164331831 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨742,244⟩) 439 445 48188 1317 451230) := schedule (strip auxSeed0 empty ⟨742,244⟩) 445 221161490164331831 7361178747338258 [⟨14,6675925,149142200562754945⟩,⟨13,100000000,146779046998378813⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨742,244⟩) 439 445 48188 1317 451230) (by decide +kernel) ⟨leaf0_0_0,leaf0_0_1,trivial⟩
def g2 : Grid := ⟨4741,1560,3485,⟨2416665482,13280401490862,4901842408320,168965789237927352⟩,29019358197720⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 166951947341544096
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e4 : Band.Earn 4741 1560 1359 96580 14934216945263560200 := approveClipFast 4741 1560 1359 96580 0 2759 3268 14934216945263560200 (by decide +kernel)
theorem e5 : Band.Earn 4741 1560 1359 6013 577852338659549616 := approveClipFast 4741 1560 1359 6013 0 2759 3268 577852338659549616 (by decide +kernel)
theorem e6 : Band.Earn 4741 1560 889 96580 24245844268335262128 := approveClipFast 4741 1560 889 96580 81 1349 3738 24245844268335262128 (by decide +kernel)
theorem e7 : Band.Earn 4741 1560 889 6013 1080138043033540056 := approveClipFast 4741 1560 889 6013 81 1349 3738 1080138043033540056 (by decide +kernel)
def r2 : Suite := ⟨⟨4741,1560,96580,6013,37,1287,634,961,1359,889,1560,4⟩,1260,1287,967,8,8,0,1684,315504,6447891,176223,5731922,156656,4281,⟨2243,6,791,90,25,58,11,110,24,2002800810058,593,189⟩,⟨82051,6,791,166,875,312,32,855,108,54,1848,438⟩,5336,1702,2753,244⟩
theorem ts2 : SoundFracSemi r2 445 48188 1317 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 439 445 48188 1317 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 439 445 g2 g2 g2loss 14934216945263560200 577852338659549616 24245844268335262128 1080138043033540056 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨742,244⟩ ⟨1483,488⟩) 439 445 48188 1317 451230) 17 143510981505717526 := ⟨r2,326,653,t2,by decide +kernel⟩
def r3 : Suite := ⟨⟨4741,1560,96580,6013,37,1287,609,949,1359,889,1560,4⟩,1260,1287,955,9,8,0,1728,323917,6974388,190613,6170347,168638,4608,⟨2074,6,791,81,26,54,11,107,23,2002900720054,536,171⟩,⟨75857,6,791,160,826,312,32,855,108,54,1812,426⟩,4741,1560,2647,235⟩
theorem ts3 : SoundFracSemi r3 445 48188 1317 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 439 445 48188 1317 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 439 445 g2 g2 g2loss 14934216945263560200 577852338659549616 24245844268335262128 1080138043033540056 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨742,244⟩ ⟨1483,488⟩) 439 445 48188 1317 451230) 16 123851104820013161 := ⟨r3,338,678,t3,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨742,244⟩ ⟨1483,488⟩) 445 221161490164331831 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨742,244⟩ ⟨1483,488⟩) 439 445 48188 1317 451230) := schedule (strip auxSeed0 ⟨742,244⟩ ⟨1483,488⟩) 445 221161490164331831 25530705700447511 [⟨17,5560970,143510981505717526⟩,⟨16,100000000,123851104820013161⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨742,244⟩ ⟨1483,488⟩) 439 445 48188 1317 451230) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
theorem e8 : Band.Earn 4000 1316 1158 96580 7423305463091705976 := approveClipFast 4000 1316 1158 96580 0 2362 2746 7423305463091705976 (by decide +kernel)
theorem e9 : Band.Earn 4000 1316 1158 6013 314343061710604776 := approveClipFast 4000 1316 1158 6013 0 2362 2746 314343061710604776 (by decide +kernel)
theorem e10 : Band.Earn 4000 1316 750 96580 12327029364188572200 := approveClipFast 4000 1316 750 96580 68 1138 3154 12327029364188572200 (by decide +kernel)
theorem e11 : Band.Earn 4000 1316 750 6013 583834206411665640 := approveClipFast 4000 1316 750 6013 68 1138 3154 583834206411665640 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1316,96580,6013,37,1100,593,847,1158,750,1316,4⟩,1073,1100,854,6,5,0,1332,216218,3183950,87018,2953267,80714,2205,⟨2727,6,667,97,28,61,12,123,26,2003100880061,648,203⟩,⟨99771,6,667,186,880,324,34,919,118,57,2032,488⟩,6218,1948,3305,285⟩
theorem ts4 : SoundFracSemi r4 445 48188 1317 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 439 445 48188 1317 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 439 445 g0 g0 g0loss 7423305463091705976 314343061710604776 12327029364188572200 583834206411665640 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1483,488⟩ (finish auxSeed0)) 439 445 48188 1317 451230) 21 214146197216126897 := ⟨r4,253,507,t4,by decide +kernel⟩
def r5 : Suite := ⟨⟨4000,1316,96580,6013,37,1100,557,829,1158,750,1316,4⟩,1073,1100,835,7,6,0,1214,226567,3695101,100988,3387136,92571,2530,⟨2350,6,667,86,27,61,11,115,25,2003100760061,568,181⟩,⟨85969,6,667,170,893,297,33,857,109,55,1874,447⟩,5213,1662,3068,266⟩
theorem ts5 : SoundFracSemi r5 445 48188 1317 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 439 445 48188 1317 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 439 445 g0 g0 g0loss 7423305463091705976 314343061710604776 12327029364188572200 583834206411665640 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1483,488⟩ (finish auxSeed0)) 439 445 48188 1317 451230) 20 163847683836109799 := ⟨r5,271,543,t5,by decide +kernel⟩
def r6 : Suite := ⟨⟨4000,1316,96580,6013,37,1100,522,762,1158,750,1316,4⟩,1073,1100,770,9,8,0,1284,183864,5027492,137403,4496402,122888,3358,⟨1727,6,667,69,25,59,10,104,22,2002900610059,467,147⟩,⟨63185,6,667,145,798,312,32,855,108,54,1722,396⟩,4003,1316,2630,231⟩
theorem ts6 : SoundFracSemi r6 445 48188 1317 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 439 445 48188 1317 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 439 445 g0 g0 g0loss 7423305463091705976 314343061710604776 12327029364188572200 583834206411665640 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1483,488⟩ (finish auxSeed0)) 439 445 48188 1317 451230) 16 103026781075632153 := ⟨r6,338,676,t6,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨1483,488⟩ (finish auxSeed0)) 445 221161490164331831 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1483,488⟩ (finish auxSeed0)) 439 445 48188 1317 451230) := schedule (strip auxSeed0 ⟨1483,488⟩ (finish auxSeed0)) 445 221161490164331831 108983561367244688 [⟨21,4548449,214146197216126897⟩,⟨20,23043752,163847683836109799⟩,⟨16,100000000,103026781075632153⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1483,488⟩ (finish auxSeed0)) 439 445 48188 1317 451230) (by decide +kernel) ⟨leaf0_2_0,leaf0_2_1,leaf0_2_2,trivial⟩
theorem f0 : windowSemantic d0 439 445 48188 1317 451230 221161490164331831 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨742,244⟩ sched0_0 (WindowCoverSemantic.more ⟨742,244⟩ ⟨1483,488⟩ sched0_1 (WindowCoverSemantic.last ⟨1483,488⟩ sched0_2))⟩
def auxSeed1 : Seed := ⟨g1,6013,1679804,1691188⟩
theorem auxSeed1s : SafePlus auxSeed1 g1loss 439 445 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r7 : Suite := ⟨⟨5483,1804,96580,6013,37,1466,705,1203,1549,1028,1804,4⟩,1439,1466,1207,7,6,0,2263,600735,6817348,186321,6139072,167783,4585,⟨3281,6,914,116,28,72,12,133,29,2003101050071,760,241⟩,⟨120023,6,914,207,910,350,36,1001,130,61,2240,542⟩,7457,2366,3096,274⟩
theorem ts7 : SoundFracSemi r7 445 48188 1317 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 439 445 48188 1317 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 439 445 g1 g1 g1loss 27477243340817270472 1042469650892539656 43223103290756356848 1803135345180645456 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨742,244⟩) 439 445 48188 1317 351105) 14 237945641047753182 := ⟨r7,263,761,t7,by decide +kernel⟩
def r8 : Suite := ⟨⟨5483,1804,96580,6013,37,1466,693,1203,1549,1028,1804,4⟩,1439,1466,1207,7,6,0,2317,615182,6928800,189367,6235876,170429,4657,⟨3228,6,914,116,28,71,12,133,29,2003101040070,754,241⟩,⟨118092,6,914,206,892,345,36,991,129,61,2224,539⟩,7383,2360,3071,272⟩
theorem ts8 : SoundFracSemi r8 445 48188 1317 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 439 445 48188 1317 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 439 445 g1 g1 g1loss 27477243340817270472 1042469650892539656 43223103290756356848 1803135345180645456 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨742,244⟩) 439 445 48188 1317 351105) 13 233206608591390294 := ⟨r8,263,773,t8,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨742,244⟩) 445 263140955528739963 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨742,244⟩) 439 445 48188 1317 351105) := schedule (strip auxSeed1 empty ⟨742,244⟩) 445 263140955528739963 7361178747338258 [⟨14,6675925,237945641047753182⟩,⟨13,100000000,233206608591390294⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨742,244⟩) 439 445 48188 1317 351105) (by decide +kernel) ⟨leaf1_0_0,leaf1_0_1,trivial⟩
def r9 : Suite := ⟨⟨4741,1560,96580,6013,37,1287,671,1024,1359,889,1560,4⟩,1260,1287,1030,7,6,0,1933,362813,4790571,130928,4362991,119242,3258,⟨3019,6,791,101,30,67,12,130,28,3003300910067,673,213⟩,⟨110437,6,791,194,970,340,35,960,124,59,2121,510⟩,6420,2032,3194,280⟩
theorem ts9 : SoundFracSemi r9 445 48188 1317 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 439 445 48188 1317 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 439 445 g2 g2 g2loss 14934216945263560200 577852338659549616 24245844268335262128 1080138043033540056 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨742,244⟩ ⟨1483,488⟩) 439 445 48188 1317 351105) 18 216339020969197552 := ⟨r9,263,616,t9,by decide +kernel⟩
def r10 : Suite := ⟨⟨4741,1560,96580,6013,37,1287,634,1024,1359,889,1560,4⟩,1260,1287,1029,7,6,0,1822,400734,5091033,139140,4624642,126393,3454,⟨2841,6,791,101,28,63,12,127,27,2003100910063,670,211⟩,⟨103919,6,791,189,918,321,35,934,120,58,2065,496⟩,6362,2004,3098,271⟩
theorem ts10 : SoundFracSemi r10 445 48188 1317 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t10 : PreparedSemantic r10 439 445 48188 1317 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r10 439 445 g2 g2 g2loss 14934216945263560200 577852338659549616 24245844268335262128 1080138043033540056 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts10.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨742,244⟩ ⟨1483,488⟩) 439 445 48188 1317 351105) 17 202091774571106945 := ⟨r10,263,653,t10,by decide +kernel⟩
def r11 : Suite := ⟨⟨4741,1560,96580,6013,37,1287,609,1024,1359,889,1560,4⟩,1260,1287,1029,7,6,0,1937,426357,5294343,144696,4801691,131232,3586,⟨2732,6,791,101,27,61,12,123,26,2003000910061,666,211⟩,⟨99929,6,791,187,863,325,34,920,118,57,2039,490⟩,6308,2000,3038,266⟩
theorem ts11 : SoundFracSemi r11 445 48188 1317 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t11 : PreparedSemantic r11 439 445 48188 1317 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r11 439 445 g2 g2 g2loss 14934216945263560200 577852338659549616 24245844268335262128 1080138043033540056 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts11.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨742,244⟩ ⟨1483,488⟩) 439 445 48188 1317 351105) 16 193863143566302945 := ⟨r11,263,678,t11,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨742,244⟩ ⟨1483,488⟩) 445 263140955528739963 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨742,244⟩ ⟨1483,488⟩) 439 445 48188 1317 351105) := schedule (strip auxSeed1 ⟨742,244⟩ ⟨1483,488⟩) 445 263140955528739963 21707985952035265 [⟨18,5267775,216339020969197552⟩,⟨17,10561466,202091774571106945⟩,⟨16,100000000,193863143566302945⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨742,244⟩ ⟨1483,488⟩) 439 445 48188 1317 351105) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,leaf1_1_2,trivial⟩
def r12 : Suite := ⟨⟨4000,1316,96580,6013,37,1100,630,865,1158,750,1316,4⟩,1073,1100,872,6,5,0,1261,204355,2704696,73920,2543128,69504,1899,⟨3210,6,667,98,33,71,12,133,28,3003700880070,658,207⟩,⟨117449,6,667,199,1037,343,36,989,128,61,2180,524⟩,6432,2024,3586,308⟩
theorem ts12 : SoundFracSemi r12 445 48188 1317 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t12 : PreparedSemantic r12 439 445 48188 1317 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r12 439 445 g0 g0 g0loss 7423305463091705976 314343061710604776 12327029364188572200 583834206411665640 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts12.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1483,488⟩ (finish auxSeed1)) 439 445 48188 1317 351105) 22 256277173857213123 := ⟨r12,235,470,t12,by decide +kernel⟩
theorem leaf1_2_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1483,488⟩ (finish auxSeed1)) 439 445 48188 1317 351105) 21 214146197216126897 := ⟨r4,253,507,t4,by decide +kernel⟩
def r13 : Suite := ⟨⟨4000,1316,96580,6013,37,1100,522,837,1158,750,1316,4⟩,1073,1100,842,7,6,0,1207,264781,3816431,104304,3499047,95630,2613,⟨2275,6,667,85,27,59,11,111,24,2003000760059,564,179⟩,⟨83236,6,667,168,852,312,32,855,108,54,1860,442⟩,5166,1640,3019,262⟩
theorem ts13 : SoundFracSemi r13 445 48188 1317 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t13 : PreparedSemantic r13 439 445 48188 1317 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r13 439 445 g0 g0 g0loss 7423305463091705976 314343061710604776 12327029364188572200 583834206411665640 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts13.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1483,488⟩ (finish auxSeed1)) 439 445 48188 1317 351105) 19 157021940662830300 := ⟨r13,263,578,t13,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨1483,488⟩ (finish auxSeed1)) 445 263140955528739963 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1483,488⟩ (finish auxSeed1)) 439 445 48188 1317 351105) := schedule (strip auxSeed1 ⟨1483,488⟩ (finish auxSeed1)) 445 263140955528739963 95377411148057980 [⟨22,4350452,256277173857213123⟩,⟨21,13108822,214146197216126897⟩,⟨19,100000000,157021940662830300⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1483,488⟩ (finish auxSeed1)) 439 445 48188 1317 351105) (by decide +kernel) ⟨leaf1_2_0,leaf1_2_1,leaf1_2_2,trivial⟩
theorem f1 : windowSemantic d0 439 445 48188 1317 351105 263140955528739963 := ⟨auxSeed1,g1loss,g1ok,g1lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨742,244⟩ sched1_0 (WindowCoverSemantic.more ⟨742,244⟩ ⟨1483,488⟩ sched1_1 (WindowCoverSemantic.last ⟨1483,488⟩ sched1_2))⟩
def stops : List Stop := [⟨451230,44577613243843880,221161490164331831⟩,⟨351105,2598147879435748,263140955528739963⟩]
theorem gate : doorsSemantic d0 439 445 48188 1317 stops := ⟨f0,f1,trivial⟩
def ticket : Ticket := ⟨450519822213010256449,342382724678338129,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 439 445 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 445 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[17683],[46000,45083]],[(0,351105),(351105,47749),(398854,47749),(446603,4627),(451230,43122),(494352,4627),(498979,43122),(542101,4627),(546728,43122),(589850,4627),(594477,43122),(637599,4627),(642226,43122),(685348,4627),(689975,43122),(733097,4627),(737724,43122),(780846,4627),(785473,43122),(828595,4627),(833222,43122),(876344,4627),(880971,43122),(924093,4627),(928720,43122),(971842,4627),(976469,43122),(1019591,4627),(1024218,43122),(1067340,4627),(1071967,43122),(1115089,4627),(1119716,43122),(1162838,4627),(1167465,43122),(1210587,4627),(1215214,43122),(1258336,4627),(1262963,43122),(1306085,4627),(1310712,43122),(1353834,4627),(1358461,43122),(1401583,4627),(1406210,43122),(1449332,4627),(1453959,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 439 445 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 439 445 48188 1317 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan439to445
