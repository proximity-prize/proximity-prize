import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan889to914
theorem fp : FracPrice 889 48638 2667 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,195580,589044,589044⟩
def g1 : Grid := ⟨4520,1488,3322,⟨2096329425,10983736060600,4055735675480,133217620336416192⟩,23988151644408⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 131628013033740312
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,4800,2045983,2084230⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 889 914 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4520 1488 982 195580 37195089794803173744 := approveClipFast 4520 1488 982 195580 24 1689 3429 37195089794803173744 (by decide +kernel)
theorem e1 : Band.Earn 4520 1488 982 4800 565285047210707184 := approveClipFast 4520 1488 982 4800 24 1689 3429 565285047210707184 (by decide +kernel)
theorem e2 : Band.Earn 4520 1488 744 195580 43807243758056555904 := approveClipFast 4520 1488 744 195580 119 975 3667 43807243758056555904 (by decide +kernel)
theorem e3 : Band.Earn 4520 1488 744 4800 718759589691521664 := approveClipFast 4520 1488 744 4800 119 975 3667 718759589691521664 (by decide +kernel)
def r0 : Suite := ⟨⟨4520,1488,195580,4800,19,937,449,735,982,744,1488,5⟩,924,937,739,10,10,0,3222,211210,4551604,249581,3890477,213329,11697,⟨2756,6,754,72,39,62,12,124,26,3004100690062,535,162⟩,⟨50248,6,754,129,730,312,32,855,108,54,1626,364⟩,4520,1488,1970,179⟩
theorem ts0 : SoundFracSemi r0 914 48638 2667 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 889 914 48638 2667 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 889 914 g1 g1 g1loss 37195089794803173744 565285047210707184 43807243758056555904 718759589691521664 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨520,172⟩) 889 914 48638 2667 564852) 15 134935605212944055 := ⟨r0,202,488,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨520,172⟩) 914 180644548908303427 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨520,172⟩) 889 914 48638 2667 564852) := schedule (strip auxSeed0 empty ⟨520,172⟩) 914 180644548908303427 2510614973167876 [⟨15,100000000,134935605212944055⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨520,172⟩) 889 914 48638 2667 564852) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
theorem e4 : Band.Earn 4000 1316 886 195580 22479333155357058648 := approveClipFast 4000 1316 886 195580 14 1546 3018 22479333155357058648 (by decide +kernel)
theorem e5 : Band.Earn 4000 1316 886 4800 363539926009189368 := approveClipFast 4000 1316 886 4800 14 1546 3018 363539926009189368 (by decide +kernel)
theorem e6 : Band.Earn 4000 1316 658 195580 26883116863175157408 := approveClipFast 4000 1316 658 195580 105 862 3246 26883116863175157408 (by decide +kernel)
theorem e7 : Band.Earn 4000 1316 658 4800 466448241055524768 := approveClipFast 4000 1316 658 4800 105 862 3246 466448241055524768 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1316,195580,4800,19,845,480,663,886,658,1316,5⟩,832,845,669,9,8,0,2662,122163,2716034,148930,2364575,129658,7109,⟨3197,6,667,70,47,71,12,133,28,3005400630070,508,157⟩,⟨58295,6,667,139,786,312,32,855,108,54,1686,384⟩,4310,1332,2256,202⟩
theorem ts1 : SoundFracSemi r1 914 48638 2667 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 889 914 48638 2667 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 889 914 g0 g0 g0loss 22479333155357058648 363539926009189368 26883116863175157408 466448241055524768 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨520,172⟩ (finish auxSeed0)) 889 914 48638 2667 564852) 22 158716523371239490 := ⟨r1,182,365,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨4000,1316,195580,4800,19,845,403,652,886,658,1316,5⟩,832,845,656,10,9,0,2495,163233,3525401,193310,3036299,166491,9129,⟨2463,6,667,64,40,64,11,117,25,3004200610064,480,145⟩,⟨44912,6,667,123,634,312,32,855,108,54,1590,352⟩,4000,1316,1980,178⟩
theorem ts2 : SoundFracSemi r2 914 48638 2667 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 889 914 48638 2667 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 889 914 g0 g0 g0loss 22479333155357058648 363539926009189368 26883116863175157408 466448241055524768 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨520,172⟩ (finish auxSeed0)) 889 914 48638 2667 564852) 17 120094852679288487 := ⟨r2,193,442,t2,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨520,172⟩ (finish auxSeed0)) 914 180644548908303427 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨520,172⟩ (finish auxSeed0)) 889 914 48638 2667 564852) := schedule (strip auxSeed0 ⟨520,172⟩ (finish auxSeed0)) 914 180644548908303427 53869360235561007 [⟨22,22018607,158716523371239490⟩,⟨17,100000000,120094852679288487⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨520,172⟩ (finish auxSeed0)) 889 914 48638 2667 564852) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
theorem f0 : windowSemantic d0 889 914 48638 2667 564852 180644548908303427 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨520,172⟩ sched0_0 (WindowCoverSemantic.last ⟨520,172⟩ sched0_1)⟩
def auxSeed1 : Seed := ⟨g1,4800,2045983,2084230⟩
theorem auxSeed1s : SafePlus auxSeed1 g1loss 889 914 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r3 : Suite := ⟨⟨4520,1488,195580,4800,19,937,449,779,982,744,1488,5⟩,924,937,782,8,7,0,3131,258154,3493969,191587,3044606,166946,9154,⟨3590,6,754,87,42,70,13,142,30,3004800780070,610,189⟩,⟨65459,6,754,152,684,312,32,855,108,54,1764,410⟩,5412,1678,2249,203⟩
theorem ts3 : SoundFracSemi r3 914 48638 2667 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 889 914 48638 2667 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 889 914 g1 g1 g1loss 37195089794803173744 565285047210707184 43807243758056555904 718759589691521664 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨520,172⟩) 889 914 48638 2667 433236) 15 191649670757803024 := ⟨r3,158,488,t3,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨520,172⟩) 914 219875297223647683 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨520,172⟩) 889 914 48638 2667 433236) := schedule (strip auxSeed1 empty ⟨520,172⟩) 914 219875297223647683 2510614973167876 [⟨15,100000000,191649670757803024⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨520,172⟩) 889 914 48638 2667 433236) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def r4 : Suite := ⟨⟨4000,1316,195580,4800,19,845,498,687,886,658,1316,5⟩,832,845,692,8,7,0,2423,130706,2212251,121305,1952398,107057,5870,⟨3925,6,667,78,52,76,13,147,31,3005900700075,564,175⟩,⟨71570,6,667,155,817,312,32,855,108,54,1782,416⟩,4969,1542,2501,223⟩
theorem ts4 : SoundFracSemi r4 914 48638 2667 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 889 914 48638 2667 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 889 914 g0 g0 g0loss 22479333155357058648 363539926009189368 26883116863175157408 466448241055524768 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨520,172⟩ (finish auxSeed1)) 889 914 48638 2667 433236) 23 213911804414473545 := ⟨r4,158,347,t4,by decide +kernel⟩
def r5 : Suite := ⟨⟨4000,1316,195580,4800,19,845,480,687,886,658,1316,5⟩,832,845,692,8,7,0,2648,143089,2331464,127842,2053667,112610,6174,⟨3724,6,667,78,49,73,13,144,31,3005600700073,561,175⟩,⟨67911,6,667,151,795,312,32,855,108,54,1758,408⟩,4930,1538,2436,217⟩
theorem ts5 : SoundFracSemi r5 914 48638 2667 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 889 914 48638 2667 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 889 914 g0 g0 g0loss 22479333155357058648 363539926009189368 26883116863175157408 466448241055524768 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨520,172⟩ (finish auxSeed1)) 889 914 48638 2667 433236) 22 202521699902713429 := ⟨r5,158,365,t5,by decide +kernel⟩
def r6 : Suite := ⟨⟨4000,1316,195580,4800,19,845,407,687,886,658,1316,5⟩,832,845,691,8,7,0,2950,193308,2814939,154353,2464368,135130,7409,⟨3085,6,667,77,41,68,12,131,28,3004600690068,542,169⟩,⟨56247,6,667,139,672,312,32,855,108,54,1686,384⟩,4695,1464,2216,198⟩
theorem ts6 : SoundFracSemi r6 914 48638 2667 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 889 914 48638 2667 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 889 914 g0 g0 g0loss 22479333155357058648 363539926009189368 26883116863175157408 466448241055524768 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨520,172⟩ (finish auxSeed1)) 889 914 48638 2667 433236) 18 162337590167614686 := ⟨r6,158,438,t6,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨520,172⟩ (finish auxSeed1)) 914 219875297223647683 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨520,172⟩ (finish auxSeed1)) 889 914 48638 2667 433236) := schedule (strip auxSeed1 ⟨520,172⟩ (finish auxSeed1)) 914 219875297223647683 47412362990890536 [⟨23,4168982,213911804414473545⟩,⟨22,21081349,202521699902713429⟩,⟨18,100000000,162337590167614686⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨520,172⟩ (finish auxSeed1)) 889 914 48638 2667 433236) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,leaf1_1_2,trivial⟩
theorem f1 : windowSemantic d0 889 914 48638 2667 433236 219875297223647683 := ⟨auxSeed1,g1loss,g1ok,g1lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨520,172⟩ sched1_0 (WindowCoverSemantic.last ⟨520,172⟩ sched1_1)⟩
def auxSeed2 : Seed := ⟨g1,4800,2045983,2084230⟩
theorem auxSeed2s : SafePlus auxSeed2 g1loss 889 914 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r7 : Suite := ⟨⟨4520,1488,195580,4800,19,937,449,793,982,744,1488,5⟩,924,937,796,7,7,0,3321,273902,3157050,173112,2775146,152171,8344,⟨3973,6,754,98,41,77,13,148,31,3004600880075,673,211⟩,⟨72444,6,754,158,759,312,32,855,108,54,1800,422⟩,6202,1946,2366,212⟩
theorem ts7 : SoundFracSemi r7 914 48638 2667 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 889 914 48638 2667 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 889 914 g1 g1 g1loss 37195089794803173744 565285047210707184 43807243758056555904 718759589691521664 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨520,172⟩) 889 914 48638 2667 394848) 15 234847642172493177 := ⟨r7,144,488,t7,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨520,172⟩) 914 257509604006888302 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨520,172⟩) 889 914 48638 2667 394848) := schedule (strip auxSeed2 empty ⟨520,172⟩) 914 257509604006888302 2510614973167876 [⟨15,100000000,234847642172493177⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨520,172⟩) 889 914 48638 2667 394848) (by decide +kernel) ⟨leaf2_0_0,trivial⟩
def r8 : Suite := ⟨⟨4000,1316,195580,4800,19,845,480,701,886,658,1316,5⟩,832,845,706,7,6,0,2879,155828,2106644,115515,1871909,102643,5628,⟨4122,6,667,87,49,80,13,149,32,3005400790076,620,191⟩,⟨75158,6,667,161,772,312,32,855,108,54,1818,428⟩,5630,1736,2562,228⟩
theorem ts8 : SoundFracSemi r8 914 48638 2667 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 889 914 48638 2667 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 889 914 g0 g0 g0loss 22479333155357058648 363539926009189368 26883116863175157408 466448241055524768 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨520,172⟩ (finish auxSeed2)) 889 914 48638 2667 394848) 22 244790086661724196 := ⟨r8,144,365,t8,by decide +kernel⟩
def r9 : Suite := ⟨⟨4000,1316,195580,4800,19,845,403,701,886,658,1316,5⟩,832,845,704,7,7,0,2548,209877,2567435,140781,2266774,124295,6815,⟨3382,6,667,87,40,66,13,136,29,3004500780066,601,189⟩,⟨61669,6,667,145,719,312,32,855,108,54,1722,396⟩,5391,1696,2321,207⟩
theorem ts9 : SoundFracSemi r9 914 48638 2667 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 889 914 48638 2667 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 889 914 g0 g0 g0loss 22479333155357058648 363539926009189368 26883116863175157408 466448241055524768 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨520,172⟩ (finish auxSeed2)) 889 914 48638 2667 394848) 17 196959907777873362 := ⟨r9,144,442,t9,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨520,172⟩ (finish auxSeed2)) 914 257509604006888302 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨520,172⟩ (finish auxSeed2)) 889 914 48638 2667 394848) := schedule (strip auxSeed2 ⟨520,172⟩ (finish auxSeed2)) 914 257509604006888302 53869360235561007 [⟨22,22018607,244790086661724196⟩,⟨17,100000000,196959907777873362⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨520,172⟩ (finish auxSeed2)) 889 914 48638 2667 394848) (by decide +kernel) ⟨leaf2_1_0,leaf2_1_1,trivial⟩
theorem f2 : windowSemantic d0 889 914 48638 2667 394848 257509604006888302 := ⟨auxSeed2,g1loss,g1ok,g1lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨520,172⟩ sched2_0 (WindowCoverSemantic.last ⟨520,172⟩ sched2_1)⟩
def stops : List Stop := [⟨564852,85094554499872284,180644548908303427⟩,⟨433236,45863806184528028,219875297223647683⟩,⟨394848,8229499401287409,257509604006888302⟩]
theorem gate : doorsSemantic d0 889 914 48638 2667 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨453738574066667228641,344828584749506041,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 889 914 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 914 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[26022],[46330,43358],[56987,55079,43966]],[(0,394848),(394848,38388),(433236,9361),(442597,38388),(480985,9361),(490346,38388),(528734,9361),(538095,26757),(564852,11631),(576483,9361),(585844,26757),(612601,11631),(624232,9361),(633593,26757),(660350,11631),(671981,9361),(681342,26757),(708099,11631),(719730,9361),(729091,26757),(755848,11631),(767479,9361),(776840,26757),(803597,11631),(815228,9361),(824589,26757),(851346,11631),(862977,9361),(872338,26757),(899095,11631),(910726,9361),(920087,26757),(946844,11631),(958475,9361),(967836,26757),(994593,11631),(1006224,9361),(1015585,26757),(1042342,11631),(1053973,9361),(1063334,26757),(1090091,11631),(1101722,9361),(1111083,26757),(1137840,11631),(1149471,9361),(1158832,26757),(1185589,11631),(1197220,9361),(1206581,26757),(1233338,11631),(1244969,9361),(1254330,26757),(1281087,11631),(1292718,9361),(1302079,26757),(1328836,11631),(1340467,9361),(1349828,26757),(1376585,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 889 914 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 889 914 48638 2667 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan889to914
