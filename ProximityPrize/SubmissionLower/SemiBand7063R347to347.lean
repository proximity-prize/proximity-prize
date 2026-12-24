import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan347to347
theorem fp : FracPrice 347 48096 1041 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3980,1310,2925,⟨1431297536,6603199305600,2437793776800,70530502451161728⟩,14421141912660⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 69688895484338232
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,74000,585929,585929⟩
def g1 : Grid := ⟨6587,2168,4841,⟨6479446400,49472857080500,18265809394280,874281052734423936⟩,108035852489868⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 863860411481948616
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,7150,1817444,1817444⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 347 347 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 6587 2168 2076 74000 31523753638652279328 := approveClipFast 6587 2168 2076 74000 0 4396 4353 31523753638652279328 (by decide +kernel)
theorem e1 : Band.Earn 6587 2168 2076 7150 1855583118734411592 := approveClipFast 6587 2168 2076 7150 0 2732 4353 1855583118734411592 (by decide +kernel)
theorem e2 : Band.Earn 6587 2168 1466 74000 60455259995246021520 := approveClipFast 6587 2168 1466 74000 21 2566 4963 60455259995246021520 (by decide +kernel)
theorem e3 : Band.Earn 6587 2168 1466 7150 3734363486964147120 := approveClipFast 6587 2168 1466 7150 21 2566 4963 3734363486964147120 (by decide +kernel)
def r0 : Suite := ⟨⟨6587,2168,74000,7150,47,1979,943,1537,2076,1466,2168,4⟩,1945,1979,1542,9,8,0,2596,915018,17209201,372479,14857645,321582,6960,⟨2255,6,1098,111,20,59,11,111,24,2002201010059,714,229⟩,⟨104162,6,1098,193,845,500,48,1800,200,100,2955,584⟩,6587,2168,2869,255⟩
theorem ts0 : SoundFracSemi r0 347 48096 1041 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 347 347 48096 1041 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 347 347 g1 g1 g1loss 31523753638652279328 1855583118734411592 60455259995246021520 3734363486964147120 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 347 347 48096 1041 460122) 15 163208457831914935 := ⟨r0,442,1036,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨340,112⟩) 347 215515926338956587 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 347 347 48096 1041 460122) := schedule (strip auxSeed0 empty ⟨340,112⟩) 347 215515926338956587 1554547601213199 [⟨15,100000000,163208457831914935⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 347 347 48096 1041 460122) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
def g2 : Grid := ⟨6247,2056,4592,⟨5527150020,40023159194760,14776205593800,670806514722329328⟩,87442127505000⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 662810562384707352
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e4 : Band.Earn 6247 2056 1978 74000 25118307986913820512 := approveClipFast 6247 2056 1978 74000 0 4197 4119 25118307986913820512 (by decide +kernel)
theorem e5 : Band.Earn 6247 2056 1978 7150 1544744728738034136 := approveClipFast 6247 2056 1978 7150 0 2960 4119 1544744728738034136 (by decide +kernel)
theorem e6 : Band.Earn 6247 2056 1390 74000 49016128557346957728 := approveClipFast 6247 2056 1390 74000 20 2433 4707 49016128557346957728 (by decide +kernel)
theorem e7 : Band.Earn 6247 2056 1390 7150 3119338254743353728 := approveClipFast 6247 2056 1390 7150 20 2433 4707 3119338254743353728 (by decide +kernel)
def r1 : Suite := ⟨⟨6247,2056,74000,7150,47,1887,927,1445,1978,1390,2056,4⟩,1853,1887,1451,9,8,0,2493,750398,15151659,327945,13127679,284138,6149,⟨2185,6,1042,106,20,57,11,111,23,2002300960057,684,219⟩,⟨100908,6,1042,188,866,500,48,1800,200,100,2925,574⟩,6247,2056,2900,257⟩
theorem ts1 : SoundFracSemi r1 347 48096 1041 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 347 347 48096 1041 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 347 347 g2 g2 g2loss 25118307986913820512 1544744728738034136 49016128557346957728 3119338254743353728 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 347 347 48096 1041 460122) 17 157810659125799825 := ⟨r1,442,960,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨6247,2056,74000,7150,47,1887,900,1445,1978,1390,2056,4⟩,1853,1887,1450,9,8,0,2241,789437,15593442,337507,13496891,292129,6322,⟨2123,6,1042,106,20,56,11,109,23,2002200960056,682,219⟩,⟨98049,6,1042,186,841,500,48,1800,200,100,2913,570⟩,6247,2056,2858,253⟩
theorem ts2 : SoundFracSemi r2 347 48096 1041 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 347 347 48096 1041 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 347 347 g2 g2 g2loss 25118307986913820512 1544744728738034136 49016128557346957728 3119338254743353728 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 347 347 48096 1041 460122) 16 153445848321150275 := ⟨r2,442,987,t2,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 347 215515926338956587 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 347 347 48096 1041 460122) := schedule (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 347 215515926338956587 6736036913618245 [⟨17,5560970,157810659125799825⟩,⟨16,100000000,153445848321150275⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 347 347 48096 1041 460122) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
def g3 : Grid := ⟨5737,1888,4217,⟨4281161850,28469526860250,10509854967360,438238448727888312⟩,62198724428280⟩
theorem g3ok : Ready g3 := Ready.ok _ (by decide +kernel)
def g3loss : ℤ := 433014801266695152
theorem g3lossok : GoodLoss g3 g3loss := checkLossFull_ok _ _ g3ok (by decide +kernel)
theorem e8 : Band.Earn 5737 1888 1828 74000 17495096825959336224 := approveClipFast 5737 1888 1828 74000 0 3889 3771 17495096825959336224 (by decide +kernel)
theorem e9 : Band.Earn 5737 1888 1828 7150 1107670467870462168 := approveClipFast 5737 1888 1828 7150 0 3302 3771 1107670467870462168 (by decide +kernel)
theorem e10 : Band.Earn 5737 1888 1276 74000 34987236634013210064 := approveClipFast 5737 1888 1276 74000 18 2233 4323 34987236634013210064 (by decide +kernel)
theorem e11 : Band.Earn 5737 1888 1276 7150 2324181270637556064 := approveClipFast 5737 1888 1276 7150 18 2233 4323 2324181270637556064 (by decide +kernel)
def r3 : Suite := ⟨⟨5737,1888,74000,7150,47,1747,879,1313,1828,1276,1888,4⟩,1713,1747,1319,9,8,0,1903,571532,12367953,267694,10790104,233543,5054,⟨2073,6,957,97,21,54,11,107,23,2002300890054,638,201⟩,⟨95734,6,957,181,891,500,48,1800,200,100,2883,560⟩,5737,1888,2947,260⟩
theorem ts3 : SoundFracSemi r3 347 48096 1041 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 347 347 48096 1041 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 347 347 g3 g3 g3loss 17495096825959336224 1107670467870462168 34987236634013210064 2324181270637556064 g3ok g3ok g3lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1837,606⟩) 347 347 48096 1041 460122) 19 149111779859781082 := ⟨r3,434,868,t3,by decide +kernel⟩
def r4 : Suite := ⟨⟨5737,1888,74000,7150,47,1747,834,1305,1828,1276,1888,4⟩,1713,1747,1311,9,8,0,2050,616370,13295981,287781,11558696,250178,5414,⟨1928,6,957,97,20,59,10,104,22,2002100890059,635,199⟩,⟨89052,6,957,176,825,500,48,1800,200,100,2853,550⟩,5737,1888,2842,251⟩
theorem ts4 : SoundFracSemi r4 347 48096 1041 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 347 347 48096 1041 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 347 347 g3 g3 g3loss 17495096825959336224 1107670467870462168 34987236634013210064 2324181270637556064 g3ok g3ok g3lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1837,606⟩) 347 347 48096 1041 460122) 18 139108867196537914 := ⟨r4,442,913,t4,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨850,280⟩ ⟨1837,606⟩) 347 215515926338956587 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1837,606⟩) 347 347 48096 1041 460122) := schedule (strip auxSeed0 ⟨850,280⟩ ⟨1837,606⟩) 347 215515926338956587 34620100925257081 [⟨19,5003968,149111779859781082⟩,⟨18,100000000,139108867196537914⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1837,606⟩) 347 347 48096 1041 460122) (by decide +kernel) ⟨leaf0_2_0,leaf0_2_1,trivial⟩
def g4 : Grid := ⟨4750,1562,3491,⟨2427750280,13365559966838,4930732704216,170401708697782320⟩,29198837036604⟩
theorem g4ok : Ready g4 := Ready.ok _ (by decide +kernel)
def g4loss : ℤ := 168373317990291384
theorem g4lossok : GoodLoss g4 g4loss := checkLossFull_ok _ _ g4ok (by decide +kernel)
theorem e12 : Band.Earn 4750 1562 1529 74000 7922222758351414296 := approveClipFast 4750 1562 1529 74000 0 3267 3107 7922222758351414296 (by decide +kernel)
theorem e13 : Band.Earn 4750 1562 1529 7150 524250532516963896 := approveClipFast 4750 1562 1529 7150 0 3267 3107 524250532516963896 (by decide +kernel)
theorem e14 : Band.Earn 4750 1562 1057 74000 16512912090520791192 := approveClipFast 4750 1562 1057 74000 15 1851 3579 16512912090520791192 (by decide +kernel)
theorem e15 : Band.Earn 4750 1562 1057 7150 1184846085327229992 := approveClipFast 4750 1562 1057 7150 15 1851 3579 1184846085327229992 (by decide +kernel)
def r5 : Suite := ⟨⟨4750,1562,74000,7150,47,1465,701,1078,1529,1057,1562,4⟩,1431,1465,1084,8,7,0,1361,407821,7980938,172741,7101781,153712,3326,⟨1821,6,792,90,20,59,10,104,22,2002200810059,587,187⟩,⟨84089,6,792,170,825,500,48,1800,200,100,2817,538⟩,5271,1680,3037,263⟩
theorem ts5 : SoundFracSemi r5 347 48096 1041 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 347 347 48096 1041 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 347 347 g4 g4 g4loss 7922222758351414296 524250532516963896 16512912090520791192 1184846085327229992 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_3_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1837,606⟩ ⟨2607,858⟩) 347 347 48096 1041 460122) 21 137541803240688266 := ⟨r5,387,774,t5,by decide +kernel⟩
def r6 : Suite := ⟨⟨4750,1562,74000,7150,47,1465,701,1023,1529,1057,1562,4⟩,1431,1465,1031,9,8,0,1434,330718,9224396,199654,8111055,175557,3799,⟨1575,6,792,81,19,59,10,104,22,2002100740059,545,168⟩,⟨72754,6,792,157,798,500,48,1800,200,100,2739,512⟩,4750,1562,2825,246⟩
theorem ts6 : SoundFracSemi r6 347 48096 1041 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 347 347 48096 1041 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 347 347 g4 g4 g4loss 7922222758351414296 524250532516963896 16512912090520791192 1184846085327229992 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_3_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1837,606⟩ ⟨2607,858⟩) 347 347 48096 1041 460122) 18 113304853729426599 := ⟨r6,442,884,t6,by decide +kernel⟩
theorem sched0_3 : Schedule (strip auxSeed0 ⟨1837,606⟩ ⟨2607,858⟩) 347 215515926338956587 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1837,606⟩ ⟨2607,858⟩) 347 347 48096 1041 460122) := schedule (strip auxSeed0 ⟨1837,606⟩ ⟨2607,858⟩) 347 215515926338956587 52251487311311345 [⟨21,13710624,137541803240688266⟩,⟨18,100000000,113304853729426599⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1837,606⟩ ⟨2607,858⟩) 347 347 48096 1041 460122) (by decide +kernel) ⟨leaf0_3_0,leaf0_3_1,trivial⟩
theorem e16 : Band.Earn 3980 1310 1289 74000 3841716409559261640 := approveClipFast 3980 1310 1289 74000 0 2760 2595 3841716409559261640 (by decide +kernel)
theorem e17 : Band.Earn 3980 1310 1289 7150 274032915042581640 := approveClipFast 3980 1310 1289 7150 0 2760 2595 274032915042581640 (by decide +kernel)
theorem e18 : Band.Earn 3980 1310 886 74000 8194080909570480288 := approveClipFast 3980 1310 886 74000 12 1551 2998 8194080909570480288 (by decide +kernel)
theorem e19 : Band.Earn 3980 1310 886 7150 621756425125368288 := approveClipFast 3980 1310 886 7150 12 1551 2998 621756425125368288 (by decide +kernel)
def r7 : Suite := ⟨⟨3980,1310,74000,7150,47,1237,600,919,1289,886,1310,4⟩,1203,1237,925,6,6,0,985,294370,4458843,96508,4108328,88921,1924,⟨1920,6,664,96,20,59,10,104,22,2002200870059,623,199⟩,⟨88688,6,664,173,895,500,48,1800,200,100,2835,544⟩,5886,1880,3406,289⟩
theorem ts7 : SoundFracSemi r7 347 48096 1041 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 347 347 48096 1041 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 347 347 g0 g0 g0loss 3841716409559261640 274032915042581640 8194080909570480288 621756425125368288 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_4_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2607,858⟩ ⟨5862,1930⟩) 347 347 48096 1041 460122) 24 175833443115816849 := ⟨r7,318,637,t7,by decide +kernel⟩
def r8 : Suite := ⟨⟨3980,1310,74000,7150,47,1237,593,795,1289,886,1310,4⟩,1203,1237,806,9,8,0,965,161571,6479961,140253,5773023,124952,2704,⟨1321,6,664,68,19,59,10,104,22,2002200610059,467,143⟩,⟨61026,6,664,143,758,500,48,1800,200,100,2655,484⟩,3980,1310,2825,243⟩
theorem ts8 : SoundFracSemi r8 347 48096 1041 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 347 347 48096 1041 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 347 347 g0 g0 g0loss 3841716409559261640 274032915042581640 8194080909570480288 621756425125368288 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_4_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2607,858⟩ ⟨5862,1930⟩) 347 347 48096 1041 460122) 18 95234062882235856 := ⟨r8,442,884,t8,by decide +kernel⟩
theorem sched0_4 : Schedule (strip auxSeed0 ⟨2607,858⟩ ⟨5862,1930⟩) 347 215515926338956587 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2607,858⟩ ⟨5862,1930⟩) 347 347 48096 1041 460122) := schedule (strip auxSeed0 ⟨2607,858⟩ ⟨5862,1930⟩) 347 215515926338956587 111710222140335251 [⟨24,24368365,175833443115816849⟩,⟨18,100000000,95234062882235856⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2607,858⟩ ⟨5862,1930⟩) 347 347 48096 1041 460122) (by decide +kernel) ⟨leaf0_4_0,leaf0_4_1,trivial⟩
def r9 : Suite := ⟨⟨3980,1310,74000,7150,47,1237,647,942,1289,886,1310,4⟩,1203,1237,948,6,5,0,935,279100,3778361,81779,3529994,76403,1653,⟨2266,6,664,97,23,59,11,111,24,2002600870059,630,201⟩,⟨104661,6,664,189,940,500,48,1800,200,100,2931,576⟩,6053,1932,3700,312⟩
theorem ts9 : SoundFracSemi r9 347 48096 1041 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 347 347 48096 1041 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 347 347 g0 g0 g0loss 3841716409559261640 274032915042581640 8194080909570480288 621756425125368288 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_5_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5862,1930⟩ (finish auxSeed0)) 347 347 48096 1041 460122) 25 209434336473139365 := ⟨r9,295,590,t9,by decide +kernel⟩
def r10 : Suite := ⟨⟨3980,1310,74000,7150,47,1237,593,803,1289,886,1310,4⟩,1203,1237,813,9,8,0,922,169627,6352906,137503,5668536,122691,2655,⟨1348,6,664,68,20,59,10,104,22,2002200600059,461,143⟩,⟨62247,6,664,144,787,500,48,1800,200,100,2661,486⟩,3980,1310,2853,246⟩
theorem ts10 : SoundFracSemi r10 347 48096 1041 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t10 : PreparedSemantic r10 347 347 48096 1041 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r10 347 347 g0 g0 g0loss 3841716409559261640 274032915042581640 8194080909570480288 621756425125368288 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts10.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_5_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5862,1930⟩ (finish auxSeed0)) 347 347 48096 1041 460122) 19 96875705097388207 := ⟨r10,434,868,t10,by decide +kernel⟩
theorem leaf0_5_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5862,1930⟩ (finish auxSeed0)) 347 347 48096 1041 460122) 18 95234062882235856 := ⟨r8,442,884,t8,by decide +kernel⟩
theorem sched0_5 : Schedule (strip auxSeed0 ⟨5862,1930⟩ (finish auxSeed0)) 347 215515926338956587 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5862,1930⟩ (finish auxSeed0)) 347 347 48096 1041 460122) := schedule (strip auxSeed0 ⟨5862,1930⟩ (finish auxSeed0)) 347 215515926338956587 114378992013376660 [⟨25,23407178,209434336473139365⟩,⟨19,27429267,96875705097388207⟩,⟨18,100000000,95234062882235856⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5862,1930⟩ (finish auxSeed0)) 347 347 48096 1041 460122) (by decide +kernel) ⟨leaf0_5_0,leaf0_5_1,leaf0_5_2,trivial⟩
theorem f0 : windowSemantic d0 347 347 48096 1041 460122 215515926338956587 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨340,112⟩ sched0_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,280⟩ sched0_1 (WindowCoverSemantic.more ⟨850,280⟩ ⟨1837,606⟩ sched0_2 (WindowCoverSemantic.more ⟨1837,606⟩ ⟨2607,858⟩ sched0_3 (WindowCoverSemantic.more ⟨2607,858⟩ ⟨5862,1930⟩ sched0_4 (WindowCoverSemantic.last ⟨5862,1930⟩ sched0_5)))))⟩
def g5 : Grid := ⟨6241,2054,4587,⟨5511128560,39868750479768,14719045038516,667579450741716576⟩,87078536462940⟩
theorem g5ok : Ready g5 := Ready.ok _ (by decide +kernel)
def g5loss : ℤ := 659622648144291624
theorem g5lossok : GoodLoss g5 g5loss := checkLossFull_ok _ _ g5ok (by decide +kernel)
def auxSeed1 : Seed := ⟨g5,6250,1675346,1675346⟩
theorem auxSeed1s : SafePlus auxSeed1 g5loss 347 347 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 6241 2054 1944 74000 26577088612389725400 := approveClipFast 6241 2054 1944 74000 0 4096 4147 26577088612389725400 (by decide +kernel)
theorem e21 : Band.Earn 6241 2054 1944 6250 1219048225145843760 := approveClipFast 6241 2054 1944 6250 0 2064 4147 1219048225145843760 (by decide +kernel)
theorem e22 : Band.Earn 6241 2054 1389 74000 48817758798675521712 := approveClipFast 6241 2054 1389 74000 20 2431 4702 48817758798675521712 (by decide +kernel)
theorem e23 : Band.Earn 6241 2054 1389 6250 2550444363448161624 := approveClipFast 6241 2054 1389 6250 20 2044 4702 2550444363448161624 (by decide +kernel)
def r11 : Suite := ⟨⟨6241,2054,74000,6250,47,1852,881,1521,1944,1389,2054,4⟩,1818,1852,1525,7,6,0,2300,975504,10949819,237000,9759186,211229,4571,⟨3014,6,1041,132,23,67,12,130,28,2002501200067,847,271⟩,⟨139225,6,1041,227,924,500,48,1800,200,100,3159,652⟩,8574,2744,3186,280⟩
theorem ts11 : SoundFracSemi r11 347 48096 1041 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t11 : PreparedSemantic r11 347 347 48096 1041 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r11 347 347 g5 g5 g5loss 26577088612389725400 1219048225145843760 48817758798675521712 2550444363448161624 g5ok g5ok g5lossok fp e20 e21 e22 e23 (by decide +kernel) P hm
  exact ts11.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 347 347 48096 1041 344571) 13 232418931300781882 := ⟨r11,331,971,t11,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨340,112⟩) 347 262397285461923911 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 347 347 48096 1041 344571) := schedule (strip auxSeed1 empty ⟨340,112⟩) 347 262397285461923911 2197555672790351 [⟨13,100000000,232418931300781882⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 347 347 48096 1041 344571) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def g6 : Grid := ⟨5901,1942,4337,⟨4658729904,31866022589976,11763914698476,504533266203312288⟩,69597486109872⟩
theorem g6ok : Ready g6 := Ready.ok _ (by decide +kernel)
def g6loss : ℤ := 498519678021388704
theorem g6lossok : GoodLoss g6 g6loss := checkLossFull_ok _ _ g6ok (by decide +kernel)
theorem e24 : Band.Earn 5901 1942 1848 74000 20890342584641565360 := approveClipFast 5901 1942 1848 74000 0 3903 3911 20890342584641565360 (by decide +kernel)
theorem e25 : Band.Earn 5901 1942 1848 6250 1040203686246426432 := approveClipFast 5901 1942 1848 6250 0 2292 3911 1040203686246426432 (by decide +kernel)
theorem e26 : Band.Earn 5901 1942 1313 74000 39105456281912088576 := approveClipFast 5901 1942 1313 74000 19 2298 4446 39105456281912088576 (by decide +kernel)
theorem e27 : Band.Earn 5901 1942 1313 6250 2074502709991510488 := approveClipFast 5901 1942 1313 6250 19 2273 4446 2074502709991510488 (by decide +kernel)
def r12 : Suite := ⟨⟨5901,1942,74000,6250,47,1762,846,1431,1848,1313,1942,4⟩,1728,1762,1436,7,6,0,2381,839068,9796843,212044,8759011,189581,4103,⟨2847,6,984,125,23,64,12,127,26,2002501140064,808,257⟩,⟨131526,6,984,218,933,500,48,1800,200,100,3105,634⟩,8048,2560,3185,279⟩
theorem ts12 : SoundFracSemi r12 347 48096 1041 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t12 : PreparedSemantic r12 347 347 48096 1041 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r12 347 347 g6 g6 g6loss 20890342584641565360 1040203686246426432 39105456281912088576 2074502709991510488 g6ok g6ok g6lossok fp e24 e25 e26 e27 (by decide +kernel) P hm
  exact ts12.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 347 347 48096 1041 344571) 15 217261488839503272 := ⟨r12,331,916,t12,by decide +kernel⟩
def r13 : Suite := ⟨⟨5901,1942,74000,6250,47,1762,839,1431,1848,1313,1942,4⟩,1728,1762,1435,7,6,0,2003,849091,9874595,213727,8825946,191030,4134,⟨2825,6,984,125,22,63,12,127,27,2002501130063,802,257⟩,⟨130491,6,984,218,917,500,48,1800,200,100,3105,634⟩,7973,2556,3172,278⟩
theorem ts13 : SoundFracSemi r13 347 48096 1041 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t13 : PreparedSemantic r13 347 347 48096 1041 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r13 347 347 g6 g6 g6loss 20890342584641565360 1040203686246426432 39105456281912088576 2074502709991510488 g6ok g6ok g6lossok fp e24 e25 e26 e27 (by decide +kernel) P hm
  exact ts13.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 347 347 48096 1041 344571) 14 214802693754687504 := ⟨r13,331,923,t13,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 347 262397285461923911 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 347 347 48096 1041 344571) := schedule (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 347 262397285461923911 9076227655644101 [⟨15,6257659,217261488839503272⟩,⟨14,100000000,214802693754687504⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 347 347 48096 1041 344571) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
def g7 : Grid := ⟨5391,1774,3962,⟨3552390720,22198275464928,8194138435816,321114517935340992⟩,48480009544572⟩
theorem g7ok : Ready g7 := Ready.ok _ (by decide +kernel)
def g7loss : ℤ := 317287232588689968
theorem g7lossok : GoodLoss g7 g7loss := checkLossFull_ok _ _ g7ok (by decide +kernel)
theorem e28 : Band.Earn 5391 1774 1702 74000 14174871277071012912 := approveClipFast 5391 1774 1702 74000 0 3607 3559 14174871277071012912 (by decide +kernel)
theorem e29 : Band.Earn 5391 1774 1702 6250 762435571731564456 := approveClipFast 5391 1774 1702 6250 0 2634 3559 762435571731564456 (by decide +kernel)
theorem e30 : Band.Earn 5391 1774 1199 74000 27336411582486233040 := approveClipFast 5391 1774 1199 74000 17 2098 4062 27336411582486233040 (by decide +kernel)
theorem e31 : Band.Earn 5391 1774 1199 6250 1524423251955641040 := approveClipFast 5391 1774 1199 6250 17 2098 4062 1524423251955641040 (by decide +kernel)
def r14 : Suite := ⟨⟨5391,1774,74000,6250,47,1625,848,1294,1702,1199,1774,4⟩,1591,1625,1300,7,6,0,1926,578807,7598604,164465,6852184,148310,3210,⟨2799,6,899,114,24,63,12,125,26,2002701040063,749,235⟩,⟨129278,6,899,212,998,500,48,1800,200,100,3069,622⟩,7307,2294,3304,287⟩
theorem ts14 : SoundFracSemi r14 347 48096 1041 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t14 : PreparedSemantic r14 347 347 48096 1041 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r14 347 347 g7 g7 g7loss 14174871277071012912 762435571731564456 27336411582486233040 1524423251955641040 g7ok g7ok g7lossok fp e28 e29 e30 e31 (by decide +kernel) P hm
  exact ts14.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1491,492⟩) 347 347 48096 1041 344571) 18 210032084833979832 := ⟨r14,331,777,t14,by decide +kernel⟩
def r15 : Suite := ⟨⟨5391,1774,74000,6250,47,1625,776,1294,1702,1199,1774,4⟩,1591,1625,1299,7,6,0,1909,672037,8334934,180403,7487128,162052,3507,⟨2551,6,899,114,22,66,11,118,26,2002501030065,736,235⟩,⟨117857,6,899,205,904,500,48,1800,200,100,3027,608⟩,7130,2278,3154,274⟩
theorem ts15 : SoundFracSemi r15 347 48096 1041 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t15 : PreparedSemantic r15 347 347 48096 1041 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r15 347 347 g7 g7 g7loss 14174871277071012912 762435571731564456 27336411582486233040 1524423251955641040 g7ok g7ok g7lossok fp e28 e29 e30 e31 (by decide +kernel) P hm
  exact ts15.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1491,492⟩) 347 347 48096 1041 344571) 16 189937680238857597 := ⟨r15,331,849,t15,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨850,280⟩ ⟨1491,492⟩) 347 262397285461923911 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1491,492⟩) 347 347 48096 1041 344571) := schedule (strip auxSeed1 ⟨850,280⟩ ⟨1491,492⟩) 347 262397285461923911 23530383492131756 [⟨18,10561466,210032084833979832⟩,⟨16,100000000,189937680238857597⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1491,492⟩) 347 347 48096 1041 344571) (by decide +kernel) ⟨leaf1_2_0,leaf1_2_1,trivial⟩
theorem e32 : Band.Earn 4750 1562 1512 74000 8296302129380762472 := approveClipFast 4750 1562 1512 74000 0 3216 3124 8296302129380762472 (by decide +kernel)
theorem e33 : Band.Earn 4750 1562 1512 6250 453369221104097664 := approveClipFast 4750 1562 1512 6250 0 3063 3124 453369221104097664 (by decide +kernel)
theorem e34 : Band.Earn 4750 1562 1057 6250 978484688099493192 := approveClipFast 4750 1562 1057 6250 15 1851 3579 978484688099493192 (by decide +kernel)
def r16 : Suite := ⟨⟨4750,1562,74000,6250,47,1445,760,1114,1512,1057,1562,4⟩,1411,1445,1120,7,6,0,1322,395785,5904510,127798,5371727,116266,2516,⟨2461,6,792,101,24,64,11,117,25,2002700910064,660,211⟩,⟨113661,6,792,197,979,500,48,1800,200,100,2979,592⟩,6259,2002,3301,284⟩
theorem ts16 : SoundFracSemi r16 347 48096 1041 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t16 : PreparedSemantic r16 347 347 48096 1041 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r16 347 347 g4 g4 g4loss 8296302129380762472 453369221104097664 16512912090520791192 978484688099493192 g4ok g4ok g4lossok fp e32 e33 e14 e34 (by decide +kernel) P hm
  exact ts16.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_3_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1491,492⟩ ⟨2261,744⟩) 347 347 48096 1041 344571) 20 181369846149384080 := ⟨r16,331,685,t16,by decide +kernel⟩
def r17 : Suite := ⟨⟨4750,1562,74000,6250,47,1445,690,1114,1512,1057,1562,4⟩,1411,1445,1119,7,6,0,1349,473827,6539395,141540,5920656,128147,2773,⟨2222,6,792,101,22,58,11,113,24,2002400910058,656,209⟩,⟨102626,6,792,189,885,500,48,1800,200,100,2931,576⟩,6177,1968,3137,271⟩
theorem ts17 : SoundFracSemi r17 347 48096 1041 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t17 : PreparedSemantic r17 347 347 48096 1041 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r17 347 347 g4 g4 g4loss 8296302129380762472 453369221104097664 16512912090520791192 978484688099493192 g4ok g4ok g4lossok fp e32 e33 e14 e34 (by decide +kernel) P hm
  exact ts17.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_3_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1491,492⟩ ⟨2261,744⟩) 347 347 48096 1041 344571) 18 162374857692781805 := ⟨r17,331,755,t17,by decide +kernel⟩
theorem sched1_3 : Schedule (strip auxSeed1 ⟨1491,492⟩ ⟨2261,744⟩) 347 262397285461923911 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1491,492⟩ ⟨2261,744⟩) 347 347 48096 1041 344571) := schedule (strip auxSeed1 ⟨1491,492⟩ ⟨2261,744⟩) 347 262397285461923911 43692449641686530 [⟨20,9550086,181369846149384080⟩,⟨18,100000000,162374857692781805⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1491,492⟩ ⟨2261,744⟩) 347 347 48096 1041 344571) (by decide +kernel) ⟨leaf1_3_0,leaf1_3_1,trivial⟩
theorem e35 : Band.Earn 3980 1310 1277 74000 3999113345097150552 := approveClipFast 3980 1310 1277 74000 0 2724 2607 3999113345097150552 (by decide +kernel)
theorem e36 : Band.Earn 3980 1310 1277 6250 234648971678310552 := approveClipFast 3980 1310 1277 6250 0 2724 2607 234648971678310552 (by decide +kernel)
theorem e37 : Band.Earn 3980 1310 886 6250 519810396165000288 := approveClipFast 3980 1310 886 6250 12 1551 2998 519810396165000288 (by decide +kernel)
def r18 : Suite := ⟨⟨3980,1310,74000,6250,47,1223,631,927,1277,886,1310,4⟩,1189,1223,933,6,5,0,923,275588,3762182,81429,3513744,76052,1646,⟨2276,6,664,97,23,59,11,111,24,2002600870059,630,201⟩,⟨105111,6,664,190,926,500,48,1800,200,100,2937,578⟩,6051,1932,3467,293⟩
theorem ts18 : SoundFracSemi r18 347 48096 1041 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t18 : PreparedSemantic r18 347 347 48096 1041 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r18 347 347 g0 g0 g0loss 3999113345097150552 234648971678310552 8194080909570480288 519810396165000288 g0ok g0ok g0lossok fp e35 e36 e18 e37 (by decide +kernel) P hm
  exact ts18.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_4_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2261,744⟩ ⟨5554,1828⟩) 347 347 48096 1041 344571) 22 183653723219304100 := ⟨r18,296,592,t18,by decide +kernel⟩
def r19 : Suite := ⟨⟨3980,1310,74000,6250,47,1223,585,892,1277,886,1310,4⟩,1189,1223,898,7,6,0,921,275016,4616316,99916,4234514,91652,1983,⟨1855,6,664,85,22,59,10,104,22,2002400760059,557,177⟩,⟨85663,6,664,170,880,500,48,1800,200,100,2817,538⟩,5088,1618,3129,267⟩
theorem ts19 : SoundFracSemi r19 347 48096 1041 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t19 : PreparedSemantic r19 347 347 48096 1041 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r19 347 347 g0 g0 g0loss 3999113345097150552 234648971678310552 8194080909570480288 519810396165000288 g0ok g0ok g0lossok fp e35 e36 e18 e37 (by decide +kernel) P hm
  exact ts19.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_4_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2261,744⟩ ⟨5554,1828⟩) 347 347 48096 1041 344571) 20 132796412006640765 := ⟨r19,331,662,t19,by decide +kernel⟩
theorem sched1_4 : Schedule (strip auxSeed1 ⟨2261,744⟩ ⟨5554,1828⟩) 347 262397285461923911 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2261,744⟩ ⟨5554,1828⟩) 347 347 48096 1041 344571) := schedule (strip auxSeed1 ⟨2261,744⟩ ⟨5554,1828⟩) 347 262397285461923911 122004571867642668 [⟨22,8715808,183653723219304100⟩,⟨20,100000000,132796412006640765⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2261,744⟩ ⟨5554,1828⟩) 347 347 48096 1041 344571) (by decide +kernel) ⟨leaf1_4_0,leaf1_4_1,trivial⟩
def r20 : Suite := ⟨⟨3980,1310,74000,6250,47,1223,677,950,1277,886,1310,4⟩,1189,1223,957,5,5,0,1004,260547,3149011,68157,2988915,64692,1400,⟨2719,6,664,113,24,61,12,122,26,2002601030061,737,233⟩,⟨125579,6,664,205,1108,500,48,1800,200,100,3027,608⟩,7535,2384,3789,318⟩
theorem ts20 : SoundFracSemi r20 347 48096 1041 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t20 : PreparedSemantic r20 347 347 48096 1041 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r20 347 347 g0 g0 g0loss 3999113345097150552 234648971678310552 8194080909570480288 519810396165000288 g0ok g0ok g0lossok fp e35 e36 e18 e37 (by decide +kernel) P hm
  exact ts20.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_5_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5554,1828⟩ (finish auxSeed1)) 347 347 48096 1041 344571) 23 257006952863966941 := ⟨r20,273,546,t20,by decide +kernel⟩
def r21 : Suite := ⟨⟨3980,1310,74000,6250,47,1223,585,904,1277,886,1310,4⟩,1189,1223,910,6,6,0,969,289571,4429804,95879,4081001,88330,1911,⟨1933,6,664,96,20,59,10,104,22,2002200870059,623,199⟩,⟨89270,6,664,173,921,500,48,1800,200,100,2835,544⟩,5885,1880,3195,272⟩
theorem ts21 : SoundFracSemi r21 347 48096 1041 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t21 : PreparedSemantic r21 347 347 48096 1041 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r21 347 347 g0 g0 g0loss 3999113345097150552 234648971678310552 8194080909570480288 519810396165000288 g0ok g0ok g0lossok fp e35 e36 e18 e37 (by decide +kernel) P hm
  exact ts21.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_5_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5554,1828⟩ (finish auxSeed1)) 347 347 48096 1041 344571) 21 154536605906836193 := ⟨r21,319,638,t21,by decide +kernel⟩
theorem leaf1_5_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5554,1828⟩ (finish auxSeed1)) 347 347 48096 1041 344571) 20 132796412006640765 := ⟨r19,331,662,t19,by decide +kernel⟩
theorem sched1_5 : Schedule (strip auxSeed1 ⟨5554,1828⟩ (finish auxSeed1)) 347 262397285461923911 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5554,1828⟩ (finish auxSeed1)) 347 347 48096 1041 344571) := schedule (strip auxSeed1 ⟨5554,1828⟩ (finish auxSeed1)) 347 262397285461923911 123676281902814672 [⟨23,8351133,257006952863966941⟩,⟨21,12557799,154536605906836193⟩,⟨20,100000000,132796412006640765⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5554,1828⟩ (finish auxSeed1)) 347 347 48096 1041 344571) (by decide +kernel) ⟨leaf1_5_0,leaf1_5_1,leaf1_5_2,trivial⟩
theorem f1 : windowSemantic d0 347 347 48096 1041 344571 262397285461923911 := ⟨auxSeed1,g5loss,g5ok,g5lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨340,112⟩ sched1_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,280⟩ sched1_1 (WindowCoverSemantic.more ⟨850,280⟩ ⟨1491,492⟩ sched1_2 (WindowCoverSemantic.more ⟨1491,492⟩ ⟨2261,744⟩ sched1_3 (WindowCoverSemantic.more ⟨2261,744⟩ ⟨5554,1828⟩ sched1_4 (WindowCoverSemantic.last ⟨5554,1828⟩ sched1_5)))))⟩
def stops : List Stop := [⟨460122,50289705064095124,215515926338956587⟩,⟨344571,3408345941127800,262397285461923911⟩]
theorem gate : doorsSemantic d0 347 347 48096 1041 stops := ⟨f0,f1,trivial⟩
def ticket : Ticket := ⟨443488621019984767501,338582926327574251,1001119,[]⟩
theorem fit : fitAllPlus d0 g0loss 347 347 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 347 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[19483],[48149,47029]],[(0,344571),(344571,47749),(392320,47749),(440069,20053),(460122,27696),(487818,20053),(507871,27696),(535567,20053),(555620,27696),(583316,20053),(603369,27696),(631065,20053),(651118,27696),(678814,20053),(698867,27696),(726563,20053),(746616,27696),(774312,20053),(794365,27696),(822061,20053),(842114,27696),(869810,20053),(889863,27696),(917559,20053),(937612,27696),(965308,20053),(985361,27696),(1013057,20053),(1033110,27696),(1060806,20053),(1080859,27696),(1108555,20053),(1128608,27696),(1156304,20053),(1176357,27696),(1204053,20053),(1224106,27696),(1251802,20053),(1271855,27696),(1299551,20053),(1319604,27696),(1347300,20053),(1367353,27696),(1395049,20053),(1415102,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 347 347 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 347 347 48096 1041 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan347to347
