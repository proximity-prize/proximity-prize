import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1161to1166
theorem fp : FracPrice 1161 48910 3483 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,255420,589265,589265⟩
def g1 : Grid := ⟨4220,1388,3102,⟨1703629175,8332748321350,3074511778030,94386015319466112⟩,18210767689620⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 93261714432889392
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,4800,2371458,2378935⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 1161 1166 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4220 1388 868 255420 38455955374499113824 := approveClipFast 4220 1388 868 255420 41 1431 3251 38455955374499113824 (by decide +kernel)
theorem e1 : Band.Earn 4220 1388 868 4800 473632909511190624 := approveClipFast 4220 1388 868 4800 41 1431 3251 473632909511190624 (by decide +kernel)
theorem e2 : Band.Earn 4220 1388 694 255420 43530771755885147568 := approveClipFast 4220 1388 694 255420 111 909 3425 43530771755885147568 (by decide +kernel)
theorem e3 : Band.Earn 4220 1388 694 4800 564040392965772048 := approveClipFast 4220 1388 694 4800 111 909 3425 564040392965772048 (by decide +kernel)
def r0 : Suite := ⟨⟨4220,1388,255420,4800,15,835,403,687,868,694,1388,5⟩,825,835,690,10,9,0,4017,196060,3422333,243712,2978843,212130,15106,⟨2978,6,704,68,45,66,12,129,28,3005000620066,498,153⟩,⟨41810,6,704,120,574,312,32,855,108,54,1572,346⟩,4220,1388,1860,167⟩
theorem ts0 : SoundFracSemi r0 1166 48910 3483 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 1161 1166 48910 3483 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 1161 1166 g1 g1 g1loss 38455955374499113824 473632909511190624 43530771755885147568 564040392965772048 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨220,72⟩) 1161 1166 48910 3483 556182) 17 142978453906345817 := ⟨r0,148,432,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨220,72⟩) 1166 174435655670515639 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨220,72⟩) 1161 1166 48910 3483 556182) := schedule (strip auxSeed0 empty ⟨220,72⟩) 1166 174435655670515639 292673482393193 [⟨17,100000000,142978453906345817⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨220,72⟩) 1161 1166 48910 3483 556182) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
theorem e4 : Band.Earn 4000 1316 830 255420 30887561332007624088 := approveClipFast 4000 1316 830 255420 36 1378 3074 30887561332007624088 (by decide +kernel)
theorem e5 : Band.Earn 4000 1316 830 4800 389926075293462168 := approveClipFast 4000 1316 830 4800 36 1378 3074 389926075293462168 (by decide +kernel)
theorem e6 : Band.Earn 4000 1316 658 255420 35168961555216455328 := approveClipFast 4000 1316 658 255420 105 862 3246 35168961555216455328 (by decide +kernel)
theorem e7 : Band.Earn 4000 1316 658 4800 466448241055524768 := approveClipFast 4000 1316 658 4800 105 862 3246 466448241055524768 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1316,255420,4800,15,798,455,651,830,658,1316,5⟩,788,798,655,10,9,0,3322,128431,2560969,182372,2245104,159879,11385,⟨3391,6,667,65,55,67,13,136,29,3006200590067,487,151⟩,⟨47605,6,667,126,680,312,32,855,108,54,1608,358⟩,4129,1316,2039,183⟩
theorem ts1 : SoundFracSemi r1 1166 48910 3483 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 1161 1166 48910 3483 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 1161 1166 g0 g0 g0loss 30887561332007624088 389926075293462168 35168961555216455328 466448241055524768 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨220,72⟩ (finish auxSeed0)) 1161 1166 48910 3483 556182) 24 163648631424285161 := ⟨r1,147,343,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨4000,1316,255420,4800,15,798,384,651,830,658,1316,5⟩,788,798,654,10,9,0,3582,174718,3106758,221239,2709808,192972,13742,⟨2795,6,667,64,45,63,12,125,26,3005000590063,476,145⟩,⟨39242,6,667,116,561,312,32,855,108,54,1548,338⟩,4000,1316,1851,166⟩
theorem ts2 : SoundFracSemi r2 1166 48910 3483 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 1161 1166 48910 3483 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 1161 1166 g0 g0 g0loss 30887561332007624088 389926075293462168 35168961555216455328 466448241055524768 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨220,72⟩ (finish auxSeed0)) 1161 1166 48910 3483 556182) 19 134101309054801630 := ⟨r2,147,414,t2,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨220,72⟩ (finish auxSeed0)) 1166 174435655670515639 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨220,72⟩ (finish auxSeed0)) 1161 1166 48910 3483 556182) := schedule (strip auxSeed0 ⟨220,72⟩ (finish auxSeed0)) 1166 174435655670515639 34212548221405730 [⟨24,20221098,163648631424285161⟩,⟨19,100000000,134101309054801630⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨220,72⟩ (finish auxSeed0)) 1161 1166 48910 3483 556182) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
theorem f0 : windowSemantic d0 1161 1166 48910 3483 556182 174435655670515639 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨220,72⟩ sched0_0 (WindowCoverSemantic.last ⟨220,72⟩ sched0_1)⟩
def auxSeed1 : Seed := ⟨g1,4800,2371458,2378935⟩
theorem auxSeed1s : SafePlus auxSeed1 g1loss 1161 1166 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r3 : Suite := ⟨⟨4220,1388,255420,4800,15,835,403,719,868,694,1388,5⟩,825,835,722,8,7,0,4672,228217,2628993,187217,2334954,166277,11841,⟨3876,6,704,82,49,75,13,145,31,3005400750075,592,181⟩,⟨54427,6,704,139,616,312,32,855,108,54,1686,384⟩,5309,1624,2123,189⟩
theorem ts3 : SoundFracSemi r3 1166 48910 3483 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 1161 1166 48910 3483 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 1161 1166 g1 g1 g1loss 38455955374499113824 473632909511190624 43530771755885147568 564040392965772048 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨220,72⟩) 1161 1166 48910 3483 405768) 17 209474960679673981 := ⟨r3,116,432,t3,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨220,72⟩) 1166 239310731199779666 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨220,72⟩) 1161 1166 48910 3483 405768) := schedule (strip auxSeed1 empty ⟨220,72⟩) 1166 239310731199779666 292673482393193 [⟨17,100000000,209474960679673981⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨220,72⟩) 1161 1166 48910 3483 405768) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def r4 : Suite := ⟨⟨4000,1316,255420,4800,15,798,441,682,830,658,1316,5⟩,788,798,685,8,7,0,3390,165269,2064827,147041,1844097,131322,9351,⟨4205,6,667,79,56,81,13,152,32,3006200720077,581,179⟩,⟨59044,6,667,142,700,312,32,855,108,54,1704,390⟩,5219,1608,2271,202⟩
theorem ts4 : SoundFracSemi r4 1166 48910 3483 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 1161 1166 48910 3483 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 1161 1166 g0 g0 g0loss 30887561332007624088 389926075293462168 35168961555216455328 466448241055524768 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨220,72⟩ (finish auxSeed1)) 1161 1166 48910 3483 405768) 23 233541042392413337 := ⟨r4,116,357,t4,by decide +kernel⟩
def r5 : Suite := ⟨⟨4000,1316,255420,4800,15,798,427,682,830,658,1316,5⟩,788,798,685,8,7,0,3585,174830,2148129,152973,1916411,136472,9718,⟨4042,6,667,78,54,78,13,147,32,3005900720076,576,175⟩,⟨56754,6,667,140,667,312,32,855,108,54,1692,386⟩,5149,1566,2226,198⟩
theorem ts5 : SoundFracSemi r5 1166 48910 3483 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 1161 1166 48910 3483 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 1161 1166 g0 g0 g0loss 30887561332007624088 389926075293462168 35168961555216455328 466448241055524768 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨220,72⟩ (finish auxSeed1)) 1161 1166 48910 3483 405768) 22 221049070654409497 := ⟨r5,116,371,t5,by decide +kernel⟩
def r6 : Suite := ⟨⟨4000,1316,255420,4800,15,798,384,682,830,658,1316,5⟩,788,798,685,8,7,0,4182,204196,2403986,171193,2138517,152288,10844,⟨3612,6,667,78,48,71,13,140,30,3005400700071,557,173⟩,⟨50714,6,667,134,597,312,32,855,108,54,1656,374⟩,4937,1534,2104,187⟩
theorem ts6 : SoundFracSemi r6 1166 48910 3483 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1161 1166 48910 3483 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1161 1166 g0 g0 g0loss 30887561332007624088 389926075293462168 35168961555216455328 466448241055524768 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨220,72⟩ (finish auxSeed1)) 1161 1166 48910 3483 405768) 19 193537698337238350 := ⟨r6,116,414,t6,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨220,72⟩ (finish auxSeed1)) 1166 239310731199779666 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨220,72⟩ (finish auxSeed1)) 1161 1166 48910 3483 405768) := schedule (strip auxSeed1 ⟨220,72⟩ (finish auxSeed1)) 1166 239310731199779666 38669781970447377 [⟨23,4168982,233541042392413337⟩,⟨22,16798554,221049070654409497⟩,⟨19,100000000,193537698337238350⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨220,72⟩ (finish auxSeed1)) 1161 1166 48910 3483 405768) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,leaf1_1_2,trivial⟩
theorem f1 : windowSemantic d0 1161 1166 48910 3483 405768 239310731199779666 := ⟨auxSeed1,g1loss,g1ok,g1lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨220,72⟩ sched1_0 (WindowCoverSemantic.last ⟨220,72⟩ sched1_1)⟩
def stops : List Stop := [⟨556182,91303447737660072,174435655670515639⟩,⟨405768,26428372208396045,239310731199779666⟩]
theorem gate : doorsSemantic d0 1161 1166 48910 3483 stops := ⟨f0,f1,trivial⟩
def ticket : Ticket := ⟨455472784912218431905,346146374145821545,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 1161 1166 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1166 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[38462],[58272,51972]],[(0,405768),(405768,47749),(453517,47749),(501266,47749),(549015,7167),(556182,40582),(596764,7167),(603931,40582),(644513,7167),(651680,40582),(692262,7167),(699429,40582),(740011,7167),(747178,40582),(787760,7167),(794927,40582),(835509,7167),(842676,40582),(883258,7167),(890425,40582),(931007,7167),(938174,40582),(978756,7167),(985923,40582),(1026505,7167),(1033672,40582),(1074254,7167),(1081421,40582),(1122003,7167),(1129170,40582),(1169752,7167),(1176919,40582),(1217501,7167),(1224668,40582),(1265250,7167),(1272417,40582),(1312999,7167),(1320166,40582),(1360748,7167),(1367915,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1161 1166 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1161 1166 48910 3483 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1161to1166
