import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan424to424
theorem fp : FracPrice 424 48173 1272 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3980,1310,2925,⟨1431297536,6603199305600,2437793776800,70530502451161728⟩,14421141912660⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 69688895484338232
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,90312,585917,585917⟩
def g1 : Grid := ⟨6048,1990,4445,⟨5013648864,35147113157112,12973180530040,570367950647800992⟩,76766129290800⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 563572772471339544
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,6611,1826917,1826917⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 424 424 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 6048 1990 1746 90312 35997351968625882336 := approveClipFast 6048 1990 1746 90312 0 3556 4157 35997351968625882336 (by decide +kernel)
theorem e1 : Band.Earn 6048 1990 1746 6611 1608418194360594408 := approveClipFast 6048 1990 1746 6611 0 2554 4157 1608418194360594408 (by decide +kernel)
theorem e2 : Band.Earn 6048 1990 1220 90312 56935874980412863632 := approveClipFast 6048 1990 1220 90312 69 1978 4683 56935874980412863632 (by decide +kernel)
theorem e3 : Band.Earn 6048 1990 1220 6611 2743822726441772616 := approveClipFast 6048 1990 1220 6611 69 1978 4683 2743822726441772616 (by decide +kernel)
def r0 : Suite := ⟨⟨6048,1990,90312,6611,38,1655,787,1290,1746,1220,1990,4⟩,1627,1655,1295,9,8,0,2752,650598,12164949,321213,10604594,280012,7393,⟨2468,6,1008,103,24,64,11,117,25,2002700930064,672,215⟩,⟨93445,6,1008,181,831,500,48,1800,200,100,2883,560⟩,6142,1990,2727,241⟩
theorem ts0 : SoundFracSemi r0 424 48173 1272 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 424 424 48173 1272 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 424 424 g1 g1 g1loss 35997351968625882336 1608418194360594408 56935874980412863632 2743822726441772616 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 424 424 48173 1272 464280) 15 164118675520942468 := ⟨r0,365,868,t0,by decide +kernel⟩
def r1 : Suite := ⟨⟨6048,1990,90312,6611,38,1655,783,1290,1746,1220,1990,4⟩,1627,1655,1295,9,8,0,2774,655762,12222872,322742,10653152,281294,7427,⟨2456,6,1008,103,24,63,11,117,25,2002600930063,672,213⟩,⟨93002,6,1008,181,821,500,48,1800,200,100,2883,560⟩,6133,1990,2721,240⟩
theorem ts1 : SoundFracSemi r1 424 48173 1272 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 424 424 48173 1272 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 424 424 g1 g1 g1loss 35997351968625882336 1608418194360594408 56935874980412863632 2743822726441772616 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 424 424 48173 1272 464280) 14 163293327664394351 := ⟨r1,365,872,t1,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨340,112⟩) 424 218736598818004783 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 424 424 48173 1272 464280) := schedule (strip auxSeed0 empty ⟨340,112⟩) 424 218736598818004783 1427923330236187 [⟨15,6257659,164118675520942468⟩,⟨14,100000000,163293327664394351⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 424 424 48173 1272 464280) (by decide +kernel) ⟨leaf0_0_0,leaf0_0_1,trivial⟩
def g2 : Grid := ⟨5708,1878,4195,⟨4214772000,27885464804600,10292136299800,427108899953409504⟩,60903846793308⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 422021376037128120
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e4 : Band.Earn 5708 1878 1658 90312 28189531959804155952 := approveClipFast 5708 1878 1658 90312 0 3387 3913 28189531959804155952 (by decide +kernel)
theorem e5 : Band.Earn 5708 1878 1658 6611 1285400021792485752 := approveClipFast 5708 1878 1658 6611 0 2782 3913 1285400021792485752 (by decide +kernel)
theorem e6 : Band.Earn 5708 1878 1151 90312 45254497105476352224 := approveClipFast 5708 1878 1151 90312 65 1866 4420 45254497105476352224 (by decide +kernel)
theorem e7 : Band.Earn 5708 1878 1151 6611 2246304642251187024 := approveClipFast 5708 1878 1151 6611 65 1866 4420 2246304642251187024 (by decide +kernel)
def r2 : Suite := ⟨⟨5708,1878,90312,6611,38,1572,780,1207,1658,1151,1878,4⟩,1544,1572,1213,9,8,0,2563,516972,10499972,277250,9190895,242684,6408,⟨2403,6,952,97,25,62,11,116,25,2002800870062,635,203⟩,⟨91000,6,952,177,855,500,48,1800,200,100,2859,552⟩,5732,1878,2770,244⟩
theorem ts2 : SoundFracSemi r2 424 48173 1272 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 424 424 48173 1272 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 424 424 g2 g2 g2loss 28189531959804155952 1285400021792485752 45254497105476352224 2246304642251187024 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 424 424 48173 1272 464280) 17 158945606215847926 := ⟨r2,365,792,t2,by decide +kernel⟩
def r3 : Suite := ⟨⟨5708,1878,90312,6611,38,1572,745,1207,1658,1151,1878,4⟩,1544,1572,1212,9,8,0,2368,559248,10980942,289949,9597019,253407,6691,⟨2298,6,952,97,24,60,11,112,24,2002600870060,634,201⟩,⟨87014,6,952,174,815,500,48,1800,200,100,2841,546⟩,5708,1878,2709,239⟩
theorem ts3 : SoundFracSemi r3 424 48173 1272 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 424 424 48173 1272 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 424 424 g2 g2 g2loss 28189531959804155952 1285400021792485752 45254497105476352224 2246304642251187024 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 424 424 48173 1272 464280) 16 151962396542552336 := ⟨r3,365,827,t3,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 424 218736598818004783 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 424 424 48173 1272 464280) := schedule (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 424 218736598818004783 6180107338254520 [⟨17,5560970,158945606215847926⟩,⟨16,100000000,151962396542552336⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 424 424 48173 1272 464280) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
def g3 : Grid := ⟨5198,1710,3820,⟨3183005184,19177246826592,7077224952960,267509747115461568⟩,41882263889808⟩
theorem g3ok : Ready g3 := Ready.ok _ (by decide +kernel)
def g3loss : ℤ := 264323589255590736
theorem g3lossok : GoodLoss g3 g3loss := checkLossFull_ok _ _ g3ok (by decide +kernel)
theorem e8 : Band.Earn 5198 1710 1521 90312 19086601232316711600 := approveClipFast 5198 1710 1521 90312 0 3118 3552 19086601232316711600 (by decide +kernel)
theorem e9 : Band.Earn 5198 1710 1521 6611 867937689982498464 := approveClipFast 5198 1710 1521 6611 0 3118 3552 867937689982498464 (by decide +kernel)
theorem e10 : Band.Earn 5198 1710 1048 90312 31194363508433411832 := approveClipFast 5198 1710 1048 90312 60 1699 4025 31194363508433411832 (by decide +kernel)
theorem e11 : Band.Earn 5198 1710 1048 6611 1615628757384481536 := approveClipFast 5198 1710 1048 6611 60 1699 4025 1615628757384481536 (by decide +kernel)
def r4 : Suite := ⟨⟨5198,1710,90312,6611,38,1445,729,1087,1521,1048,1710,4⟩,1417,1445,1093,9,8,0,1942,390552,8497776,224382,7491446,197810,5223,⟨2242,6,867,89,25,58,11,110,24,2002800800058,587,187⟩,⟨84896,6,867,170,851,500,48,1800,200,100,2817,538⟩,5223,1710,2804,245⟩
theorem ts4 : SoundFracSemi r4 424 48173 1272 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 424 424 48173 1272 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 424 424 g3 g3 g3loss 19086601232316711600 867937689982498464 31194363508433411832 1615628757384481536 g3ok g3ok g3lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1298,428⟩) 424 424 48173 1272 464280) 19 147713402495749415 := ⟨r4,358,716,t4,by decide +kernel⟩
def r5 : Suite := ⟨⟨5198,1710,90312,6611,38,1445,685,1080,1521,1048,1710,4⟩,1417,1445,1086,9,8,0,2125,428033,9232899,243793,8107201,214069,5652,⟨2064,6,867,88,23,54,11,107,23,2002600800054,584,185⟩,⟨78137,6,867,164,791,500,48,1800,200,100,2781,526⟩,5198,1710,2690,236⟩
theorem ts5 : SoundFracSemi r5 424 48173 1272 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 424 424 48173 1272 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 424 424 g3 g3 g3loss 19086601232316711600 867937689982498464 31194363508433411832 1615628757384481536 g3ok g3ok g3lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1298,428⟩) 424 424 48173 1272 464280) 17 136212025592113371 := ⟨r5,365,760,t5,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨850,280⟩ ⟨1298,428⟩) 424 218736598818004783 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1298,428⟩) 424 424 48173 1272 464280) := schedule (strip auxSeed0 ⟨850,280⟩ ⟨1298,428⟩) 424 218736598818004783 13819997400084773 [⟨19,10030284,147713402495749415⟩,⟨17,100000000,136212025592113371⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1298,428⟩) 424 424 48173 1272 464280) (by decide +kernel) ⟨leaf0_2_0,leaf0_2_1,trivial⟩
def g4 : Grid := ⟨4750,1562,3491,⟨2427750280,13365559966838,4930732704216,170401708697782320⟩,29198837036604⟩
theorem g4ok : Ready g4 := Ready.ok _ (by decide +kernel)
def g4loss : ℤ := 168373317990291384
theorem g4lossok : GoodLoss g4 g4loss := checkLossFull_ok _ _ g4ok (by decide +kernel)
theorem e12 : Band.Earn 4750 1562 1399 90312 13108711525754871168 := approveClipFast 4750 1562 1399 90312 0 2877 3237 13108711525754871168 (by decide +kernel)
theorem e13 : Band.Earn 4750 1562 1399 6611 627262293110001264 := approveClipFast 4750 1562 1399 6611 0 2877 3237 627262293110001264 (by decide +kernel)
theorem e14 : Band.Earn 4750 1562 958 90312 21782632716196678728 := approveClipFast 4750 1562 958 90312 54 1554 3678 21782632716196678728 (by decide +kernel)
theorem e15 : Band.Earn 4750 1562 958 6611 1169084206536201288 := approveClipFast 4750 1562 958 6611 54 1554 3678 1169084206536201288 (by decide +kernel)
def r6 : Suite := ⟨⟨4750,1562,90312,6611,38,1330,652,991,1399,958,1562,4⟩,1302,1330,997,8,8,0,1679,337246,6952318,183574,6182913,163258,4310,⟨2090,6,792,90,23,55,11,107,23,2002600800055,587,187⟩,⟨79127,6,792,163,860,500,48,1800,200,100,2775,524⟩,5269,1680,2833,246⟩
theorem ts6 : SoundFracSemi r6 424 48173 1272 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 424 424 48173 1272 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 424 424 g4 g4 g4loss 13108711525754871168 627262293110001264 21782632716196678728 1169084206536201288 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_3_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1298,428⟩ ⟨2068,680⟩) 424 424 48173 1272 464280) 20 145474279289726014 := ⟨r6,339,678,t6,by decide +kernel⟩
def r7 : Suite := ⟨⟨4750,1562,90312,6611,38,1330,631,965,1399,958,1562,4⟩,1302,1330,971,9,8,0,1611,323577,7776705,205342,6863141,181220,4785,⟨1868,6,792,81,23,59,10,104,22,2002600730059,539,169⟩,⟨70739,6,792,155,780,500,48,1800,200,100,2727,508⟩,4750,1562,2678,233⟩
theorem ts7 : SoundFracSemi r7 424 48173 1272 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 424 424 48173 1272 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 424 424 g4 g4 g4loss 13108711525754871168 627262293110001264 21782632716196678728 1169084206536201288 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_3_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1298,428⟩ ⟨2068,680⟩) 424 424 48173 1272 464280) 18 123139656950057600 := ⟨r7,365,730,t7,by decide +kernel⟩
theorem sched0_3 : Schedule (strip auxSeed0 ⟨1298,428⟩ ⟨2068,680⟩) 424 218736598818004783 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1298,428⟩ ⟨2068,680⟩) 424 424 48173 1272 464280) := schedule (strip auxSeed0 ⟨1298,428⟩ ⟨2068,680⟩) 424 218736598818004783 35703021722203520 [⟨20,9550086,145474279289726014⟩,⟨18,100000000,123139656950057600⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1298,428⟩ ⟨2068,680⟩) 424 424 48173 1272 464280) (by decide +kernel) ⟨leaf0_3_0,leaf0_3_1,trivial⟩
theorem e16 : Band.Earn 3980 1310 1184 90312 6340011271640894304 := approveClipFast 3980 1310 1184 90312 0 2445 2700 6340011271640894304 (by decide +kernel)
theorem e17 : Band.Earn 3980 1310 1184 6611 329453272065646368 := approveClipFast 3980 1310 1184 6611 0 2445 2700 329453272065646368 (by decide +kernel)
theorem e18 : Band.Earn 3980 1310 803 90312 10794553969668528456 := approveClipFast 3980 1310 803 90312 46 1302 3081 10794553969668528456 (by decide +kernel)
theorem e19 : Band.Earn 3980 1310 803 6611 614148972530890464 := approveClipFast 3980 1310 803 6611 46 1302 3081 614148972530890464 (by decide +kernel)
def r8 : Suite := ⟨⟨3980,1310,90312,6611,38,1127,562,845,1184,803,1310,4⟩,1099,1127,851,7,6,0,1200,240239,3962276,104623,3632460,95914,2532,⟨2161,6,664,85,25,56,11,110,23,2002900760056,563,179⟩,⟨81809,6,664,167,831,500,48,1800,200,100,2799,532⟩,5155,1640,3145,268⟩
theorem ts8 : SoundFracSemi r8 424 48173 1272 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 424 424 48173 1272 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 424 424 g0 g0 g0loss 6340011271640894304 329453272065646368 10794553969668528456 614148972530890464 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_4_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2068,680⟩ ⟨5383,1772⟩) 424 424 48173 1272 464280) 23 164789344272418031 := ⟨r8,282,565,t8,by decide +kernel⟩
def r9 : Suite := ⟨⟨3980,1310,90312,6611,38,1127,536,762,1184,803,1310,4⟩,1099,1127,770,9,8,0,1131,173183,5508190,145442,4917288,129840,3428,⟨1554,6,664,68,23,59,10,104,22,2002600600059,461,143⟩,⟨58849,6,664,140,765,500,48,1800,200,100,2637,478⟩,3980,1310,2667,230⟩
theorem ts9 : SoundFracSemi r9 424 48173 1272 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 424 424 48173 1272 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 424 424 g0 g0 g0loss 6340011271640894304 329453272065646368 10794553969668528456 614148972530890464 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_4_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2068,680⟩ ⟨5383,1772⟩) 424 424 48173 1272 464280) 18 102414390155267083 := ⟨r9,365,730,t9,by decide +kernel⟩
theorem sched0_4 : Schedule (strip auxSeed0 ⟨2068,680⟩ ⟨5383,1772⟩) 424 218736598818004783 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2068,680⟩ ⟨5383,1772⟩) 424 424 48173 1272 464280) := schedule (strip auxSeed0 ⟨2068,680⟩ ⟨5383,1772⟩) 424 218736598818004783 97812876316715242 [⟨23,21081349,164789344272418031⟩,⟨18,100000000,102414390155267083⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2068,680⟩ ⟨5383,1772⟩) 424 424 48173 1272 464280) (by decide +kernel) ⟨leaf0_4_0,leaf0_4_1,trivial⟩
theorem leaf0_5_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5383,1772⟩ (finish auxSeed0)) 424 424 48173 1272 464280) 23 164789344272418031 := ⟨r8,282,565,t8,by decide +kernel⟩
theorem leaf0_5_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5383,1772⟩ (finish auxSeed0)) 424 424 48173 1272 464280) 18 102414390155267083 := ⟨r9,365,730,t9,by decide +kernel⟩
theorem sched0_5 : Schedule (strip auxSeed0 ⟨5383,1772⟩ (finish auxSeed0)) 424 218736598818004783 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5383,1772⟩ (finish auxSeed0)) 424 424 48173 1272 464280) := schedule (strip auxSeed0 ⟨5383,1772⟩ (finish auxSeed0)) 424 218736598818004783 112636386514554841 [⟨23,21081349,164789344272418031⟩,⟨18,100000000,102414390155267083⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5383,1772⟩ (finish auxSeed0)) 424 424 48173 1272 464280) (by decide +kernel) ⟨leaf0_5_0,leaf0_5_1,trivial⟩
theorem f0 : windowSemantic d0 424 424 48173 1272 464280 218736598818004783 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨340,112⟩ sched0_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,280⟩ sched0_1 (WindowCoverSemantic.more ⟨850,280⟩ ⟨1298,428⟩ sched0_2 (WindowCoverSemantic.more ⟨1298,428⟩ ⟨2068,680⟩ sched0_3 (WindowCoverSemantic.more ⟨2068,680⟩ ⟨5383,1772⟩ sched0_4 (WindowCoverSemantic.last ⟨5383,1772⟩ sched0_5)))))⟩
def g5 : Grid := ⟨5691,1872,4183,⟨4175620564,27543366029796,10164015644016,420639489116690352⟩,60177712878576⟩
theorem g5ok : Ready g5 := Ready.ok _ (by decide +kernel)
def g5loss : ℤ := 415631239998779352
theorem g5lossok : GoodLoss g5 g5loss := checkLossFull_ok _ _ g5ok (by decide +kernel)
def auxSeed1 : Seed := ⟨g5,5761,1669526,1669526⟩
theorem auxSeed1s : SafePlus auxSeed1 g5loss 424 424 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 5691 1872 1622 90312 29124034410442079016 := approveClipFast 5691 1872 1622 90312 0 3284 3932 29124034410442079016 (by decide +kernel)
theorem e21 : Band.Earn 5691 1872 1622 5761 1067771771895228624 := approveClipFast 5691 1872 1622 5761 0 1943 3932 1067771771895228624 (by decide +kernel)
theorem e22 : Band.Earn 5691 1872 1148 90312 44690157301912777944 := approveClipFast 5691 1872 1148 90312 65 1862 4406 44690157301912777944 (by decide +kernel)
theorem e23 : Band.Earn 5691 1872 1148 5761 1789922491989752808 := approveClipFast 5691 1872 1148 5761 65 1862 4406 1789922491989752808 (by decide +kernel)
def r10 : Suite := ⟨⟨5691,1872,90312,5761,38,1537,727,1263,1622,1148,1872,4⟩,1509,1537,1267,7,6,0,2385,678700,7672251,202584,6899799,182188,4810,⟨3258,6,949,121,27,72,12,133,29,2003001090071,784,251⟩,⟨123382,6,949,211,906,500,48,1800,200,100,3063,620⟩,7779,2492,3016,263⟩
theorem ts10 : SoundFracSemi r10 424 48173 1272 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t10 : PreparedSemantic r10 424 424 48173 1272 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r10 424 424 g5 g5 g5loss 29124034410442079016 1067771771895228624 44690157301912777944 1789922491989752808 g5ok g5ok g5lossok fp e20 e21 e22 e23 (by decide +kernel) P hm
  exact ts10.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 424 424 48173 1272 348528) 13 228486628556352703 := ⟨r10,274,810,t10,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨340,112⟩) 424 254512134870800532 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 424 424 48173 1272 348528) := schedule (strip auxSeed1 empty ⟨340,112⟩) 424 254512134870800532 2004485164303615 [⟨13,100000000,228486628556352703⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 424 424 48173 1272 348528) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def g6 : Grid := ⟨5351,1760,3933,⟨3470991992,21527346915192,7943297149920,309141824759403552⟩,47033138819232⟩
theorem g6ok : Ready g6 := Ready.ok _ (by decide +kernel)
def g6loss : ℤ := 305461259985429192
theorem g6lossok : GoodLoss g6 g6loss := checkLossFull_ok _ _ g6ok (by decide +kernel)
theorem e24 : Band.Earn 5351 1760 1536 90312 22434170598596803392 := approveClipFast 5351 1760 1536 90312 0 3121 3687 22434170598596803392 (by decide +kernel)
theorem e25 : Band.Earn 5351 1760 1536 5761 862799291628194808 := approveClipFast 5351 1760 1536 5761 0 2171 3687 862799291628194808 (by decide +kernel)
theorem e26 : Band.Earn 5351 1760 1079 90312 34992984109718726568 := approveClipFast 5351 1760 1079 90312 61 1750 4144 34992984109718726568 (by decide +kernel)
theorem e27 : Band.Earn 5351 1760 1079 5761 1452474494113583952 := approveClipFast 5351 1760 1079 5761 61 1750 4144 1452474494113583952 (by decide +kernel)
def r11 : Suite := ⟨⟨5351,1760,90312,5761,38,1456,712,1182,1536,1079,1760,4⟩,1428,1456,1187,7,6,0,2358,557137,6647827,175534,6003757,158528,4185,⟨3125,6,892,114,27,69,12,131,28,2003001030069,746,237⟩,⟨118348,6,892,205,913,500,48,1800,200,100,3027,608⟩,7296,2318,3047,265⟩
theorem ts11 : SoundFracSemi r11 424 48173 1272 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t11 : PreparedSemantic r11 424 424 48173 1272 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r11 424 424 g6 g6 g6loss 22434170598596803392 862799291628194808 34992984109718726568 1452474494113583952 g6ok g6ok g6lossok fp e24 e25 e26 e27 (by decide +kernel) P hm
  exact ts11.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 424 424 48173 1272 348528) 15 217283281756567714 := ⟨r11,274,744,t11,by decide +kernel⟩
def r12 : Suite := ⟨⟨5351,1760,90312,5761,38,1456,689,1182,1536,1079,1760,4⟩,1428,1456,1186,7,6,0,2055,584343,6861352,181172,6189337,163428,4315,⟨3028,6,892,114,26,67,12,130,28,2002901030067,745,237⟩,⟨114665,6,892,202,895,500,48,1800,200,100,3009,602⟩,7276,2316,2999,261⟩
theorem ts12 : SoundFracSemi r12 424 48173 1272 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t12 : PreparedSemantic r12 424 424 48173 1272 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r12 424 424 g6 g6 g6loss 22434170598596803392 862799291628194808 34992984109718726568 1452474494113583952 g6ok g6ok g6lossok fp e24 e25 e26 e27 (by decide +kernel) P hm
  exact ts12.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 424 424 48173 1272 348528) 14 210447616300441110 := ⟨r12,274,767,t12,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 424 254512134870800532 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 424 424 48173 1272 348528) := schedule (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 424 254512134870800532 8267692702749260 [⟨15,6257659,217283281756567714⟩,⟨14,100000000,210447616300441110⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 424 424 48173 1272 348528) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
def g7 : Grid := ⟨4841,1592,3558,⟨2570055614,14420155189706,5320019160176,187364131415758248⟩,31504616622348⟩
theorem g7ok : Ready g7 := Ready.ok _ (by decide +kernel)
def g7loss : ℤ := 185133757974067632
theorem g7lossok : GoodLoss g7 g7loss := checkLossFull_ok _ _ g7ok (by decide +kernel)
theorem e28 : Band.Earn 4841 1592 1404 90312 14702495891680189800 := approveClipFast 4841 1592 1404 90312 0 2867 3321 14702495891680189800 (by decide +kernel)
theorem e29 : Band.Earn 4841 1592 1404 5761 583443229390597728 := approveClipFast 4841 1592 1404 5761 0 2513 3321 583443229390597728 (by decide +kernel)
theorem e30 : Band.Earn 4841 1592 976 90312 23497848143640529056 := approveClipFast 4841 1592 976 90312 55 1583 3749 23497848143640529056 (by decide +kernel)
theorem e31 : Band.Earn 4841 1592 976 5761 1026338994470577456 := approveClipFast 4841 1592 976 5761 55 1583 3749 1026338994470577456 (by decide +kernel)
def r13 : Suite := ⟨⟨4841,1592,90312,5761,38,1331,631,1057,1404,976,1592,4⟩,1303,1331,1062,7,6,0,1915,451720,5693195,150327,5163789,136348,3600,⟨2702,6,807,103,26,61,12,122,26,2002900930061,677,215⟩,⟨102297,6,807,189,878,500,48,1800,200,100,2931,576⟩,6445,2048,2978,257⟩
theorem ts13 : SoundFracSemi r13 424 48173 1272 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t13 : PreparedSemantic r13 424 424 48173 1272 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r13 424 424 g7 g7 g7loss 14702495891680189800 583443229390597728 23497848143640529056 1026338994470577456 g7ok g7ok g7lossok fp e28 e29 e30 e31 (by decide +kernel) P hm
  exact ts13.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨941,310⟩) 424 424 48173 1272 348528) 16 183938911112991180 := ⟨r13,274,700,t13,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨850,280⟩ ⟨941,310⟩) 424 254512134870800532 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨941,310⟩) 424 424 48173 1272 348528) := schedule (strip auxSeed1 ⟨850,280⟩ ⟨941,310⟩) 424 254512134870800532 8798075829815607 [⟨16,100000000,183938911112991180⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨941,310⟩) 424 424 48173 1272 348528) (by decide +kernel) ⟨leaf1_2_0,trivial⟩
theorem e32 : Band.Earn 4750 1562 1380 90312 13575843857842728192 := approveClipFast 4750 1562 1380 90312 0 2820 3256 13575843857842728192 (by decide +kernel)
theorem e33 : Band.Earn 4750 1562 1380 5761 538794453001826592 := approveClipFast 4750 1562 1380 5761 0 2574 3256 538794453001826592 (by decide +kernel)
theorem e34 : Band.Earn 4750 1562 958 5761 959749596039177288 := approveClipFast 4750 1562 958 5761 54 1554 3678 959749596039177288 (by decide +kernel)
def r14 : Suite := ⟨⟨4750,1562,90312,5761,38,1308,678,1034,1380,958,1562,4⟩,1280,1308,1040,7,6,0,1837,369458,5010198,132293,4567160,120595,3184,⟨2900,6,792,101,29,65,12,126,27,2003200910065,672,211⟩,⟨109799,6,792,194,952,500,48,1800,200,100,2961,586⟩,6406,2012,3115,268⟩
theorem ts14 : SoundFracSemi r14 424 48173 1272 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t14 : PreparedSemantic r14 424 424 48173 1272 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r14 424 424 g4 g4 g4loss 13575843857842728192 538794453001826592 21782632716196678728 959749596039177288 g4ok g4ok g4lossok fp e32 e33 e14 e34 (by decide +kernel) P hm
  exact ts14.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_3_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨941,310⟩ ⟨1711,562⟩) 424 424 48173 1272 348528) 18 197643590784403687 := ⟨r14,274,630,t14,by decide +kernel⟩
def r15 : Suite := ⟨⟨4750,1562,90312,5761,38,1308,620,1034,1380,958,1562,4⟩,1280,1308,1039,7,6,0,1821,429482,5492845,145037,4987577,131696,3477,⟨2645,6,792,101,26,59,12,120,26,2002900910059,663,211⟩,⟨100152,6,792,187,869,500,48,1800,200,100,2919,572⟩,6282,2000,2975,257⟩
theorem ts15 : SoundFracSemi r15 424 48173 1272 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t15 : PreparedSemantic r15 424 424 48173 1272 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r15 424 424 g4 g4 g4loss 13575843857842728192 538794453001826592 21782632716196678728 959749596039177288 g4ok g4ok g4lossok fp e32 e33 e14 e34 (by decide +kernel) P hm
  exact ts15.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_3_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨941,310⟩ ⟨1711,562⟩) 424 424 48173 1272 348528) 16 179203162192640314 := ⟨r15,274,688,t15,by decide +kernel⟩
theorem sched1_3 : Schedule (strip auxSeed1 ⟨941,310⟩ ⟨1711,562⟩) 424 254512134870800532 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨941,310⟩ ⟨1711,562⟩) 424 424 48173 1272 348528) := schedule (strip auxSeed1 ⟨941,310⟩ ⟨1711,562⟩) 424 254512134870800532 30842831346746168 [⟨18,10561466,197643590784403687⟩,⟨16,100000000,179203162192640314⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨941,310⟩ ⟨1711,562⟩) 424 424 48173 1272 348528) (by decide +kernel) ⟨leaf1_3_0,leaf1_3_1,trivial⟩
theorem e35 : Band.Earn 3980 1310 1170 90312 6545808143289259488 := approveClipFast 3980 1310 1170 90312 0 2403 2714 6545808143289259488 (by decide +kernel)
theorem e36 : Band.Earn 3980 1310 1170 5761 277839533462220288 := approveClipFast 3980 1310 1170 5761 0 2403 2714 277839533462220288 (by decide +kernel)
theorem e37 : Band.Earn 3980 1310 803 5761 510764971771437264 := approveClipFast 3980 1310 803 5761 46 1302 3081 510764971771437264 (by decide +kernel)
def r16 : Suite := ⟨⟨3980,1310,90312,5761,38,1112,633,873,1170,803,1310,4⟩,1084,1112,880,6,5,0,1213,210612,2728898,72056,2576874,68041,1796,⟨3137,6,664,97,33,70,12,131,28,3003700870070,650,205⟩,⟨118784,6,664,200,1048,500,48,1800,200,100,2997,598⟩,6360,2006,3538,298⟩
theorem ts16 : SoundFracSemi r16 424 48173 1272 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t16 : PreparedSemantic r16 424 424 48173 1272 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r16 424 424 g0 g0 g0loss 6545808143289259488 277839533462220288 10794553969668528456 510764971771437264 g0ok g0ok g0lossok fp e35 e36 e18 e37 (by decide +kernel) P hm
  exact ts16.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_4_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1711,562⟩ ⟨5065,1666⟩) 424 424 48173 1272 348528) 22 237979166790323041 := ⟨r16,239,479,t16,by decide +kernel⟩
def r17 : Suite := ⟨⟨3980,1310,90312,5761,38,1112,595,854,1170,803,1310,4⟩,1084,1112,860,6,5,0,1112,222277,3222958,85101,3002150,79271,2093,⟨2656,6,664,97,27,60,12,120,26,2003100870060,639,203⟩,⟨100576,6,664,186,902,500,48,1800,200,100,2913,570⟩,6144,1952,3256,276⟩
theorem ts17 : SoundFracSemi r17 424 48173 1272 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t17 : PreparedSemantic r17 424 424 48173 1272 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r17 424 424 g0 g0 g0loss 6545808143289259488 277839533462220288 10794553969668528456 510764971771437264 g0ok g0ok g0lossok fp e35 e36 e18 e37 (by decide +kernel) P hm
  exact ts17.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_4_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1711,562⟩ ⟨5065,1666⟩) 424 424 48173 1272 348528) 21 199193797940150475 := ⟨r17,258,517,t17,by decide +kernel⟩
def r18 : Suite := ⟨⟨3980,1310,90312,5761,38,1112,528,838,1170,803,1310,4⟩,1084,1112,843,7,6,0,1111,260902,3919120,103483,3599409,95041,2509,⟨2184,6,664,85,26,57,11,111,23,2002900760057,564,179⟩,⟨82710,6,664,167,866,500,48,1800,200,100,2799,532⟩,5175,1644,2952,252⟩
theorem ts18 : SoundFracSemi r18 424 48173 1272 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t18 : PreparedSemantic r18 424 424 48173 1272 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r18 424 424 g0 g0 g0loss 6545808143289259488 277839533462220288 10794553969668528456 510764971771437264 g0ok g0ok g0lossok fp e35 e36 e18 e37 (by decide +kernel) P hm
  exact ts18.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_4_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1711,562⟩ ⟨5065,1666⟩) 424 424 48173 1272 348528) 19 145009999808207977 := ⟨r18,274,584,t18,by decide +kernel⟩
theorem sched1_4 : Schedule (strip auxSeed1 ⟨1711,562⟩ ⟨5065,1666⟩) 424 254512134870800532 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1711,562⟩ ⟨5065,1666⟩) 424 424 48173 1272 348528) := schedule (strip auxSeed1 ⟨1711,562⟩ ⟨5065,1666⟩) 424 254512134870800532 92540117615520304 [⟨22,4350452,237979166790323041⟩,⟨21,13108822,199193797940150475⟩,⟨19,100000000,145009999808207977⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1711,562⟩ ⟨5065,1666⟩) 424 424 48173 1272 348528) (by decide +kernel) ⟨leaf1_4_0,leaf1_4_1,leaf1_4_2,trivial⟩
theorem leaf1_5_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5065,1666⟩ (finish auxSeed1)) 424 424 48173 1272 348528) 22 237979166790323041 := ⟨r16,239,479,t16,by decide +kernel⟩
theorem leaf1_5_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5065,1666⟩ (finish auxSeed1)) 424 424 48173 1272 348528) 19 145009999808207977 := ⟨r18,274,584,t18,by decide +kernel⟩
theorem sched1_5 : Schedule (strip auxSeed1 ⟨5065,1666⟩ (finish auxSeed1)) 424 254512134870800532 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5065,1666⟩ (finish auxSeed1)) 424 424 48173 1272 348528) := schedule (strip auxSeed1 ⟨5065,1666⟩ (finish auxSeed1)) 424 254512134870800532 106570176618825381 [⟨22,13108822,237979166790323041⟩,⟨19,100000000,145009999808207977⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5065,1666⟩ (finish auxSeed1)) 424 424 48173 1272 348528) (by decide +kernel) ⟨leaf1_5_0,leaf1_5_1,trivial⟩
theorem f1 : windowSemantic d0 424 424 48173 1272 348528 254512134870800532 := ⟨auxSeed1,g5loss,g5ok,g5lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨340,112⟩ sched1_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,280⟩ sched1_1 (WindowCoverSemantic.more ⟨850,280⟩ ⟨941,310⟩ sched1_2 (WindowCoverSemantic.more ⟨941,310⟩ ⟨1711,562⟩ sched1_3 (WindowCoverSemantic.more ⟨1711,562⟩ ⟨5065,1666⟩ sched1_4 (WindowCoverSemantic.last ⟨5065,1666⟩ sched1_5)))))⟩
def stops : List Stop := [⟨464280,47069032585046928,218736598818004783⟩,⟨348528,11293496532251179,254512134870800532⟩]
theorem gate : doorsSemantic d0 424 424 48173 1272 stops := ⟨f0,f1,trivial⟩
def ticket : Ticket := ⟨444008438874631050001,338979733850205001,1001119,[]⟩
theorem fit : fitAllPlus d0 g0loss 424 424 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 424 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[29156],[47074,42938]],[(0,348528),(348528,47749),(396277,47749),(444026,20254),(464280,27495),(491775,20254),(512029,27495),(539524,20254),(559778,27495),(587273,20254),(607527,27495),(635022,20254),(655276,27495),(682771,20254),(703025,27495),(730520,20254),(750774,27495),(778269,20254),(798523,27495),(826018,20254),(846272,27495),(873767,20254),(894021,27495),(921516,20254),(941770,27495),(969265,20254),(989519,27495),(1017014,20254),(1037268,27495),(1064763,20254),(1085017,27495),(1112512,20254),(1132766,27495),(1160261,20254),(1180515,27495),(1208010,20254),(1228264,27495),(1255759,20254),(1276013,27495),(1303508,20254),(1323762,27495),(1351257,20254),(1371511,27495),(1399006,20254),(1419260,27495),(1446755,20254),(1467009,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 424 424 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 424 424 48173 1272 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan424to424
