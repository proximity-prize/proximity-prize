import ProximityPrize.SubmissionBinaryLower.MuTail72
import ProximityPrize.SubmissionBinaryLower.NewTail711
import ProximityPrize.SubmissionBinaryLower.NewTail713
import ProximityPrize.SubmissionBinaryLower.TwinPayment64
import ProximityPrize.SubmissionBinaryLower.FourthAb47
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.Swift78x8201
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 5200000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private theorem ufcAux0:affineMoments 1048575 826 16561 827 = ![342378,188536152,0,197694201315324,122520981265172049,0,0,0]:= uel' (by decide +kernel)
private theorem ufcAux1:affineMoments 1048575 826 16561 16561 = ![13346529,113240126804,0,118740760501770932,1311982413110542618326,0,0,0]:= udB_m ufcAux0 (by decide +kernel)
private theorem ufcAux2:affineMoments 1048575 826 16561 16562 = ![13347355,113253806190,0,118755104363605157,1312219961806379218551,0,0,0]:= udB_s ufcAux1 (by decide +kernel)
theorem ufc:affineMoments 1048575 826 16561 17388 = ![13688493,118997489702,94097094,124777787114347094,1413636423666707233539,1674812825290796331,1597227555084,38885581350]:= udB_t ufcAux2 (by decide +kernel)
private theorem ufaAux0:affineMoments 1048575 825 16557 826 = ![341551,187853050,0,196977917977225,121929331227902275,0,0,0]:= uel' (by decide +kernel)
private theorem ufaAux1:affineMoments 1048575 825 16557 16558 = ![13328317,113062333672,0,118554331082394625,1309683122162971998475,0,0,0]:= udB_m ufaAux0 (by decide +kernel)
private theorem ufaAux3:affineMoments 1048575 825 16557 17382 = ![13668629,118790635412,93755956,124560884892243525,1410801932184516232625,1668298591875996850,1591015091792,38697728300]:= udB_t ufaAux1 (by decide +kernel)
theorem ufa:affineMoments 1048575 825 16557 17383 = ![13668629,118790635412,93755956,124560884892243525,1410801932184516232625,1668298591875996850,1591015091792,38697728300]:= udB_s ufaAux3 (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨5666,826,395,2074,733,16561,19865,20976334247,493083792,335571458,335606150,1000000000000000000000,true,38075995770,2,⟨true,1799,11094870000,121,76,428009,18478504344,29571277192,0,0⟩,⟨true,1799,11094870000,121,76,428009,18478504344,49904390796,0,0⟩,13688493,118997489702,94097094,124777787114347094,1413636423666707233539,1674812825290796331,1597227555084,38885581350,13668629,118790635412,93755956,124560884892243525,1410801932184516232625,1668298591875996850,1591015091792,38697728300,24696970542,100247491281246,24669200711,100126127186910,24660186870,100073133229795,31756492076,144395178621799,31700036928,144085232911767,28390868737,122704433609681,28339462295,122434636209565,46970350295,255512326228150,46879178378,254906494668747⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 18231573525 826 18226330650 825 18390261199 (-790) 3358 676 = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-1653539720699839016408) 4586682917081154 12097834619997748 6048365146922350 (-2804151111787948) 1083915660097938 (-114470432696830) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-1653535013633397248322) 4586682411341881 12097843340256094 6048374534204930 (-2803688123372556) 1082424474016032 (-114473901667202) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-1653544298194384913481) 4586678942371509 12097853311719834 6048384505668670 (-2803730508404504) 1082415941472376 (-114466951104352) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-3307079436473039577996) 9173365820493679 24195669203943434 12096730275820320 (-5608302215219658) 2167831316964812 (-228940865052522) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-3307070022340156041824) 9173364809015133 24195686644460126 12096749050385480 (-5607376238388874) 2164848944801000 (-228947802993266) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-3307088591462131372142) 9173357871074389 24195706587387606 12096768993312960 (-5607461008452770) 2164831879713688 (-228933901867566) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<= n₀) (hn1:0<= n₁) (hv:0<= n₃) (he:0<= E) (hz:0<= tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<= t)
  (bad : ¬ (0≤(-158687674) + 1*t + 790*n₀ + 790*n₁ - 3358*n₃ - 676*E + 825*tau ∨ 0≤(-16633284104) + 826*t + 4148*n₃ + 1466*E ∨ 0≤(-666849179) + 826*t + 3304*n₀ + 1652*n₁ - 1652*n₃ + 1466*E ∨ 0≤360519638659574 - 1000000000*t - 2637606308*n₀ - 1318684953*n₁ + 611276818*n₃ - 235991216*E + 24956391*tau)):
  udx q t n₀ n₁ n₃ E tau:=by
 push Not at bad
 obtain ⟨width,_,_,row⟩:=bad
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[width,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[width,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (bad : ¬ (0≤(-158687674) + 1*((f.WF:ℤ)-5242874) + 790*(count f.k 0:ℤ) + 790*(count f.k 1:ℤ) - 3358*(count f.k 3:ℤ) - 676*(exceptionalCount f:ℤ) + 825*(d.natDegree:ℤ) ∨ 0≤(-16633284104) + 826*((f.WF:ℤ)-5242874) + 4148*(count f.k 3:ℤ) + 1466*(exceptionalCount f:ℤ) ∨ 0≤(-666849179) + 826*((f.WF:ℤ)-5242874) + 3304*(count f.k 0:ℤ) + 1652*(count f.k 1:ℤ) - 1652*(count f.k 3:ℤ) + 1466*(exceptionalCount f:ℤ) ∨ 0≤360519638659574 - 1000000000*((f.WF:ℤ)-5242874) - 2637606308*(count f.k 0:ℤ) - 1318684953*(count f.k 1:ℤ) + 611276818*(count f.k 3:ℤ) - 235991216*(exceptionalCount f:ℤ) + 24956391*(d.natDegree:ℤ)))
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 push Not at bad
 obtain ⟨_,hw,hg,_⟩:=bad
 refine UgZAFuCore.ugZ78P _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap 36831287023 472177498 5939999900000000000 ⟨true,1714,14640986634,161,84,428001,17696195989,(if q=1 then 32335085471 else 55823191773),0,0⟩ ?_ ?_ ?_ pass
 . rcases hq with rfl|rfl <;> decide +kernel
 . change 2 * ((5666:ℤ)*1476660+2074*(count f.k 3:ℤ)+733*(exceptionalCount f:ℤ))-1+826*((f.WF:ℤ)-1048574) <= (36831287023:ℤ)
   omega
 . change 2*(733:ℤ)*(exceptionalCount f:ℤ)+826*((f.WF:ℤ)-5242874+4*(count f.k 0:ℤ)+2*(count f.k 1:ℤ)-2*(count f.k 3:ℤ)-235680) <= (472177498:ℤ)+1
   omega
end
end ProximityPrize.SubmissionBinaryLower.Swift78x8201
namespace ProximityPrize.SubmissionBinaryLower.Swift78x8202
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 5200000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private theorem ufcAux0:affineMoments 1048575 670 16340 671 = ![225456,100703680,0,105595310904160,53088042557066440,0,0,0]:= uel' (by decide +kernel)
private theorem ufcAux1:affineMoments 1048575 670 16340 16341 = ![10732191,89465742140,0,93811536996967160,1022505400815138862715,0,0,0]:= udB_m ufcAux0 (by decide +kernel)
theorem ufc:affineMoments 1048575 670 16340 17011 = ![10956641,93183494755,50239615,97709879344986340,1087082767086646596980,878452304874333065,837758224365,16842915265]:= udB_t ufcAux1 (by decide +kernel)
private theorem ufaAux0:affineMoments 1048575 669 16336 670 = ![224785,100254110,0,105123903266195,52772199439629890,0,0,0]:= uel' (by decide +kernel)
private theorem ufaAux1:affineMoments 1048575 669 16336 16336 = ![10713172,89277768494,0,93614432542723682,1020043536857325234719,0,0,0]:= udB_m ufaAux0 (by decide +kernel)
private theorem ufaAux2:affineMoments 1048575 669 16336 16337 = ![10713841,89288697278,0,93625892192183036,1020230741690893241663,0,0,0]:= udB_s ufaAux1 (by decide +kernel)
private theorem ufaAux3:affineMoments 1048575 669 16336 17005 = ![10937621,92994381854,50014496,97511580296656356,1084581622375937016044,874279810367618861,833779019580,16742212924]:= udB_t ufaAux2 (by decide +kernel)
theorem ufa:affineMoments 1048575 669 16336 17006 = ![10937622,92994398859,50015165,97511598127673562,1084581925592384604074,874291739318129675,833790395925,16742660485]:= udB_s ufaAux3 (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨5597,670,332,762,745,16340,19020,20058323039,487034880,336510876,336539016,1000000000000000000000,true,29631970602,2,⟨true,1770,11360402297,113,76,428009,18252038861,29610344006,0,0⟩,⟨true,1770,11360402297,113,76,428009,18252038861,50095755415,0,0⟩,10956641,93183494755,50239615,97709879344986340,1087082767086646596980,878452304874333065,837758224365,16842915265,10937622,92994398859,50015165,97511598127673562,1084581925592384604074,874291739318129675,833790395925,16742660485,19800115433,78383885132302,19772309302,78266942208988,19765039034,78225003417605,25596949258,114031159068317,25544212670,113753372459925,22291466175,93174505217970,22244627227,92941394554178,25737911660,114950540230240,25676637094,114616701651765⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 17836260750 670 17831017875 669 17922240967 (-664) 860 826 = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-1402466952868193190101) 3680535722427525 9785030435828132 4892065864703506 (-2986031517573908) 1123326773644010 (-75526148590035) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-1402465452231462811941) 3680535317735511 9785034941568326 4892070908443532 (-2985847181460986) 1121941305862942 (-75527999151140) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-1402470051501190442376) 3680533467174406 9785040455855926 4892076422731132 (-2985854323459986) 1121934446222042 (-75524289724280) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-2804933901569527192478) 7361071433917428 19570060842577870 9784131714869154 (-5972063026274296) 2246653543948930 (-151052296955620) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-2804930900296066436158) 7361070624533400 19570069854058258 9784141802349206 (-5971694354048452) 2243882608386794 (-151055998077830) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-2804940098835521697028) 7361066923411190 19570080882633458 9784152830924406 (-5971708638046452) 2243868889104994 (-151048579224110) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<= n₀) (hn1:0<= n₁) (hv:0<= n₃) (he:0<= E) (hz:0<= tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<= t)
  (bad : ¬ (0≤(-85980217) + 1*t + 664*n₀ + 664*n₁ - 860*n₃ - 826*E + 669*tau ∨ 0≤(-16604164252) + 670*t + 1524*n₃ + 1490*E ∨ 0≤(-628777125) + 670*t + 2680*n₀ + 1340*n₁ - 1340*n₃ + 1490*E ∨ 0≤381055642376984 - 1000000000*t - 2658592984*n₀ - 1329175910*n₁ + 811255855*n₃ - 304829301*E + 20519931*tau)):
  udx q t n₀ n₁ n₃ E tau:=by
 push Not at bad
 obtain ⟨width,_,_,row⟩:=bad
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[width,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[width,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (bad : ¬ (0≤(-85980217) + 1*((f.WF:ℤ)-5242874) + 664*(count f.k 0:ℤ) + 664*(count f.k 1:ℤ) - 860*(count f.k 3:ℤ) - 826*(exceptionalCount f:ℤ) + 669*(d.natDegree:ℤ) ∨ 0≤(-16604164252) + 670*((f.WF:ℤ)-5242874) + 1524*(count f.k 3:ℤ) + 1490*(exceptionalCount f:ℤ) ∨ 0≤(-628777125) + 670*((f.WF:ℤ)-5242874) + 2680*(count f.k 0:ℤ) + 1340*(count f.k 1:ℤ) - 1340*(count f.k 3:ℤ) + 1490*(exceptionalCount f:ℤ) ∨ 0≤381055642376984 - 1000000000*((f.WF:ℤ)-5242874) - 2658592984*(count f.k 0:ℤ) - 1329175910*(count f.k 1:ℤ) + 811255855*(count f.k 3:ℤ) - 304829301*(exceptionalCount f:ℤ) + 20519931*(d.natDegree:ℤ)))
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 push Not at bad
 obtain ⟨_,hw,hg,_⟩:=bad
 refine UgZAFuCore.ugZ78P _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap 35944077291 470871524 5939999900000000000 ⟨true,1714,14288248273,161,84,428001,17647298028,(if q=1 then 31933449149 else 55044366417),0,0⟩ ?_ ?_ ?_ pass
 . rcases hq with rfl|rfl <;> decide +kernel
 . change 2 * ((5597:ℤ)*1476660+762*(count f.k 3:ℤ)+745*(exceptionalCount f:ℤ))-1+670*((f.WF:ℤ)-1048574) <= (35944077291:ℤ)
   omega
 . change 2*(745:ℤ)*(exceptionalCount f:ℤ)+670*((f.WF:ℤ)-5242874+4*(count f.k 0:ℤ)+2*(count f.k 1:ℤ)-2*(count f.k 3:ℤ)-235680) <= (470871524:ℤ)+1
   omega
end
end ProximityPrize.SubmissionBinaryLower.Swift78x8202
section UnitTailBridge47
namespace ProximityPrize.SubmissionBinaryLower.Wide78x0
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 5200000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private theorem ufcAux0:affineMoments 1048575 1202 33568 1203 = ![724206,580330408,0,608519667403396,548732610081012343,0,0,0]:= uel' (by decide +kernel)
private theorem ufcAux1:affineMoments 1048575 1202 33568 33569 = ![39644321,677225997832,0,710122227005261064,15898427030560633748524,0,0,0]:= udB_m ufcAux0 (by decide +kernel)
theorem ufc:affineMoments 1048575 1202 33568 34771 = ![40366723,701765392171,289804003,735853621845392986,16772561886379080736790,10383393824898630570,9902385700709,174244928005]:= udB_t ufcAux1 (by decide +kernel)
private theorem ufaAux0:affineMoments 1048575 1201 33564 1202 = ![723003,578884402,0,607003422384949,546910083568839049,0,0,0]:= uel' (by decide +kernel)
private theorem ufaAux1:affineMoments 1048575 1201 33564 33564 = ![39605946,676461649190,0,709320750170471468,15878109051584443776776,0,0,0]:= udB_m ufaAux0 (by decide +kernel)
private theorem ufaAux2:affineMoments 1048575 1201 33564 33565 = ![39607147,676501959554,0,709363018609682168,15879527749478111711576,0,0,0]:= udB_s ufaAux1 (by decide +kernel)
private theorem ufaAux3:affineMoments 1048575 1201 33564 34765 = ![40328347,700997396754,289080400,735048321094231368,16751985345100265680276,10356103030744619900,9876359145600,173664600000]:= udB_t ufaAux2 (by decide +kernel)
theorem ufa:affineMoments 1048575 1201 33564 34766 = ![40328348,700997431519,289081601,735048357547940042,16751986612413447731886,10356146811648737374,9876400898365,173666042401]:= udB_s ufaAux3 (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨11489,1202,606,894,1549,33568,38376,40384060927,996724976,154711813,154762297,1000000000000000000000,false,0,2,⟨true,3793,11092619985,233,58,428027,39087290910,50177813743,0,0⟩,⟨true,3793,11092619985,233,58,428027,39087290910,80813107633,0,0⟩,40366723,701765392171,289804003,735853621845392986,16772561886379080736790,10383393824898630570,9902385700709,174244928005,40328348,700997431519,289081601,735048357547940042,16751986612413447731886,10356146811648737374,9876400898365,173666042401,150723214259,1215834593438567,150604293626,1214823280967269,150577407360,1214506118771772,195290913692,1776848016037004,195074646462,1774553318011356,167471817716,1418537116514385,167282650420,1416654285846857,175741160132,1522294819365489,175514875190,1519923500791900⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inl rfl), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 36458952750 1202 36453709875 1201 36472441703 (-1212) 576 1886 = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-2487124060300368924421) 6238570675630013 16636939999071156 8318328623231762 (-5967181919544610) 2270151306961050 (-111739584462889) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-2487131313079035798915) 6238569183481137 16636968666266968 8318359280011258 (-5966328673194246) 2258517929135232 (-111750280482126) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-2487154118758033459860) 6238558487461900 16637001061662256 8318391675406546 (-5966344069025670) 2258467518478868 (-111728861714778) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-4974248104545655735054) 12477141310931678 33273879890602054 16636657192695798 (-11934363800515360) 4540302599234482 (-223479168203376) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-4974262610102989484042) 12477138326633926 33273937224993678 16636718506254790 (-11932657307814632) 4517035843582846 (-223500560241850) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-4974308221460984805932) 12477116934595452 33274002015784254 16636783297045366 (-11932688099477480) 4516935022270118 (-223457722707154) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<= n₀) (hn1:0<= n₁) (hv:0<= n₃) (he:0<= E) (hz:0<= tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<= t)
  (bad : ¬ (0 <= (-13488953) + 1202*t + 1212*(n₀+n₁) + 1310*n₃ - 1886*(E+n₃) \/
   0 <= (-1384278329) + 1202*t - 1310*n₃ + 3098*(E+n₃) \/
   0 <= (-1261442639) + 1202*t + 4808*(n₀+n₁) - 5502*n₃ + 3098*(E+n₃) \/
   0 <= 405944717038891 - 1000000000*t - 1357688583*(n₀+n₁) + 1344468797*n₃ - 368619278*(E+n₃))):
  udx q t n₀ n₁ n₃ E tau:=by
 push Not at bad
 obtain ⟨width,_,_,row⟩:=bad
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[width,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[width,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (bad : ¬ (0 <= (-13488953) + 1202*((f.WF:ℤ)-5242874) + 1212*((count f.k 0:ℤ)+count f.k 1) + 1310*(count f.k 3:ℤ) - 1886*((exceptionalCount f:ℤ)+count f.k 3) \/
   0 <= (-1384278329) + 1202*((f.WF:ℤ)-5242874) - 1310*(count f.k 3:ℤ) + 3098*((exceptionalCount f:ℤ)+count f.k 3) \/
   0 <= (-1261442639) + 1202*((f.WF:ℤ)-5242874) + 4808*((count f.k 0:ℤ)+count f.k 1) - 5502*(count f.k 3:ℤ) + 3098*((exceptionalCount f:ℤ)+count f.k 3) \/
   0 <= 405944717038891 - 1000000000*((f.WF:ℤ)-5242874) - 1357688583*((count f.k 0:ℤ)+count f.k 1) + 1344468797*(count f.k 3:ℤ) - 368619278*((exceptionalCount f:ℤ)+count f.k 3)))
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 push Not at bad
 obtain ⟨_,hw,hg,_⟩:=bad
 refine UgZUtiCore.ugZ78 _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap 40356520408 978155278 5939999900000000000 ⟨true,3719,10944147665,236,59,428026,38359510835,(if q=1 then 49301561348 else 79424492828),0,0⟩ ?_ ?_ ?_ pass
 . rcases hq with rfl|rfl <;> decide +kernel
 . change 2 * ((11489:ℤ)*1476660+894*(count f.k 3:ℤ)+1549*(exceptionalCount f:ℤ))-1+1202*((f.WF:ℤ)-1048574) <= (40356520408:ℤ)
   omega
 . change 2*(1549:ℤ)*(exceptionalCount f:ℤ)+1202*((f.WF:ℤ)-5242874+4*((count f.k 0:ℤ)+count f.k 1)-2*(count f.k 3:ℤ)-235680) <= (978155278:ℤ)+1
   omega
end
end ProximityPrize.SubmissionBinaryLower.Wide78x0
namespace ProximityPrize.SubmissionBinaryLower.Slope77
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private theorem uAmD:affineMoments 1048575 1056 14165 1057 = ![559153, 393643712, 0, 412764758488544, 327012879912548984, 0, 0, 0]:=
 uel' (by decide +kernel)
private theorem uAl9:affineMoments 1048575 1056 14165 14165 = ![14407755, 105788432510, 0, 110927098113750050, 1049316748161246779060, 0, 0, 0]:=udB_m uAmD (by decide +kernel)
private theorem uAmA:affineMoments 1048575 1056 14165 14166 = ![14408811, 105803390750, 0, 110942782949701010, 1049538923862492127460, 0, 0, 0]:=udB_s uAl9 (by decide +kernel)
theorem ufc:affineMoments 1048575 1056 14165 15222 = ![14966379, 113897884014, 196542544, 119430465831471762, 1172795077640830327596, 3028125758055498056, 2887848664800, 103823529040]:=udB_t uAmA (by decide +kernel)
private theorem uAay:affineMoments 1048575 1055 14161 1056 = ![558096, 392527520, 0, 411594348020240, 325776926458019960, 0, 0, 0]:=
 uel' (by decide +kernel)
private theorem uAav:affineMoments 1048575 1055 14161 14162 = ![14391479, 105643825352, 0, 110775466678556815, 1047657831715159149440, 0, 0, 0]:=udB_m uAay (by decide +kernel)
private theorem uAaw:affineMoments 1048575 1055 14161 15216 = ![14947991, 113720576760, 195984976, 119244545894786975, 1170607073046833111480, 3018610550638666280, 2878774246656, 103431001520]:=udB_t uAav (by decide +kernel)
theorem ufa:affineMoments 1048575 1055 14161 15217 = ![14947991, 113720576760, 195984976, 119244545894786975, 1170607073046833111480, 3018610550638666280, 2878774246656, 103431001520]:=udB_s uAaw (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨4809, 1056, 526, 1742, 574, 14165, 18389, 19420440071, 420209776, 359877141, 359921493, 5936200000000000000, false, 0, 2,
   ⟨true,1604,10533105873,118,83,428002,16490720943,27021729664,0,0⟩, ⟨true,1604,10533105873,118,83,428002,16490720943,45799184473,0,0⟩,
   14966379, 113897884014, 196542544, 119430465831471762, 1172795077640830327596, 3028125758055498056, 2887848664800, 103823529040,
   14947991, 113720576760, 195984976, 119244545894786975, 1170607073046833111480, 3018610550638666280, 2878774246656, 103431001520,
   21950587981, 78387001725144, 21931977955, 78312657445240, 21922383196, 78263847038608, 27811592060, 109917697667512, 27766126561, 109691213356800, 27294798740, 107004867652760, 27249999721, 106783312085408, 41887430452, 198071712255256, 41811059086, 197612421173588⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inl rfl), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 15960360075 1056 15955117200 1055 16408719783 (-1052) 2432 96 = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-1773712828399344680234) 5379326484405007 13810113246044020 6904342068607318 (-4708550539571574) 730702478438290 (-200647883817392) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-1773719061084687169256) 5379325931329340 13810133627761308 6904363160336772 (-4708074294234152) 729716975658300 (-200655135261504) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-1773743528962493643864) 5379318679885228 13810155330538140 6904384863113604 (-4708124466433064) 729714995176764 (-200640611743264) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-3547425651871108673632) 10758652953862023 27620226453713226 13808684118029340 (-9417101066059074) 1461404954845768 (-401295767077216) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-3547438117241793651676) 10758651847710689 27620267217147802 13808726301488248 (-9416148575384230) 1459433949285788 (-401310269965440) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-3547487052997406600892) 10758637344822465 27620310622701466 13808769707041912 (-9416248919782054) 1459429988322716 (-401281222928960) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<= n₀) (hn1:0<= n₁) (hv:0<= n₃) (he:0<= E) (hz:0<= tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<= t)
  (row:329734000000<=1000000*t+1283490*(n₀+n₁)-875310*n₃-37302*tau+135650*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZUtiCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.Slope77
namespace ProximityPrize.SubmissionBinaryLower.JetPrice77
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private theorem uAmD:affineMoments 1048575 1844 13647 1845 = ![1702935, 2093474760, 0, 2195164249729620, 3036460948438496865, 0, 0, 0]:=
 uel' (by decide +kernel)
private theorem uAl9:affineMoments 1048575 1844 13647 13647 = ![23471724, 170703632910, 0, 178995540766483134, 1637393689310776258455, 0, 0, 0]:=udB_m uAmD (by decide +kernel)
private theorem uAmA:affineMoments 1048575 1844 13647 13648 = ![23473568, 170728797978, 0, 179021928225961988, 1637753798970284178993, 0, 0, 0]:=udB_s uAl9 (by decide +kernel)
theorem ufc:affineMoments 1048575 1844 13647 15492 = ![25173736, 194976877048, 1045886374, 204447855646713736, 2000719384032409109728, 15977953551125825779, 15237779841648, 964568495670]:=udB_t uAmA (by decide +kernel)
private theorem uAay:affineMoments 1048575 1843 13643 1844 = ![1701090, 2090072580, 0, 2191596810537210, 3029882590567692825, 0, 0, 0]:=
 uel' (by decide +kernel)
private theorem uAav:affineMoments 1048575 1843 13643 13644 = ![23454390, 170536754080, 0, 178820555824170610, 1635427893937566455125, 0, 0, 0]:=udB_m uAay (by decide +kernel)
private theorem uAaw:affineMoments 1048575 1843 13643 15486 = ![25152714, 194751174618, 1044186206, 204211189753129872, 1997779365717352144578, 15947053086994477987, 15208310831548, 962478423090]:=udB_t uAav (by decide +kernel)
theorem ufa:affineMoments 1048575 1843 13643 15487 = ![25152714, 194751174618, 1044186206, 204211189753129872, 1997779365717352144578, 15947053086994477987, 15208310831548, 962478423090]:=udB_s uAaw (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨4557, 1844, 884, 1343, 449, 13647, 21023, 22242865199, 413497176, 365670447, 365747895, 5936200000000000000, false, 0, 2,
   ⟨true,1578,10703233086,133,86,427999,16227718771,26928854705,0,0⟩, ⟨true,1578,10703233086,133,86,427999,16227718771,45744941024,0,0⟩,
   25173736, 194976877048, 1045886374, 204447855646713736, 2000719384032409109728, 15977953551125825779, 15237779841648, 964568495670,
   25152714, 194751174618, 1044186206, 204211189753129872, 1997779365717352144578, 15947053086994477987, 15208310831548, 962478423090,
   31604920827, 116854551475243, 31590853883, 116790411873667, 31575751470, 116713861816017, 38761849719, 154752096331315, 38710804430, 154482687790225, 46404906729, 198562712270075, 46346911010, 198236046977815, 55226532840, 253038978720845, 55140746193, 252516162417267⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inl rfl), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 16243475325 1844 16238232450 1843 17166043975 (-1768) 918 (-870) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-2760417826677464989726) 9197409319857684 22087216798748206 11042357794705588 (-9716306147421522) 440636944684708 (-621676946156194) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-2760585058980009893760) 9197408389207266 22087325961718852 11042468075254796 (-9715439949459068) 439747386695960 (-621715581045816) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-2760724150497026944278) 9197369754317644 22087437179908740 11042579293444684 (-9715497697365356) 439802115103880 (-621638248360356) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-5520835645807670086958) 18394818614562654 44174433537094134 22084715559213724 (-19432612268271008) 881273888164300 (-1243353890612220) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-5521170110412759895026) 18394816753261818 44174651863035426 22084936120312140 (-19430879872346100) 879494772186804 (-1243431160391464) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-5521448293446793996062) 18394739483482574 44174874299415202 22085158556691916 (-19430995368158676) 879604229002644 (-1243276495020544) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<= n₀) (hn1:0<= n₁) (hv:0<= n₃) (he:0<= E) (hz:0<= tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<= t)
  (row:300165000000<=1000000*t+1200595*(n₀+n₁)-1056418*n₃-67597*tau+47809*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZUtiCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.JetPrice77
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucZ ucK
open udD (G_val)
section
open ubY ujF
open udR ucF
open udj (three regular)
open ucg (count ueQ)
open ucu (exceptionalCount)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K}
private theorem uB70 (t a b v e τ:ℤ)
  (an:0<=a) (bn:0<=b) (vn:0<=v) (d:τ<=t)
  (cash:1000000*t+1241726*(a+b)+71386*(e+v)<=308826541114+1098115*v+54409*τ)
  (up:2097163+11*v<=7*t+8*(a+b))
  (tg:¬ (962698*t+1283490*(a+b)+135650*(e+v)<=329734000000+1010960*v /\
    932403*t+1200595*(a+b)+47809*(e+v)<=300165000000+1104227*v /\
    945591*t+1241726*(a+b)+71386*(e+v)<=308826541114+1098115*v)):
  329734000000<=1000000*t+1283490*(a+b)-875310*v-37302*τ+135650*e \/
  300165000000<=1000000*t+1200595*(a+b)-1056418*v-67597*τ+47809*e:=by
 by_contra! bad
 apply tg
 refine ⟨?_,?_,?_⟩ <;> linarith only[an,bn,vn,d,cash,bad.1,bad.2]
theorem uB72 (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (cap: ∀ i,f.k i<=3)
  (up:2097163+11*count f.k 3<=7*(f.WF-5242874)+8*(count f.k 0+count f.k 1))
  (many: ¬ ((962698*(f.WF-5242874)+1283490*(count f.k 0+count f.k 1)+135650*(exceptionalCount f+count f.k 3)<=329734000000+1010960*count f.k 3 /\
    932403*(f.WF-5242874)+1200595*(count f.k 0+count f.k 1)+47809*(exceptionalCount f+count f.k 3)<=300165000000+1104227*count f.k 3 /\
    945591*(f.WF-5242874)+1241726*(count f.k 0+count f.k 1)+71386*(exceptionalCount f+count f.k 3)<=308826541114+1098115*count f.k 3 /\
    ubQ.ub2.Jet73.WideSave ((f.WF:ℤ)-5242874) ((count f.k 0:ℤ)+count f.k 1) (count f.k 3) ((exceptionalCount f:ℤ)+count f.k 3)))):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have h:=window.height
 obtain ⟨den,_,red,_⟩:=uAmW f window.weightCap (by omega)
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 have wl:=window.lower
 by_cases wide0 : ubQ.ub2.Jet73.Wide0 ((f.WF:ℤ)-5242874) ((count f.k 0:ℤ)+count f.k 1) (count f.k 3) ((exceptionalCount f:ℤ)+count f.k 3)
 case neg =>
  have pass:=Wide78x0.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) den.natDegree (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by omega) (by omega) (by omega) (by omega) (by omega) wide0
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   Wide78x0.ugZ hq f window cap upper (by omega) den red S P Az native gap wide0 pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 have few: ¬ ((962698*(f.WF-5242874)+1283490*(count f.k 0+count f.k 1)+135650*(exceptionalCount f+count f.k 3)<=329734000000+1010960*count f.k 3 /\
    932403*(f.WF-5242874)+1200595*(count f.k 0+count f.k 1)+47809*(exceptionalCount f+count f.k 3)<=300165000000+1104227*count f.k 3 /\
    945591*(f.WF-5242874)+1241726*(count f.k 0+count f.k 1)+71386*(exceptionalCount f+count f.k 3)<=308826541114+1098115*count f.k 3)):=by
  intro no
  exact many ⟨no.1,no.2.1,no.2.2,wide0⟩
 clear many
 by_cases cash:1000000*(f.WF-5242874)+1241726*(count f.k 0+count f.k 1)+71386*(exceptionalCount f+count f.k 3)<=308826541114+1098115*count f.k 3+54409*den.natDegree
 case neg=>exact uBPl hq window plane tight42 native gap cap up den red cash
 have row:=uB70 ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (exceptionalCount f) den.natDegree (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by omega) (by exact_mod_cast cash) (by omega) (by omega)
 rcases row with row|row
 .have pass:=Slope77.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   Slope77.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 .have pass:=JetPrice77.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   JetPrice77.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
end
end ProximityPrize.SubmissionBinaryLower.ucb
end UnitTailBridge47
section UnitTailFinish65
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucZ ucK
open udD (G_val)
section
open ubY ubQ uby ujF
open udR ucF
open udj (three regular)
open ucg (count ueQ)
open ucu (exceptionalCount)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K}
private theorem uPriceTwin78 (t n m v ex z:ℤ)
 (u0:(0≤0 + 1*t))
 (u1:(0≤0 + 1*n))
 (u2:(0≤0 + 1*m))
 (u3:(0≤0 + 1*v))
 (u6:(0≤289412 - 3*v - 1*ex))
 (u7:(0≤0 + 1*t - 1*z))
 (u8:(0≤317877000 - 1000*t - 2556*n - 1278*m + 1210*v))
 (u10:(0≤(-2097166) + 6*t + 8*n + 8*m - 5*v + 1*ex))
 (u12:(0≤329734000000 - 962698*t - 1283490*n - 1283490*m + 875310*v - 135650*ex))
 (u13:(0≤443609317340 - 1000000*t - 2703115*n - 1351504*m - 190079*v - 514859*ex + 13118*z))
 (u14:(0≤(-2097163) + 7*t + 8*n + 8*m - 11*v))
 (u15:(0≤428636 - 1*t))
 (hSP0:(0≤(-158687674) + 1*t + 790*n + 790*m - 3358*v - 676*ex + 825*z ∨ 0≤(-16633284104) + 826*t + 4148*v + 1466*ex ∨ 0≤(-666849179) + 826*t + 3304*n + 1652*m - 1652*v + 1466*ex ∨ 0≤360519638659574 - 1000000000*t - 2637606308*n - 1318684953*m + 611276818*v - 235991216*ex + 24956391*z))
 (hSP1:(0≤(-85980217) + 1*t + 664*n + 664*m - 860*v - 826*ex + 669*z ∨ 0≤(-16604164252) + 670*t + 1524*v + 1490*ex ∨ 0≤(-628777125) + 670*t + 2680*n + 1340*m - 1340*v + 1490*ex ∨ 0≤381055642376984 - 1000000000*t - 2658592984*n - 1329175910*m + 811255855*v - 304829301*ex + 20519931*z))
 :False:=by
 rcases hSP0 with hSP0|hSP0
 ·linarith only[u1,u2,u3,u7,u10,u12,hSP0]
 ·rcases hSP0 with hSP0|hSP0
  ·linarith only[u3,u6,u15,hSP0]
  ·rcases hSP0 with hSP0|hSP0
   ·rcases hSP1 with hSP1|hSP1
    ·linarith only[u0,u3,u7,u8,u12,hSP0,hSP1]
    ·rcases hSP1 with hSP1|hSP1
     ·linarith only[u3,u6,u15,hSP1]
     ·rcases hSP1 with hSP1|hSP1
      ·linarith only[u1,u3,u7,u10,u13,u14,hSP1]
      ·linarith only[u1,u3,u7,u10,u14,hSP0,hSP1]
   ·linarith only[u1,u2,u7,u10,u12,u14,hSP0]
private theorem twin78 (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
 (w:den.natDegree+4*1048575+(1048575-1)<= f.WF)
 (cap:∀i,f.k i<=3)
 (wu:2097163+11*count f.k 3<=7*(f.WF-5242874)+8*(count f.k 0+count f.k 1))
 (ss:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=317877000+1210*count f.k 3)
 (ip:962698*(f.WF-5242874)+1283490*(count f.k 0+count f.k 1)+135650*(exceptionalCount f+count f.k 3)<=329734000000+1010960*count f.k 3)
 (un:2097166+5*count f.k 3<=6*(f.WF-5242874)+8*(count f.k 0+count f.k 1)+exceptionalCount f):
 FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have wl:=window.lower
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 rcases uAFH hq window plane tight42 native gap cap den red with paid|saved
 .exact paid
 have ca:(f.WF:ℤ)-5242874+2*((count f.k 0:ℤ)+count f.k 1)<=531401:=by clear * - plane wl;omega
 have cb:(exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)<=289412:=by clear * - ev threeCount;omega
 have cc:1000*((f.WF:ℤ)-5242874)+1317*((count f.k 0:ℤ)+count f.k 1)<=322680000+1145*(count f.k 3:ℤ):=by clear * - tight42 wl;omega
 have cd:(f.WF:ℤ)-5242874<=428636:=by clear * - upper;omega
 have ce:(den.natDegree:ℤ)<=(f.WF:ℤ)-5242874:=by clear * - w;omega
 have cf:(three f).card<=96471:=by clear * - cb threeCount;omega
 have cg:5939999900000000000*q+2097152*(42*q)<=uhT q:=by
  unfold uhT escapeReserve denominatorReserve
  clear * - hq;omega
 by_cases tagRow76:1000000*((f.WF:ℤ)-5242874)+2703115*(count f.k 0:ℤ)+1351504*(count f.k 1:ℤ)+190079*(count f.k 3:ℤ)-13118*(den.natDegree:ℤ)+514859*(exceptionalCount f:ℤ)<443609317341
 case neg=>
  have row:443609317341<=1000000*((f.WF:ℤ)-5242874)+2703115*(count f.k 0:ℤ)+1351504*(count f.k 1:ℤ)+190079*(count f.k 3:ℤ)-13118*(den.natDegree:ℤ)+514859*(exceptionalCount f:ℤ):=le_of_not_gt tagRow76
  have pass:=Tag76.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   Tag76.ugZ hq f window cap upper cf den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
 by_cases hSP0:(0≤(-158687674) + 1*((f.WF:ℤ)-5242874) + 790*(count f.k 0:ℤ) + 790*(count f.k 1:ℤ) - 3358*(count f.k 3:ℤ) - 676*(exceptionalCount f:ℤ) + 825*(den.natDegree:ℤ) ∨ 0≤(-16633284104) + 826*((f.WF:ℤ)-5242874) + 4148*(count f.k 3:ℤ) + 1466*(exceptionalCount f:ℤ) ∨ 0≤(-666849179) + 826*((f.WF:ℤ)-5242874) + 3304*(count f.k 0:ℤ) + 1652*(count f.k 1:ℤ) - 1652*(count f.k 3:ℤ) + 1466*(exceptionalCount f:ℤ) ∨ 0≤360519638659574 - 1000000000*((f.WF:ℤ)-5242874) - 2637606308*(count f.k 0:ℤ) - 1318684953*(count f.k 1:ℤ) + 611276818*(count f.k 3:ℤ) - 235991216*(exceptionalCount f:ℤ) + 24956391*(den.natDegree:ℤ))
 case neg=>
  have pass:=Swift78x8201.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce hSP0
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   Swift78x8201.ugZ hq f window cap upper cf den red S P Az native gap hSP0 pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
 by_cases hSP1:(0≤(-85980217) + 1*((f.WF:ℤ)-5242874) + 664*(count f.k 0:ℤ) + 664*(count f.k 1:ℤ) - 860*(count f.k 3:ℤ) - 826*(exceptionalCount f:ℤ) + 669*(den.natDegree:ℤ) ∨ 0≤(-16604164252) + 670*((f.WF:ℤ)-5242874) + 1524*(count f.k 3:ℤ) + 1490*(exceptionalCount f:ℤ) ∨ 0≤(-628777125) + 670*((f.WF:ℤ)-5242874) + 2680*(count f.k 0:ℤ) + 1340*(count f.k 1:ℤ) - 1340*(count f.k 3:ℤ) + 1490*(exceptionalCount f:ℤ) ∨ 0≤381055642376984 - 1000000000*((f.WF:ℤ)-5242874) - 2658592984*(count f.k 0:ℤ) - 1329175910*(count f.k 1:ℤ) + 811255855*(count f.k 3:ℤ) - 304829301*(exceptionalCount f:ℤ) + 20519931*(den.natDegree:ℤ))
 case neg=>
  have pass:=Swift78x8202.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce hSP1
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   Swift78x8202.ugZ hq f window cap upper cf den red S P Az native gap hSP1 pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
 apply False.elim
 apply uPriceTwin78 ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) den.natDegree
  (by clear * - wl;omega)
  (by clear * - wl;omega)
  (by clear * - wl;omega)
  (by clear * - wl;omega)
  (by clear * - cb;omega)
  (by clear * - ce;omega)
  (by clear * - ss wl;omega)
  (by clear * - un wl;omega)
  (by clear * - ip wl;omega)
  (by clear * - tagRow76;omega)
  (by clear * - wu wl;omega)
  (by clear * - cd;omega) hSP0 hSP1
open ubQ.ub2 ucP ubY.ubh ucn
theorem uDhk {u₀ u₁:I-> K} {q:ℕ} {f:ucZ.Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az)
  (cap: ∀ i,d.D.k i<=3):
  (tags47 d.D).card<= exceptionalCount f+count f.k 3:=by
 have sub:tags47 d.D ⊆ uc1.exceptions f ∪ uc1.forced f:=by
  intro i hi
  obtain ⟨hb,ha⟩:=(Finset.mem_filter.mp hi).2
  have hc:=cap i
  by_cases h:d.D.k i=2
  .refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d.orders ▸ h,?_⟩)
   exact (d.slopeFibre i).mp ((uAB6 (D:=d.D) i (by omega)
    (by omega)).mpr ⟨ha,upT (D:=d.D) i hb⟩)
  .exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[<-d.orders];omega⟩)
 have:=(Finset.card_le_card sub).trans (Finset.card_union_le _ _)
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (ueK.exceptional f)
 have e:B.filter (ueK.exceptional f)=uc1.exceptions f:=by
  unfold B uc1.exceptions
  rw[Finset.filter_filter]
 have r:B.filter (fun i=> ¬ ueK.exceptional f i)=regular f:=by
  unfold B regular
  rw[Finset.filter_filter]
 rw[e,r] at eq
 have he:exceptionalCount f=B.card-(regular f).card:=rfl
 change (tags47 d.D).card<=(uc1.exceptions f).card+count f.k 3 at this
 omega
def uAYD {D:ubN} (s:ubh D):Prop:=
 ∃f:Twin s,¬ ujH D /\
 2097163+11*D.n3<=7*cost D+8*(D.n0+D.n1) /\
 1000*cost D+1300*(2*D.n0+D.n1)<=318958000+1197*D.n3/\D.gj 1≠0 /\
 1000*cost D+1278*(2*D.n0+D.n1)<=317877000+1210*D.n3
theorem uCiC (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (s:ubh d.D) (ab:uAYD s):
  FamilyPayment u₀ u₁ q S P Az (uhT q)\/ui1 s:=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 obtain ⟨t,ng,up,sh,mid,short41b⟩:=ab
 have tight:=uDhk d low.orderCap
 have wu:=up
 rw[cost,d.weight,counts.1,counts.2.1,counts.2.2.2] at wu
 norm_num[wY] at wu
 have wl:=window.lower
 by_cases sm:uAZU d.D
 .by_cases ip:962698*(f.WF-5242874)+1283490*(count f.k 0+count f.k 1)+135650*(exceptionalCount f+count f.k 3)<=329734000000+1010960*count f.k 3
  case neg=>exact Or.inl (uB72 hq window plane tight42 native gap cap (by omega) (fun h=>ip h.1))
  have hs:962698*cost d.D+1283490*(d.D.n0+d.D.n1)+135650*(tags47 d.D).card<=329734000000+1010960*d.D.n3:=by
   rw[cost,d.weight,counts.1,counts.2.1,counts.2.2.2]
   norm_num[wY]
   omega
  have strong:986882*cost d.D+1351504*(d.D.n0+d.D.n1)+514859*(tags47 d.D).card<=443609317341+324780*d.D.n3:=by
   have r:=sm.2.2.2.2.2.2.2
   rw[d.weight,stable] at r
   rw[cost,d.weight]
   norm_num[wY]
   clear * - r w wl
   omega
  have ss:=short41b
  rw[cost,d.weight,counts.1,counts.2.1,counts.2.2.2] at ss
  norm_num[wY] at ss
  by_cases un:2097166+5*count f.k 3<=6*(f.WF-5242874)+8*(count f.k 0+count f.k 1)+exceptionalCount f
  ·exact Or.inl (twin78 hq window plane tight42 native gap den red w cap wu ss ip un)
  have paid:6*cost d.D+8*(d.D.n0+d.D.n1)+(tags47 d.D).card<2097166+6*d.D.n3:=by
   rw[cost,d.weight,counts.1,counts.2.1,counts.2.2.2]
   norm_num[wY]
   clear * - un tight
   omega
  exact Or.inr ⟨t,t.deriv_zero (by rw[counts.2.2.2];omega) hs strong paid,ng,up,sh,mid,sm⟩
 left
 have sm:=(not_and.mp sm) short41b
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at sm
 rcases uAFH hq window plane tight42 native gap cap den red with paid|saved
 .exact paid
 have ca:(f.WF:ℤ)-5242874+2*((count f.k 0:ℤ)+count f.k 1)<=531401:=by clear * - plane wl;omega
 have cb:(exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)<=289412:=by clear * - ev threeCount;omega
 have cc:1000*((f.WF:ℤ)-5242874)+1317*((count f.k 0:ℤ)+count f.k 1)<=322680000+1145*(count f.k 3:ℤ):=by clear * - tight42 wl;omega
 have cd:(f.WF:ℤ)-5242874<=428636:=by clear * - upper;omega
 have ce:(den.natDegree:ℤ)<=(f.WF:ℤ)-5242874:=by clear * - w;omega
 have cf:(three f).card<=96471:=by clear * - cb threeCount;omega
 have cg:5939999900000000000*q+2097152*(42*q)<=uhT q:=by
  unfold uhT escapeReserve denominatorReserve
  clear * - hq;omega
 by_cases small0:1000000*((f.WF:ℤ)-5242874)+2416768*(count f.k 0:ℤ)+1208279*(count f.k 1:ℤ)-1107703*(count f.k 3:ℤ)-74453*(den.natDegree:ℤ)+33295*(exceptionalCount f:ℤ)<295979000000
 case neg=>
  have row:295979000000<=1000000*((f.WF:ℤ)-5242874)+2416768*(count f.k 0:ℤ)+1208279*(count f.k 1:ℤ)-1107703*(count f.k 3:ℤ)-74453*(den.natDegree:ℤ)+33295*(exceptionalCount f:ℤ):=le_of_not_gt small0
  have pass:=u51.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   u51.ugZ hq f window cap upper cf den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
 by_cases small1:1000000*((f.WF:ℤ)-5242874)+2475327*(count f.k 0:ℤ)+1237537*(count f.k 1:ℤ)-1099190*(count f.k 3:ℤ)-63112*(den.natDegree:ℤ)+48622*(exceptionalCount f:ℤ)<301986685084
 case neg=>
  have row:301986685084<=1000000*((f.WF:ℤ)-5242874)+2475327*(count f.k 0:ℤ)+1237537*(count f.k 1:ℤ)-1099190*(count f.k 3:ℤ)-63112*(den.natDegree:ℤ)+48622*(exceptionalCount f:ℤ):=le_of_not_gt small1
  have pass:=uAY0.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   uAY0.ugZ hq f window cap upper cf den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
 by_cases hotRow75:1000000*((f.WF:ℤ)-5242874)+2457319*(count f.k 0:ℤ)+1228544*(count f.k 1:ℤ)-1085106*(count f.k 3:ℤ)-63156*(den.natDegree:ℤ)+50796*(exceptionalCount f:ℤ)<301839286233
 case neg=>
  have row:301839286233<=1000000*((f.WF:ℤ)-5242874)+2457319*(count f.k 0:ℤ)+1228544*(count f.k 1:ℤ)-1085106*(count f.k 3:ℤ)-63156*(den.natDegree:ℤ)+50796*(exceptionalCount f:ℤ):=le_of_not_gt hotRow75
  have pass:=HotPrice75.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   HotPrice75.ugZ hq f window cap upper cf den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
 by_cases direct76:1000000*((f.WF:ℤ)-5242874)+2389827*(count f.k 0:ℤ)+1194786*(count f.k 1:ℤ)-1092226*(count f.k 3:ℤ)-75685*(den.natDegree:ℤ)+33948*(exceptionalCount f:ℤ)<295136890720
 case neg=>
  have row:295136890720<=1000000*((f.WF:ℤ)-5242874)+2389827*(count f.k 0:ℤ)+1194786*(count f.k 1:ℤ)-1092226*(count f.k 3:ℤ)-75685*(den.natDegree:ℤ)+33948*(exceptionalCount f:ℤ):=le_of_not_gt direct76
  have pass:=Direct76.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   Direct76.ugZ hq f window cap upper cf den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
 by_cases tagRow76:1000000*((f.WF:ℤ)-5242874)+2703115*(count f.k 0:ℤ)+1351504*(count f.k 1:ℤ)+190079*(count f.k 3:ℤ)-13118*(den.natDegree:ℤ)+514859*(exceptionalCount f:ℤ)<443609317341
 case neg=>
  have row:443609317341<=1000000*((f.WF:ℤ)-5242874)+2703115*(count f.k 0:ℤ)+1351504*(count f.k 1:ℤ)+190079*(count f.k 3:ℤ)-13118*(den.natDegree:ℤ)+514859*(exceptionalCount f:ℤ):=le_of_not_gt tagRow76
  have pass:=Tag76.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   Tag76.ugZ hq f window cap upper cf den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
 by_cases uzP:1000000*((f.WF:ℤ)-5242874)+2297518*(count f.k 0:ℤ)+1148640*(count f.k 1:ℤ)-
   1098530*(count f.k 3:ℤ)-95867*(den.natDegree:ℤ)<287460*1000000
 case neg=>
  have csh:1000*((f.WF:ℤ)-5242874)+1278*(2*(count f.k 0:ℤ)+(count f.k 1:ℤ))<=317877000+1210*(count f.k 3:ℤ):=by
   have sh:=short41b
   rw[cost,d.weight,counts.1,counts.2.1,counts.2.2.2] at sh
   norm_num[wY] at sh
   clear * - sh wl;omega
  have pass:=uAQ0.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   ca cb cc cd ce csh small0 (le_of_not_gt uzP)
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   uAQ0.ugZ hq f window cap upper cf den red S P Az native gap pass
  have cg72:5939900000000000000*q+2097152*(42*q)<=uhT q:=by clear * - cg;omega
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg72⟩
 by_cases uz75:1000000*((f.WF:ℤ)-5242874)+2254000*(count f.k 0:ℤ)+1127000*(count f.k 1:ℤ)-
   1068800*(count f.k 3:ℤ)-95867*(den.natDegree:ℤ)<287931*1000000
 case neg=>
  have csh:1000*((f.WF:ℤ)-5242874)+1278*(2*(count f.k 0:ℤ)+(count f.k 1:ℤ))<=317877000+1210*(count f.k 3:ℤ):=by
   have sh:=short41b
   rw[cost,d.weight,counts.1,counts.2.1,counts.2.2.2] at sh
   norm_num[wY] at sh
   clear * - sh wl;omega
  have pass:=MuAb75.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   ca cb cc cd ce csh small0 (le_of_not_gt uz75)
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   MuAb75.ugZ hq f window cap upper cf den red S P Az native gap pass
  have cg72:5939900000000000000*q+2097152*(42*q)<=uhT q:=by clear * - cg;omega
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg72⟩
 have small2:¬(1000000*((f.WF:ℤ)-5242874)+2449384*(count f.k 0:ℤ)+1224559*(count f.k 1:ℤ)-1102810*(count f.k 3:ℤ)-68473*(den.natDegree:ℤ)+40456*(exceptionalCount f:ℤ)<298917634073):=by
  intro fin
  apply sm
  have hit:(↑(tags47 d.D).card:ℤ)<=(↑(exceptionalCount f):ℤ)+count f.k 3:=by exact_mod_cast tight
  exact ⟨by linarith only [hit,small0],by linarith only [hit,small1],by linarith only [hit,fin],uzP,uz75,by linarith only [hit,hotRow75],by linarith only [hit,tagRow76],by linarith only [hit,direct76]⟩
 have row:298917634073<=1000000*((f.WF:ℤ)-5242874)+2449384*(count f.k 0:ℤ)+1224559*(count f.k 1:ℤ)-1102810*(count f.k 3:ℤ)-68473*(den.natDegree:ℤ)+40456*(exceptionalCount f:ℤ):=le_of_not_gt small2
 have pass:=uAY1.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   ca cb cc cd ce saved row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  uAY1.ugZ hq f window cap upper cf den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
end
end ProximityPrize.SubmissionBinaryLower.ucb
end UnitTailFinish65
