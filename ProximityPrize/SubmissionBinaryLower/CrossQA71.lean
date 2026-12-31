import ProximityPrize.SubmissionBinaryLower.FourTight69
set_option Elab.async false
set_option linter.all false
/-! An independent interpolation plan for the companion projection, case QA.
At each regular site we keep the exact mixed-height width for every ordinate. -/
namespace ProximityPrize.SubmissionBinaryLower.B71QA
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
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem uDcR:affineMoments 1048575 2760 11905 2761 = ![3812941,7015811440,0,7356600972792280,15230003163923217670,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2760 11905 11905 = ![29054953,192102866716,0,201434225131156780,1622727016903783659310,0,0,0]:=by
 apply udB 1048575 2760 11905 2761 4572 0 2760 0 2761 0 0 (by decide) _ _ uDcR
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2760 11905 11906 = ![29057713,192135724516,0,201468678994984360,1623137190152650999210,0,0,0]:=by
 rw[show (11906:ℕ)=11905+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2760 11905 14666 = ![32866513,240985488456,3505999940,252691313210177400,2281783258943856599380,48840608459332458970,46578085226440,4839155940740]:=by
 apply udB 1048575 2760 11905 11906 1380 1 2760 2 2758 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBfD:affineMoments 1048575 2759 11901 2760 = ![3810180,7008191080,0,7348610457615460,15207949342035194470,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2759 11901 11902 = ![29037529,191937275210,0,201260590054407959,1620914800553598081320,0,0,0]:=by
 apply udB 1048575 2759 11901 2760 4571 0 2759 0 2760 0 0 (by decide) _ _ uBfD
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2759 11901 14660 = ![32843569,240735148390,3502191140,252428812923550219,2278638845197506447150,48771024278246329570,46511724506800,4832147749660]:=by
 apply udB 1048575 2759 11901 11902 1379 1 2758 2 2758 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2759 11901 14661 = ![32843569,240735148390,3502191140,252428812923550219,2278638845197506447150,48771024278246329570,46511724506800,4832147749660]:=by
 rw[show (14661:ℕ)=14660+1 by decide,momentsNext,ulT]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,710,11024156114,143,172,427833,7298008509,(if q=1 then 18320067471 else 32992226245),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 4022 22945 24632290993 227877396 q (671821925*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
end ProximityPrize.SubmissionBinaryLower.B71QA
namespace ProximityPrize.SubmissionBinaryLower.B71QA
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
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private def _cfg : UgZCore.Cfg :=
  ⟨4010,2760,1227,57,1,11905,22945,24618191959,235185687,787978573,788094493,5936200000000000000,true,134222064563,3,⟨true,733,11095529098,142,167,427838,7531467091,18624899037,0,0⟩,⟨true,733,11095529098,142,167,427838,7531467091,33485160060,0,0⟩,32866513,240985488456,3505999940,252691313210177400,2281783258943856599380,48840608459332458970,46578085226440,4839155940740,32843569,240735148390,3502191140,252428812923550219,2278638845197506447150,48771024278246329570,46511724506800,4832147749660,32625459395,121098248890560,32616635465,121051750070180,32598311695,120963022322050,32643793946,121187053072050,32598311695,120963022322050,59274579143,266764653676202,59207608790,266362762972130,33679340318,126231096305762,33614314760,125909067685430⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 15377352375 2760 15372109500 2759 16988582607 (-2454) (-2340) (-2452) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-7325948509138531310300) 25879787766324371 57745936419536782 28868637748462782 (-28763840325614818) 1804401264968 (-3001203942887260) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-7326685838338933181648) 25879786551112318 57746279785421410 28868982470306390 (-28763432253823978) 2148557063558 (-3001333523959440) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-7327184726940571931788) 25879656970040138 57746625616843810 28869328301728790 (-28763102487919978) 2494106634758 (-3001074220889480) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-14651897008980202174452) 51759575499805173 115491872765789522 57737275460289062 (-57527680614726038) 3608802527692 (-6002407881965720) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-14653371667381005917148) 51759573069381067 115492559497558778 57737964903976278 (-57526864471144358) 4297114124872 (-6002667044110080) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-14654369444584283417428) 51759313907236707 115493251160403578 57738656566821078 (-57526204939336358) 4988213267272 (-6002148437970160) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (row:283247*1000000≤1000000*t+2231880*n₀+1115773*n₁-1113741*n₃-115585*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
