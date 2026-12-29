import ProximityPrize.SubmissionBinaryLower.EvenPayer47
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.uAYZ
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
private theorem uDcX:affineMoments 1048575 2936 18537 2937 = ![4314453,8444822672,0,8855025710881064,19500980371787823194,0,0,0]:=
 uel' (by decide +kernel)
private theorem uDb2:affineMoments 1048575 2936 18537 18537 = ![50123853,500277449672,0,524578355330657264,6530706066487320311594,0,0,0]:=udB_m uDcX (by decide +kernel)
private theorem uDb3:affineMoments 1048575 2936 18537 18538 = ![50126789,500331874304,0,524635423634848084,6531763941642105541934,0,0,0]:=udB_s uDb2 (by decide +kernel)
theorem ufc:affineMoments 1048575 2936 18537 21474 = ![54436837,584447488924,4220254844,612836945798813476,8255283855180739207844,88528297185207194406,84427252678808,6196388635580]:=udB_t uDb3 (by decide +kernel)
private theorem uBfJ:affineMoments 1048575 2935 18533 2936 = ![4311516,8436199640,0,8845983819413180,19474433378438115770,0,0,0]:=
 uel' (by decide +kernel)
private theorem uBei:affineMoments 1048575 2935 18533 18534 = ![50099445,499946727390,0,524231568272528655,6525316317547949592000,0,0,0]:=udB_m uBfJ (by decide +kernel)
private theorem uBet:affineMoments 1048575 2935 18533 21468 = ![54406557,583986378882,4215944796,612353437408170075,8246896910234478874170,88417991995686845310,84322057340208,6187952435940]:=udB_t uBei (by decide +kernel)
theorem ufa:affineMoments 1048575 2935 18533 21469 = ![54406557,583986378882,4215944796,612353437408170075,8246896910234478874170,88417991995686845310,84322057340208,6187952435940]:=udB_s uBet (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,872,10675671167,194,150,428015,8975719414,(if q=1 then 19649293429 else 34811837449),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 6264 30281 32360694901 239261806 q (631698465*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA6P:rankKerD 6264 2936=92450652136/\localMoment 6264 2936=484285931504874:=
 ubt.ubs' (by decide +kernel)
theorem uA6O:rankKerD 6264 2935=92425490700/\localMoment 6264 2935=484117842708210:=
 ubt.ubs' (by decide +kernel)
theorem uA6N:rankKerD 6263 2935=92393023336/\localMoment 6263 2935=483887510662358:=
 ubt.ubs' (by decide +kernel)
theorem uA6Q:rankKerD 6265 2936=92483134965/\localMoment 6265 2936=484516415593470:=
 ubt.ubs' (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨6264,2936,1370,1582,1,18537,30281,32369119939,241705567,654458163,654581475,5936200000000000000,false,0,3,⟨true,872,10678438543,194,150,428015,9067208824,19743550215,0,0⟩,⟨true,872,10678438543,194,150,428015,9067208824,34954606332,0,0⟩,54436837,584447488924,4220254844,612836945798813476,8255283855180739207844,88528297185207194406,84427252678808,6196388635580,54406557,583986378882,4215944796,612353437408170075,8246896910234478874170,88417991995686845310,84322057340208,6187952435940,92450652136,484285931504874,92425490700,484117842708210,92393023336,483887510662358,92483134965,484516415593470,92393023336,483887510662358,142459621711,874080865145884,142338425568,873095903890842,151183091097,948675956974496,151015002566,947265872122318⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inl rfl), by decide +kernel, uA6P, uA6O, uA6N, uA6Q, uA6N, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 22516050975 2936 22510808100 2935 24246795199 (-2740) 424 (-2738) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-10427117251673593837352) 35606231145369681 84986129232533200 42489527354579152 (-39391212766491860) 4627468079706 (-2820661985217252) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-10427792917021860273848) 35606229132327072 84986561764440772 42489962289071660 (-39388746591647496) 5061761541220 (-2820817975174704) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-10428396140038655872092) 35606073142369620 84986998717107012 42490399241737900 (-39388814207680520) 5498395263908 (-2820505835788024) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-20854234487417518700092) 71212462236332805 169972258335208686 84979054644235318 (-78782425472793164) 9254936153272 (-5641323966124456) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-20855585818114051573084) 71212458210247587 169973123399023830 84979924513220334 (-78777493123104436) 10123523076300 (-5641635946039360) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-20856792264147642769572) 71212146230332683 169973997304356310 84980798418552814 (-78777628355170484) 10996790521676 (-5641011667266000) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=529289) (ec:E+3*n₃<=285944)
  (tight42:1000*t+1317*(n₀+n₁)<=321973000+1145*n₃) (upper:t<=426595) (ht:tau<=t)
  (row:293724*1000000<=1000000*t+2378381*n₀+1189100*n₁-1098466*n₃-78933*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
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
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669469) (n3:(three f).card<=95315)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82131)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.uAYZ
