import ProximityPrize.SubmissionBinaryLower.ThinTotal69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAY1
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
private theorem uAPf:affineMoments 1048575 1938 14143 1939 = ![1880830,2430032360,0,2548069966870820,3704256714338454575,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAPd:affineMoments 1048575 1938 14143 14143 = ![25538284,192647794298,0,202005636772849082,1915329352400437226573,0,0,0]:=by
 apply udB 1048575 1938 14143 1939 6102 0 1938 0 1939 0 0 (by decide) _ _ uAPf
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAPe:affineMoments 1048575 1938 14143 14144 = ![25540222,192675203432,0,202034377303656179,1915735829727641999444,0,0,0]:=by
 rw[show (14144:ℕ)=14143+1 by decide,momentsNext,uAPd]
 decide +kernel
theorem ufc:affineMoments 1048575 1938 14143 16082 = ![27418144,220448730528,1214076250,231157001052068832,2346855745311124899488,19238647909682748665,18347423574080,1176743170330]:=by
 apply udB 1048575 1938 14143 14144 969 1 1938 2 1936 2 (-2) (by decide) _ _ uAPe
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAEG:affineMoments 1048575 1937 14139 1938 = ![1878891,2426274578,0,2544129652489061,3696620385066605633,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAEE:affineMoments 1048575 1937 14139 14140 = ![25520266,192467470566,0,201816553844843292,1913124437754512909808,0,0,0]:=by
 apply udB 1048575 1937 14139 1938 6101 0 1937 0 1938 0 0 (by decide) _ _ uAEG
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAEF:affineMoments 1048575 1937 14139 16076 = ![27396250,220204206670,1212198328,230900599482574420,2343546928909230949940,19203169882837621340,18313589055344,1174316895752]:=by
 apply udB 1048575 1937 14139 14140 968 1 1936 2 1936 2 (-2) (by decide) _ _ uAEE
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 1937 14139 16077 = ![27396250,220204206670,1212198328,230900599482574420,2343546928909230949940,19203169882837621340,18313589055344,1174316895752]:=by
 rw[show (16077:ℕ)=16076+1 by decide,momentsNext,uAEF]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1248,10864827823,138,105,427900,12828153551,(if q=1 then 23690884222 else 40968784928),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 4819 21895 23427321661 405146285 q (378503609*q)
   (5939999900000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem u0W:rankKerD 4819 1938=37185425390∧localMoment 4819 1938=145221857045565:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0V:rankKerD 4819 1937=37169660079∧localMoment 4819 1937=145146029459047:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0U:rankKerD 4818 1937=37152863407∧localMoment 4818 1937=145056058056844:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0Y:rankKerD 5248 1938=44752096073∧localMoment 5248 1938=187388045742340:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0X:rankKerD 5246 1937=44695928773∧localMoment 5246 1937=187077096699228:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0a:rankKerD 5642 1938=52330021198∧localMoment 5642 1938=232697031069412:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0Z:rankKerD 5640 1937=52267272916∧localMoment 5640 1937=232329461917460:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0c:rankKerD 6048 1938=60768370873∧localMoment 6048 1938=286495708734340:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0b:rankKerD 6045 1937=60676965076∧localMoment 6045 1937=285921984513425:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨4814,1938,831,1277,428,14143,21895,23430361121,415404463,451478363,451559759,5939999900000000000,true,89064889469,2,⟨true,1280,10710934207,140,103,427902,13152498886,23861335941,0,0⟩,⟨true,1280,10710934207,140,103,427902,13152498886,41147515704,0,0⟩,27418144,220448730528,1214076250,231157001052068832,2346855745311124899488,19238647909682748665,18347423574080,1176743170330,27396250,220204206670,1212198328,230900599482574420,2343546928909230949940,19203169882837621340,18313589055344,1174316895752,37101442300,144772141355620,37085715469,144696545765532,37068938172,144606760983329,44641348598,186748096205412,44585279116,186437964986260,52390029889,233067473502891,52327230307,232699450874319,61699514330,292637253388277,61607169972,292054294448404⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 16862134575 1938 16856891700 1937 17701978863 (-1662) 892 (-806) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-3700237505283814000448) 12368593788547080 30294506158467562 15145512692000722 (-13641870192753922) 499481689661952 (-847813378752512) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-3700368055566059682742) 12368592774885830 30294619329509458 15145627104562596 (-13640982718512748) 498583706529670 (-847858230090648) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-3700520507057949978941) 12368547923547694 30294734810444926 15145742585498064 (-13641044697450436) 498639709919554 (-847768457931262) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-7400475002372411840094) 24737187549697910 60589012249833686 30291025350454600 (-27283740355291504) 998963378217096 (-1695626755627102) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-7400736102936903204682) 24737185522375410 60589238591917478 30291254175578348 (-27281965406809156) 997167411952532 (-1695716458303374) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-7401041005920683797080) 24737095819699138 60589469553788414 30291485137449284 (-27282089364684532) 997279418732300 (-1695536913984602) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<296314*1000000)
  (row:299250575978≤1000000*t+2449384*n₀+1224559*n₁-1102810*n₃-68473*tau+40456*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.uAY1
