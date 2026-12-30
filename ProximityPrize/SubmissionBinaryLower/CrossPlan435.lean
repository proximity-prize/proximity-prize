import ProximityPrize.SubmissionBinaryLower.CrossPlan434
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQa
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
private def _cfg : UgZCore.Cfg :=
  ⟨4800,3000,1346,1168,2,14235,26235,28270038911,250765694,715748653,715874653,5936200000000000000,true,195058748389,3,⟨true,807,10051509726,180,159,427926,8291123733,18340536307,0,0⟩,⟨true,807,10051509726,180,159,427926,8291123733,32536613244,0,0⟩,42715118,368086848806,4502249500,385966603424751450,4116016681594485869500,74285259066844274750,70844020882000,6754499249500,42688884,367754061660,4497749500,385617651203823384,4111113265293180432660,74189787902600249750,70752972385000,6745499250500,52038721900,224615211223650,52025578600,224536973325850,52001281900,224398780662550,52087346503,224891861537852,52025578600,224536973325850,90191056231,467787388755580,90102479560,467175039178970,84521834996,428595255236338,84405724905,427808342663030⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, uA43, uA42, uA4z, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 18072190125 3000 18066947250 2999 19821469183 (-2692) (-356) (-2688) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-8707898892771811857460) 30554143296256056 69552231382810102 34771847367820102 (-33980682342220400) 4710391853862 (-3220800383250500) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-8708791204378361633360) 30554141716767348 69552676318547206 34772294101513006 (-33978943851687978) 5153984828406 (-3220966799982000) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-8709431547708798307860) 30553975300035848 69553124536547206 34772742319513006 (-33978884577687978) 5601536828406 (-3220633800019000) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-17415797773377979007482) 61108286549823228 139104462668445402 69543694687058802 (-67961364636964644) 9420783701212 (-6441600762001000) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-17417582396591078559282) 61108283390845812 139105352539919610 69544588154444610 (-67957887655899800) 10307969650300 (-6441933595464000) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-17418863083251951908282) 61107950557382812 139106248975919610 69545484590444610 (-67957769107899800) 11203073650300 (-6441267595538000) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (row:285061*1000000≤1000000*t+2276421*n₀+1138094*n₁-1113172*n₃-105408*tau+125*E):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
