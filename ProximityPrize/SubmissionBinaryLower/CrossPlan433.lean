import ProximityPrize.SubmissionBinaryLower.CrossPlan432
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQY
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
  ⟨5600, 3600, 1620, 1400, 1, 16487, 30887, 33441589203, 296239887, 515464258, 515615458, 5936200000000000000, false, 0, 3,
   ⟨true,1068,11032230247,194,127,428038,11108268730,22138401825,0,0⟩, ⟨true,1068,11032230247,194,127,428038,11108268730,38723781645,0,0⟩,
   59365044, 596217976092, 7779239400, 625179157438428900, 7756291686018979542600, 149171196874342859700, 142260894907200, 14004574919400,
   59334158, 595759444878, 7772759400, 624698353155963008, 7748411291605411139778, 149010262868732489700, 142107416110800, 13989022920600,
   84409762200, 428567734765100, 84392078400, 428442867754300, 84358242200, 428217140950500, 84443613201, 428793604932500, 84358242200, 428217140950500, 148691703210, 910447663608560, 148568091429, 909438606967962, 138853102900, 830354200591300, 138691094897, 829059920252908⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inl rfl), by decide +kernel, uA5k, uA5j, uA5i, uA5l, uA5i, uA7Z, uA7Y, uA7J, uA7I⟩
private theorem _aw : _cfg.checkAW 21062726025 3600 21057483150 3599 23334260479 (-3240) (-440) (-3238) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-8694633017771023042048) 30584041730743254 69757807007186572 34875555278404572 (-34451025586104368) 2460188923438 (-3340093783320600) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-8696164443273089904214) 30584039535379408 69758579257945678 34876330033042478 (-34448124443797240) 3233981359324 (-3340381375418400) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-8697312316202759993614) 30583751943281608 69759356080345678 34877106855442478 (-34448018949397240) 4010324239324 (-3339805951462800) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-17389266018678188651834) 61168083402152350 139515613879042742 69751110489151142 (-68902051105371532) 4920377843508 (-6680187560161200) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-17392328869682322376166) 61168079011424658 139517158380560954 69752659998426954 (-68896248820757276) 6467962715280 (-6680762744356800) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-17394624615541662554966) 61167503827229058 139518712025360954 69754213643226954 (-68896037831957276) 8020648475280 (-6679611896445600) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=529289) (ec:E+3*n₃<=285944)
  (tight42:1000*t+1317*(n₀+n₁)<=321973000+1145*n₃) (upper:t<=426595) (ht:tau<=t)
  (row:284377*1000000<=1000000*t+2280921*n₀+1140374*n₁-1126357*n₃-109203*tau+126*E):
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
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669469) (n3:(three f).card<=95315)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82131)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
