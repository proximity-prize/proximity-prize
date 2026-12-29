import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQO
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
private theorem uDcN:affineMoments 1048575 2724 15459 2725 = ![3714175,6744941800,0,7072573975464100,14451036775367022325,0,0,0]:=
 uel' (by decide +kernel)
private theorem ulX:affineMoments 1048575 2724 15459 15459 = ![38407958,322163473128,0,337812513218461108,3512959330237182778003,0,0,0]:=udB_m uDcN (by decide +kernel)
private theorem ulY:affineMoments 1048575 2724 15459 15460 = ![38410682,322205583444,0,337856669039352082,3513641935072336345069,0,0,0]:=udB_s ulX (by decide +kernel)
theorem ufc:affineMoments 1048575 2724 15459 18184 = ![42120770,382930448330,3370614494,401531237499669270,4557439133460641076080,59452044560261321719,56697948593096,4591619130350]:=udB_t ulY (by decide +kernel)
private theorem uBe9:affineMoments 1048575 2723 15455 2724 = ![3711450,6737518900,0,7064790511808050,14429834620367942125,0,0,0]:=
 uel' (by decide +kernel)
private theorem ulS:affineMoments 1048575 2723 15455 15456 = ![38387052,321921406462,0,337558688209967386,3509628317966515192063,0,0,0]:=udB_m uBe9 (by decide +kernel)
private theorem ulT:affineMoments 1048575 2723 15455 18178 = ![42094416,382585621488,3366904406,401169660750753888,4552106616320600882160,59370717736230301687,56620389206180,4584881611450]:=udB_t ulS (by decide +kernel)
theorem ufa:affineMoments 1048575 2723 15455 18179 = ![42094416,382585621488,3366904406,401169660750753888,4552106616320600882160,59370717736230301687,56620389206180,4584881611450]:=udB_s ulT (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,809,10785153415,168,157,428008,8330574809,(if q=1 then 19113631072 else 34063077315),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 5245 26355 28311094721 222026206 q (680638849*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA5W:rankKerD 5245 2724=58867557315/\localMoment 5245 2724=264390781851015:=
 ubt.ubs' (by decide +kernel)
theorem uA5V:rankKerD 5245 2723=58850620699/\localMoment 5245 2723=264291209128991:=
 ubt.ubs' (by decide +kernel)
theorem uA5X:rankKerD 5246 2724=58892431319/\localMoment 5246 2724=264540716268695:=
 ubt.ubs' (by decide +kernel)
theorem uA5U:rankKerD 5244 2723=58825759910/\localMoment 5244 2723=264141386883605:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQO
namespace ProximityPrize.SubmissionBinaryLower.uAQO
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
  ⟨5245,2724,1229,1261,1,15459,26355,28318702491,224294007,705178548,705292956,5936200000000000000,false,0,3,⟨true,809,10788049482,168,157,428008,8415478025,19201430355,0,0⟩,⟨true,809,10788049482,168,157,428008,8415478025,34196224287,0,0⟩,42120770,382930448330,3370614494,401531237499669270,4557439133460641076080,59452044560261321719,56697948593096,4591619130350,42094416,382585621488,3366904406,401169660750753888,4552106616320600882160,59370717736230301687,56620389206180,4584881611450,58867557315,264390781851015,58850620699,264291209128991,58825759910,264141386883605,58892431319,264540716268695,58825759910,264141386883605,93549556325,495165183122875,93458458768,494524442266497,94562525429,502509714307355,94439032478,501631366074755⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inl rfl), by decide +kernel, uA5W, uA5V, uA5U, uA5X, uA5U, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 19066239225 2724 19060996350 2723 20645802215 (-2458) 64 (-2456) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-8599473755033881749502) 29683696399788816 70117308628598256 35055018293666596 (-33294769189891364) 3571405974632 (-2616213747637426) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-8600031564757258253678) 29683694842295424 70117642661205282 35055354165972008 (-33293140701421360) 3906726463228 (-2616338323100448) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-8600509722092573389996) 29683570266832402 70117980078868530 35055691583635256 (-33293149486909744) 4243869579964 (-2616089034901148) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-17198947497874690848102) 59367392757483216 140234617157764250 70110036537622508 (-66589538332567108) 7142811944780 (-5232427491564764) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-17200063117321443856454) 59367389642496432 140235285222978302 70110708282233332 (-66586281355627100) 7813452921972 (-5232676642490808) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-17201019431992074129090) 59367140491570388 140235960058304798 70111383117559828 (-66586298926603868) 8487739155444 (-5232178066092208) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=529289) (ec:E+3*n₃<=285944)
  (tight42:1000*t+1317*(n₀+n₁)<=321973000+1145*n₃) (upper:t<=426595) (ht:tau<=t)
  (row:290284*1000000<=1000000*t+2355789*n₀+1177788*n₁-1116839*n₃-87874*tau+139*E):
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
