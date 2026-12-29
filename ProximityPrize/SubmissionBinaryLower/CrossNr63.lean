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
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2724 15459 15459 = ![38407958,322163473128,0,337812513218461108,3512959330237182778003,0,0,0]:=by
 apply udB 1048575 2724 15459 2725 6367 0 2724 0 2725 0 0 (by decide) _ _ uDcN
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2724 15459 15460 = ![38410682,322205583444,0,337856669039352082,3513641935072336345069,0,0,0]:=by
 rw[show (15460:ℕ)=15459+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2724 15459 18184 = ![42120770,382930448330,3370614494,401531237499669270,4557439133460641076080,59452044560261321719,56697948593096,4591619130350]:=by
 apply udB 1048575 2724 15459 15460 1362 1 2724 2 2722 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBe9:affineMoments 1048575 2723 15455 2724 = ![3711450,6737518900,0,7064790511808050,14429834620367942125,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2723 15455 15456 = ![38387052,321921406462,0,337558688209967386,3509628317966515192063,0,0,0]:=by
 apply udB 1048575 2723 15455 2724 6366 0 2723 0 2724 0 0 (by decide) _ _ uBe9
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2723 15455 18178 = ![42094416,382585621488,3366904406,401169660750753888,4552106616320600882160,59370717736230301687,56620389206180,4584881611450]:=by
 apply udB 1048575 2723 15455 15456 1361 1 2722 2 2722 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2723 15455 18179 = ![42094416,382585621488,3366904406,401169660750753888,4552106616320600882160,59370717736230301687,56620389206180,4584881611450]:=by
 rw[show (18179:ℕ)=18178+1 by decide,momentsNext,ulT]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,849,10785153415,168,150,428095,8720284957,(if q=1 then 19503341220 else 34647642536),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 5245 26355 28311094721 222026206 q (680638849*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA5W:rankKerD 5245 2724=58867557315∧localMoment 5245 2724=264390781851015:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5V:rankKerD 5245 2723=58850620699∧localMoment 5245 2723=264291209128991:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5X:rankKerD 5246 2724=58892431319∧localMoment 5246 2724=264540716268695:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5U:rankKerD 5244 2723=58825759910∧localMoment 5244 2723=264141386883605:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6j:rankKerD 6471 2724=93454876544∧localMoment 6471 2724=494480342921795:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6i:rankKerD 6469 2723=93363842335∧localMoment 6469 2723=493840276436255:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6n:rankKerD 6506 2724=94562525429∧localMoment 6506 2724=502509714307355:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6m:rankKerD 6503 2723=94439032478∧localMoment 6503 2723=501631366074755:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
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
  ⟨5245, 2724, 1226, 1261, 1, 15459, 26355, 28311094721, 222026206, 680524441, 680638849, 5936200000000000000, false, 0, 3,
   ⟨true,849,10785153415,168,150,428095,8720284957,19503341220,0,0⟩, ⟨true,849,10785153415,168,150,428095,8720284957,34647642536,0,0⟩,
   42120770, 382930448330, 3370614494, 401531237499669270, 4557439133460641076080, 59452044560261321719, 56697948593096, 4591619130350,
   42094416, 382585621488, 3366904406, 401169660750753888, 4552106616320600882160, 59370717736230301687, 56620389206180, 4584881611450,
   58867557315, 264390781851015, 58850620699, 264291209128991, 58825759910, 264141386883605, 58892431319, 264540716268695, 58825759910, 264141386883605, 93454876544, 494480342921795, 93363842335, 493840276436255, 94562525429, 502509714307355, 94439032478, 501631366074755⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, priced 1 (.inl rfl), priced 2 (.inr rfl), (.inl rfl), by decide +kernel, uA5W, uA5V, uA5U, uA5X, uA5U, uA6j, uA6i, uA6n, uA6m⟩
private theorem _aw : _cfg.checkAW 19066239225 2724 19060996350 2723 20634058503 (-2452) 70 (-2450) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-8283812139069016788716) 28645896163622304 67665894170397636 33829444939686822 (-32130711073940610) 3460025358258 (-2524744841106010) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-8284366913227316603484) 28645894606128912 67666227378783708 33829779987771280 (-32129083409691560) 3794521625900 (-2524869416569032) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-8284843458465047973530) 28645770030665890 67666563972807420 33830116581794992 (-32129093018819480) 4130841103100 (-2524620128369732) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-16567624265967077203330) 57291792285150192 135331788241363010 67658889829662960 (-64261422100665600) 6920050712032 (-5049489678501932) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-16568733814283676832866) 57291789170163408 135332454658135154 67659559925831876 (-64258166772167500) 7589043247316 (-5049738829427976) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-16569686904759139572958) 57291540019237364 135333127846182578 67660233113879300 (-64258185990423340) 8261682201716 (-5049240253029376) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤527181) (ec:E+3*n₃≤282503)
  (tight42:1000*t+1317*(n₀+n₁)≤321267000+1145*n₃) (upper:t≤424556) (ht:tau≤t)
  (row:289755*1000000≤1000000*t+2355789*n₀+1177788*n₁-1116839*n₃-87874*tau+139*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 · apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5667430) (n3:(three f).card≤94168)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<81301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
