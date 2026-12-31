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
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulX:affineMoments 1048575 2724 15459 15459 = ![38407958,322163473128,0,337812513218461108,3512959330237182778003,0,0,0]:=by
 apply udB 1048575 2724 15459 2725 6367 0 2724 0 2725 0 0 (by decide) _ _ uDcN
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ulY:affineMoments 1048575 2724 15459 15460 = ![38410682,322205583444,0,337856669039352082,3513641935072336345069,0,0,0]:=by
 rw[show (15460:ℕ)=15459+1 by decide,momentsNext,ulX]
 decide+kernel
theorem ufc:affineMoments 1048575 2724 15459 18184 = ![42120770,382930448330,3370614494,401531237499669270,4557439133460641076080,59452044560261321719,56697948593096,4591619130350]:=by
 apply udB 1048575 2724 15459 15460 1362 1 2724 2 2722 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uBe9:affineMoments 1048575 2723 15455 2724 = ![3711450,6737518900,0,7064790511808050,14429834620367942125,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulS:affineMoments 1048575 2723 15455 15456 = ![38387052,321921406462,0,337558688209967386,3509628317966515192063,0,0,0]:=by
 apply udB 1048575 2723 15455 2724 6366 0 2723 0 2724 0 0 (by decide) _ _ uBe9
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ulT:affineMoments 1048575 2723 15455 18178 = ![42094416,382585621488,3366904406,401169660750753888,4552106616320600882160,59370717736230301687,56620389206180,4584881611450]:=by
 apply udB 1048575 2723 15455 15456 1361 1 2722 2 2722 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem ufa:affineMoments 1048575 2723 15455 18179 = ![42094416,382585621488,3366904406,401169660750753888,4552106616320600882160,59370717736230301687,56620389206180,4584881611450]:=by
 rw[show (18179:ℕ)=18178+1 by decide,momentsNext,ulT]
 decide+kernel
def priceWitness(q:ℕ):CapWitness:=
 ⟨true,734,10779660874,168,170,427756,7541339784,(if q=1 then 18318903506 else 32868239668),0,0⟩
theorem priced(q:ℕ)(hq:q=1\/q=2):
  uhe.allowance 5232 26355 28296731875 235449056 q (787050168*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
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
private def _cfg:UgZCore.Cfg :=
 ⟨5232,2724,1249,1229,2,15459,26355,28296731875,235449056,786935760,787050168,5936200000000000000,true,186512714115,3,
  ⟨true,734,10779660874,168,170,427756,7541339784,18318903506,0,0⟩,⟨true,734,10779660874,168,170,427756,7541339784,32868239668,0,0⟩,
  42120770,382930448330,3370614494,401531237499669270,4557439133460641076080,59452044560261321719,56697948593096,4591619130350,
  42094416,382585621488,3366904406,401169660750753888,4552106616320600882160,59370717736230301687,56620389206180,4584881611450,
  58544691122,262446832015213,58527855308,262347972817897,58503065330,262198892388547,58594302905,262745273419635,58527855308,262347972817897,93770666529,496765613478455,93679421090,496123297420995,93139631459,492202124460935,93017334833,491337092598155⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 19066239225 2724 19060996350 2723 20688792159 (-2498) (-40) (-2494)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-9643559542529041714854) 33125218492717008 78023355254194676 39007413257746640 (-36981327631492054) 7169165838910 (-2919540198792082)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-9644142505902160296086) 33125216935223616 78023694793272608 39007754631282944 (-36979711995141436) 7507595833258 (-2919664774255104)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-9644626564607063570068) 33125092359760594 78024037701866096 39008097539876432 (-36979706504211196) 7849955333722 (-2919415486055804)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-19287119072804033963558) 66250436943339600 156046710409240334 78014826465924218 (-73962655215989634) 14338331668764 (-5839080393874076)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-19288284999550271126022) 66250433828352816 156047389487396198 78015509212996826 (-73959423943288398) 15015191657460 (-5839329544800120)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-19289253116960077673986) 66250184677426772 156048075304583174 78016195030183802 (-73959412961427918) 15699910658388 (-5838830968401520)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (row:291241*1000000<=1000000*t+2355789*n₀+1177788*n₁-1116839*n₃-87874*tau+139*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply UgZCore.aw1_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 ·apply UgZCore.aw2_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
