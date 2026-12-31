import ProximityPrize.SubmissionBinaryLower.GroupOfCrossPlan430
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQb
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
private def _cfg:UgZCore.Cfg :=
 ⟨5200,3400,1547,1244,2,15505,29105,31333035559,293585056,637870012,638012812,5936200000000000000,true,275227263493,3,
  ⟨true,905,10839532539,185,144,427782,9302710090,20140145477,0,0⟩,⟨true,905,10839532539,185,144,427782,9302710090,35630044247,0,0⟩,
  52728153,498399682256,6553556100,522609357196905200,6100909496638342925700,118232655486408373050,112755570366600,11142683036100,
  52699049,497992836350,6547776100,522182748826840299,6094328290623164297750,118097482301282138050,112626659030000,11129581703900,
  68453028700,324353179903550,68437885200,324252878672550,68408308700,324069063289050,68512216103,324721131021352,68437885200,324252878672550,122362070978,701883351723442,122253521415,701053189546690,110521529090,612223975980730,110382045839,611192405929890⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,uA5R,uA5Q,uA5P,(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 19823310375 3400 19818067500 3399 21844198687 (-3094) (-606) (-3090)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-9567149668738119585232) 33614644814386042 75454513485314020 37722956532857020 (-36980949929091008) 4403938942470 (-3686792502683900)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-9568539418743462507820) 33614642864521229 75455171189604108 37723616425808108 (-36978544829033462) 5059920434118 (-3687034770399600)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-9569479790090622698920) 33614400596805529 75455832872444108 37724278108648108 (-36978415229873462) 5720747834118 (-3686550021108200)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-19134299322478385251836) 67229289576073035 150909026852335638 75445913006574638 (-73961899800205668) 8807877878148 (-7373584999587800)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-19137078822489071097012) 67229285676343409 150910342260915814 75447232792476814 (-73957089600090576) 10119840861444 (-7374069535019200)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-19138959565183391479212) 67228801140912009 150911665626595814 75448556158156814 (-73956830401770576) 11441495661444 (-7373100036436400)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (row:284690*1000000<=1000000*t+2244772*n₀+1122289*n₁-1101832*n₃-109671*tau+128*E):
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
