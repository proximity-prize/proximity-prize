import ProximityPrize.SubmissionBinaryLower.CrossPlan433
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQZ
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
 ⟨4400,2800,1233,1076,2,12959,24159,26161265815,241985056,765735958,765853558,5936200000000000000,true,150044235663,3,
  ⟨true,754,11088184273,151,164,427762,7750127551,18836214672,0,0⟩,⟨true,754,11088184273,151,164,427762,7750127551,33798464043,0,0⟩,
  36294480,285973279920,3660626200,299864381188914000,2920262478443076708000,55117127417804713100,52563846272000,5125791346200,
  36270322,285692257194,3656706200,299569707835948872,2916474338380870217094,55040850479116763100,52491102834800,5118474013800,
  40634508400,161615010952100,40623545400,161554554554100,40602828400,161446178631100,40675971203,161831988103702,40623545400,161554554554100,70446989761,336286974849068,70371871704,335808943071580,66177821426,309154217528200,66079035799,308537656081452⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,uA4k,uA4j,uA4i,(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 16524493425 2800 16519250550 2799 18164785631 (-2466) (-314) (-2462)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-7939567623396071454268) 27773203926299994 63446038456571912 31718751690381912 (-31242112107697456) 4179489569526 (-3001630499373800)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-7940270369006342275598) 27773202584298080 63446393320736084 31719108087604084 (-31240752961703882) 4533183513682 (-3001765797503200)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-7940792093692535171798) 27773067286168680 63446750989376084 31719465756244084 (-31240707419143882) 4890271993682 (-3001495056204400)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-15879135236423957269010) 55546407816329666 126892076830287022 63437503339341022 (-62484224174594476) 8358979133644 (-6003260994827600)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-15880540727644498911670) 55546405132325838 126892786558615366 63438216133785366 (-62481505882607328) 9066367021956 (-6003531591086400)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-15881584177016884704070) 55546134536067038 126893501895895366 63438931471065366 (-62481414797487328) 9780543981956 (-6002990108488800)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (row:285921*1000000<=1000000*t+2284487*n₀+1142110*n₁-1125920*n₃-108072*tau+117*E):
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
