import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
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
 uel' (by decide +kernel)
private theorem ulX:affineMoments 1048575 2760 11905 11905 = ![29054953,192102866716,0,201434225131156780,1622727016903783659310,0,0,0]:=udB_m uDcR (by decide +kernel)
private theorem ulY:affineMoments 1048575 2760 11905 11906 = ![29057713,192135724516,0,201468678994984360,1623137190152650999210,0,0,0]:=udB_s ulX (by decide +kernel)
theorem ufc:affineMoments 1048575 2760 11905 14666 = ![32866513,240985488456,3505999940,252691313210177400,2281783258943856599380,48840608459332458970,46578085226440,4839155940740]:=udB_t ulY (by decide +kernel)
private theorem uBfD:affineMoments 1048575 2759 11901 2760 = ![3810180,7008191080,0,7348610457615460,15207949342035194470,0,0,0]:=
 uel' (by decide +kernel)
private theorem ulS:affineMoments 1048575 2759 11901 11902 = ![29037529,191937275210,0,201260590054407959,1620914800553598081320,0,0,0]:=udB_m uBfD (by decide +kernel)
private theorem ulT:affineMoments 1048575 2759 11901 14660 = ![32843569,240735148390,3502191140,252428812923550219,2278638845197506447150,48771024278246329570,46511724506800,4832147749660]:=udB_t ulS (by decide +kernel)
theorem ufa:affineMoments 1048575 2759 11901 14661 = ![32843569,240735148390,3502191140,252428812923550219,2278638845197506447150,48771024278246329570,46511724506800,4832147749660]:=udB_s ulT (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,820,11180527123,141,152,428013,8440037360,(if q=1 then 19618467331 else 35018011539),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 4022 22945 24632290993 224953006 q (671821925*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA4Y:rankKerD 4022 2760=32845838393/\localMoment 4022 2760=122166824602172:=
 ubt.ubs' (by decide +kernel)
theorem uA4X:rankKerD 4022 2759=32836951187/\localMoment 4022 2759=122119938670248:=
 ubt.ubs' (by decide +kernel)
theorem uA4Z:rankKerD 4023 2760=32864239196/\localMoment 4023 2760=122256160985978:=
 ubt.ubs' (by decide +kernel)
theorem uA4W:rankKerD 4021 2759=32818561189/\localMoment 4021 2759=122030679045050:=
 ubt.ubs' (by decide +kernel)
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
  ⟨4022,2760,1211,25,1,11905,22945,24637332463,227250687,696040572,696156492,5936200000000000000,true,132309845535,3,⟨true,820,11182906870,141,152,428013,8526058226,19706867944,0,0⟩,⟨true,820,11182906870,141,152,428013,8526058226,35151802342,0,0⟩,32866513,240985488456,3505999940,252691313210177400,2281783258943856599380,48840608459332458970,46578085226440,4839155940740,32843569,240735148390,3502191140,252428812923550219,2278638845197506447150,48771024278246329570,46511724506800,4832147749660,32845838393,122166824602172,32836951187,122119938670248,32818561189,122030679045050,32864239196,122256160985978,32818561189,122030679045050,59174199081,266159421424498,59107303724,265758212156410,33307514768,124413586183722,33242927450,124094901866410⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, uA4Y, uA4X, uA4W, uA4Z, uA4W, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 15377352375 2760 15372109500 2759 16958198703 (-2422) (-2372) (-2420) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-6456139497024532574520) 22860215686758802 51192734932567876 25592544144940544 (-25547307836477780) 1564150700828 (-2651030484678460) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-6456856902851185225932) 22860214471546749 51193073775465648 25592884348698168 (-25546938275220820) 1903788413434 (-2651160065750640) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-6457351509582922433672) 22860084890474569 51193415097268848 25593225670501368 (-25546603999697620) 2244828365434 (-2650900762680680) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-12912278984773862674604) 45720431340674035 102385469791586798 51185088253112130 (-51094615636251490) 3128301399460 (-5302060965548120) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-12913713796427167977428) 45720428910249929 102386147477382342 51185768660627378 (-51093876513737570) 3807576824672 (-5302320127692480) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-12914703009890642392908) 45720169748105569 102386830120988742 51186451304233778 (-51093207962691170) 4489656728672 (-5301801521552560) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=529289) (ec:E+3*n₃<=285944)
  (tight42:1000*t+1317*(n₀+n₁)<=321973000+1145*n₃) (upper:t<=426595) (ht:tau<=t)
  (row:282958*1000000<=1000000*t+2231880*n₀+1115773*n₁-1113741*n₃-115585*tau):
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
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
