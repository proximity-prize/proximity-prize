import ProximityPrize.SubmissionBinaryLower.BetaPlans76x3
import ProximityPrize.SubmissionBinaryLower.BetaReceiptEarlyOther76

set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000

namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlydirectrefund076
open ubl (wY N)
open udo (CapWitness)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted ucZ udR uzs uld ueS ucK
open ucF (cut)
open udH (diagonalTop)
open udj (three)
open udD (G_val)
open ucg (count)
open ucu (exceptionalCount)
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcStep0:
  affineMoments 1048575 3172 6102 3173 = ![5035551,10648511848,0,11165757986760676,26566129690000338373,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 3172 6102 6103 = ![14330976,53756046018,0,56367225888847866,243160989282954462883,0,0,0]:=by
 apply udB 1048575 3172 6102 3173 1465 0 3172 0 3173 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcStep2:
  affineMoments 1048575 3172 6102 9275 = ![19361768,89775679330,5321740528,94136502250529588,516531414464262085662,42902300822325755135,40914873501736,8441612799880]:=by
 apply udB 1048575 3172 6102 6103 1586 1 3171 2 3171 2 (-2) (by decide) _ _ ufcStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 3172 6102 9275 = ![19361768,89775679330,5321740528,94136502250529588,516531414464262085662,42902300822325755135,40914873501736,8441612799880]:=
 ufcStep2
private theorem ufaStep0:
  affineMoments 1048575 3171 6098 3172 = ![5032378,10638447092,0,11155204340270354,26532653523333036989,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 3171 6098 6098 = ![14312187,53645722634,0,56251543580905421,242473981353950595389,0,0,0]:=by
 apply udB 1048575 3171 6098 3172 1463 0 3171 0 3172 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep2:
  affineMoments 1048575 3171 6098 6099 = ![14315358,53665059392,0,56271819616899236,242597624621440879259,0,0,0]:=by
 rw[show (6099:ℕ)=6098+1 by decide,momentsNext,ufaStep1]
 decide +kernel
private theorem ufaStep3:
  affineMoments 1048575 3171 6098 9269 = ![19342978,89640192717,5316706565,93994434414772431,515466755545889978334,42836625887018355965,40852240927745,8430964294375]:=by
 apply udB 1048575 3171 6098 6099 1585 1 3171 2 3169 2 (-2) (by decide) _ _ ufaStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep4:
  affineMoments 1048575 3171 6098 9270 = ![19342979,89640201986,5316709736,93994444134010935,515466845633511671910,42836656706723652149,40852270319744,8430974349616]:=by
 rw[show (9270:ℕ)=9269+1 by decide,momentsNext,ufaStep3]
 decide +kernel
theorem ufa:
  affineMoments 1048575 3171 6098 9270 = ![19342979,89640201986,5316709736,93994444134010935,515466845633511671910,42836656706723652149,40852270319744,8430974349616]:=
 ufaStep4
private abbrev cfg : BP76Core.Cfg :=
 ⟨1863,3172,1311,937,130,6102,18790,20366743881,162768839,983928002,984061226,5939915999411919616,
  ⟨true,585,10862268690,120,202,427803,6006216550,16077894781,0,0⟩,⟨true,585,10862268690,120,202,427803,6006216550,29548015363,0,0⟩,
  19361768,89775679330,5321740528,94136502250529588,516531414464262085662,42902300822325755135,40914873501736,8441612799880,
  19342979,89640201986,5316709736,93994444134010935,515466845633511671910,42836656706723652149,40852270319744,8430974349616,
  5554707,92232534784,
  6569985072,17027109088731,6577623927,17050689379458,6585267816,17074291711554,6587004132,17081954652834,21281926562,71705793011853,21317165899,71860166245727,16101268400,50633232481300,16058964312,50463851452353,7624199577,20343725052384,7605604072,20281666273506,7613905732,20308213056918⟩
private theorem cert : BP76Core.Cert cfg :=
 ⟨ufc,ufa,by decide +kernel,by decide +kernel,by decide,by decide +kernel,
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)⟩
abbrev AffinePassFor {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 cfg.AffinePassFor f tau marks
abbrev NativeSurplus {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.NativeSurplus f d marks
theorem uzX {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874≤ f.WF) (height:mixed q f.F≤42*q) (cap: ∀ i,f.k i≤3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=
 BP76Core.uzX cert hq f wfLo height cap d red pass
private theorem _aw : cfg.checkAW 9724484550 3172 9719241675 3171 11000469623 (-2622) (-748) 260 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-4978889679153894365578) 19032008962624056 28386956579676116 13344930982931864 (-16799739574741810) (-1687188470811262) 474494470098090 1689443738271120 (-4949901106435064) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-4980535385185189765868) 19032008246933833 28387471437923310 13345446406826844 (-16798584566557418) (-1686672481641012) 474292634479820 1689443738271120 (-4950097824695296) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-4981185541522573783618) 19031811528673601 28387959495178398 13345934464081932 (-16798445334358026) (-1686184424385924) 474244238260780 1689443738271120 (-4949704202035528) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-9957779353247656391130) 38064017905905133 56773913130501534 26689861952300808 (-33599479132409360) (-3374376939907734) 948988939713880 3378887474825200 (-9899802207839336) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-9961070765310247191710) 38064016474524687 56774942846995922 26690892800090768 (-33597169116040576) (-3373344961567234) 948585268477340 3378887474825200 (-9900195644359800) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-9962371077985015227210) 38063623038004223 56775918961506098 26691868914600944 (-33596890651641792) (-3372368847057058) 948488476039260 3378887474825200 (-9899408399040264) = true := by decide +kernel
theorem paid_oneBoost76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+285457999999)
  (hGlo:2*n₃+265440≤t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁≤2*n₃+285440)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hf:0≤f)
  (hr:0≤r₄)
  (hEhi:E≤0+8000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1052773226111)
  (hInvoice:3936928*n₃+279000*E+1003588*tau+1049008051840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hTrade:3936928*n₃+271000*E+979588*tau+1053202355840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄≤n₁)
  (hCall79_0:0≤n₃):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 let _E:List Int:=[0,0,0,0,0,t,0,0,0,0,0,0,0,0,0,n₁,E,f,r₄,n₃,n₀,tau]
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hCall79_0])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hCall79_0])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hNo,hGlo,hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hCall79_0]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hNo,hGlo,hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hCall79_0]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hNo,hGlo,hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hCall79_0]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hNo,hGlo,hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hCall79_0]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hNo,hGlo,hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hCall79_0]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hNo,hGlo,hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hCall79_0]
theorem paid_twoZero76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+285457999999)
  (hGlo:2*n₃+265440≤t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁≤2*n₃+285440)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hr:0≤r₄)
  (htau0:0≤tau)
  (hEhi:E≤0+8000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1052773226111)
  (hTrade:3936928*n₃+280376*E+989188*tau+1050266343040≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄≤n₁)
  (hBPzero0:393693*n₃+38338*E+763068*tau+1101014013568≤4000000*t+6350769*n₀+2779489*n₁+5679*f+22467*r₄)
  (hBPzero1:393693*n₃+38338*E+1689698*tau+1101014800000≤4000000*t+7440737*n₀+5727531*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 let _E:List Int:=[0,0,0,0,0,t,0,0,0,0,0,0,0,0,0,n₁,E,f,r₄,n₃,n₀,tau]
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn1,hf,hEhi,hNoDirect,hTrade])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn1,hf,hEhi,hNoDirect,hTrade])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hG,hn0,hf,hr,hEhi,hTrade,hBPzero0,hBPzero1]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hG,hn0,hf,hr,hEhi,hTrade,hBPzero0,hBPzero1]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hG,hn0,hf,hr,hEhi,hTrade,hBPzero0,hBPzero1]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hG,hn0,hf,hr,hEhi,hTrade,hBPzero0,hBPzero1]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hG,hn0,hf,hr,hEhi,hTrade,hBPzero0,hBPzero1]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hG,hn0,hf,hr,hEhi,hTrade,hBPzero0,hBPzero1]
theorem paid_deepTrade76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+285457999999)
  (hMark:f≤n₁+E)
  (hGlo:2*n₃+265440≤t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁≤2*n₃+285440)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hr:0≤r₄)
  (hEhi:E≤0+8000)
  (hFourthCount:r₄≤n₁)
  (hBPdeep0:7092643*n₃+728414*E+1038170*tau+1048580232832≤4000000*t+6220307*n₀+3110141*n₁+107903*f+426875*r₄)
  (hBPdeep1:4364467*n₃+38338*E+1088896*tau+1048580494976≤4000000*t+5816317*n₀+2909609*n₁+107903*f+426875*r₄)
  (hBPdeep2:393693*n₃+728414*E+1906817*tau+1048580757120≤4000000*t+6939399*n₀+4130270*n₁+107903*f+22467*r₄)
  (hBPdeep3:393693*n₃+728414*E+314632*tau+1048580494976≤4000000*t+5093669*n₀+2177929*n₁+5679*f+426875*r₄)
  (hCall79_0:4477129*n₃+728414*E+1015240*tau+1048580232832≤4000000*t+5761439*n₀+2880727*n₁+107903*f+22467*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 let _E:List Int:=[0,0,0,0,0,t,0,0,0,0,0,0,0,0,0,n₁,E,f,r₄,n₃,n₀,tau]
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hMark,hn0,hn1,hn3,hf,hFourthCount,hBPdeep0])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hMark,hn0,hn1,hn3,hf,hFourthCount,hBPdeep0])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hMark,hG,hn0,hn3,hr,hBPdeep1,hBPdeep3,hCall79_0]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hMark,hG,hn0,hn3,hr,hBPdeep1,hBPdeep3,hCall79_0]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hMark,hG,hn0,hn3,hr,hBPdeep1,hBPdeep3,hCall79_0]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hMark,hG,hn0,hn3,hr,hBPdeep1,hBPdeep3,hCall79_0]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hMark,hG,hn0,hn3,hr,hBPdeep1,hBPdeep3,hCall79_0]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hMark,hG,hn0,hn3,hr,hBPdeep1,hBPdeep3,hCall79_0]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5673535)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤292845)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(3172:ℤ)*G_val f.WF f.k (Az z)+2*(130:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)≤162768839+1)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_credit cert hq f wfLo wfHi height den red cap ev smallOnes S P Az native credit surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlydirectrefund076


namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlydirectrefund376
open ubl (wY N)
open udo (CapWitness)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted ucZ udR uzs uld ueS ucK
open ucF (cut)
open udH (diagonalTop)
open udj (three)
open udD (G_val)
open ucg (count)
open ucu (exceptionalCount)
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcStep0:
  affineMoments 1048575 3104 6274 3105 = ![4822065,9978459840,0,10463158537498080,24360848864929904760,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 3104 6274 6275 = ![14663330,56129072850,0,58855522303275470,259938313319988307620,0,0,0]:=by
 apply udB 1048575 3104 6274 3105 1585 0 3104 0 3105 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcStep2:
  affineMoments 1048575 3104 6274 9379 = ![19480738,91340311858,4986821216,95777137277265598,532508415915907267468,40923890249104896776,39028111349024,7740795039840]:=by
 apply udB 1048575 3104 6274 6275 1552 1 3103 2 3103 2 (-2) (by decide) _ _ ufcStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 3104 6274 9379 = ![19480738,91340311858,4986821216,95777137277265598,532508415915907267468,40923890249104896776,39028111349024,7740795039840]:=
 ufcStep2
private theorem ufaStep0:
  affineMoments 1048575 3103 6270 3104 = ![4818960,9968821920,0,10453052460353040,24329479601471700600,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 3103 6270 6270 = ![14644641,56016876718,0,58737876278077843,259222337050277219410,0,0,0]:=by
 apply udB 1048575 3103 6270 3104 1583 0 3103 0 3104 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep2:
  affineMoments 1048575 3103 6270 6271 = ![14647744,56036332528,0,58758277149235840,259350250512437860600,0,0,0]:=by
 rw[show (6271:ℕ)=6270+1 by decide,momentsNext,ufaStep1]
 decide +kernel
private theorem ufaStep3:
  affineMoments 1048575 3103 6270 9373 = ![19462048,91204019313,4982000705,95634224360627007,531423257646573495830,40860818118713018140,38967961006557,7730816586207]:=by
 apply udB 1048575 3103 6270 6271 1551 1 3103 2 3101 2 (-2) (by decide) _ _ ufaStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep4:
  affineMoments 1048575 3103 6270 9374 = ![19462049,91204028686,4982003808,95634234188917379,531423349767139152586,40860848615898042456,38967990090976,7730826214816]:=by
 rw[show (9374:ℕ)=9373+1 by decide,momentsNext,ufaStep3]
 decide +kernel
theorem ufa:
  affineMoments 1048575 3103 6270 9374 = ![19462049,91204028686,4982003808,95634234188917379,531423349767139152586,40860848615898042456,38967990090976,7730826214816]:=
 ufaStep4
private abbrev cfg : BP76Core.Cfg :=
 ⟨1959,3104,1145,584,83,6274,18690,20262603703,164784709,971934150,972064518,5939915999411919616,
  ⟨true,593,11276477485,115,199,427806,6088421645,16556490606,0,0⟩,⟨true,593,11276477485,115,199,427806,6088421645,30473013299,0,0⟩,
  19480738,91340311858,4986821216,95777137277265598,532508415915907267468,40923890249104896776,39028111349024,7740795039840,
  19462049,91204028686,4982003808,95634234188917379,531423349767139152586,40860848615898042456,38967990090976,7730826214816,
  4940675,81433992695,
  7196131668,18814395452457,7204125203,18839468246500,7212123800,18864563761330,7214043620,18873028887650,19913567663,65632317995002,19947281760,65776784052600,12784596824,37834792663772,12748002190,37697777104295,7895838156,21037208529561,7876912940,20973871907170,7885330024,21000871920626⟩
private theorem cert : BP76Core.Cert cfg :=
 ⟨ufc,ufa,by decide +kernel,by decide +kernel,by decide,by decide +kernel,
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)⟩
abbrev AffinePassFor {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 cfg.AffinePassFor f tau marks
abbrev NativeSurplus {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.NativeSurplus f d marks
theorem uzX {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874≤ f.WF) (height:mixed q f.F≤42*q) (cap: ∀ i,f.k i≤3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=
 BP76Core.uzX cert hq f wfLo height cap d red pass
private theorem _aw : cfg.checkAW 9833536350 3104 9828293475 3103 10587718519 (-2290) (-1122) 166 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-4978352545926412296854) 18915738770196468 29811190392427708 14263021494671044 (-16375815655704890) (-1275307587233090) 326359568425806 1028387974226684 (-4682168143261600) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-4979740947613366050890) 18915738050100655 29811616133146600 14263447827286114 (-16374958498077274) (-1274880663096430) 326238628570204 1028387974226684 (-4682352477402496) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-4980262045991294133178) 18915553715959759 29812024312126440 14263856006265954 (-16374758508201562) (-1274472484116590) 326209040050268 1028387974226684 (-4681983630876608) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-9956705086730794073858) 37831477520930887 59622380754183322 28526042974667188 (-32751631294560998) (-2550615173154010) 652719136515794 2056775947395284 (-9364336281705792) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-9959481890104701581930) 37831476080739261 59623232235621106 28526895639897328 (-32749916979305766) (-2549761324880690) 652477256804590 2056775947395284 (-9364704949987584) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-9960524086860557746506) 37831107412457469 59624048593580786 28527711997857008 (-32749516999554342) (-2548944966921010) 652418079764718 2056775947395284 (-9363967256935808) = true := by decide +kernel
theorem paid_oneBoost76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+285457999999)
  (hSites:2*E≤t+tau)
  (hGeo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hf:0≤f)
  (hr:0≤r₄)
  (hElo:0+45000≤E)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1052773226111)
  (hInvoice:3936928*n₃+279000*E+1003588*tau+1049008051840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hTrade:3936928*n₃+271000*E+979588*tau+1053202355840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄≤n₁)
  (extrahUncap:f<45000)
  (extrahn3:0≤n₃)
  (extrahr_le:r₄≤f)
  (extrahtau0:0≤tau)
  (newbxone0:393693*n₃+728414*E+850122*tau+1101014800000≤4000000*t+11839362*n₀+5727531*n₁+107903*f+426875*r₄)
  (hCall79_0:t+4*n₀+2*n₁≤2*n₃+285440):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGeo,hn0,hn1,hf,hElo,hNoDirect,hInvoice])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGeo,hn0,hn1,hf,hElo,hNoDirect,hInvoice])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hn0,hn1,hElo,hTrade,extrahn3,extrahr_le,newbxone0,hCall79_0]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hn0,hElo,hTrade,extrahUncap,extrahn3,extrahr_le,newbxone0,hCall79_0]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hn0,hElo,hTrade,hFourthCount,extrahr_le,extrahtau0,newbxone0,hCall79_0]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hn0,hn1,hElo,hTrade,extrahn3,extrahr_le,newbxone0,hCall79_0]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hn0,hElo,hTrade,extrahUncap,extrahn3,extrahr_le,newbxone0,hCall79_0]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hn0,hElo,hTrade,hFourthCount,extrahr_le,extrahtau0,newbxone0,hCall79_0]

theorem paid_twoZero76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+285457999999)
  (hGeo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁)
  (hG:t+4*n₀+2*n₁≤2*n₃+285440)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hElo:0+45000≤E)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1052773226111)
  (hTrade:3936928*n₃+280376*E+989188*tau+1050266343040≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄≤n₁)
  (hBPzero0:393693*n₃+38338*E+763068*tau+1101014013568≤4000000*t+6350769*n₀+2779489*n₁+5679*f+22467*r₄)
  (hBPzero1:393693*n₃+38338*E+1689698*tau+1101014800000≤4000000*t+7440737*n₀+5727531*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 let _E:List Int:=[0,0,0,0,0,t,0,0,0,0,0,0,0,0,0,n₁,E,f,r₄,n₃,n₀,tau]
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGeo,hn0,hn1,hElo,hNoDirect,hTrade,hFourthCount])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGeo,hn0,hn1,hElo,hNoDirect,hTrade,hFourthCount])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hGeo,hG,hn0,hn3,hf,hTrade,hBPzero0,hBPzero1]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hGeo,hG,hn0,hn3,hf,hTrade,hBPzero0,hBPzero1]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hGeo,hG,hn0,hn3,hf,hTrade,hBPzero0,hBPzero1]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hGeo,hG,hn0,hn3,hf,hTrade,hBPzero0,hBPzero1]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hGeo,hG,hn0,hn3,hf,hTrade,hBPzero0,hBPzero1]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hGeo,hG,hn0,hn3,hf,hTrade,hBPzero0,hBPzero1]
theorem paid_deepTrade76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+285457999999)
  (hGeo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hElo:0+45000≤E)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1052773226111)
  (hFourthCount:r₄≤n₁)
  (hBPdeep0:7092643*n₃+728414*E+1038170*tau+1048580232832≤4000000*t+6220307*n₀+3110141*n₁+107903*f+426875*r₄)
  (hBPdeep1:4364467*n₃+38338*E+1088896*tau+1048580494976≤4000000*t+5816317*n₀+2909609*n₁+107903*f+426875*r₄)
  (hBPdeep2:393693*n₃+728414*E+1906817*tau+1048580757120≤4000000*t+6939399*n₀+4130270*n₁+107903*f+22467*r₄)
  (hBPdeep3:393693*n₃+728414*E+314632*tau+1048580494976≤4000000*t+5093669*n₀+2177929*n₁+5679*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 let _E:List Int:=[0,0,0,0,0,t,0,0,0,0,0,0,0,0,0,n₁,E,f,r₄,n₃,n₀,tau]
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGeo,hn0,hn3,hf,hElo,hNoDirect,hBPdeep0])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGeo,hn0,hn3,hf,hElo,hNoDirect,hBPdeep0])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hNo,hGeo,hn0,hn1,hn3,hElo,hNoDirect,hBPdeep0]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hNo,hGeo,hn0,hn1,hn3,hElo,hNoDirect,hBPdeep0]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hNo,hGeo,hn0,hn1,hn3,hElo,hNoDirect,hBPdeep0]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hNo,hGeo,hn0,hn1,hn3,hElo,hNoDirect,hBPdeep0]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hNo,hGeo,hn0,hn1,hn3,hElo,hNoDirect,hBPdeep0]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hNo,hGeo,hn0,hn1,hn3,hElo,hNoDirect,hBPdeep0]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5673535)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤292845)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(3104:ℤ)*G_val f.WF f.k (Az z)+2*(83:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)≤164784709+1)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_credit cert hq f wfLo wfHi height den red cap ev smallOnes S P Az native credit surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlydirectrefund376
