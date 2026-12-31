import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
import ProximityPrize.SubmissionBinaryLower.BetaPlans76x0
set_option Elab.async false
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlynewdirectrefund076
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
  affineMoments 1048575 3044 6080 3045 = ![4637535,9411104360,0,9868244048734820,22531668224273777765,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 3044 6080 6081 = ![13880637,51582757994,0,54088371692315522,231730571968808904869,0,0,0]:=by
 apply udB 1048575 3044 6080 3045 1518 0 3044 0 3045 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcStep2:
  affineMoments 1048575 3044 6080 9125 = ![18513605,84454439130,4703235696,88556785337659820,478790499144229642020,37491972211727405311,35755175308040,7159502276360]:=by
 apply udB 1048575 3044 6080 6081 1522 1 3043 2 3043 2 (-2) (by decide) _ _ ufcStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 3044 6080 9125 = ![18513605,84454439130,4703235696,88556785337659820,478790499144229642020,37491972211727405311,35755175308040,7159502276360]:=
 ufcStep2
private theorem ufaStep0:
  affineMoments 1048575 3043 6076 3044 = ![4634490,9401835380,0,9858524832665810,22502082930559711325,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 3043 6076 6076 = ![13862382,51476409712,0,53976857574911626,231072370413562503833,0,0,0]:=by
 apply udB 1048575 3043 6076 3044 1516 0 3043 0 3044 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep2:
  affineMoments 1048575 3043 6076 6077 = ![13865425,51494898980,0,53996244954476323,231190168131797602805,0,0,0]:=by
 rw[show (6077:ℕ)=6076+1 by decide,momentsNext,ufaStep1]
 decide +kernel
private theorem ufaStep3:
  affineMoments 1048575 3043 6076 9119 = ![18495349,84324916889,4698599685,88420971590833510,477787647693285873332,37432840518982002315,35698782864147,7150091178087]:=by
 apply udB 1048575 3043 6076 6077 1521 1 3043 2 3041 2 (-2) (by decide) _ _ ufaStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep4:
  affineMoments 1048575 3043 6076 9120 = ![18495350,84324926008,4698602728,88420981152785892,477787734888729644790,37432869616003100741,35698810613264,7150100437936]:=by
 rw[show (9120:ℕ)=9119+1 by decide,momentsNext,ufaStep3]
 decide +kernel
theorem ufa:
  affineMoments 1048575 3043 6076 9120 = ![18495350,84324926008,4698602728,88420981152785892,477787734888729644790,37432869616003100741,35698810613264,7150100437936]:=
 ufaStep4
private abbrev cfg : BP76Core.Cfg :=
 ⟨1887,3044,1157,700,79,6080,18256,19794765203,161381029,992370968,992498816,5939915999411919616,
  ⟨true,581,10827900491,117,203,427802,5965111621,15999183975,0,0⟩,⟨true,581,10827900491,117,203,427802,5965111621,29412763963,0,0⟩,
  18513605,84454439130,4703235696,88556785337659820,478790499144229642020,37491972211727405311,35755175308040,7159502276360,
  18495350,84324926008,4698602728,88420981152785892,477787734888729644790,37432869616003100741,35698810613264,7150100437936,
  4851301,78138888204,
  6527181960,16606329425205,6534700499,16629236778376,6542223968,16652165579512,6544005296,16659827665016,18780516573,60700683032067,18812939740,60836930919625,13078987246,38685061617241,13041997100,38546203557730,7154175700,18540742408510,7136414950,18483024954395,7144326040,18507663126545⟩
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
private theorem _aw : cfg.checkAW 9567198300 3044 9561955425 3043 10425422647 (-2314) (-914) 158 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-4822770558401158974502) 18354163984091392 28524861840152272 13592763329446312 (-15993385433828118) (-1329550446450538) 311834224992252 979339153435092 (-4597590071824856) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-4824117584214981704872) 18354163299763442 28525276723586798 13593178769617544 (-15992493474475360) (-1329134449907420) 311724896023252 979339153435092 (-4597763920125792) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-4824629376768298057678) 18353989451462506 28525673389041022 13593575435071768 (-15992336796763536) (-1328737784453196) 311697811692324 979339153435092 (-4597416052104104) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-9645541111942544424594) 36708327949687434 57049723651560334 27185526645195352 (-31986770851539810) (-2659100891561270) 623668449670242 1958678305883316 (-9195180139016744) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-9648235163570189885334) 36708326581031534 57050553418429386 27186357525537816 (-31984986932834294) (-2658268898475034) 623449791732242 1958678305883316 (-9195527835618616) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-9649258748676822590946) 36707978884429662 57051346749337834 27187150856446264 (-31984673577410646) (-2657475567566586) 623395623070386 1958678305883316 (-9194832099575240) = true := by decide +kernel
theorem paid_oneBoost76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+285457999999)
  (hGeo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁)
  (hGlo:2*n₃+265440≤t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁≤2*n₃+285440)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hf:0≤f)
  (hr:0≤r₄)
  (hEhi:E≤0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1052773226111)
  (hInvoice:3936928*n₃+279000*E+1003588*tau+1049008051840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hTrade:3936928*n₃+271000*E+979588*tau+1053202355840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄≤n₁)
  (extrahUncap:f<45000)
  (extrahn3:0≤n₃)
  (extrahr_le:r₄≤f)
  (newbxone0:393693*n₃+728414*E+850122*tau+1101014800000≤4000000*t+11839362*n₀+5727531*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGeo,hGlo,hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,extrahUncap,extrahn3,extrahr_le,newbxone0])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGeo,hGlo,hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,extrahUncap,extrahn3,extrahr_le,newbxone0])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hNo,hGeo,hGlo,hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,extrahUncap,extrahn3,extrahr_le,newbxone0]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hNo,hGeo,hGlo,hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,extrahUncap,extrahn3,extrahr_le,newbxone0]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hNo,hGeo,hGlo,hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,extrahUncap,extrahn3,extrahr_le,newbxone0]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hNo,hGeo,hGlo,hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,extrahUncap,extrahn3,extrahr_le,newbxone0]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hNo,hGeo,hGlo,hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,extrahUncap,extrahn3,extrahr_le,newbxone0]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hNo,hGeo,hGlo,hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,extrahUncap,extrahn3,extrahr_le,newbxone0]

theorem paid_j0Boost76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+285457999999)
  (hGeo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁)
  (hGlo:2*n₃+265440≤t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁≤2*n₃+285440)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hEhi:E≤0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1052773226111)
  (hTrade:3936928*n₃+280376*E+989188*tau+1050266343040≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄≤n₁)
  (hBPzero0:393693*n₃+38338*E+763068*tau+1101014013568≤4000000*t+6350769*n₀+2779489*n₁+5679*f+22467*r₄)
  (hBPzero1:393693*n₃+38338*E+1689698*tau+1101014800000≤4000000*t+7440737*n₀+5727531*n₁+107903*f+426875*r₄)
  (hCall79_0:0≤f):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hGeo,hGlo,hn0,hn1,hNoDirect,hTrade])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hGeo,hGlo,hn0,hn1,hNoDirect,hTrade])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hG,hn0,hEhi,hTrade,hBPzero0,hBPzero1,hCall79_0]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hG,hn0,hEhi,hTrade,hBPzero0,hBPzero1,hCall79_0]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hG,hn0,hEhi,hTrade,hBPzero0,hBPzero1,hCall79_0]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hG,hn0,hEhi,hTrade,hBPzero0,hBPzero1,hCall79_0]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hG,hn0,hEhi,hTrade,hBPzero0,hBPzero1,hCall79_0]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hG,hn0,hEhi,hTrade,hBPzero0,hBPzero1,hCall79_0]
theorem paid_deepY76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hGeo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hr:0≤r₄)
  (hElo:0+8000≤E)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1052773226111)
  (hBPdeep0:7092643*n₃+728414*E+1038170*tau+1048580232832≤4000000*t+6220307*n₀+3110141*n₁+107903*f+426875*r₄)
  (hBPdeep1:4364467*n₃+38338*E+1088896*tau+1048580494976≤4000000*t+5816317*n₀+2909609*n₁+107903*f+426875*r₄)
  (hBPdeep2:393693*n₃+728414*E+1906817*tau+1048580757120≤4000000*t+6939399*n₀+4130270*n₁+107903*f+22467*r₄)
  (hBPdeep3:393693*n₃+728414*E+314632*tau+1048580494976≤4000000*t+5093669*n₀+2177929*n₁+5679*f+426875*r₄)
  (extrahn1:0≤n₁)
  (extrahthi:t≤430661)
  (newbxdeep0:4477129*n₃+728414*E+1015240*tau+1048580232832≤4000000*t+5761439*n₀+2880727*n₁+107903*f+22467*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hn0,hn3,hf,hr,hNoDirect,hBPdeep0,hBPdeep1,hBPdeep3])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hn0,hn3,hf,hr,hNoDirect,hBPdeep0,hBPdeep1,hBPdeep3])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hGeo,hn0,hr,hElo,hNoDirect,hBPdeep2,hBPdeep3,newbxdeep0]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hn0,hr,hElo,hNoDirect,hBPdeep0,hBPdeep2,hBPdeep3,newbxdeep0]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hn0,hr,hElo,hNoDirect,hBPdeep0,hBPdeep2,hBPdeep3,newbxdeep0]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hGeo,hn0,hr,hElo,hNoDirect,hBPdeep2,hBPdeep3,newbxdeep0]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hn0,hr,hElo,hNoDirect,hBPdeep0,hBPdeep2,hBPdeep3,newbxdeep0]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hn0,hr,hElo,hNoDirect,hBPdeep0,hBPdeep2,hBPdeep3,newbxdeep0]

theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5673535)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤292845)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(3044:ℤ)*G_val f.WF f.k (Az z)+2*(79:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)≤161381029+1)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_credit cert hq f wfLo wfHi height den red cap ev smallOnes S P Az native credit surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlynewdirectrefund076


namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlynewdirectrefund276lo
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
  affineMoments 1048575 2912 5821 2913 = ![4244241,8239486528,0,8639715466354336,18871298507384458408,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2912 5821 5821 = ![12713791,45221777330,0,47418408714513710,194456923907459867180,0,0,0]:=by
 apply udB 1048575 2912 5821 2913 1454 0 2912 0 2913 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcStep2:
  affineMoments 1048575 2912 5821 5822 = ![12716703,45238728082,0,47436182845053694,194560387121333114044,0,0,0]:=by
 rw[show (5822:ℕ)=5821+1 by decide,momentsNext,ufcStep1]
 decide +kernel
private theorem ufcStep3:
  affineMoments 1048575 2912 5821 8734 = ![16956575,74036644866,4117621872,77632950205831166,401756272262980576468,31420502334561797912,29964963237664,5996286320752]:=by
 apply udB 1048575 2912 5821 5822 1456 1 2912 2 2910 2 (-2) (by decide) _ _ ufcStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 2912 5821 8734 = ![16956575,74036644866,4117621872,77632950205831166,401756272262980576468,31420502334561797912,29964963237664,5996286320752]:=
 ufcStep3
private theorem ufaStep0:
  affineMoments 1048575 2911 5817 2912 = ![4241328,8231003872,0,8630820769580464,18845397150378943144,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2911 5817 5818 = ![12702147,45158249124,0,47351794647089151,194086500536658130564,0,0,0]:=by
 apply udB 1048575 2911 5817 2912 1453 0 2911 0 2912 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep2:
  affineMoments 1048575 2911 5817 8728 = ![16939107,73918027444,4113382000,77508570976456111,400877208068246889324,31368739623661152440,29915598410880,5988055316880]:=by
 apply udB 1048575 2911 5817 5818 1455 1 2910 2 2910 2 (-2) (by decide) _ _ ufaStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep3:
  affineMoments 1048575 2911 5817 8729 = ![16939107,73918027444,4113382000,77508570976456111,400877208068246889324,31368739623661152440,29915598410880,5988055316880]:=by
 rw[show (8729:ℕ)=8728+1 by decide,momentsNext,ufaStep2]
 decide +kernel
theorem ufa:
  affineMoments 1048575 2911 5817 8729 = ![16939107,73918027444,4113382000,77508570976456111,400877208068246889324,31368739623661152440,29915598410880,5988055316880]:=
 ufaStep3
private abbrev cfg : BP76Core.Cfg :=
 ⟨1828,2912,1084,356,89,5821,17469,18943774791,200201999,867093525,867215829,5939915999411919616,
  ⟨true,667,11657584010,104,177,427828,6848817427,18069142701,0,0⟩,⟨true,667,11657584010,104,177,427828,6848817427,32932542188,0,0⟩,
  16956575,74036644866,4117621872,77632950205831166,401756272262980576468,31420502334561797912,29964963237664,5996286320752,
  16939107,73918027444,4113382000,77508570976456111,400877208068246889324,31368739623661152440,29915598410880,5988055316880,
  4328412,66761225606,
  5872095537,14368854310041,5879083812,14389358486223,5886076826,14409882547249,5887748532,14416786693029,16440818575,50832698448170,16470490400,50951975959976,8686703480,23078225291030,8658101812,22982844805841,6529394655,16325245989171,6512723500,16272886318805,6520137462,16295204861091⟩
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
private theorem _aw : cfg.checkAW 9157205475 2912 9151962600 2911 9945002015 (-2168) (-1456) 178 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-3865285916532619019206) 14687716013198303 23226293838643070 11099140623440534 (-12690943017499924) (-1019794319139652) 279020007016646 926364571063256 (-3676336764351888) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-3866431515499489761288) 14687715386451344 23226648822970440 11099496125250940 (-12690346919186710) (-1019438300196896) 278904479428692 926364571063256 (-3676488959485888) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-3866874359771686393048) 14687563191317344 23226988928542792 11099836230823292 (-12690118508802326) (-1019098194624544) 278876555631700 926364571063256 (-3676184412342624) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-7730571828607560563208) 29375432009457499 46452587650499702 22198281234080658 (-25381886020363578) (-2039588637103164) 558040013711468 1852729141058156 (-7352673524463904) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-7732863026541302047372) 29375430755963581 46453297619154442 22198992237701470 (-25380693823737150) (-2038876599217652) 557808958535560 1852729141058156 (-7352977914731904) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-7733748715085695310892) 29375126365695581 46453977830299146 22199672448846174 (-25380237002968382) (-2038196388072948) 557753110941576 1852729141058156 (-7352368820445376) = true := by decide +kernel
theorem paid_oneBoost76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+285457999999)
  (hGlo:2*n₃+285440≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hf:0≤f)
  (hr:0≤r₄)
  (hEhi:E≤0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1052773226111)
  (hTrade:3936928*n₃+271000*E+979588*tau+1053202355840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄≤n₁)
  (extrag1:t+4*n₀+2*n₁≤301440+2*n₃)
  (extrahE:0≤E)
  (extrahn3:0≤n₃)
  (extrahtau0:0≤tau)
  (newbxone0:393693*n₃+728414*E+850122*tau+1101014800000≤4000000*t+11839362*n₀+5727531*n₁+107903*f+426875*r₄)
  (hRow0:393693*n₃+38338*E+1157192*tau+1101015062144≤4000000*t+11839362*n₀+2946117*n₁+107903*f+426875*r₄)
  (hRow1:393693*n₃+499970*E+999995*tau+1101013751424≤4000000*t+6100009*n₀+5727531*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,extrag1,extrahE,extrahn3,extrahtau0,newbxone0,hRow0,hRow1])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,extrag1,extrahE,extrahn3,extrahtau0,newbxone0,hRow0,hRow1])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,extrag1,extrahE,extrahn3,extrahtau0,newbxone0,hRow0,hRow1]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,extrag1,extrahE,extrahn3,extrahtau0,newbxone0,hRow0,hRow1]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,extrag1,extrahE,extrahn3,extrahtau0,newbxone0,hRow0,hRow1]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,extrag1,extrahE,extrahn3,extrahtau0,newbxone0,hRow0,hRow1]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,extrag1,extrahE,extrahn3,extrahtau0,newbxone0,hRow0,hRow1]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,extrag1,extrahE,extrahn3,extrahtau0,newbxone0,hRow0,hRow1]

theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5673535)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤292845)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(2912:ℤ)*G_val f.WF f.k (Az z)+2*(89:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)≤200201999+1)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_credit cert hq f wfLo wfHi height den red cap ev smallOnes S P Az native credit surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlynewdirectrefund276lo

namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlynewdirectrefund276hi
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
  affineMoments 1048575 2827 5750 2828 = ![4000206,7539054908,0,7905260730628646,16763105379298043843,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2827 5750 5750 = ![12262161,42970449656,0,45057723802304477,182255429806841555813,0,0,0]:=by
 apply udB 1048575 2827 5750 2828 1461 0 2827 0 2828 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcStep2:
  affineMoments 1048575 2827 5750 5751 = ![12264988,42986704906,0,45074768647078676,182353437664293200063,0,0,0]:=by
 rw[show (5751:ℕ)=5750+1 by decide,momentsNext,ufcStep1]
 decide +kernel
private theorem ufcStep3:
  affineMoments 1048575 2827 5750 8577 = ![16260952,69731024551,3767526645,73118186087774399,371903717089180929224,28300629140887321911,26989616506701,5326338297951]:=by
 apply udB 1048575 2827 5750 5751 1413 1 2827 2 2825 2 (-2) (by decide) _ _ ufcStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcStep4:
  affineMoments 1048575 2827 5750 8578 = ![16260953,69731033128,3767529472,73118195081399347,371903794227502108220,28300654565865049907,26989640753880,5326346289880]:=by
 rw[show (8578:ℕ)=8577+1 by decide,momentsNext,ufcStep3]
 decide +kernel
theorem ufc:
  affineMoments 1048575 2827 5750 8578 = ![16260953,69731033128,3767529472,73118195081399347,371903794227502108220,28300654565865049907,26989640753880,5326346289880]:=
 ufcStep4
private theorem ufaStep0:
  affineMoments 1048575 2826 5746 2827 = ![3997378,7531060152,0,7896877633353324,16739406363300708549,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2826 5746 5747 = ![12250758,42909174252,0,44993471965797864,181903120582290923529,0,0,0]:=by
 apply udB 1048575 2826 5746 2827 1460 0 2826 0 2827 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep2:
  affineMoments 1048575 2826 5746 8573 = ![16243896,69617278707,3763533507,72998915071627026,371075276075844038499,28252879407458750118,26944078758123,5318815226901]:=by
 apply udB 1048575 2826 5746 5747 1413 1 2825 2 2825 2 (-2) (by decide) _ _ ufaStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:
  affineMoments 1048575 2826 5746 8573 = ![16243896,69617278707,3763533507,72998915071627026,371075276075844038499,28252879407458750118,26944078758123,5318815226901]:=
 ufaStep2
private abbrev cfg : BP76Core.Cfg :=
 ⟨1813,2827,1014,1,78,5750,17058,18436059056,239201509,755929916,756048650,5939915999411919616,
  ⟨true,765,11345269682,104,156,427849,7855832784,19002748852,0,0⟩,⟨true,765,11345269682,104,156,427849,7855832784,34176793283,0,0⟩,
  16260953,69731033128,3767529472,73118195081399347,371903794227502108220,28300654565865049907,26989640753880,5326346289880,
  16243896,69617278707,3763533507,72998915071627026,371075276075844038499,28252879407458750118,26944078758123,5318815226901,
  3992118,60067295665,
  5628374302,13495256869701,5635137592,13514743314303,5641905521,13534248922614,5643549912,13540884040299,15042150375,45149718890025,15070115060,45258851363341,5650324295,13560417240370,5628374302,13495256869701,6185967788,15122956916683,6169917915,15073596204975,6177046050,15094610953380⟩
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
private theorem _aw : cfg.checkAW 8993627775 2827 8988384900 2826 9607103335 (-2028) (-2026) 156 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-3238091088880942609273) 12279177256538445 19679243592464232 9447122656896358 (-10994075562589022) (-777984799275398) 213536071256690 685144639572120 (-3020642746456683) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-3239106900726506790187) 12279176655514293 19679555476704536 9447435041963408 (-10993761474990208) (-777671913724888) 213440685556982 685144639572120 (-3020781997196442) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-3239489710810421637481) 12279037404774534 19679855317934276 9447734883193148 (-10993461929461878) (-777372072495148) 213417620847002 685144639572120 (-3020503347866219) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-6476182173478374151473) 24558354496832994 39358487158895236 18894245301295346 (-21988151110634182) (-1555969597521586) 427072142230864 1370289278237880 (-6041285488917401) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-6478213797169502513301) 24558353294784690 39359110927375844 18894870071429446 (-21987522935436554) (-1555343826420566) 426881370831448 1370289278237880 (-6041563990396919) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-6478979417337332207889) 24558074793305172 39359710609835324 18895469753888926 (-21986923844379894) (-1554744143961086) 426835241411488 1370289278237880 (-6041006691736473) = true := by decide +kernel
theorem paid_oneBoost76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+285457999999)
  (hGlo:2*n₃+285440≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hf:0≤f)
  (hr:0≤r₄)
  (hEhi:E≤0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1052773226111)
  (hTrade:3936928*n₃+271000*E+979588*tau+1053202355840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄≤n₁)
  (extrag0:301440+2*n₃≤t+4*n₀+2*n₁)
  (extrahE:0≤E)
  (extrahn3:0≤n₃)
  (extrahr_le:r₄≤f)
  (hRow0:393693*n₃+38338*E+1157192*tau+1101015062144≤4000000*t+11839362*n₀+2946117*n₁+107903*f+426875*r₄)
  (hRow1:393693*n₃+499970*E+999995*tau+1101013751424≤4000000*t+6100009*n₀+5727531*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hn0,hf,hEhi,hNoDirect,hTrade,extrag0,extrahn3])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hn0,hn1,hf,hEhi,hNoDirect,hTrade,extrag0])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hNo,hf,hNoDirect,hTrade,extrahE,extrahn3,hRow0,hRow1]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hNo,hf,hNoDirect,hTrade,extrahE,extrahn3,hRow0,hRow1]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hNo,hf,hNoDirect,hTrade,extrahE,extrahn3,hRow0,hRow1]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hNo,hf,hNoDirect,hTrade,extrahE,extrahn3,hRow0,hRow1]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hNo,hf,hNoDirect,hTrade,extrahE,extrahn3,hRow0,hRow1]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hNo,hf,hNoDirect,hTrade,extrahE,extrahn3,hRow0,hRow1]

theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5673535)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤292845)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(2827:ℤ)*G_val f.WF f.k (Az z)+2*(78:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)≤239201509+1)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_credit cert hq f wfLo wfHi height den red cap ev smallOnes S P Az native credit surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlynewdirectrefund276hi


namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlynewdirectrefund376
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
  affineMoments 1048575 2972 6147 2973 = ![4420851,8759179448,0,9184652210096876,20474885939358460823,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2972 6147 6147 = ![13855566,51776763284,0,54291801163302368,234446340872934071465,0,0,0]:=by
 apply udB 1048575 2972 6147 2973 1587 0 2972 0 2973 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcStep2:
  affineMoments 1048575 2972 6147 6148 = ![13858538,51795032168,0,54310957453927762,234564094591408368383,0,0,0]:=by
 rw[show (6148:ℕ)=6147+1 by decide,momentsNext,ufcStep1]
 decide +kernel
private theorem ufcStep3:
  affineMoments 1048575 2972 6147 9120 = ![18274930,83319973834,4377380042,87367214411008534,472797599354979680744,35036693248395806877,33413635653176,6505880535002]:=by
 apply udB 1048575 2972 6147 6148 1486 1 2972 2 2970 2 (-2) (by decide) _ _ ufcStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 2972 6147 9120 = ![18274930,83319973834,4377380042,87367214411008534,472797599354979680744,35036693248395806877,33413635653176,6505880535002]:=
 ufcStep3
private theorem ufaStep0:
  affineMoments 1048575 2971 6143 2972 = ![4417878,8750343692,0,9175387261667054,20447350512625029839,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2971 6143 6144 = ![13843476,51707507370,0,54219181165956078,234021371396868717741,0,0,0]:=by
 apply udB 1048575 2971 6143 2972 1586 0 2971 0 2972 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep2:
  affineMoments 1048575 2971 6143 9114 = ![18256896,83192110080,4372963650,87233139711080448,471806828833582918656,34980710094015196005,33360245893260,6497130191310]:=by
 apply udB 1048575 2971 6143 6144 1485 1 2970 2 2970 2 (-2) (by decide) _ _ ufaStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep3:
  affineMoments 1048575 2971 6143 9115 = ![18256896,83192110080,4372963650,87233139711080448,471806828833582918656,34980710094015196005,33360245893260,6497130191310]:=by
 rw[show (9115:ℕ)=9114+1 by decide,momentsNext,ufaStep2]
 decide +kernel
theorem ufa:
  affineMoments 1048575 2971 6143 9115 = ![18256896,83192110080,4372963650,87233139711080448,471806828833582918656,34980710094015196005,33360245893260,6497130191310]:=
 ufaStep3
private abbrev cfg : BP76Core.Cfg :=
 ⟨1935,2972,1071,3,81,6147,18035,19467624381,251380359,656316236,656441060,5939915999411919616,
  ⟨true,881,10558698236,118,139,427866,9047816372,18522646193,0,0⟩,⟨true,881,10558698236,118,139,427866,9047816372,33063355538,0,0⟩,
  18274930,83319973834,4377380042,87367214411008534,472797599354979680744,35036693248395806877,33413635653176,6505880535002,
  18256896,83192110080,4372963650,87233139711080448,471806828833582918656,34980710094015196005,33360245893260,6497130191310,
  4474638,71150068227,
  6759066976,17152177340549,6766684035,17175439543800,6774306000,17198723267220,6776179080,17206705085460,17932169246,56958684156199,17963582923,57088511768073,6799080232,17276714014609,6774306000,17198723267220,7410103008,19166031844008,7392029515,19107148396700,7400047200,19132192049880⟩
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
private theorem _aw : cfg.checkAW 9561955425 2972 9556712550 2971 10206464183 (-2142) (-2136) 162 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-3163013425923998964918) 11982213998625792 19296711965016160 9291919833991240 (-10692928001702886) (-706432565205634) 207512483215986 649209644785764 (-2898518253615238) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-3164196757880432203958) 11982213323120640 19297074813046844 9292283246047334 (-10692561100641290) (-706068589487174) 207402244750800 649209644785764 (-2898680053270288) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-3164641478841729213080) 11982051523465590 19297424829778412 9292633262778902 (-10692212064348746) (-705718572755606) 207375772897152 649209644785764 (-2898356290553684) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-6326026847028757040454) 23964427978994688 38593423900630678 18583839653824768 (-21385855987113314) (-1412865129334862) 415024966115748 1298419288582356 (-5797036502814084) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-6328393510941623518534) 23964426627984384 38594149596692046 18584566477936956 (-21385122184990122) (-1412137177897942) 414804489185376 1298419288582356 (-5797360102124184) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-6329282952864217536778) 23964103028674284 38594849630155182 18585266511400092 (-21384424112405034) (-1411437144434806) 414751545478080 1298419288582356 (-5796712576690976) = true := by decide +kernel
theorem paid_oneBoost76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+285457999999)
  (hGlo:2*n₃+285440≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hf:0≤f)
  (hr:0≤r₄)
  (hElo:0+45000≤E)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1052773226111)
  (hTrade:3936928*n₃+271000*E+979588*tau+1053202355840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄≤n₁)
  (extrahn3:0≤n₃)
  (extrahtau0:0≤tau)
  (newbxone0:393693*n₃+728414*E+850122*tau+1101014800000≤4000000*t+11839362*n₀+5727531*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn1,hf,hr,hElo,hNoDirect,hTrade,hFourthCount,extrahn3,extrahtau0,newbxone0])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn1,hf,hr,hElo,hNoDirect,hTrade,hFourthCount,extrahn3,extrahtau0,newbxone0])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hElo,hNoDirect,hTrade,hFourthCount,extrahn3,extrahtau0,newbxone0]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hElo,hNoDirect,hTrade,hFourthCount,extrahn3,extrahtau0,newbxone0]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hElo,hNoDirect,hTrade,hFourthCount,extrahn3,extrahtau0,newbxone0]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hElo,hNoDirect,hTrade,hFourthCount,extrahn3,extrahtau0,newbxone0]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hElo,hNoDirect,hTrade,hFourthCount,extrahn3,extrahtau0,newbxone0]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hElo,hNoDirect,hTrade,hFourthCount,extrahn3,extrahtau0,newbxone0]

theorem paid_j0Boost76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+285457999999)
  (hSites:2*E≤t+tau)
  (hGlo:2*n₃+285440≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hr:0≤r₄)
  (hElo:0+45000≤E)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1052773226111)
  (hTrade:3936928*n₃+280376*E+989188*tau+1050266343040≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄≤n₁)
  (extrageo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁)
  (extrahUncap:f<45000)
  (extrahf:0≤f)
  (extrahtau0:0≤tau)
  (newbpzero0:393693*n₃+38338*E+763068*tau+1101014013568≤4000000*t+6350769*n₀+2779489*n₁+5679*f+22467*r₄)
  (newbpzero1:393693*n₃+38338*E+1689698*tau+1101014800000≤4000000*t+7440737*n₀+5727531*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hTrade,hFourthCount,extrageo,extrahUncap,newbpzero1])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hTrade,hFourthCount,extrageo,extrahUncap,newbpzero1])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hn0,hn1,hn3,hr,hElo,hTrade,extrahf,newbpzero0]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hGlo,hn0,hr,hElo,hTrade,extrahf,newbpzero0,newbpzero1]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hGlo,hn0,hr,hElo,hTrade,extrahf,newbpzero0,newbpzero1]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hn0,hn1,hn3,hr,hElo,hTrade,extrahf,newbpzero0]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hGlo,hn0,hr,hElo,hTrade,extrahf,newbpzero0,newbpzero1]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hGlo,hn0,hr,hElo,hTrade,extrahf,newbpzero0,newbpzero1]

theorem paid_deepY76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hGlo:2*n₃+285440≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hr:0≤r₄)
  (hElo:0+45000≤E)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1052773226111)
  (hdRow79:4364467*n₃+38338*E+1088896*tau+1048580494976≤4000000*t+5816317*n₀+2909609*n₁+107903*f+426875*r₄)
  (extrahUncap:f<45000)
  (extrahtau0:0≤tau)
  (newbpdeep0:7092643*n₃+728414*E+1038170*tau+1048580232832≤4000000*t+6220307*n₀+3110141*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hn0,hn3,hf,hr,hNoDirect,hdRow79,extrahtau0,newbpdeep0])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hn0,hn3,hf,hr,hNoDirect,hdRow79,extrahtau0,newbpdeep0])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hn0,hn3,hf,hElo,hNoDirect,hdRow79,extrahtau0,newbpdeep0]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hn0,hn3,hf,hElo,hNoDirect,hdRow79,extrahtau0,newbpdeep0]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hn0,hn3,hf,hElo,hNoDirect,hdRow79,extrahtau0,newbpdeep0]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hn0,hn3,hf,hElo,hNoDirect,hdRow79,extrahtau0,newbpdeep0]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hn0,hn3,hf,hElo,hNoDirect,hdRow79,extrahtau0,newbpdeep0]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hn0,hn3,hf,hElo,hNoDirect,hdRow79,extrahtau0,newbpdeep0]

theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5673535)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤292845)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(2972:ℤ)*G_val f.WF f.k (Az z)+2*(81:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)≤251380359+1)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_credit cert hq f wfLo wfHi height den red cap ev smallOnes S P Az native credit surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlynewdirectrefund376


namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlynewdirecthigh476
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
  affineMoments 1048575 2624 5500 2625 = ![3446625,6029296000,0,6322166038552000,12443603305379974000,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2624 5500 5501 = ![10994687,36693298594,0,38475662657384862,148522646972073129844,0,0,0]:=by
 apply udB 1048575 2624 5500 2625 1438 0 2624 0 2625 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcStep2:
  affineMoments 1048575 2624 5500 8125 = ![14437375,58641009250,3012926656,61489477336090750,296620425369553194500,21521797664597680656,20524810904000,3953714296000]:=by
 apply udB 1048575 2624 5500 5501 1312 1 2623 2 2623 2 (-2) (by decide) _ _ ufcStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 2624 5500 8125 = ![14437375,58641009250,3012926656,61489477336090750,296620425369553194500,21521797664597680656,20524810904000,3953714296000]:=
 ufcStep2
private theorem ufaStep0:
  affineMoments 1048575 2623 5496 2624 = ![3444000,6022408000,0,6314943457396000,12424651252426630000,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2623 5496 5496 = ![10978692,36609490892,0,38387784021009656,148055010102716995268,0,0,0]:=by
 apply udB 1048575 2623 5496 2624 1436 0 2623 0 2624 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep2:
  affineMoments 1048575 2623 5496 5497 = ![10981315,36623906900,0,38402900283159503,148138089079492554380,0,0,0]:=by
 rw[show (5497:ℕ)=5496+1 by decide,momentsNext,ufaStep1]
 decide +kernel
private theorem ufaStep3:
  affineMoments 1048575 2623 5496 8119 = ![14421379,58539979989,3009481345,61383540606932430,295922671473028317262,21482983174079756090,20487794477367,3947685005247]:=by
 apply udB 1048575 2623 5496 5497 1311 1 2623 2 2621 2 (-2) (by decide) _ _ ufaStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep4:
  affineMoments 1048575 2623 5496 8120 = ![14421380,58539988108,3009483968,61383549120310232,295922740593142691700,21483005504669730736,20487815773504,3947691885376]:=by
 rw[show (8120:ℕ)=8119+1 by decide,momentsNext,ufaStep3]
 decide +kernel
theorem ufa:
  affineMoments 1048575 2623 5496 8120 = ![14421380,58539988108,3009483968,61383549120310232,295922740593142691700,21483005504669730736,20487815773504,3947691885376]:=
 ufaStep4
private abbrev cfg : BP76Core.Cfg :=
 ⟨1742,2624,882,1,87,5500,15996,17288327613,230869999,720145085,720255293,5939915999411919616,
  ⟨true,803,10150831358,109,150,427855,8246304499,17541967438,0,0⟩,⟨true,803,10150831358,109,150,427855,8246304499,31388399810,0,0⟩,
  14437375,58641009250,3012926656,61489477336090750,296620425369553194500,21521797664597680656,20524810904000,3953714296000,
  14421380,58539988108,3009483968,61383549120310232,295922740593142691700,21483005504669730736,20487815773504,3947691885376,
  3314556,46678889649,
  4852497790,10965668295695,4858580844,10982244245271,4864668263,10998837318742,4866186416,11004583021796,12027611743,33507234449522,12051704000,33594500870000,4872279944,11021200839572,4852497790,10965668295695,5412770035,12515612385025,5398158948,12472953057327,5404625498,12491058279505⟩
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
private theorem _aw : cfg.checkAW 8518623300 2624 8513380425 2623 8843780847 (-1764) (-1762) 174 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-2747386101401666175812) 10385427328243672 16968112545537022 8200496034012086 (-9314211517302118) (-560833645203510) 208857798980120 679405038194808 (-2479212898120512) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-2748157426074737652272) 10385426794652612 16968344955950558 8200728894894628 (-9313977139091460) (-560600334174972) 208762358559410 679405038194808 (-2479324249027328) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-2748432430813676086288) 10385315443745796 16968569653310942 8200953592255012 (-9313752696489988) (-560375636814588) 208740194534066 679405038194808 (-2479101419834240) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-5494772198988349666454) 20770854642065964 33936225067511904 16400992056636870 (-18628423021670364) (-1121667289628214) 417715597670182 1358810075446188 (-4958425792798336) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-5496314848334492619374) 20770853574883844 33936689888338976 16401457778401954 (-18627954265249048) (-1121200667571138) 417524716828762 1358810075446188 (-4958648494611968) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-5496864857812369487406) 20770630873070212 33937139283059744 16401907173122722 (-18627505380046104) (-1120751272850370) 417480388778074 1358810075446188 (-4958202836225792) = true := by decide +kernel
theorem paid_oneBoost76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+285457999999)
  (hGlo:2*n₃+316740≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hE:0≤E)
  (hf:0≤f)
  (hr:0≤r₄)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1052773226111)
  (hTrade:3936928*n₃+271000*E+979588*tau+1053202355840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (extrageo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁)
  (extrahn1:0≤n₁)
  (extrahtau0:0≤tau)
  (hRow1:393693*n₃+499970*E+999995*tau+1101013751424≤4000000*t+6100009*n₀+5727531*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,extrageo,extrahn1,extrahtau0,hRow1])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,extrageo,extrahn1,extrahtau0,hRow1])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,extrageo,extrahn1,extrahtau0,hRow1]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,extrageo,extrahn1,extrahtau0,hRow1]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,extrageo,extrahn1,extrahtau0,hRow1]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,extrageo,extrahn1,extrahtau0,hRow1]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,extrageo,extrahn1,extrahtau0,hRow1]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,extrageo,extrahn1,extrahtau0,hRow1]

theorem paid_j0Boost76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+285457999999)
  (hGlo:2*n₃+316740≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hE:0≤E)
  (hf:0≤f)
  (hr:0≤r₄)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1052773226111)
  (hTrade:3936928*n₃+280376*E+989188*tau+1050266343040≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (extrageo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁)
  (extrahn1:0≤n₁)
  (extrahtau0:0≤tau)
  (newbpzero0:393693*n₃+38338*E+763068*tau+1101014013568≤4000000*t+6350769*n₀+2779489*n₁+5679*f+22467*r₄)
  (newbpzero1:393693*n₃+38338*E+1689698*tau+1101014800000≤4000000*t+7440737*n₀+5727531*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,extrageo,extrahn1,extrahtau0,newbpzero0,newbpzero1])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,extrageo,extrahn1,extrahtau0,newbpzero0,newbpzero1])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,extrageo,extrahn1,extrahtau0,newbpzero0,newbpzero1]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,extrageo,extrahn1,extrahtau0,newbpzero0,newbpzero1]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,extrageo,extrahn1,extrahtau0,newbpzero0,newbpzero1]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,extrageo,extrahn1,extrahtau0,newbpzero0,newbpzero1]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,extrageo,extrahn1,extrahtau0,newbpzero0,newbpzero1]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,extrageo,extrahn1,extrahtau0,newbpzero0,newbpzero1]

theorem paid_deepY76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hGlo:2*n₃+316740≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hE:0≤E)
  (hf:0≤f)
  (hr:0≤r₄)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1052773226111)
  (hdRow79:393693*n₃+728414*E+1906817*tau+1048580757120≤4000000*t+6939399*n₀+4130270*n₁+107903*f+22467*r₄)
  (extrahtau0:0≤tau)
  (extrahthi:t≤430661)
  (newbpdeep0:7092643*n₃+728414*E+1038170*tau+1048580232832≤4000000*t+6220307*n₀+3110141*n₁+107903*f+426875*r₄)
  (newbpdeep1:4364467*n₃+38338*E+1088896*tau+1048580494976≤4000000*t+5816317*n₀+2909609*n₁+107903*f+426875*r₄)
  (newbpdeep3:393693*n₃+728414*E+314632*tau+1048580494976≤4000000*t+5093669*n₀+2177929*n₁+5679*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hn0,hn3,hf,hr,hNoDirect,newbpdeep0,newbpdeep1,newbpdeep3])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hn0,hn3,hf,hr,hNoDirect,newbpdeep0,newbpdeep1,newbpdeep3])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hGlo,hn0,hf,hNoDirect,hdRow79,newbpdeep0,newbpdeep1,newbpdeep3]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hGlo,hn0,hf,hNoDirect,hdRow79,newbpdeep0,newbpdeep1,newbpdeep3]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hGlo,hn0,hf,hNoDirect,hdRow79,newbpdeep0,newbpdeep1,newbpdeep3]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hGlo,hn0,hf,hNoDirect,hdRow79,newbpdeep0,newbpdeep1,newbpdeep3]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hGlo,hn0,hf,hNoDirect,hdRow79,newbpdeep0,newbpdeep1,newbpdeep3]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hGlo,hn0,hf,hNoDirect,hdRow79,newbpdeep0,newbpdeep1,newbpdeep3]

theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5673535)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤292845)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_gap cert 85001 (by decide) hq f wfLo wfHi height den red cap ev smallOnes S P Az native gap surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlynewdirecthigh476

