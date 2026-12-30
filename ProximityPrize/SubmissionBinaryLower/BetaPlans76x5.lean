import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
import ProximityPrize.SubmissionBinaryLower.BetaPlans76x0
import ProximityPrize.SubmissionBinaryLower.TJoinBase72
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
 ⟨1887,3044,1157,700,79,6080,18256,19787247363,161381029,992370968,992498816,5939915999411919616,
  ⟨true,581,10823742036,117,203,427882,5963996854,16163826104,0,0⟩,⟨true,581,10823742036,117,203,427882,5963996854,29657647915,0,0⟩,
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
private theorem _aw : cfg.checkAW 9567198300 3044 9561955425 3043 10425724567 (-2314) (-914) 158 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-4817301067765936846342) 18354163984091392 28524861840152272 13592763329446312 (-15993385433828118) (-1329550446450538) 311834224992252 979339153435092 (-4597590071824856) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-4818647886967464912712) 18354163299763442 28525276723586798 13593178769617544 (-15992493474475360) (-1329134449907420) 311724896023252 979339153435092 (-4597763920125792) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-4819159731275852112238) 18353989451462506 28525673389041022 13593575435071768 (-15992336796763536) (-1328737784453196) 311697811692324 979339153435092 (-4597416052104104) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-9634602130677611717874) 36708327949687434 57049723651560334 27185526645195352 (-31986770851539810) (-2659100891561270) 623668449670242 1958678305883316 (-9195180139016744) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-9637295769080667850614) 36708326581031534 57050553418429386 27186357525537816 (-31984986932834294) (-2658268898475034) 623449791732242 1958678305883316 (-9195527835618616) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-9638319457697442249666) 36707978884429662 57051346749337834 27187150856446264 (-31984673577410646) (-2657475567566586) 623395623070386 1958678305883316 (-9194832099575240) = true := by decide +kernel
theorem paid_oneBoost76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284992999999)
  (hGeo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁)
  (hGlo:2*n₃+265680≤t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁≤2*n₃+285680)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hf:0≤f)
  (hr:0≤r₄)
  (hEhi:E≤0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1051571033727)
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
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284992999999)
  (hGeo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁)
  (hGlo:2*n₃+265680≤t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁≤2*n₃+285680)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hEhi:E≤0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1051571033727)
  (hInvoice:3936928*n₃+283376*E+1003588*tau+1049008051840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hTrade:3936928*n₃+280376*E+989188*tau+1050266343040≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄≤n₁)
  (hBPzero0:393693*n₃+38338*E+763068*tau+1101014013568≤4000000*t+6350769*n₀+2779489*n₁+5679*f+22467*r₄)
  (hBPzero1:393693*n₃+38338*E+1689698*tau+1101014800000≤4000000*t+7440737*n₀+5727531*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hGeo,hGlo,hG,hn0,hn1,hn3,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBPzero0,hBPzero1])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hGeo,hGlo,hG,hn0,hn1,hn3,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBPzero0,hBPzero1])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hNo,hGeo,hGlo,hG,hn0,hn1,hn3,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBPzero0,hBPzero1]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hNo,hGeo,hGlo,hG,hn0,hn1,hn3,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBPzero0,hBPzero1]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hNo,hGeo,hGlo,hG,hn0,hn1,hn3,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBPzero0,hBPzero1]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hNo,hGeo,hGlo,hG,hn0,hn1,hn3,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBPzero0,hBPzero1]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hNo,hGeo,hGlo,hG,hn0,hn1,hn3,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBPzero0,hBPzero1]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hNo,hGeo,hGlo,hG,hn0,hn1,hn3,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBPzero0,hBPzero1]
theorem paid_j1All76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hGeo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁)
  (hG:t+4*n₀+2*n₁≤2*n₃+285680)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hr:0≤r₄)
  (hEhi:E≤0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1051571033727)
  (hThird:3936928*n₃+271000*E+979588*tau+1051105203840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourth:3856928*n₃+194000*E+1083588*tau+1049008051840≤4000250*t+6371493*n₀+3094740*n₁+56791*f+224671*r₄)
  (hBPj10:393693*n₃+728414*E+1782685*tau+1101015586432≤4000000*t+7271588*n₀+4827139*n₁+5679*f+22467*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hGeo,hG,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hGeo,hG,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hGeo,hG,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hGeo,hG,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hGeo,hG,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hGeo,hG,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hGeo,hG,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hGeo,hG,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10]
theorem paid_deepY76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hGeo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hr:0≤r₄)
  (hElo:0+8000≤E)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1051571033727)
  (hThird:3936928*n₃+383376*E+954588*tau+1048483763840≤4000125*t+6226368*n₀+2925615*n₁+76791*f+244671*r₄)
  (hFourth:3936928*n₃+158376*E+1173588*tau+1048483763840≤4000125*t+6226368*n₀+3144615*n₁+56791*f+224671*r₄)
  (hBPdeep0:7092643*n₃+728414*E+1038170*tau+1048580232832≤4000000*t+6220307*n₀+3110141*n₁+107903*f+426875*r₄)
  (hBPdeep1:4364467*n₃+38338*E+1088896*tau+1048580494976≤4000000*t+5816317*n₀+2909609*n₁+107903*f+426875*r₄)
  (hBPdeep2:393693*n₃+728414*E+1906817*tau+1048580757120≤4000000*t+6939399*n₀+4130270*n₁+107903*f+22467*r₄)
  (hBPdeep3:393693*n₃+728414*E+314632*tau+1048580494976≤4000000*t+5093669*n₀+2177929*n₁+5679*f+426875*r₄)
  (extrahn1:0≤n₁)
  (extrahthi:t≤428621)
  (newbxdeep0:4477129*n₃+728414*E+1015240*tau+1048580232832≤4000000*t+5761439*n₀+2880727*n₁+107903*f+22467*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hGeo,hn0,hn3,hf,hr,hElo,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3,extrahn1,extrahthi,newbxdeep0])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hGeo,hn0,hn3,hf,hr,hElo,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3,extrahn1,extrahthi,newbxdeep0])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hGeo,hn0,hn3,hf,hr,hElo,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3,extrahn1,extrahthi,newbxdeep0]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hGeo,hn0,hn3,hf,hr,hElo,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3,extrahn1,extrahthi,newbxdeep0]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hGeo,hn0,hn3,hf,hr,hElo,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3,extrahn1,extrahthi,newbxdeep0]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hGeo,hn0,hn3,hf,hr,hElo,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3,extrahn1,extrahthi,newbxdeep0]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hGeo,hn0,hn3,hf,hr,hElo,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3,extrahn1,extrahthi,newbxdeep0]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hGeo,hn0,hn3,hf,hr,hElo,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3,extrahn1,extrahthi,newbxdeep0]

theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5671495)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤289395)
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
  affineMoments 1048575 2772 5536 2773 = ![3846151,7107687048,0,7452939392513076,15496524231882813273,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2772 5536 5537 = ![11509341,38944410594,0,40836121165494138,159302641769977900425,0,0,0]:=by
 apply udB 1048575 2772 5536 2773 1382 0 2772 0 2773 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcStep2:
  affineMoments 1048575 2772 5536 8309 = ![15351333,63765600834,3551922528,66862993621400460,329169025422349287252,25781617736473988235,24587297160888,4923854045880]:=by
 apply udB 1048575 2772 5536 5537 1386 1 2771 2 2771 2 (-2) (by decide) _ _ ufcStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 2772 5536 8309 = ![15351333,63765600834,3551922528,66862993621400460,329169025422349287252,25781617736473988235,24587297160888,4923854045880]:=
 ufcStep2
private theorem ufaStep0:
  affineMoments 1048575 2771 5532 2772 = ![3843378,7100000292,0,7444879256183754,15474181533977932689,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2771 5532 5532 = ![11492718,38856235992,0,40743663509062674,158805758262203153829,0,0,0]:=by
 apply udB 1048575 2771 5532 2772 1380 0 2771 0 2772 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep2:
  affineMoments 1048575 2771 5532 5533 = ![11495489,38871565164,0,40759737291754739,158894678428055657409,0,0,0]:=by
 rw[show (5533:ℕ)=5532+1 by decide,momentsNext,ufaStep1]
 decide +kernel
private theorem ufaStep3:
  affineMoments 1048575 2771 5532 8303 = ![15334709,63658207969,3548077765,66750384178688534,328411901606199269764,25736964599625858415,24544712560355,4916746364375]:=by
 apply udB 1048575 2771 5532 5533 1385 1 2771 2 2769 2 (-2) (by decide) _ _ ufaStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep4:
  affineMoments 1048575 2771 5532 8304 = ![15334710,63658216272,3548080536,66750392885003988,328411973894736484326,25736988724825981449,24544735567968,4916754042816]:=by
 rw[show (8304:ℕ)=8303+1 by decide,momentsNext,ufaStep3]
 decide +kernel
theorem ufa:
  affineMoments 1048575 2771 5532 8304 = ![15334710,63658216272,3548080536,66750392885003988,328411973894736484326,25736988724825981449,24544735567968,4916754042816]:=
 ufaStep4
private abbrev cfg : BP76Core.Cfg :=
 ⟨1722,2772,1050,1,299,5536,16624,17927456981,209861999,861900500,862016924,5939915999411919616,
  ⟨true,671,11032148756,104,177,427908,6890155054,17920206658,0,0⟩,⟨true,671,11032148756,104,177,427908,6890155054,32396418559,0,0⟩,
  15351333,63765600834,3551922528,66862993621400460,329169025422349287252,25781617736473988235,24587297160888,4923854045880,
  15334710,63658216272,3548080536,66750392885003988,328411973894736484326,25736988724825981449,24544735567968,4916754042816,
  4004700,58746234925,
  4950800700,11479643592090,4957051372,11497004430856,4963306537,11514383093353,4964790040,11520197436111,14180800325,41735645841815,14207687340,41838530564061,4971051422,11537601676209,4950800700,11479643592090,7041655103,17567604106143,7024329820,17512806723475,7031968450,17535987141565⟩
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
private theorem _aw : cfg.checkAW 8711561100 2772 8706318225 2771 9489636239 (-2100) (-2098) 598 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-3469910790241246977998) 13216930496799888 20606380098688378 9823755223889692 (-11715811723089746) (-951124648699400) 461187903357610 3165688140530916 (-3311390008447752) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-3470922727158961537264) 13216929929415618 20606692162363290 9824067750446814 (-11715497599214356) (-950811659592550) 460725434932152 3165688140530916 (-3311521287427584) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-3471308719687942656478) 13216798650435786 20606990685141690 9824366273225214 (-11715199360743364) (-950513136814150) 460640427017160 3165688140530916 (-3311258587314216) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-6939821576456674007514) 26433860978265066 41212760173468632 19647510436381590 (-23431623432586424) (-1902249296295250) 922375806180010 6331376277388916 (-6622780013053512) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-6941845450292103126046) 26433859843496526 41213384300818456 19648135489495834 (-23430995184835644) (-1901623318081550) 921450869329094 6331376277388916 (-6623042571013176) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-6942617435350065364474) 26433597285536862 41213981346375256 19648732535052634 (-23430398707893660) (-1901026272524750) 921280853499110 6331376277388916 (-6622517170786440) = true := by decide +kernel
theorem paid_oneBoost76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284992999999)
  (hGlo:2*n₃+285680≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hf:0≤f)
  (hr:0≤r₄)
  (hEhi:E≤0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1051571033727)
  (hTrade:3936928*n₃+271000*E+979588*tau+1053202355840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄≤n₁)
  (extrag1:t+4*n₀+2*n₁≤301680+2*n₃)
  (extrahE:0≤E)
  (extrahn3:0≤n₃)
  (extrahtau0:0≤tau)
  (newbxone0:393693*n₃+728414*E+850122*tau+1101014800000≤4000000*t+11839362*n₀+5727531*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,extrag1,extrahE,extrahn3,extrahtau0,newbxone0])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,extrag1,extrahE,extrahn3,extrahtau0,newbxone0])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,extrag1,extrahE,extrahn3,extrahtau0,newbxone0]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,extrag1,extrahE,extrahn3,extrahtau0,newbxone0]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,extrag1,extrahE,extrahn3,extrahtau0,newbxone0]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,extrag1,extrahE,extrahn3,extrahtau0,newbxone0]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,extrag1,extrahE,extrahn3,extrahtau0,newbxone0]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,extrag1,extrahE,extrahn3,extrahtau0,newbxone0]

theorem paid_j0Boost76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284992999999)
  (hGlo:2*n₃+285680≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hE:0≤E)
  (hf:0≤f)
  (hEhi:E≤0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1051571033727)
  (hInvoice:3936928*n₃+283376*E+1003588*tau+1049008051840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hTrade:3936928*n₃+280376*E+989188*tau+1050266343040≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hBPzero0:393693*n₃+38338*E+763068*tau+1101014013568≤4000000*t+6350769*n₀+2779489*n₁+5679*f+22467*r₄)
  (hBPzero1:393693*n₃+38338*E+1689698*tau+1101014800000≤4000000*t+7440737*n₀+5727531*n₁+107903*f+426875*r₄)
  (extrag1:t+4*n₀+2*n₁≤301680+2*n₃)
  (extrahUncap:f<45000)
  (extrahn1:0≤n₁)
  (extrahr:0≤r₄)
  (extrahtau0:0≤tau):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hGlo,hn0,hn3,hE,hf,hEhi,hNoDirect,hInvoice,hTrade,hBPzero0,hBPzero1,extrag1,extrahUncap,extrahn1,extrahr,extrahtau0])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hGlo,hn0,hn3,hE,hf,hEhi,hNoDirect,hInvoice,hTrade,hBPzero0,hBPzero1,extrag1,extrahUncap,extrahn1,extrahr,extrahtau0])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hE,hf,hEhi,hNoDirect,hInvoice,hTrade,hBPzero0,hBPzero1,extrag1,extrahUncap,extrahn1,extrahr,extrahtau0]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hE,hf,hEhi,hNoDirect,hInvoice,hTrade,hBPzero0,hBPzero1,extrag1,extrahUncap,extrahn1,extrahr,extrahtau0]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hE,hf,hEhi,hNoDirect,hInvoice,hTrade,hBPzero0,hBPzero1,extrag1,extrahUncap,extrahn1,extrahr,extrahtau0]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hE,hf,hEhi,hNoDirect,hInvoice,hTrade,hBPzero0,hBPzero1,extrag1,extrahUncap,extrahn1,extrahr,extrahtau0]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hE,hf,hEhi,hNoDirect,hInvoice,hTrade,hBPzero0,hBPzero1,extrag1,extrahUncap,extrahn1,extrahr,extrahtau0]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hE,hf,hEhi,hNoDirect,hInvoice,hTrade,hBPzero0,hBPzero1,extrag1,extrahUncap,extrahn1,extrahr,extrahtau0]

theorem paid_j1All76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284992999999)
  (hGlo:2*n₃+285680≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hr:0≤r₄)
  (hEhi:E≤0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1051571033727)
  (hThird:3936928*n₃+271000*E+979588*tau+1051105203840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourth:3856928*n₃+194000*E+1083588*tau+1049008051840≤4000250*t+6371493*n₀+3094740*n₁+56791*f+224671*r₄)
  (hBPj10:393693*n₃+728414*E+1782685*tau+1101015586432≤4000000*t+7271588*n₀+4827139*n₁+5679*f+22467*r₄)
  (extrag1:t+4*n₀+2*n₁≤301680+2*n₃)
  (extrahE:0≤E)
  (extrahUncap:f<45000)
  (extrahtau0:0≤tau)
  (newbxj10:7480163*n₃+38338*E+100359*tau+1101014275712≤4000000*t+5530656*n₀+1514610*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,extrag1,extrahE,extrahUncap,extrahtau0,newbxj10])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,extrag1,extrahE,extrahUncap,extrahtau0,newbxj10])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,extrag1,extrahE,extrahUncap,extrahtau0,newbxj10]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,extrag1,extrahE,extrahUncap,extrahtau0,newbxj10]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,extrag1,extrahE,extrahUncap,extrahtau0,newbxj10]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,extrag1,extrahE,extrahUncap,extrahtau0,newbxj10]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,extrag1,extrahE,extrahUncap,extrahtau0,newbxj10]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,extrag1,extrahE,extrahUncap,extrahtau0,newbxj10]

theorem paid_deepY76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hGlo:2*n₃+285680≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hE:0≤E)
  (hf:0≤f)
  (hr:0≤r₄)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1051571033727)
  (hThird:3936928*n₃+383376*E+954588*tau+1048483763840≤4000125*t+6226368*n₀+2925615*n₁+76791*f+244671*r₄)
  (hFourth:3936928*n₃+158376*E+1173588*tau+1048483763840≤4000125*t+6226368*n₀+3144615*n₁+56791*f+224671*r₄)
  (hBPdeep0:7092643*n₃+728414*E+1038170*tau+1048580232832≤4000000*t+6220307*n₀+3110141*n₁+107903*f+426875*r₄)
  (hBPdeep1:4364467*n₃+38338*E+1088896*tau+1048580494976≤4000000*t+5816317*n₀+2909609*n₁+107903*f+426875*r₄)
  (hBPdeep2:393693*n₃+728414*E+1906817*tau+1048580757120≤4000000*t+6939399*n₀+4130270*n₁+107903*f+22467*r₄)
  (hBPdeep3:393693*n₃+728414*E+314632*tau+1048580494976≤4000000*t+5093669*n₀+2177929*n₁+5679*f+426875*r₄)
  (extrag1:t+4*n₀+2*n₁≤301680+2*n₃)
  (extrahn1:0≤n₁)
  (newbxdeep0:4477129*n₃+728414*E+1015240*tau+1048580232832≤4000000*t+5761439*n₀+2880727*n₁+107903*f+22467*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3,extrag1,extrahn1,newbxdeep0])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3,extrag1,extrahn1,newbxdeep0])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3,extrag1,extrahn1,newbxdeep0]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3,extrag1,extrahn1,newbxdeep0]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3,extrag1,extrahn1,newbxdeep0]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3,extrag1,extrahn1,newbxdeep0]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3,extrag1,extrahn1,newbxdeep0]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3,extrag1,extrahn1,newbxdeep0]

theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5671495)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤289395)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(2772:ℤ)*G_val f.WF f.k (Az z)+2*(299:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)≤209861999+1)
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
  affineMoments 1048575 2929 6703 2930 = ![4293915,8384584690,0,8791861699024405,19315720152756617785,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2929 6703 6704 = ![15349848,61635486928,0,64629410324584888,302017245508003112068,0,0,0]:=by
 apply udB 1048575 2929 6703 2930 1887 0 2929 0 2930 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcStep2:
  affineMoments 1048575 2929 6703 9632 = ![19639368,94578285608,4190146120,99172397074463168,569445375902223731968,35886490209786509060,34224065435440,6137515993080]:=by
 apply udB 1048575 2929 6703 6704 1464 1 2928 2 2928 2 (-2) (by decide) _ _ ufcStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcStep3:
  affineMoments 1048575 2929 6703 9633 = ![19639368,94578285608,4190146120,99172397074463168,569445375902223731968,35886490209786509060,34224065435440,6137515993080]:=by
 rw[show (9633:ℕ)=9632+1 by decide,momentsNext,ufcStep2]
 decide +kernel
theorem ufc:
  affineMoments 1048575 2929 6703 9633 = ![19639368,94578285608,4190146120,99172397074463168,569445375902223731968,35886490209786509060,34224065435440,6137515993080]:=
 ufcStep3
private theorem ufaStep0:
  affineMoments 1048575 2928 6699 2929 = ![4290985,8376002720,0,8782862864122640,19289362565329348100,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2928 6699 6699 = ![15331430,61519185670,0,64507459765467050,301231294494145943120,0,0,0]:=by
 apply udB 1048575 2928 6699 2929 1885 0 2928 0 2929 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep2:
  affineMoments 1048575 2928 6699 6700 = ![15334358,61538800342,0,64528027215874322,301369075844424258248,0,0,0]:=by
 rw[show (6700:ℕ)=6699+1 by decide,momentsNext,ufaStep1]
 decide +kernel
private theorem ufaStep3:
  affineMoments 1048575 2928 6699 9628 = ![19620950,94440536750,4185856600,99027957102464850,568314107458994967700,35830001304300762380,34170193353760,6129139990360]:=by
 apply udB 1048575 2928 6699 6700 1464 1 2928 2 2926 2 (-2) (by decide) _ _ ufaStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:
  affineMoments 1048575 2928 6699 9628 = ![19620950,94440536750,4185856600,99027957102464850,568314107458994967700,35830001304300762380,34170193353760,6129139990360]:=
 ufaStep3
private abbrev cfg : BP76Core.Cfg :=
 ⟨2122,2929,1022,190,1,6703,18419,19844227348,240648769,751863459,751986477,5939915999411919616,
  ⟨true,769,12211716096,104,156,427929,7898186409,20107805353,0,0⟩,⟨true,769,12211716096,104,156,427929,7898186409,36267603927,0,0⟩,
  19639368,94578285608,4190146120,99172397074463168,569445375902223731968,35886490209786509060,34224065435440,6137515993080,
  19620950,94440536750,4185856600,99027957102464850,568314107458994967700,35830001304300762380,34170193353760,6129139990360,
  4462052,72270197027,
  8173174520,21467451031110,8181635189,21494482616166,8190100908,21521537660997,8192353411,21531320281526,19630474973,63631990956202,19663688980,63772627010540,9894054876,27113982691746,9863066675,27006896267505,8200826304,21558409521627,8181635189,21494482616166,8190100908,21521537660997⟩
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
private theorem _aw : cfg.checkAW 10099874400 2929 10094631525 2928 10553523727 (-2044) (-1664) 2 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-3924698663054544672266) 14752180816845500 24962328096230010 12232252733521382 (-12985979679785036) (-490228855211296) 3689768059914 8811839751200 (-3225100406140520) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-3925779568986474897154) 14752180090870350 24962657922627012 12232583186381590 (-12985497782297792) (-489897776261582) 3688504919948 8811839751200 (-3225255282834720) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-3926176451712616737314) 14752025214176150 24962982330445572 12232907594200150 (-12985233685130432) (-489573368443022) 3688187495468 8811839751200 (-3224945370734080) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-7849397320889221389932) 29504361614070050 49924656159259300 24464505450773482 (-25971959342298236) (-980457709770536) 7379536114920 17623679490680 (-6450200807991520) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-7851559132753081839708) 29504360162119750 49925315812053304 24465166356493898 (-25970995547323748) (-979795551871108) 7377009834988 17623679490680 (-6450510561379920) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-7852352898205365520028) 29504050408731350 49925964627690424 24465815172131018 (-25970467352989028) (-979146736233988) 7376374986028 17623679490680 (-6449890737178640) = true := by decide +kernel
theorem paid_oneBoost76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284992999999)
  (hGlo:2*n₃+285680≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hf:0≤f)
  (hr:0≤r₄)
  (hEhi:E≤0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1051571033727)
  (hTrade:3936928*n₃+271000*E+979588*tau+1053202355840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄≤n₁)
  (extrag0:301680+2*n₃≤t+4*n₀+2*n₁)
  (extrahE:0≤E)
  (extrahn3:0≤n₃)
  (extrahr_le:r₄≤f)
  (newbxone1:393693*n₃+38338*E+1250057*tau+1101013489280≤4000000*t+11839362*n₀+5727531*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,extrag0,extrahE,extrahn3,extrahr_le,newbxone1])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,extrag0,extrahE,extrahn3,extrahr_le,newbxone1])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,extrag0,extrahE,extrahn3,extrahr_le,newbxone1]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,extrag0,extrahE,extrahn3,extrahr_le,newbxone1]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,extrag0,extrahE,extrahn3,extrahr_le,newbxone1]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,extrag0,extrahE,extrahn3,extrahr_le,newbxone1]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,extrag0,extrahE,extrahn3,extrahr_le,newbxone1]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,extrag0,extrahE,extrahn3,extrahr_le,newbxone1]

theorem paid_j0Boost76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284992999999)
  (hGlo:2*n₃+285680≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hE:0≤E)
  (hf:0≤f)
  (hEhi:E≤0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1051571033727)
  (hInvoice:3936928*n₃+283376*E+1003588*tau+1049008051840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hTrade:3936928*n₃+280376*E+989188*tau+1050266343040≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hBPzero0:393693*n₃+38338*E+763068*tau+1101014013568≤4000000*t+6350769*n₀+2779489*n₁+5679*f+22467*r₄)
  (hBPzero1:393693*n₃+38338*E+1689698*tau+1101014800000≤4000000*t+7440737*n₀+5727531*n₁+107903*f+426875*r₄)
  (extrag0:301680+2*n₃≤t+4*n₀+2*n₁)
  (extrageo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁)
  (extrahn1:0≤n₁)
  (extrahtau0:0≤tau):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hGlo,hn0,hn3,hE,hf,hEhi,hNoDirect,hInvoice,hTrade,hBPzero0,hBPzero1,extrag0,extrageo,extrahn1,extrahtau0])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hGlo,hn0,hn3,hE,hf,hEhi,hNoDirect,hInvoice,hTrade,hBPzero0,hBPzero1,extrag0,extrageo,extrahn1,extrahtau0])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hE,hf,hEhi,hNoDirect,hInvoice,hTrade,hBPzero0,hBPzero1,extrag0,extrageo,extrahn1,extrahtau0]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hE,hf,hEhi,hNoDirect,hInvoice,hTrade,hBPzero0,hBPzero1,extrag0,extrageo,extrahn1,extrahtau0]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hE,hf,hEhi,hNoDirect,hInvoice,hTrade,hBPzero0,hBPzero1,extrag0,extrageo,extrahn1,extrahtau0]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hE,hf,hEhi,hNoDirect,hInvoice,hTrade,hBPzero0,hBPzero1,extrag0,extrageo,extrahn1,extrahtau0]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hE,hf,hEhi,hNoDirect,hInvoice,hTrade,hBPzero0,hBPzero1,extrag0,extrageo,extrahn1,extrahtau0]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hE,hf,hEhi,hNoDirect,hInvoice,hTrade,hBPzero0,hBPzero1,extrag0,extrageo,extrahn1,extrahtau0]

theorem paid_j1All76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284992999999)
  (hGlo:2*n₃+285680≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hr:0≤r₄)
  (hEhi:E≤0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1051571033727)
  (hThird:3936928*n₃+271000*E+979588*tau+1051105203840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourth:3856928*n₃+194000*E+1083588*tau+1049008051840≤4000250*t+6371493*n₀+3094740*n₁+56791*f+224671*r₄)
  (hBPj10:393693*n₃+728414*E+1782685*tau+1101015586432≤4000000*t+7271588*n₀+4827139*n₁+5679*f+22467*r₄)
  (extrahE:0≤E)
  (extrahUncap:f<45000)
  (extraht0:0≤t)
  (extrahtau0:0≤tau)
  (extrahthi:t≤428621)
  (newbxj10:7480163*n₃+38338*E+100359*tau+1101014275712≤4000000*t+5530656*n₀+1514610*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,extrahE,extrahUncap,extraht0,extrahtau0,extrahthi,newbxj10])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,extrahE,extrahUncap,extraht0,extrahtau0,extrahthi,newbxj10])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,extrahE,extrahUncap,extraht0,extrahtau0,extrahthi,newbxj10]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,extrahE,extrahUncap,extraht0,extrahtau0,extrahthi,newbxj10]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,extrahE,extrahUncap,extraht0,extrahtau0,extrahthi,newbxj10]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,extrahE,extrahUncap,extraht0,extrahtau0,extrahthi,newbxj10]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,extrahE,extrahUncap,extraht0,extrahtau0,extrahthi,newbxj10]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,extrahE,extrahUncap,extraht0,extrahtau0,extrahthi,newbxj10]

theorem paid_deepY76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hGlo:2*n₃+285680≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hE:0≤E)
  (hf:0≤f)
  (hr:0≤r₄)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1051571033727)
  (hThird:3936928*n₃+383376*E+954588*tau+1048483763840≤4000125*t+6226368*n₀+2925615*n₁+76791*f+244671*r₄)
  (hFourth:3936928*n₃+158376*E+1173588*tau+1048483763840≤4000125*t+6226368*n₀+3144615*n₁+56791*f+224671*r₄)
  (hBPdeep0:7092643*n₃+728414*E+1038170*tau+1048580232832≤4000000*t+6220307*n₀+3110141*n₁+107903*f+426875*r₄)
  (hBPdeep1:4364467*n₃+38338*E+1088896*tau+1048580494976≤4000000*t+5816317*n₀+2909609*n₁+107903*f+426875*r₄)
  (hBPdeep2:393693*n₃+728414*E+1906817*tau+1048580757120≤4000000*t+6939399*n₀+4130270*n₁+107903*f+22467*r₄)
  (hBPdeep3:393693*n₃+728414*E+314632*tau+1048580494976≤4000000*t+5093669*n₀+2177929*n₁+5679*f+426875*r₄)
  (extrag0:301680+2*n₃≤t+4*n₀+2*n₁)
  (newbxdeep0:4477129*n₃+728414*E+1015240*tau+1048580232832≤4000000*t+5761439*n₀+2880727*n₁+107903*f+22467*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3,extrag0,newbxdeep0])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3,extrag0,newbxdeep0])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3,extrag0,newbxdeep0]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3,extrag0,newbxdeep0]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3,extrag0,newbxdeep0]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3,extrag0,newbxdeep0]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3,extrag0,newbxdeep0]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBPdeep2,hBPdeep3,extrag0,newbxdeep0]

theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5671495)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤289395)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(2929:ℤ)*G_val f.WF f.k (Az z)+2*(1:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)≤240648769+1)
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
  affineMoments 1048575 2948 6783 2949 = ![4349775,8548757800,0,8964009435756100,19821665864815676125,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2948 6783 6783 = ![15654324,63551041918,0,66638012844708382,314954837415585360763,0,0,0]:=by
 apply udB 1048575 2948 6783 2949 1917 0 2948 0 2949 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcStep2:
  affineMoments 1048575 2948 6783 6784 = ![15657272,63571038202,0,66658980443859804,315097060640629456189,0,0,0]:=by
 rw[show (6784:ℕ)=6783+1 by decide,momentsNext,ufcStep1]
 decide +kernel
private theorem ufcStep3:
  affineMoments 1048575 2948 6783 9732 = ![20002624,97317765568,4272204750,102044946551597632,592110285295391225088,36990216545976081575,35276662128400,6298297309150]:=by
 apply udB 1048575 2948 6783 6784 1474 1 2948 2 2946 2 (-2) (by decide) _ _ ufcStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 2948 6783 9732 = ![20002624,97317765568,4272204750,102044946551597632,592110285295391225088,36990216545976081575,35276662128400,6298297309150]:=
 ufcStep3
private theorem ufaStep0:
  affineMoments 1048575 2947 6779 2948 = ![4346826,8540064148,0,8954893493957026,19794792068392005973,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2947 6779 6780 = ![15641646,63472422176,0,66555574173073082,314428381944895161953,0,0,0]:=by
 apply udB 1048575 2947 6779 2948 1916 0 2947 0 2948 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep2:
  affineMoments 1048575 2947 6779 9726 = ![19984050,97177438290,4267859398,101897802913434240,590945805306598365930,36932454730794913895,35221576104044,6289757245002]:=by
 apply udB 1048575 2947 6779 6780 1473 1 2946 2 2946 2 (-2) (by decide) _ _ ufaStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep3:
  affineMoments 1048575 2947 6779 9727 = ![19984050,97177438290,4267859398,101897802913434240,590945805306598365930,36932454730794913895,35221576104044,6289757245002]:=by
 rw[show (9727:ℕ)=9726+1 by decide,momentsNext,ufaStep2]
 decide +kernel
theorem ufa:
  affineMoments 1048575 2947 6779 9727 = ![19984050,97177438290,4267859398,101897802913434240,590945805306598365930,36932454730794913895,35221576104044,6289757245002]:=
 ufaStep3
private abbrev cfg : BP76Core.Cfg :=
 ⟨2135,2948,1241,483,27,6783,18575,20029324497,247728380,647205677,647329493,5939915999411919616,
  ⟨true,881,10863247360,118,139,427946,9046127684,19051636409,0,0⟩,⟨true,881,10863247360,118,139,427946,9046127684,34009116496,0,0⟩,
  20002624,97317765568,4272204750,102044946551597632,592110285295391225088,36990216545976081575,35276662128400,6298297309150,
  19984050,97177438290,4267859398,101897802913434240,590945805306598365930,36932454730794913895,35221576104044,6289757245002,
  5237020,85911612930,
  8326799712,22009202635959,8335366655,22036745761030,8343938680,22064312641910,8346218860,22074278548630,23173363199,78629335879927,23210264770,78793567369077,13100566248,38411165355255,13063724120,38273563174990,8579646208,22827904726837,8559893880,22761241329060,8568598388,22789430186698⟩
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
private theorem _aw : cfg.checkAW 10203683325 2948 10198440450 2947 11510469463 (-2482) (-1516) 54 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-3440886879073505689274) 12933693352077360 21756488358769978 10660817074336088 (-11368243054183716) (-428276059149048) 84007120474404 207947184341400 (-2812302740581290) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-3442142202390432829236) 12933692612667510 21756892987323724 10661222337219684 (-11367473419837430) (-427870162311670) 83971321842870 207947184341400 (-2812460651379016) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-3442683552022269991010) 12933534701869784 21757292038379292 10661621388275252 (-11367229680353046) (-427471111256102) 83962639829574 207947184341400 (-2812144669005540) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-6881773752830608429478) 25867386684170670 43512976683923802 21321634132200072 (-22736486090802174) (-856552117636314) 168014240818992 415894368361500 (-5624605476817228) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-6884284399464462709402) 25867385205350970 43513785941031294 21322444657967264 (-22734946822109602) (-855740323961558) 167942643555924 415894368361500 (-5624921298412680) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-6885367098728137032950) 25867069383755518 43514584043142430 21323242760078400 (-22734459343140834) (-854942221850422) 167925279529332 415894368361500 (-5624289333665728) = true := by decide +kernel
theorem paid_oneBoost76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284992999999)
  (hGlo:2*n₃+285680≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hf:0≤f)
  (hr:0≤r₄)
  (hElo:0+45000≤E)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1051571033727)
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
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284992999999)
  (hSites:2*E≤t+tau)
  (hGlo:2*n₃+285680≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hr:0≤r₄)
  (hElo:0+45000≤E)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1051571033727)
  (hInvoice:3936928*n₃+283376*E+1003588*tau+1049008051840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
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
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hSites,hGlo,hn0,hn1,hn3,hr,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,extrageo,extrahUncap,extrahf,extrahtau0,newbpzero0,newbpzero1])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hSites,hGlo,hn0,hn1,hn3,hr,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,extrageo,extrahUncap,extrahf,extrahtau0,newbpzero0,newbpzero1])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hNo,hSites,hGlo,hn0,hn1,hn3,hr,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,extrageo,extrahUncap,extrahf,extrahtau0,newbpzero0,newbpzero1]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hNo,hSites,hGlo,hn0,hn1,hn3,hr,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,extrageo,extrahUncap,extrahf,extrahtau0,newbpzero0,newbpzero1]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hNo,hSites,hGlo,hn0,hn1,hn3,hr,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,extrageo,extrahUncap,extrahf,extrahtau0,newbpzero0,newbpzero1]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hNo,hSites,hGlo,hn0,hn1,hn3,hr,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,extrageo,extrahUncap,extrahf,extrahtau0,newbpzero0,newbpzero1]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hNo,hSites,hGlo,hn0,hn1,hn3,hr,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,extrageo,extrahUncap,extrahf,extrahtau0,newbpzero0,newbpzero1]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hNo,hSites,hGlo,hn0,hn1,hn3,hr,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,extrageo,extrahUncap,extrahf,extrahtau0,newbpzero0,newbpzero1]

theorem paid_j1All76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284992999999)
  (hGlo:2*n₃+285680≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hr:0≤r₄)
  (hElo:0+45000≤E)
  (hLegacy:3936928*n₃+283376*E+1003588*tau+1047959475840≤4000000*t+6291243*n₀+3002490*n₁+56791*f+224671*r₄)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1051571033727)
  (hTrade:3936928*n₃+344000*E+913588*tau+1049008051840≤4000250*t+6291493*n₀+2984740*n₁+76791*f+244671*r₄)
  (hThird:3936928*n₃+271000*E+979588*tau+1051105203840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄≤n₁)
  (hBPj10:393693*n₃+728414*E+1782685*tau+1101015586432≤4000000*t+7271588*n₀+4827139*n₁+5679*f+22467*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn1,hn3,hf,hr,hElo,hLegacy,hNoDirect,hTrade,hThird,hFourthCount,hBPj10])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn1,hn3,hf,hr,hElo,hLegacy,hNoDirect,hTrade,hThird,hFourthCount,hBPj10])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hNo,hGlo,hn0,hn1,hn3,hf,hr,hElo,hLegacy,hNoDirect,hTrade,hThird,hFourthCount,hBPj10]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hNo,hGlo,hn0,hn1,hn3,hf,hr,hElo,hLegacy,hNoDirect,hTrade,hThird,hFourthCount,hBPj10]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hNo,hGlo,hn0,hn1,hn3,hf,hr,hElo,hLegacy,hNoDirect,hTrade,hThird,hFourthCount,hBPj10]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hNo,hGlo,hn0,hn1,hn3,hf,hr,hElo,hLegacy,hNoDirect,hTrade,hThird,hFourthCount,hBPj10]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hNo,hGlo,hn0,hn1,hn3,hf,hr,hElo,hLegacy,hNoDirect,hTrade,hThird,hFourthCount,hBPj10]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hNo,hGlo,hn0,hn1,hn3,hf,hr,hElo,hLegacy,hNoDirect,hTrade,hThird,hFourthCount,hBPj10]
theorem paid_deepY76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hGlo:2*n₃+285680≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hr:0≤r₄)
  (hElo:0+45000≤E)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1051571033727)
  (hThird:3936928*n₃+383376*E+954588*tau+1048483763840≤4000125*t+6226368*n₀+2925615*n₁+76791*f+244671*r₄)
  (hFourth:3936928*n₃+158376*E+1173588*tau+1048483763840≤4000125*t+6226368*n₀+3144615*n₁+56791*f+224671*r₄)
  (extrahUncap:f<45000)
  (extrahtau0:0≤tau)
  (newbpdeep0:7092643*n₃+728414*E+1038170*tau+1048580232832≤4000000*t+6220307*n₀+3110141*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hGlo,hn0,hn3,hf,hr,hElo,hNoDirect,hThird,hFourth,extrahUncap,extrahtau0,newbpdeep0])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hGlo,hn0,hn3,hf,hr,hElo,hNoDirect,hThird,hFourth,extrahUncap,extrahtau0,newbpdeep0])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hGlo,hn0,hn3,hf,hr,hElo,hNoDirect,hThird,hFourth,extrahUncap,extrahtau0,newbpdeep0]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hGlo,hn0,hn3,hf,hr,hElo,hNoDirect,hThird,hFourth,extrahUncap,extrahtau0,newbpdeep0]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hGlo,hn0,hn3,hf,hr,hElo,hNoDirect,hThird,hFourth,extrahUncap,extrahtau0,newbpdeep0]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hGlo,hn0,hn3,hf,hr,hElo,hNoDirect,hThird,hFourth,extrahUncap,extrahtau0,newbpdeep0]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hGlo,hn0,hn3,hf,hr,hElo,hNoDirect,hThird,hFourth,extrahUncap,extrahtau0,newbpdeep0]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hGlo,hn0,hn3,hf,hr,hElo,hNoDirect,hThird,hFourth,extrahUncap,extrahtau0,newbpdeep0]

theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5671495)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤289395)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(2948:ℤ)*G_val f.WF f.k (Az z)+2*(27:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)≤247728380+1)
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
  affineMoments 1048575 2624 6702 2625 = ![3446625,6029296000,0,6322166038552000,12443603305379974000,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2624 6702 6703 = ![14149336,55941389768,0,58658725722050936,272067878494118029568,0,0,0]:=by
 apply udB 1048575 2624 6702 2625 2039 0 2624 0 2625 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcStep2:
  affineMoments 1048575 2624 6702 9327 = ![17592024,82027211400,3012926656,86011660117416024,480706496517567400400,25319251705712551056,24146348744512,3953714296000]:=by
 apply udB 1048575 2624 6702 6703 1312 1 2623 2 2623 2 (-2) (by decide) _ _ ufcStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 2624 6702 9327 = ![17592024,82027211400,3012926656,86011660117416024,480706496517567400400,25319251705712551056,24146348744512,3953714296000]:=
 ufcStep2
private theorem ufaStep0:
  affineMoments 1048575 2623 6698 2624 = ![3444000,6022408000,0,6314943457396000,12424651252426630000,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2623 6698 6698 = ![14132139,55834480828,0,58546623708193327,271351496736113654308,0,0,0]:=by
 apply udB 1048575 2623 6698 2624 2037 0 2623 0 2624 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep2:
  affineMoments 1048575 2623 6698 6699 = ![14134762,55852049682,0,58565045965837624,271474889017815155614,0,0,0]:=by
 rw[show (6699:ℕ)=6698+1 by decide,momentsNext,ufaStep1]
 decide +kernel
private theorem ufaStep3:
  affineMoments 1048575 2623 6698 9321 = ![17574826,81903079699,3009481345,85881498750388151,479716584558217058300,25276094789482472840,24105191054057,3947685005247]:=by
 apply udB 1048575 2623 6698 6699 1311 1 2623 2 2621 2 (-2) (by decide) _ _ ufaStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep4:
  affineMoments 1048575 2623 6698 9322 = ![17574827,81903089020,3009483968,85881508524153103,479716675659480175892,25276120426067941936,24105215503040,3947691885376]:=by
 rw[show (9322:ℕ)=9321+1 by decide,momentsNext,ufaStep3]
 decide +kernel
theorem ufa:
  affineMoments 1048575 2623 6698 9322 = ![17574827,81903089020,3009483968,85881508524153103,479716675659480175892,25276120426067941936,24105215503040,3947691885376]:=
 ufaStep4
private abbrev cfg : BP76Core.Cfg :=
 ⟨2147,2624,1329,1064,87,6702,17198,18684430263,226242528,708551415,708661623,5939915999411919616,
  ⟨true,803,10970606151,109,150,427935,8244768778,18450238776,0,0⟩,⟨true,803,10970606151,109,150,427935,8244768778,33160696876,0,0⟩,
  17592024,82027211400,3012926656,86011660117416024,480706496517567400400,25319251705712551056,24146348744512,3953714296000,
  17574827,81903089020,3009483968,85881508524153103,479716675659480175892,25276120426067941936,24105215503040,3947691885376,
  4921287,75135769429,
  7684225120,19198232441960,7692157809,19222633252761,7700095268,19247055674047,7702401146,19256405240711,22723707925,75312374885150,22759703474,75470119614100,19020909634,59911256722760,18975375708,59724012503880,8411523820,21466133061625,8392319628,21403193247282,8400671048,21429518209330⟩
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
private theorem _aw : cfg.checkAW 9779010450 2624 9773767575 2623 11915008055 (-2658) (-530) 174 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-3347454949946902219378) 12452586565841877 22328006357571870 11079859654005144 (-13000824869199538) (-161527512321612) 253819356496976 668467245294048 (-2439295371424576) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-3348418524281546875796) 12452585915573278 22328345286796858 11080199170602098 (-12999936539148438) (-161187408705672) 253711216284326 668467245294048 (-2439406722331392) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-3348924192841976358260) 12452474564666462 22328683861390906 11080537745196146 (-12999869028036758) (-160848834111624) 253689052258982 668467245294048 (-2439183893138304) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-6694909895169541770694) 24905173114108927 44656012683631450 22159719292372916 (-26001649720050486) (-323055024415218) 507638712635686 1336934489644668 (-4878590739406464) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-6696837043838831083530) 24905171813571729 44656690542081426 22160398325566824 (-25999873059948286) (-322374817183338) 507422432210386 1336934489644668 (-4878813441220096) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-6697848380959690048458) 24904949111758097 44657367691269522 22161075474754920 (-25999738037724926) (-321697667995242) 507378104159698 1336934489644668 (-4878367782833920) = true := by decide +kernel
theorem paid_oneBoost76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284992999999)
  (hGlo:2*n₃+316980≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hE:0≤E)
  (hf:0≤f)
  (hr:0≤r₄)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1051571033727)
  (hTrade:3936928*n₃+271000*E+979588*tau+1053202355840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (extrageo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁)
  (extrahn1:0≤n₁)
  (extrahtau0:0≤tau):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,extrageo,extrahn1,extrahtau0])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,extrageo,extrahn1,extrahtau0])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,extrageo,extrahn1,extrahtau0]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,extrageo,extrahn1,extrahtau0]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,extrageo,extrahn1,extrahtau0]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,extrageo,extrahn1,extrahtau0]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,extrageo,extrahn1,extrahtau0]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,extrageo,extrahn1,extrahtau0]

theorem paid_j0Boost76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284992999999)
  (hGlo:2*n₃+316980≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hE:0≤E)
  (hf:0≤f)
  (hr:0≤r₄)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1051571033727)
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

theorem paid_j1All76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284992999999)
  (hGlo:2*n₃+316980≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hr:0≤r₄)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1051571033727)
  (hTrade:3936928*n₃+344000*E+913588*tau+1049008051840≤4000250*t+6291493*n₀+2984740*n₁+76791*f+244671*r₄)
  (hThird:3936928*n₃+271000*E+979588*tau+1051105203840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourth:3856928*n₃+194000*E+1083588*tau+1049008051840≤4000250*t+6371493*n₀+3094740*n₁+56791*f+224671*r₄)
  (extrahE:0≤E)
  (extrahUncap:f<45000)
  (extrahn1:0≤n₁)
  (extrahtau0:0≤tau)
  (extrahthi:t≤428621)
  (newbpj10:393693*n₃+728414*E+1782685*tau+1101015586432≤4000000*t+7271588*n₀+4827139*n₁+5679*f+22467*r₄)
  (newbxj10:7480163*n₃+38338*E+100359*tau+1101014275712≤4000000*t+5530656*n₀+1514610*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hNoDirect,hTrade,hThird,hFourth,extrahE,extrahUncap,extrahn1,extrahtau0,extrahthi,newbpj10,newbxj10])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hNoDirect,hTrade,hThird,hFourth,extrahE,extrahUncap,extrahn1,extrahtau0,extrahthi,newbpj10,newbxj10])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hNoDirect,hTrade,hThird,hFourth,extrahE,extrahUncap,extrahn1,extrahtau0,extrahthi,newbpj10,newbxj10]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hNoDirect,hTrade,hThird,hFourth,extrahE,extrahUncap,extrahn1,extrahtau0,extrahthi,newbpj10,newbxj10]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hNoDirect,hTrade,hThird,hFourth,extrahE,extrahUncap,extrahn1,extrahtau0,extrahthi,newbpj10,newbxj10]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hNoDirect,hTrade,hThird,hFourth,extrahE,extrahUncap,extrahn1,extrahtau0,extrahthi,newbpj10,newbxj10]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hNoDirect,hTrade,hThird,hFourth,extrahE,extrahUncap,extrahn1,extrahtau0,extrahthi,newbpj10,newbxj10]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hNoDirect,hTrade,hThird,hFourth,extrahE,extrahUncap,extrahn1,extrahtau0,extrahthi,newbpj10,newbxj10]

theorem paid_deepY76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hGlo:2*n₃+316980≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hE:0≤E)
  (hf:0≤f)
  (hr:0≤r₄)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1051571033727)
  (hThird:3936928*n₃+383376*E+954588*tau+1048483763840≤4000125*t+6226368*n₀+2925615*n₁+76791*f+244671*r₄)
  (hFourth:3936928*n₃+158376*E+1173588*tau+1048483763840≤4000125*t+6226368*n₀+3144615*n₁+56791*f+224671*r₄)
  (extrahtau0:0≤tau)
  (extrahthi:t≤428621)
  (newbpdeep0:7092643*n₃+728414*E+1038170*tau+1048580232832≤4000000*t+6220307*n₀+3110141*n₁+107903*f+426875*r₄)
  (newbpdeep1:4364467*n₃+38338*E+1088896*tau+1048580494976≤4000000*t+5816317*n₀+2909609*n₁+107903*f+426875*r₄)
  (newbpdeep3:393693*n₃+728414*E+314632*tau+1048580494976≤4000000*t+5093669*n₀+2177929*n₁+5679*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,extrahtau0,extrahthi,newbpdeep0,newbpdeep1,newbpdeep3])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,extrahtau0,extrahthi,newbpdeep0,newbpdeep1,newbpdeep3])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,extrahtau0,extrahthi,newbpdeep0,newbpdeep1,newbpdeep3]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,extrahtau0,extrahthi,newbpdeep0,newbpdeep1,newbpdeep3]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,extrahtau0,extrahthi,newbpdeep0,newbpdeep1,newbpdeep3]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,extrahtau0,extrahthi,newbpdeep0,newbpdeep1,newbpdeep3]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,extrahtau0,extrahthi,newbpdeep0,newbpdeep1,newbpdeep3]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,extrahtau0,extrahthi,newbpdeep0,newbpdeep1,newbpdeep3]

theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5671495)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤289395)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_gap cert 83001 (by decide) hq f wfLo wfHi height den red cap ev smallOnes S P Az native gap surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlynewdirecthigh476

