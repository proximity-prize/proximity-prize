import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
import ProximityPrize.SubmissionBinaryLower.BetaPlans76x0
import ProximityPrize.SubmissionBinaryLower.BetaLocal9bStep63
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
 uel' (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 3044 6080 6081 = ![13880637,51582757994,0,54088371692315522,231730571968808904869,0,0,0]:=udB_m ufcStep0 (by decide +kernel)
private theorem ufcStep2:
  affineMoments 1048575 3044 6080 9125 = ![18513605,84454439130,4703235696,88556785337659820,478790499144229642020,37491972211727405311,35755175308040,7159502276360]:=udB_t ufcStep1 (by decide +kernel)
theorem ufc:
  affineMoments 1048575 3044 6080 9125 = ![18513605,84454439130,4703235696,88556785337659820,478790499144229642020,37491972211727405311,35755175308040,7159502276360]:=
 ufcStep2
private theorem ufaStep0:
  affineMoments 1048575 3043 6076 3044 = ![4634490,9401835380,0,9858524832665810,22502082930559711325,0,0,0]:=
 uel' (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 3043 6076 6076 = ![13862382,51476409712,0,53976857574911626,231072370413562503833,0,0,0]:=udB_m ufaStep0 (by decide +kernel)
private theorem ufaStep2:
  affineMoments 1048575 3043 6076 6077 = ![13865425,51494898980,0,53996244954476323,231190168131797602805,0,0,0]:=udB_s ufaStep1 (by decide +kernel)
private theorem ufaStep3:
  affineMoments 1048575 3043 6076 9119 = ![18495349,84324916889,4698599685,88420971590833510,477787647693285873332,37432840518982002315,35698782864147,7150091178087]:=udB_t ufaStep2 (by decide +kernel)
private theorem ufaStep4:
  affineMoments 1048575 3043 6076 9120 = ![18495350,84324926008,4698602728,88420981152785892,477787734888729644790,37432869616003100741,35698810613264,7150100437936]:=udB_s ufaStep3 (by decide +kernel)
theorem ufa:
  affineMoments 1048575 3043 6076 9120 = ![18495350,84324926008,4698602728,88420981152785892,477787734888729644790,37432869616003100741,35698810613264,7150100437936]:=
 ufaStep4
private abbrev cfg : BP76Core.Cfg :=
 ⟨1887,3044,1157,700,79,6080,18256,19779772139,159309999,992555972,992683820,5939915999411919616,
  ⟨true,581,10819583580,117,203,427962,5983181059,16800667487,0,0⟩,⟨true,581,10819583580,117,203,427962,5983181059,30610830747,0,0⟩,
  18513605,84454439130,4703235696,88556785337659820,478790499144229642020,37491972211727405311,35755175308040,7159502276360,
  18495350,84324926008,4698602728,88420981152785892,477787734888729644790,37432869616003100741,35698810613264,7150100437936,
  4851301,78138888204,
  6527181960,16606329425205,6534700499,16629236778376,6542223968,16652165579512,6544005296,16659827665016,18780516573,60700683032067,18812939740,60836930919625,13078987246,38685061617241,13041997100,38546203557730,7154175700,18540742408510,7136414950,18483024954395,7144326040,18507663126545⟩
private theorem cert : BP76Core.Cert cfg :=
 ⟨ufc,ufa,by decide +kernel,by decide +kernel,by decide,by decide +kernel,
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel)⟩
abbrev AffinePassFor {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 cfg.AffinePassFor f tau marks
abbrev NativeSurplus {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.NativeSurplus f d marks
theorem uzX {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874<= f.WF) (height:mixed q f.F<=42*q) (cap: ∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=
 BP76Core.uzX cert hq f wfLo height cap d red pass
private theorem _aw : cfg.checkAW 9567198300 3044 9561955425 3043 10426026487 (-2314) (-914) 158 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-4812728615354380269022) 18357585697822792 28530179633979112 13595297379555400 (-15996367037103822) (-1329798315919762) 311892364719300 979521727962564 (-4598447189436728) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-4814075227943613671392) 18357585013494842 28530594517413638 13595712819726632 (-15995475077751064) (-1329382319376644) 311783035750300 979521727962564 (-4598621037737664) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-4814587124007071717638) 18357411165193906 28530991182867862 13596109485180856 (-15995318400039240) (-1328985653922420) 311755951419372 979521727962564 (-4598273169715976) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-9625457225860010112834) 36715171377150234 57060359239214014 27190594745413528 (-31992734058091218) (-2659596630499718) 623784729124338 1959043454938260 (-9196894374240488) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-9628150451038476917574) 36715170008494334 57061189006083066 27191425625755992 (-31990950139385702) (-2658764637413482) 623566071186338 1959043454938260 (-9197242070842360) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-9629174243165393010066) 36714822311892462 57061982336991514 27192218956664440 (-31990636783962054) (-2657971306505034) 623511902524482 1959043454938260 (-9196546334798984) = true := by decide +kernel
theorem paid_oneBoost76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+284553999999)
  (hGeo:16*n₃+E+2097176<=8*t+12*n₀+7*n₁)
  (hGlo:2*n₃+265920<=t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁<=2*n₃+285920)
  (hn0:0<=n₀)
  (hn1:0<=n₁)
  (hf:0<=f)
  (hr:0<=r₄)
  (hEhi:E<=0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1050371200639)
  (hInvoice:3936928*n₃+279000*E+1003588*tau+1049008051840<=4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hTrade:3936928*n₃+271000*E+979588*tau+1053202355840<=4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄<=n₁)
  (hBXone0:393693*n₃+728414*E+850122*tau+1101014800000<=4000000*t+11839362*n₀+5727531*n₁+107903*f+426875*r₄)
  (hBXone1:393693*n₃+38338*E+1250057*tau+1101013489280<=4000000*t+11839362*n₀+5727531*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGeo,hGlo,hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBXone0,hBXone1])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGeo,hGlo,hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBXone0,hBXone1])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hNo,hGeo,hGlo,hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBXone0,hBXone1]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hNo,hGeo,hGlo,hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBXone0,hBXone1]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hNo,hGeo,hGlo,hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBXone0,hBXone1]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hNo,hGeo,hGlo,hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBXone0,hBXone1]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hNo,hGeo,hGlo,hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBXone0,hBXone1]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hNo,hGeo,hGlo,hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBXone0,hBXone1]
theorem paid_j0Boost76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄<=f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+284553999999)
  (hGeo:16*n₃+E+2097176<=8*t+12*n₀+7*n₁)
  (hGlo:2*n₃+265920<=t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁<=2*n₃+285920)
  (hn0:0<=n₀)
  (hn1:0<=n₁)
  (hn3:0<=n₃)
  (hEhi:E<=0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1050371200639)
  (hInvoice:3936928*n₃+283376*E+1003588*tau+1049008051840<=4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hTrade:3936928*n₃+280376*E+989188*tau+1050266343040<=4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄<=n₁)
  (hBPzero0:393693*n₃+586210*E+1659760*tau+1101014013568<=4000000*t+11839362*n₀+4862060*n₁+107903*f+426875*r₄)
  (hBPzero1:393693*n₃+38338*E+763068*tau+1101014013568<=4000000*t+6350769*n₀+2779489*n₁+5679*f+22467*r₄)
  (hBPzero2:393693*n₃+38338*E+1689698*tau+1101014800000<=4000000*t+7440737*n₀+5727531*n₁+107903*f+426875*r₄)
  (hBXzero0:393693*n₃+38338*E+100359*tau+1101014537856<=4000000*t+5516103*n₀+2257692*n₁+107903*f+426875*r₄)
  (hBXzero1:393693*n₃+38338*E+100359*tau+1101015062144<=4000000*t+5189310*n₀+5727531*n₁+107903*f+426875*r₄)
  (hBXzero2:7480163*n₃+38338*E+100359*tau+1101014013568<=4000000*t+5419336*n₀+3014291*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hGeo,hGlo,hG,hn0,hn1,hn3,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBPzero0,hBPzero1,hBPzero2,hBXzero0,hBXzero1,hBXzero2])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hGeo,hGlo,hG,hn0,hn1,hn3,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBPzero0,hBPzero1,hBPzero2,hBXzero0,hBXzero1,hBXzero2])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hNo,hGeo,hGlo,hG,hn0,hn1,hn3,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBPzero0,hBPzero1,hBPzero2,hBXzero0,hBXzero1,hBXzero2]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hNo,hGeo,hGlo,hG,hn0,hn1,hn3,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBPzero0,hBPzero1,hBPzero2,hBXzero0,hBXzero1,hBXzero2]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hNo,hGeo,hGlo,hG,hn0,hn1,hn3,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBPzero0,hBPzero1,hBPzero2,hBXzero0,hBXzero1,hBXzero2]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hNo,hGeo,hGlo,hG,hn0,hn1,hn3,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBPzero0,hBPzero1,hBPzero2,hBXzero0,hBXzero1,hBXzero2]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hNo,hGeo,hGlo,hG,hn0,hn1,hn3,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBPzero0,hBPzero1,hBPzero2,hBXzero0,hBXzero1,hBXzero2]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hNo,hGeo,hGlo,hG,hn0,hn1,hn3,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBPzero0,hBPzero1,hBPzero2,hBXzero0,hBXzero1,hBXzero2]
theorem paid_j1All76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄<=f)
  (hGeo:16*n₃+E+2097176<=8*t+12*n₀+7*n₁)
  (hG:t+4*n₀+2*n₁<=2*n₃+285920)
  (hn0:0<=n₀)
  (hn3:0<=n₃)
  (hf:0<=f)
  (hr:0<=r₄)
  (hEhi:E<=0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1050371200639)
  (hThird:3936928*n₃+271000*E+979588*tau+1051105203840<=4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourth:3856928*n₃+194000*E+1083588*tau+1049008051840<=4000250*t+6371493*n₀+3094740*n₁+56791*f+224671*r₄)
  (hBPj10:393693*n₃+728414*E+1782685*tau+1101015586432<=4000000*t+7271588*n₀+4827139*n₁+5679*f+22467*r₄)
  (hBXj10:393693*n₃+38338*E+611756*tau+1101013751424<=4000000*t+11839362*n₀+1850984*n₁+107903*f+426875*r₄)
  (hBXj11:7480163*n₃+38338*E+100359*tau+1101014275712<=4000000*t+5530656*n₀+1514610*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hGeo,hG,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,hBXj10,hBXj11])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hGeo,hG,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,hBXj10,hBXj11])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hGeo,hG,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,hBXj10,hBXj11]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hGeo,hG,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,hBXj10,hBXj11]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hGeo,hG,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,hBXj10,hBXj11]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hGeo,hG,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,hBXj10,hBXj11]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hGeo,hG,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,hBXj10,hBXj11]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hGeo,hG,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,hBXj10,hBXj11]
theorem paid_deepY76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄<=f)
  (hGeo:16*n₃+E+2097176<=8*t+12*n₀+7*n₁)
  (hn0:0<=n₀)
  (hn3:0<=n₃)
  (hf:0<=f)
  (hr:0<=r₄)
  (hElo:0+8000<=E)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1050371200639)
  (hThird:3936928*n₃+383376*E+954588*tau+1048483763840<=4000125*t+6226368*n₀+2925615*n₁+76791*f+244671*r₄)
  (hFourth:3936928*n₃+158376*E+1173588*tau+1048483763840<=4000125*t+6226368*n₀+3144615*n₁+56791*f+224671*r₄)
  (hBPdeep0:4364467*n₃+38338*E+1088896*tau+1048580494976<=4000000*t+5816317*n₀+2909609*n₁+107903*f+426875*r₄)
  (hBPdeep1:393693*n₃+728414*E+1906817*tau+1048580757120<=4000000*t+6939399*n₀+4130273*n₁+107903*f+22467*r₄)
  (hBXdeep0:4477129*n₃+728414*E+1015240*tau+1048580232832<=4000000*t+5761439*n₀+2880727*n₁+107903*f+22467*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hGeo,hn0,hn3,hf,hr,hElo,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBXdeep0])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hGeo,hn0,hn3,hf,hr,hElo,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBXdeep0])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hGeo,hn0,hn3,hf,hr,hElo,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBXdeep0]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hGeo,hn0,hn3,hf,hr,hElo,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBXdeep0]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hGeo,hn0,hn3,hf,hr,hElo,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBXdeep0]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hGeo,hn0,hn3,hf,hr,hElo,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBXdeep0]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hGeo,hn0,hn3,hf,hr,hElo,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBXdeep0]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hGeo,hn0,hn3,hf,hr,hElo,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBXdeep0]
theorem uzB {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5669469)
  (height:mixed q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=285945)
  (smallOnes:count f.k 1<=262535) (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(3044:ℤ)*G_val f.WF f.k (Az z)+2*(79:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)<=159309999+1)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_credit cert hq f wfLo wfHi height den red cap ev smallOnes S P Az native credit surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlynewdirectrefund076
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlynewdirectrefund176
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
  affineMoments 1048575 2872 5751 2873 = ![4128501,7904703248,0,8288670255919976,17855867898815608298,0,0,0]:=
 uel' (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2872 5751 5751 = ![12395556,43548111600,0,45663445299193800,184980649154053808670,0,0,0]:=udB_m ufcStep0 (by decide +kernel)
private theorem ufcStep2:
  affineMoments 1048575 2872 5751 5752 = ![12398428,43564628472,0,45680764474128444,185080251729102946314,0,0,0]:=udB_s ufcStep1 (by decide +kernel)
private theorem ufcStep3:
  affineMoments 1048575 2872 5751 8624 = ![16522620,71233144756,3950288092,74693271040170316,381702003250701914888,29770826260292162702,28391707573344,5673600756252]:=udB_t ufcStep2 (by decide +kernel)
theorem ufc:
  affineMoments 1048575 2872 5751 8624 = ![16522620,71233144756,3950288092,74693271040170316,381702003250701914888,29770826260292162702,28391707573344,5673600756252]:=
 ufcStep3
private theorem ufaStep0:
  affineMoments 1048575 2871 5747 2872 = ![4125628,7896451992,0,8280018199285404,17831019192161117514,0,0,0]:=
 uel' (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2871 5747 5748 = ![12384062,43486174034,0,45598499136557796,184623907289679119064,0,0,0]:=udB_m ufaStep0 (by decide +kernel)
private theorem ufaStep2:
  affineMoments 1048575 2871 5747 8618 = ![16505382,71117563974,3946163900,74572075954686816,380856177777081669234,29721124513615072230,28344308237560,5665704304260]:=udB_t ufaStep1 (by decide +kernel)
private theorem ufaStep3:
  affineMoments 1048575 2871 5747 8619 = ![16505382,71117563974,3946163900,74572075954686816,380856177777081669234,29721124513615072230,28344308237560,5665704304260]:=udB_s ufaStep2 (by decide +kernel)
theorem ufa:
  affineMoments 1048575 2871 5747 8619 = ![16505382,71117563974,3946163900,74572075954686816,380856177777081669234,29721124513615072230,28344308237560,5665704304260]:=
 ufaStep3
private abbrev cfg : BP76Core.Cfg :=
 ⟨1789,2872,1082,857,91,5751,17239,18726546069,194869999,811933435,812054059,5939915999411919616,
  ⟨true,706,10700867877,112,169,427996,7314054167,18012824892,0,0⟩,⟨true,706,10700867877,112,169,427996,7314054167,32369706994,0,0⟩,
  16522620,71233144756,3950288092,74693271040170316,381702003250701914888,29770826260292162702,28391707573344,5673600756252,
  16505382,71117563974,3946163900,74572075954686816,380856177777081669234,29721124513615072230,28344308237560,5665704304260,
  4287966,65214664847,
  5539335452,13323718244733,5546068166,13343121092379,5552805540,13362543127575,5554406695,13369050221495,15759933420,48048097014225,15788781228,48162443057718,13148771328,38314863612018,13111989956,38177925973059,6187311240,15219010732530,6171216611,15169307992644,6178377480,15190502763150⟩
private theorem cert : BP76Core.Cert cfg :=
 ⟨ufc,ufa,by decide +kernel,by decide +kernel,by decide,by decide +kernel,
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel)⟩
abbrev AffinePassFor {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 cfg.AffinePassFor f tau marks
abbrev NativeSurplus {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.NativeSurplus f d marks
theorem uzX {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874<= f.WF) (height:mixed q f.F<=42*q) (cap: ∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=
 BP76Core.uzX cert hq f wfLo height cap d red pass
private theorem _aw : cfg.checkAW 9041862225 2872 9036619350 2871 9822012647 (-2164) (-450) 182 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-3515017290452214000790) 13401200319661668 20920394813276304 9979835281846308 (-12218135419303258) (-953157068381868) 267140153623980 875696192595952 (-3348541712767428) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-3516138298219185445588) 13401199708962534 20920739900651496 9980180867787176 (-12217302973259174) (-952810984220164) 267025179301244 875696192595952 (-3348687720831728) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-3516563626371744707416) 13401053700898234 20921070116456552 9980511083592232 (-12217234305462374) (-952480768415108) 266997406992316 875696192595952 (-3348395552108024) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-7030034576575308755494) 26802400622817954 41840789600786402 19959670551401158 (-24436270823558220) (-1906314135589766) 534280306918904 1751392384113372 (-6697083421410664) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-7032276592109251645090) 26802399401419686 41841479775536786 19960361723282894 (-24434605931470052) (-1905621967266358) 534050358273432 1751392384113372 (-6697375437539264) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-7033127248414370168746) 26802107385291086 41842140207146898 19961022154893006 (-24434468595876452) (-1904961535656246) 533994813655576 1751392384113372 (-6696791100091856) = true := by decide +kernel
theorem paid_oneBoost76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+284553999999)
  (hGlo:2*n₃+285920<=t+4*n₀+2*n₁)
  (hn0:0<=n₀)
  (hn1:0<=n₁)
  (hf:0<=f)
  (hr:0<=r₄)
  (hEhi:E<=0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1050371200639)
  (hTrade:3936928*n₃+271000*E+979588*tau+1053202355840<=4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄<=n₁)
  (hBXone0:393693*n₃+728414*E+850122*tau+1101014800000<=4000000*t+11839362*n₀+5727531*n₁+107903*f+426875*r₄)
  (hBXone1:393693*n₃+38338*E+1250057*tau+1101013489280<=4000000*t+11839362*n₀+5727531*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,hBXone0,hBXone1])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,hBXone0,hBXone1])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,hBXone0,hBXone1]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,hBXone0,hBXone1]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,hBXone0,hBXone1]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,hBXone0,hBXone1]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,hBXone0,hBXone1]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,hBXone0,hBXone1]
theorem paid_j0Boost76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+284553999999)
  (hGlo:2*n₃+285920<=t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁<=2*n₃+300920)
  (hn0:0<=n₀)
  (hn1:0<=n₁)
  (hn3:0<=n₃)
  (hf:0<=f)
  (hr:0<=r₄)
  (hEhi:E<=0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1050371200639)
  (hInvoice:3936928*n₃+283376*E+1003588*tau+1049008051840<=4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hTrade:3936928*n₃+280376*E+989188*tau+1050266343040<=4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄<=n₁)
  (hBPzero0:393693*n₃+586210*E+1659760*tau+1101014013568<=4000000*t+11839362*n₀+4862060*n₁+107903*f+426875*r₄)
  (hBPzero1:393693*n₃+38338*E+763068*tau+1101014013568<=4000000*t+6350769*n₀+2779489*n₁+5679*f+22467*r₄)
  (hBPzero2:393693*n₃+38338*E+1689698*tau+1101014800000<=4000000*t+7440737*n₀+5727531*n₁+107903*f+426875*r₄)
  (hBXzero0:393693*n₃+38338*E+100359*tau+1101014537856<=4000000*t+5516103*n₀+2257692*n₁+107903*f+426875*r₄)
  (hBXzero1:393693*n₃+38338*E+100359*tau+1101015062144<=4000000*t+5189310*n₀+5727531*n₁+107903*f+426875*r₄)
  (hBXzero2:7480163*n₃+38338*E+100359*tau+1101014013568<=4000000*t+5419336*n₀+3014291*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hG,hn0,hn1,hn3,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBPzero0,hBPzero1,hBPzero2,hBXzero0,hBXzero1,hBXzero2])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hG,hn0,hn1,hn3,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBPzero0,hBPzero1,hBPzero2,hBXzero0,hBXzero1,hBXzero2])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hNo,hGlo,hG,hn0,hn1,hn3,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBPzero0,hBPzero1,hBPzero2,hBXzero0,hBXzero1,hBXzero2]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hNo,hGlo,hG,hn0,hn1,hn3,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBPzero0,hBPzero1,hBPzero2,hBXzero0,hBXzero1,hBXzero2]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hNo,hGlo,hG,hn0,hn1,hn3,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBPzero0,hBPzero1,hBPzero2,hBXzero0,hBXzero1,hBXzero2]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hNo,hGlo,hG,hn0,hn1,hn3,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBPzero0,hBPzero1,hBPzero2,hBXzero0,hBXzero1,hBXzero2]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hNo,hGlo,hG,hn0,hn1,hn3,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBPzero0,hBPzero1,hBPzero2,hBXzero0,hBXzero1,hBXzero2]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hNo,hGlo,hG,hn0,hn1,hn3,hf,hr,hEhi,hNoDirect,hInvoice,hTrade,hFourthCount,hBPzero0,hBPzero1,hBPzero2,hBXzero0,hBXzero1,hBXzero2]
theorem paid_j1All76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+284553999999)
  (hGeo:16*n₃+E+2097176<=8*t+12*n₀+7*n₁)
  (hG:t+4*n₀+2*n₁<=2*n₃+300920)
  (hn0:0<=n₀)
  (hn3:0<=n₃)
  (hf:0<=f)
  (hr:0<=r₄)
  (hEhi:E<=0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1050371200639)
  (hThird:3936928*n₃+271000*E+979588*tau+1051105203840<=4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourth:3856928*n₃+194000*E+1083588*tau+1049008051840<=4000250*t+6371493*n₀+3094740*n₁+56791*f+224671*r₄)
  (hBPj10:393693*n₃+728414*E+1782685*tau+1101015586432<=4000000*t+7271588*n₀+4827139*n₁+5679*f+22467*r₄)
  (hBXj10:393693*n₃+38338*E+611756*tau+1101013751424<=4000000*t+11839362*n₀+1850984*n₁+107903*f+426875*r₄)
  (hBXj11:7480163*n₃+38338*E+100359*tau+1101014275712<=4000000*t+5530656*n₀+1514610*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGeo,hG,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,hBXj10,hBXj11])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGeo,hG,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,hBXj10,hBXj11])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hNo,hGeo,hG,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,hBXj10,hBXj11]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hNo,hGeo,hG,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,hBXj10,hBXj11]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hNo,hGeo,hG,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,hBXj10,hBXj11]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hNo,hGeo,hG,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,hBXj10,hBXj11]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hNo,hGeo,hG,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,hBXj10,hBXj11]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hNo,hGeo,hG,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,hBXj10,hBXj11]
theorem paid_deepY76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hGeo:16*n₃+E+2097176<=8*t+12*n₀+7*n₁)
  (hGlo:2*n₃+285920<=t+4*n₀+2*n₁)
  (hn0:0<=n₀)
  (hn3:0<=n₃)
  (hE:0<=E)
  (hf:0<=f)
  (hr:0<=r₄)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1050371200639)
  (hThird:3936928*n₃+383376*E+954588*tau+1048483763840<=4000125*t+6226368*n₀+2925615*n₁+76791*f+244671*r₄)
  (hFourth:3936928*n₃+158376*E+1173588*tau+1048483763840<=4000125*t+6226368*n₀+3144615*n₁+56791*f+224671*r₄)
  (hBPdeep0:4364467*n₃+38338*E+1088896*tau+1048580494976<=4000000*t+5816317*n₀+2909609*n₁+107903*f+426875*r₄)
  (hBPdeep1:393693*n₃+728414*E+1906817*tau+1048580757120<=4000000*t+6939399*n₀+4130273*n₁+107903*f+22467*r₄)
  (hBXdeep0:4477129*n₃+728414*E+1015240*tau+1048580232832<=4000000*t+5761439*n₀+2880727*n₁+107903*f+22467*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hGeo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBXdeep0])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hGeo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBXdeep0])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hGeo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBXdeep0]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hGeo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBXdeep0]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hGeo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBXdeep0]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hGeo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBXdeep0]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hGeo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBXdeep0]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hGeo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBXdeep0]
theorem uzB {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5669469)
  (height:mixed q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=285945)
  (smallOnes:count f.k 1<=262535) (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(2872:ℤ)*G_val f.WF f.k (Az z)+2*(91:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)<=194869999+1)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_credit cert hq f wfLo wfHi height den red cap ev smallOnes S P Az native credit surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlynewdirectrefund176
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlynewdirectrefund276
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
  affineMoments 1048575 2808 5646 2809 = ![3946645,7388119440,0,7746993647738280,16317105370548752250,0,0,0]:=
 uel' (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2808 5646 5647 = ![11917168,41083506132,0,43079122559680164,171293256447480871734,0,0,0]:=udB_m ufcStep0 (by decide +kernel)
private theorem ufcStep2:
  affineMoments 1048575 2808 5646 8455 = ![15859600,67034565708,3692088504,70290747474351192,352224645856249808100,27294555140536312278,26030148454440,5184616760856]:=udB_t ufcStep1 (by decide +kernel)
theorem ufc:
  affineMoments 1048575 2808 5646 8455 = ![15859600,67034565708,3692088504,70290747474351192,352224645856249808100,27294555140536312278,26030148454440,5184616760856]:=
 ufcStep2
private theorem ufaStep0:
  affineMoments 1048575 2807 5642 2808 = ![3943836,7380231768,0,7738722836014716,16293880931228984538,0,0,0]:=
 uel' (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2807 5642 5642 = ![11900291,40992276624,0,42983461605999083,170769181326675365070,0,0,0]:=udB_m ufaStep0 (by decide +kernel)
private theorem ufaStep2:
  affineMoments 1048575 2807 5642 5643 = ![11903098,41008113718,0,43000067982901912,170862874505161126288,0,0,0]:=udB_s ufaStep1 (by decide +kernel)
private theorem ufaStep3:
  affineMoments 1048575 2807 5642 8449 = ![15842722,66923615591,3688143265,70174407987033175,351428482970585780480,27247982162116068346,25985732948161,5177228647031]:=udB_t ufaStep2 (by decide +kernel)
private theorem ufaStep4:
  affineMoments 1048575 2807 5642 8450 = ![15842723,66923624040,3688146072,70174416846440543,351428557823718632712,27248007030472550322,25985756664504,5177236526280]:=udB_s ufaStep3 (by decide +kernel)
theorem ufa:
  affineMoments 1048575 2807 5642 8450 = ![15842723,66923624040,3688146072,70174416846440543,351428557823718632712,27248007030472550322,25985756664504,5177236526280]:=
 ufaStep4
private abbrev cfg : BP76Core.Cfg :=
 ⟨1766,2808,1042,566,74,5646,16878,18305875419,237281039,667127559,667245495,5939915999411919616,
  ⟨true,855,11265093948,104,141,428024,8901322837,20164319633,0,0⟩,⟨true,855,11265093948,104,141,428024,8901322837,35879061338,0,0⟩,
  15859600,67034565708,3692088504,70290747474351192,352224645856249808100,27294555140536312278,26030148454440,5184616760856,
  15842723,66923624040,3688146072,70174416846440543,351428557823718632712,27248007030472550322,25985756664504,5177236526280,
  4042960,60207197119,
  5286136170,12482722271145,5292649020,12501166852965,5299166443,12519629960008,5300726704,12525847080006,14740761203,43947506053388,14768351208,44054452424970,9754916908,26298577274607,9724413440,26194416970190,5795909840,13944910804020,5780503567,13898368764514,5787357520,13918213880620⟩
private theorem cert : BP76Core.Cert cfg :=
 ⟨ufc,ufa,by decide +kernel,by decide +kernel,by decide,by decide +kernel,
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel)⟩
abbrev AffinePassFor {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 cfg.AffinePassFor f tau marks
abbrev NativeSurplus {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.NativeSurplus f d marks
theorem uzX {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874<= f.WF) (height:mixed q f.F<=42*q) (cap: ∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=
 BP76Core.uzX cert hq f wfLo height cap d red pass
private theorem _aw : cfg.checkAW 8864653050 2808 8859410175 2807 9586310447 (-2084) (-952) 148 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-2774875668512827681982) 10569050135908225 16660622420903846 7964754405336402 (-9211569398627282) (-725012098663458) 179377005526874 569107841864320 (-2630079089566344) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-2775905298568932055232) 10569049549727474 16660939592975322 7965072059697180 (-9210916138223452) (-724693962351780) 179289068189718 569107841864320 (-2630215550971008) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-2776296823262296615364) 10568913088322810 16661243586021978 7965376052743836 (-9210777269998684) (-724389969305124) 179267479432086 569107841864320 (-2629942482291696) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-5549751332866301916030) 21138100255973727 33321244816833952 15929508798733910 (-18423138783446654) (-1450024196240110) 358754010784832 1138215682875568 (-5260158175190256) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-5551810592978510662530) 21138099083612225 33321879160976904 15930144107455466 (-18421832262638994) (-1449387923616754) 358578136110520 1138215682875568 (-5260431097999584) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-5552593642365239782794) 21137826160802897 33322487147070216 15930752093548778 (-18421554526189458) (-1448779937523442) 358534958595256 1138215682875568 (-5259884960640960) = true := by decide +kernel
theorem paid_oneBoost76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+284553999999)
  (hGlo:2*n₃+300920<=t+4*n₀+2*n₁)
  (hn0:0<=n₀)
  (hn3:0<=n₃)
  (hE:0<=E)
  (hf:0<=f)
  (hr:0<=r₄)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1050371200639)
  (hTrade:3936928*n₃+271000*E+979588*tau+1053202355840<=4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hBXone0:393693*n₃+728414*E+850122*tau+1101014800000<=4000000*t+11839362*n₀+5727531*n₁+107903*f+426875*r₄)
  (hBXone1:393693*n₃+38338*E+1250057*tau+1101013489280<=4000000*t+11839362*n₀+5727531*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,hBXone0,hBXone1])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,hBXone0,hBXone1])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,hBXone0,hBXone1]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,hBXone0,hBXone1]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,hBXone0,hBXone1]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,hBXone0,hBXone1]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,hBXone0,hBXone1]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,hBXone0,hBXone1]
theorem paid_j0Boost76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄<=f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+284553999999)
  (hGlo:2*n₃+300920<=t+4*n₀+2*n₁)
  (hn0:0<=n₀)
  (hn3:0<=n₃)
  (hE:0<=E)
  (hf:0<=f)
  (hEhi:E<=0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1050371200639)
  (hInvoice:3936928*n₃+283376*E+1003588*tau+1049008051840<=4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hTrade:3936928*n₃+280376*E+989188*tau+1050266343040<=4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hBPzero0:393693*n₃+586210*E+1659760*tau+1101014013568<=4000000*t+11839362*n₀+4862060*n₁+107903*f+426875*r₄)
  (hBPzero1:393693*n₃+38338*E+763068*tau+1101014013568<=4000000*t+6350769*n₀+2779489*n₁+5679*f+22467*r₄)
  (hBPzero2:393693*n₃+38338*E+1689698*tau+1101014800000<=4000000*t+7440737*n₀+5727531*n₁+107903*f+426875*r₄)
  (hBXzero0:393693*n₃+38338*E+100359*tau+1101014537856<=4000000*t+5516103*n₀+2257692*n₁+107903*f+426875*r₄)
  (hBXzero1:393693*n₃+38338*E+100359*tau+1101015062144<=4000000*t+5189310*n₀+5727531*n₁+107903*f+426875*r₄)
  (hBXzero2:7480163*n₃+38338*E+100359*tau+1101014013568<=4000000*t+5419336*n₀+3014291*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hGlo,hn0,hn3,hE,hf,hEhi,hNoDirect,hInvoice,hTrade,hBPzero0,hBPzero1,hBPzero2,hBXzero0,hBXzero1,hBXzero2])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hGlo,hn0,hn3,hE,hf,hEhi,hNoDirect,hInvoice,hTrade,hBPzero0,hBPzero1,hBPzero2,hBXzero0,hBXzero1,hBXzero2])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hE,hf,hEhi,hNoDirect,hInvoice,hTrade,hBPzero0,hBPzero1,hBPzero2,hBXzero0,hBXzero1,hBXzero2]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hE,hf,hEhi,hNoDirect,hInvoice,hTrade,hBPzero0,hBPzero1,hBPzero2,hBXzero0,hBXzero1,hBXzero2]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hE,hf,hEhi,hNoDirect,hInvoice,hTrade,hBPzero0,hBPzero1,hBPzero2,hBXzero0,hBXzero1,hBXzero2]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hE,hf,hEhi,hNoDirect,hInvoice,hTrade,hBPzero0,hBPzero1,hBPzero2,hBXzero0,hBXzero1,hBXzero2]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hE,hf,hEhi,hNoDirect,hInvoice,hTrade,hBPzero0,hBPzero1,hBPzero2,hBXzero0,hBXzero1,hBXzero2]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hE,hf,hEhi,hNoDirect,hInvoice,hTrade,hBPzero0,hBPzero1,hBPzero2,hBXzero0,hBXzero1,hBXzero2]
theorem paid_j1All76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄<=f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+284553999999)
  (hGlo:2*n₃+300920<=t+4*n₀+2*n₁)
  (hn0:0<=n₀)
  (hn3:0<=n₃)
  (hf:0<=f)
  (hr:0<=r₄)
  (hEhi:E<=0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1050371200639)
  (hThird:3936928*n₃+271000*E+979588*tau+1051105203840<=4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourth:3856928*n₃+194000*E+1083588*tau+1049008051840<=4000250*t+6371493*n₀+3094740*n₁+56791*f+224671*r₄)
  (hBPj10:393693*n₃+728414*E+1782685*tau+1101015586432<=4000000*t+7271588*n₀+4827139*n₁+5679*f+22467*r₄)
  (hBXj10:393693*n₃+38338*E+611756*tau+1101013751424<=4000000*t+11839362*n₀+1850984*n₁+107903*f+426875*r₄)
  (hBXj11:7480163*n₃+38338*E+100359*tau+1101014275712<=4000000*t+5530656*n₀+1514610*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,hBXj10,hBXj11])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,hBXj10,hBXj11])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,hBXj10,hBXj11]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,hBXj10,hBXj11]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,hBXj10,hBXj11]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,hBXj10,hBXj11]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,hBXj10,hBXj11]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hEhi,hNoDirect,hThird,hFourth,hBPj10,hBXj10,hBXj11]
theorem paid_deepY76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄<=f)
  (hGlo:2*n₃+300920<=t+4*n₀+2*n₁)
  (hn0:0<=n₀)
  (hn3:0<=n₃)
  (hE:0<=E)
  (hf:0<=f)
  (hr:0<=r₄)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1050371200639)
  (hThird:3936928*n₃+383376*E+954588*tau+1048483763840<=4000125*t+6226368*n₀+2925615*n₁+76791*f+244671*r₄)
  (hFourth:3936928*n₃+158376*E+1173588*tau+1048483763840<=4000125*t+6226368*n₀+3144615*n₁+56791*f+224671*r₄)
  (hBPdeep0:4364467*n₃+38338*E+1088896*tau+1048580494976<=4000000*t+5816317*n₀+2909609*n₁+107903*f+426875*r₄)
  (hBPdeep1:393693*n₃+728414*E+1906817*tau+1048580757120<=4000000*t+6939399*n₀+4130273*n₁+107903*f+22467*r₄)
  (hBXdeep0:4477129*n₃+728414*E+1015240*tau+1048580232832<=4000000*t+5761439*n₀+2880727*n₁+107903*f+22467*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBXdeep0])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBXdeep0])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBXdeep0]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBXdeep0]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBXdeep0]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBXdeep0]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBXdeep0]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBPdeep0,hBPdeep1,hBXdeep0]
theorem uzB {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5669469)
  (height:mixed q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=285945)
  (smallOnes:count f.k 1<=262535) (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(2808:ℤ)*G_val f.WF f.k (Az z)+2*(74:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)<=237281039+1)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_credit cert hq f wfLo wfHi height den red cap ev smallOnes S P Az native credit surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlynewdirectrefund276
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
 uel' (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2948 6783 6783 = ![15654324,63551041918,0,66638012844708382,314954837415585360763,0,0,0]:=udB_m ufcStep0 (by decide +kernel)
private theorem ufcStep2:
  affineMoments 1048575 2948 6783 6784 = ![15657272,63571038202,0,66658980443859804,315097060640629456189,0,0,0]:=udB_s ufcStep1 (by decide +kernel)
private theorem ufcStep3:
  affineMoments 1048575 2948 6783 9732 = ![20002624,97317765568,4272204750,102044946551597632,592110285295391225088,36990216545976081575,35276662128400,6298297309150]:=udB_t ufcStep2 (by decide +kernel)
theorem ufc:
  affineMoments 1048575 2948 6783 9732 = ![20002624,97317765568,4272204750,102044946551597632,592110285295391225088,36990216545976081575,35276662128400,6298297309150]:=
 ufcStep3
private theorem ufaStep0:
  affineMoments 1048575 2947 6779 2948 = ![4346826,8540064148,0,8954893493957026,19794792068392005973,0,0,0]:=
 uel' (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2947 6779 6780 = ![15641646,63472422176,0,66555574173073082,314428381944895161953,0,0,0]:=udB_m ufaStep0 (by decide +kernel)
private theorem ufaStep2:
  affineMoments 1048575 2947 6779 9726 = ![19984050,97177438290,4267859398,101897802913434240,590945805306598365930,36932454730794913895,35221576104044,6289757245002]:=udB_t ufaStep1 (by decide +kernel)
private theorem ufaStep3:
  affineMoments 1048575 2947 6779 9727 = ![19984050,97177438290,4267859398,101897802913434240,590945805306598365930,36932454730794913895,35221576104044,6289757245002]:=udB_s ufaStep2 (by decide +kernel)
theorem ufa:
  affineMoments 1048575 2947 6779 9727 = ![19984050,97177438290,4267859398,101897802913434240,590945805306598365930,36932454730794913895,35221576104044,6289757245002]:=
 ufaStep3
private abbrev cfg : BP76Core.Cfg :=
 ⟨2135,2948,1241,483,27,6783,18575,20022582549,244549239,647326453,647450269,5939915999411919616,
  ⟨true,881,10859692866,118,139,428026,9173387248,20030982962,0,0⟩,⟨true,881,10859692866,118,139,428026,9173387248,35476359065,0,0⟩,
  20002624,97317765568,4272204750,102044946551597632,592110285295391225088,36990216545976081575,35276662128400,6298297309150,
  19984050,97177438290,4267859398,101897802913434240,590945805306598365930,36932454730794913895,35221576104044,6289757245002,
  5237020,85911612930,
  8326799712,22009202635959,8335366655,22036745761030,8343938680,22064312641910,8346218860,22074278548630,23173363199,78629335879927,23210264770,78793567369077,13100566248,38411165355255,13063724120,38273563174990,8579646208,22827904726837,8559893880,22761241329060,8568598388,22789430186698⟩
private theorem cert : BP76Core.Cert cfg :=
 ⟨ufc,ufa,by decide +kernel,by decide +kernel,by decide,by decide +kernel,
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel)⟩
abbrev AffinePassFor {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 cfg.AffinePassFor f tau marks
abbrev NativeSurplus {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.NativeSurplus f d marks
theorem uzX {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874<= f.WF) (height:mixed q f.F<=42*q) (cap: ∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=
 BP76Core.uzX cert hq f wfLo height cap d red pass
private theorem _aw : cfg.checkAW 10203683325 2948 10198440450 2947 11510811063 (-2482) (-1516) 54 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-3437421779123390138794) 12936106945700160 21760548383385482 10662806509168792 (-11370364515783924) (-428355986531880) 84022799131620 207985989670200 (-2812827554814442) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-3438676849857912518756) 12936106206290310 21760953011939228 10663211772052388 (-11369594881437638) (-427950089694502) 83987000500086 207985989670200 (-2812985465612168) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-3439218254411522678930) 12935948295492584 21761352062994796 10663610823107956 (-11369351141953254) (-427551038638934) 83978318486790 207985989670200 (-2812669483238692) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-6874843552936722206918) 25872213871416270 43521096733154810 21325613001865480 (-22740729014002590) (-856711972401978) 168045598133424 415971979019100 (-5625655105283532) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-6877353694405766966842) 25872212392596570 43521905990262302 21326423527632672 (-22739189745310018) (-855900178727222) 167974000870356 415971979019100 (-5625970926878984) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-6878436503512987287190) 25871896571001118 43522704092373438 21327221629743808 (-22738702266341250) (-855102076616086) 167956636843764 415971979019100 (-5625338962132032) = true := by decide +kernel
theorem paid_oneBoost76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+284553999999)
  (hGlo:2*n₃+285920<=t+4*n₀+2*n₁)
  (hn0:0<=n₀)
  (hn1:0<=n₁)
  (hf:0<=f)
  (hr:0<=r₄)
  (hElo:0+45000<=E)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1050371200639)
  (hTrade:3936928*n₃+271000*E+979588*tau+1053202355840<=4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄<=n₁)
  (hBXone0:393693*n₃+728414*E+850122*tau+1101014800000<=4000000*t+11839362*n₀+5727531*n₁+107903*f+426875*r₄)
  (hBXone1:393693*n₃+38338*E+1250057*tau+1101013489280<=4000000*t+11839362*n₀+5727531*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn1,hf,hr,hElo,hNoDirect,hTrade,hFourthCount,hBXone0,hBXone1])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn1,hf,hr,hElo,hNoDirect,hTrade,hFourthCount,hBXone0,hBXone1])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hElo,hNoDirect,hTrade,hFourthCount,hBXone0,hBXone1]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hElo,hNoDirect,hTrade,hFourthCount,hBXone0,hBXone1]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hElo,hNoDirect,hTrade,hFourthCount,hBXone0,hBXone1]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hElo,hNoDirect,hTrade,hFourthCount,hBXone0,hBXone1]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hElo,hNoDirect,hTrade,hFourthCount,hBXone0,hBXone1]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hElo,hNoDirect,hTrade,hFourthCount,hBXone0,hBXone1]
theorem paid_j0Boost76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄<=f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+284553999999)
  (hSites:2*E<=t+tau)
  (hGlo:2*n₃+285920<=t+4*n₀+2*n₁)
  (hn0:0<=n₀)
  (hn1:0<=n₁)
  (hn3:0<=n₃)
  (hr:0<=r₄)
  (hElo:0+45000<=E)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1050371200639)
  (hInvoice:3936928*n₃+283376*E+1003588*tau+1049008051840<=4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hTrade:3936928*n₃+280376*E+989188*tau+1050266343040<=4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄<=n₁)
  (hBXzero0:393693*n₃+38338*E+100359*tau+1101014537856<=4000000*t+5516103*n₀+2257692*n₁+107903*f+426875*r₄)
  (hBXzero1:393693*n₃+38338*E+100359*tau+1101015062144<=4000000*t+5189310*n₀+5727531*n₁+107903*f+426875*r₄)
  (hBXzero2:7480163*n₃+38338*E+100359*tau+1101014013568<=4000000*t+5419336*n₀+3014291*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hSites,hGlo,hn0,hn1,hn3,hr,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,hBXzero0,hBXzero1,hBXzero2])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hSites,hGlo,hn0,hn1,hn3,hr,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,hBXzero0,hBXzero1,hBXzero2])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hNo,hSites,hGlo,hn0,hn1,hn3,hr,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,hBXzero0,hBXzero1,hBXzero2]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hNo,hSites,hGlo,hn0,hn1,hn3,hr,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,hBXzero0,hBXzero1,hBXzero2]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hNo,hSites,hGlo,hn0,hn1,hn3,hr,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,hBXzero0,hBXzero1,hBXzero2]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hNo,hSites,hGlo,hn0,hn1,hn3,hr,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,hBXzero0,hBXzero1,hBXzero2]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hNo,hSites,hGlo,hn0,hn1,hn3,hr,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,hBXzero0,hBXzero1,hBXzero2]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hNo,hSites,hGlo,hn0,hn1,hn3,hr,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,hBXzero0,hBXzero1,hBXzero2]
theorem paid_j1All76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+284553999999)
  (hGlo:2*n₃+285920<=t+4*n₀+2*n₁)
  (hn0:0<=n₀)
  (hn1:0<=n₁)
  (hn3:0<=n₃)
  (hf:0<=f)
  (hr:0<=r₄)
  (hElo:0+45000<=E)
  (hLegacy:3936928*n₃+283376*E+1003588*tau+1047959475840<=4000000*t+6291243*n₀+3002490*n₁+56791*f+224671*r₄)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1050371200639)
  (hTrade:3936928*n₃+344000*E+913588*tau+1049008051840<=4000250*t+6291493*n₀+2984740*n₁+76791*f+244671*r₄)
  (hThird:3936928*n₃+271000*E+979588*tau+1051105203840<=4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄<=n₁)
  (hBXj10:393693*n₃+38338*E+611756*tau+1101013751424<=4000000*t+11839362*n₀+1850984*n₁+107903*f+426875*r₄)
  (hBXj11:7480163*n₃+38338*E+100359*tau+1101014275712<=4000000*t+5530656*n₀+1514610*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn1,hn3,hf,hr,hElo,hLegacy,hNoDirect,hTrade,hThird,hFourthCount,hBXj10,hBXj11])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn1,hn3,hf,hr,hElo,hLegacy,hNoDirect,hTrade,hThird,hFourthCount,hBXj10,hBXj11])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hNo,hGlo,hn0,hn1,hn3,hf,hr,hElo,hLegacy,hNoDirect,hTrade,hThird,hFourthCount,hBXj10,hBXj11]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hNo,hGlo,hn0,hn1,hn3,hf,hr,hElo,hLegacy,hNoDirect,hTrade,hThird,hFourthCount,hBXj10,hBXj11]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hNo,hGlo,hn0,hn1,hn3,hf,hr,hElo,hLegacy,hNoDirect,hTrade,hThird,hFourthCount,hBXj10,hBXj11]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hNo,hGlo,hn0,hn1,hn3,hf,hr,hElo,hLegacy,hNoDirect,hTrade,hThird,hFourthCount,hBXj10,hBXj11]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hNo,hGlo,hn0,hn1,hn3,hf,hr,hElo,hLegacy,hNoDirect,hTrade,hThird,hFourthCount,hBXj10,hBXj11]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hNo,hGlo,hn0,hn1,hn3,hf,hr,hElo,hLegacy,hNoDirect,hTrade,hThird,hFourthCount,hBXj10,hBXj11]
theorem paid_deepY76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hGlo:2*n₃+285920<=t+4*n₀+2*n₁)
  (hn0:0<=n₀)
  (hn3:0<=n₃)
  (hf:0<=f)
  (hr:0<=r₄)
  (hElo:0+45000<=E)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1050371200639)
  (hThird:3936928*n₃+383376*E+954588*tau+1048483763840<=4000125*t+6226368*n₀+2925615*n₁+76791*f+244671*r₄)
  (hFourth:3936928*n₃+158376*E+1173588*tau+1048483763840<=4000125*t+6226368*n₀+3144615*n₁+56791*f+224671*r₄)
  (hBXdeep0:4477129*n₃+728414*E+1015240*tau+1048580232832<=4000000*t+5761439*n₀+2880727*n₁+107903*f+22467*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hGlo,hn0,hn3,hf,hr,hElo,hNoDirect,hThird,hFourth,hBXdeep0])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hGlo,hn0,hn3,hf,hr,hElo,hNoDirect,hThird,hFourth,hBXdeep0])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hGlo,hn0,hn3,hf,hr,hElo,hNoDirect,hThird,hFourth,hBXdeep0]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hGlo,hn0,hn3,hf,hr,hElo,hNoDirect,hThird,hFourth,hBXdeep0]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hGlo,hn0,hn3,hf,hr,hElo,hNoDirect,hThird,hFourth,hBXdeep0]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hGlo,hn0,hn3,hf,hr,hElo,hNoDirect,hThird,hFourth,hBXdeep0]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hGlo,hn0,hn3,hf,hr,hElo,hNoDirect,hThird,hFourth,hBXdeep0]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hGlo,hn0,hn3,hf,hr,hElo,hNoDirect,hThird,hFourth,hBXdeep0]
theorem uzB {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5669469)
  (height:mixed q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=285945)
  (smallOnes:count f.k 1<=262535) (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(2948:ℤ)*G_val f.WF f.k (Az z)+2*(27:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)<=244549239+1)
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
 uel' (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2624 6702 6703 = ![14149336,55941389768,0,58658725722050936,272067878494118029568,0,0,0]:=udB_m ufcStep0 (by decide +kernel)
private theorem ufcStep2:
  affineMoments 1048575 2624 6702 9327 = ![17592024,82027211400,3012926656,86011660117416024,480706496517567400400,25319251705712551056,24146348744512,3953714296000]:=udB_t ufcStep1 (by decide +kernel)
theorem ufc:
  affineMoments 1048575 2624 6702 9327 = ![17592024,82027211400,3012926656,86011660117416024,480706496517567400400,25319251705712551056,24146348744512,3953714296000]:=
 ufcStep2
private theorem ufaStep0:
  affineMoments 1048575 2623 6698 2624 = ![3444000,6022408000,0,6314943457396000,12424651252426630000,0,0,0]:=
 uel' (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2623 6698 6698 = ![14132139,55834480828,0,58546623708193327,271351496736113654308,0,0,0]:=udB_m ufaStep0 (by decide +kernel)
private theorem ufaStep2:
  affineMoments 1048575 2623 6698 6699 = ![14134762,55852049682,0,58565045965837624,271474889017815155614,0,0,0]:=udB_s ufaStep1 (by decide +kernel)
private theorem ufaStep3:
  affineMoments 1048575 2623 6698 9321 = ![17574826,81903079699,3009481345,85881498750388151,479716584558217058300,25276094789482472840,24105191054057,3947685005247]:=udB_t ufaStep2 (by decide +kernel)
private theorem ufaStep4:
  affineMoments 1048575 2623 6698 9322 = ![17574827,81903089020,3009483968,85881508524153103,479716675659480175892,25276120426067941936,24105215503040,3947691885376]:=udB_s ufaStep3 (by decide +kernel)
theorem ufa:
  affineMoments 1048575 2623 6698 9322 = ![17574827,81903089020,3009483968,85881508524153103,479716675659480175892,25276120426067941936,24105215503040,3947691885376]:=
 ufaStep4
private abbrev cfg : BP76Core.Cfg :=
 ⟨2147,2624,1329,1064,87,6702,17198,18677010359,223339119,708683612,708793820,5939915999411919616,
  ⟨true,803,10966296407,109,150,428015,8379554610,19343753865,0,0⟩,⟨true,803,10966296407,109,150,428015,8379554610,34498814624,0,0⟩,
  17592024,82027211400,3012926656,86011660117416024,480706496517567400400,25319251705712551056,24146348744512,3953714296000,
  17574827,81903089020,3009483968,85881508524153103,479716675659480175892,25276120426067941936,24105215503040,3947691885376,
  4921287,75135769429,
  7684225120,19198232441960,7692157809,19222633252761,7700095268,19247055674047,7702401146,19256405240711,22723707925,75312374885150,22759703474,75470119614100,19020909634,59911256722760,18975375708,59724012503880,8411523820,21466133061625,8392319628,21403193247282,8400671048,21429518209330⟩
private theorem cert : BP76Core.Cert cfg :=
 ⟨ufc,ufa,by decide +kernel,by decide +kernel,by decide,by decide +kernel,
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel)⟩
abbrev AffinePassFor {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 cfg.AffinePassFor f tau marks
abbrev NativeSurplus {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.NativeSurplus f d marks
theorem uzX {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874<= f.WF) (height:mixed q f.F<=42*q) (cap: ∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=
 BP76Core.uzX cert hq f wfLo height cap d red pass
private theorem _aw : cfg.checkAW 9779010450 2624 9773767575 2623 11915351575 (-2658) (-530) 174 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-3343892937782323875272) 12454909905246796 22332172187773000 11081926867671428 (-13003250497751768) (-161557654030794) 253866718187378 668591963645364 (-2439750484450112) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-3344856288736699403210) 12454909254978197 22332511116997988 11082266384268382 (-13002362167700668) (-161217550414854) 253758577974728 668591963645364 (-2439861835356928) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-3345362001054519610794) 12454797904071381 22332849691592036 11082604958862430 (-13002294656588988) (-160878975820806) 253736413949384 668591963645364 (-2439639006163840) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-6687785870846292595922) 24909819792918765 44664344344033710 22163853719705484 (-26006500977154946) (-323115307833582) 507733436016490 1337183926347300 (-4879500965457536) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-6689712572755043651798) 24909818492381567 44665022202483686 22164532752899392 (-26004724317052746) (-322435100601702) 507517155591190 1337183926347300 (-4879723667271168) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-6690723997390684066966) 24909595790567935 44665699351671782 22165209902087488 (-26004589294829386) (-321757951413606) 507472827540502 1337183926347300 (-4879278008884992) = true := by decide +kernel
theorem paid_oneBoost76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+284553999999)
  (hGlo:2*n₃+317220<=t+4*n₀+2*n₁)
  (hn0:0<=n₀)
  (hn3:0<=n₃)
  (hE:0<=E)
  (hf:0<=f)
  (hr:0<=r₄)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1050371200639)
  (hTrade:3936928*n₃+271000*E+979588*tau+1053202355840<=4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hBXone0:393693*n₃+728414*E+850122*tau+1101014800000<=4000000*t+11839362*n₀+5727531*n₁+107903*f+426875*r₄)
  (hBXone1:393693*n₃+38338*E+1250057*tau+1101013489280<=4000000*t+11839362*n₀+5727531*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,hBXone0,hBXone1])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,hBXone0,hBXone1])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,hBXone0,hBXone1]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,hBXone0,hBXone1]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,hBXone0,hBXone1]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,hBXone0,hBXone1]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,hBXone0,hBXone1]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,hBXone0,hBXone1]
theorem paid_j0Boost76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+284553999999)
  (hGlo:2*n₃+317220<=t+4*n₀+2*n₁)
  (hn0:0<=n₀)
  (hn3:0<=n₃)
  (hE:0<=E)
  (hf:0<=f)
  (hr:0<=r₄)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1050371200639)
  (hTrade:3936928*n₃+280376*E+989188*tau+1050266343040<=4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hBXzero0:393693*n₃+38338*E+100359*tau+1101014537856<=4000000*t+5516103*n₀+2257692*n₁+107903*f+426875*r₄)
  (hBXzero1:393693*n₃+38338*E+100359*tau+1101015062144<=4000000*t+5189310*n₀+5727531*n₁+107903*f+426875*r₄)
  (hBXzero2:7480163*n₃+38338*E+100359*tau+1101014013568<=4000000*t+5419336*n₀+3014291*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,hBXzero0,hBXzero1,hBXzero2])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,hBXzero0,hBXzero1,hBXzero2])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,hBXzero0,hBXzero1,hBXzero2]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,hBXzero0,hBXzero1,hBXzero2]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,hBXzero0,hBXzero1,hBXzero2]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,hBXzero0,hBXzero1,hBXzero2]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,hBXzero0,hBXzero1,hBXzero2]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade,hBXzero0,hBXzero1,hBXzero2]
theorem paid_j1All76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄<=f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+284553999999)
  (hGlo:2*n₃+317220<=t+4*n₀+2*n₁)
  (hn0:0<=n₀)
  (hn3:0<=n₃)
  (hf:0<=f)
  (hr:0<=r₄)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1050371200639)
  (hTrade:3936928*n₃+344000*E+913588*tau+1049008051840<=4000250*t+6291493*n₀+2984740*n₁+76791*f+244671*r₄)
  (hThird:3936928*n₃+271000*E+979588*tau+1051105203840<=4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourth:3856928*n₃+194000*E+1083588*tau+1049008051840<=4000250*t+6371493*n₀+3094740*n₁+56791*f+224671*r₄)
  (hBXj10:393693*n₃+38338*E+611756*tau+1101013751424<=4000000*t+11839362*n₀+1850984*n₁+107903*f+426875*r₄)
  (hBXj11:7480163*n₃+38338*E+100359*tau+1101014275712<=4000000*t+5530656*n₀+1514610*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hNoDirect,hTrade,hThird,hFourth,hBXj10,hBXj11])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hNoDirect,hTrade,hThird,hFourth,hBXj10,hBXj11])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hNoDirect,hTrade,hThird,hFourth,hBXj10,hBXj11]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hNoDirect,hTrade,hThird,hFourth,hBXj10,hBXj11]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hNoDirect,hTrade,hThird,hFourth,hBXj10,hBXj11]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hNoDirect,hTrade,hThird,hFourth,hBXj10,hBXj11]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hNoDirect,hTrade,hThird,hFourth,hBXj10,hBXj11]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hNo,hGlo,hn0,hn3,hf,hr,hNoDirect,hTrade,hThird,hFourth,hBXj10,hBXj11]
theorem paid_deepY76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hGlo:2*n₃+317220<=t+4*n₀+2*n₁)
  (hn0:0<=n₀)
  (hn3:0<=n₃)
  (hE:0<=E)
  (hf:0<=f)
  (hr:0<=r₄)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1050371200639)
  (hThird:3936928*n₃+383376*E+954588*tau+1048483763840<=4000125*t+6226368*n₀+2925615*n₁+76791*f+244671*r₄)
  (hFourth:3936928*n₃+158376*E+1173588*tau+1048483763840<=4000125*t+6226368*n₀+3144615*n₁+56791*f+224671*r₄)
  (hBXdeep0:4477129*n₃+728414*E+1015240*tau+1048580232832<=4000000*t+5761439*n₀+2880727*n₁+107903*f+22467*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBXdeep0])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBXdeep0])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBXdeep0]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBXdeep0]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBXdeep0]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBXdeep0]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBXdeep0]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth,hBXdeep0]
theorem uzB {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5669469)
  (height:mixed q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=285945)
  (smallOnes:count f.k 1<=262535) (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82131)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_gap cert 82131 (by decide) hq f wfLo wfHi height den red cap ev smallOnes S P Az native gap surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlynewdirecthigh476
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def f4Rdeep0 : Rate:=⟨13184858,2103729,39369,190682,10790,1383987,42687⟩
theorem f4Ldeep0k0 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:bpHdeep0 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ) :
 0<=2392831*H+1607169*a+10790*i+42687*m-190682*x0+3223410*xC-305855*y+4082680*ρ-3999994*τ+13184858:=by
 obtain ⟨⟨_,f4_1⟩,f5,_,f7,f9,f10,_,_,f13,f14,f15,f16,_,⟨_,f19_1⟩,f20,_,f22,f23,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=hh
 by_contra! bad0
 have bad : 0<=-2392831*H-1607169*a-10790*i-42687*m+190682*x0-3223410*xC+305855*y-4082680*ρ+3999994*τ-13184859:=by clear * - bad0;omega
 rcases f23 with f23|f23|f23<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>linarith);linarith]);linarith;linarith]
theorem f4Sdeep0k0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2<= j) :
 0<=204134*((8*a+20*ρ-8*τ))+2392831*(H)-25903*(a)-305855*(y)-2366922*(τ)+3223410*(ucQ76 2 τ)+10790*(i)+42687*(m)-190682*((a%2))+13184858:=by
 have hL:=f4Ldeep0k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFdeep0 s dv info lev)
 linarith only[hL]
theorem f4Ldeep0k1 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ) (hh:bpHdeep1 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ) :
 0<=2392831*H+1607169*a+10790*i+42687*m-190682*x0+3223410*xC-305855*y+4082680*ρ-3999994*τ+2103729:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,f13,f14,f15,f16,f17,f18,⟨f19,f19_1⟩,f20,f21,f22,f26,⟨f31,f31_1⟩,⟨f32,f32_1⟩,⟨f33,f33_1⟩,⟨f35,f35_1⟩,f42,f43,f97,⟨f111,_⟩,_,⟨gdv,_⟩,⟨gC,_⟩,⟨g1,g1_1⟩,⟨g2,g2_1⟩,⟨g3,_⟩,_,⟨g7,g7_1⟩,⟨g8,_⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-2392831*H-1607169*a-10790*i-42687*m+190682*x0-3223410*xC+305855*y-4082680*ρ+3999994*τ-2103730:=by clear * - bad0;omega
 rcases f26 with f26|⟨f26,f26_1⟩<;>[(rcases f21 with f21|f21|f21|f21<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>[linarith;(cases bpT x1 2<;>[(cases bpT x4 1<;>[(cases bpT x5 0<;>[linarith;(cases bpT x6 0<;>[linarith;(cases bpT ρ 0<;>linarith)])]);linarith]);(cases bpT x6 1<;>[linarith;(cases bpT x3 2<;>[linarith;(cases bpT x4 2<;>[linarith;(cases bpT x6 2<;>[linarith;(cases bpT x3 3<;>[linarith;(cases bpT x1 5<;>[linarith;(cases bpT x4 3<;>[linarith;(cases bpT x5 7<;>[linarith;(cases bpT ρ (-5)<;>linarith)])])])])])])])])])]);linarith]);(rcases f42 with f42|f42|f42|f42|f42|f42|f42|f42<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>[linarith;(cases bpT t 0<;>linarith)]);linarith]);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>[linarith;(cases bpT t 0<;>linarith)]);linarith]);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith;(rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT x5 0<;>[linarith;(cases bpT x6 0<;>[linarith;(cases bpT ρ 0<;>linarith)])]);linarith]);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT x5 0<;>[linarith;(cases bpT x6 0<;>[linarith;(cases bpT ρ 0<;>linarith)])]);linarith]);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith;(cases bpT x1 1<;>[(cases bpT x6 0<;>[linarith;(cases bpT t 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>linarith);(cases bpT x2 1<;>linarith)]);(cases bpT x3 0<;>[linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x2 1<;>linarith)])])])]);(cases bpT x3 0<;>[(rcases f17 with f17|f17|f17<;>[(cases bpT x2 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bpT x2 3<;>linarith);linarith]);(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bpT x2 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT t 1<;>linarith);linarith]);linarith]);(cases bpT x2 2<;>linarith);(cases bpT x4 1<;>linarith);(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT x4 2<;>[linarith;(cases bpT x1 4<;>[(cases bpT x3 2<;>linarith);(cases bpT x5 4<;>[(cases bpT x3 2<;>linarith);(cases bpT x6 2<;>[linarith;(cases bpT ρ (-1)<;>linarith)])])])])]);(cases bpT x4 1<;>[linarith;(cases bpT x5 1<;>[linarith;(cases bpT x2 1<;>linarith)])]);(cases bpT x1 2<;>[linarith;(cases bpT ρ 0<;>[(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT t 4<;>linarith)])]);(cases bpT x5 4<;>[linarith;(cases bpT x6 2<;>[linarith;(cases bpT x1 4<;>[linarith;(cases bpT x0 1<;>[(cases bpT a 9<;>[(cases bpT ρ (-1)<;>linarith);linarith]);(cases bpT t 5<;>linarith)])])])])]);(cases bpT x5 1<;>[linarith;(cases bpT xC 1<;>[(cases bpT x3 1<;>[linarith;(cases bpT t 3<;>[(cases bpT x5 2<;>[linarith;(cases bpT x6 1<;>[linarith;(cases bpT τ 2<;>linarith)])]);linarith])]);(cases bpT x2 2<;>linarith)])])])]);(cases bpT x4 1<;>linarith);(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT t 4<;>linarith)])]);(cases bpT x5 4<;>[linarith;(cases bpT x6 2<;>[linarith;(cases bpT x1 4<;>[linarith;(cases bpT x0 1<;>[(cases bpT a 9<;>[(cases bpT ρ (-1)<;>linarith);linarith]);(cases bpT t 5<;>linarith)])])])])]);linarith;linarith])])]);(cases bpT x1 1<;>[(cases bpT x5 0<;>[linarith;(cases bpT t 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>linarith);(cases bpT x2 1<;>linarith)]);(cases bpT x3 0<;>[linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x2 1<;>linarith)])])])]);(cases bpT x3 0<;>[(rcases f17 with f17|f17|f17<;>[(cases bpT x2 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bpT x2 3<;>linarith);linarith]);(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bpT x2 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT t 1<;>linarith);linarith]);linarith]);(cases bpT x2 2<;>linarith);(cases bpT x4 1<;>linarith);(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT x4 2<;>[linarith;(cases bpT x1 4<;>[(cases bpT x6 2<;>linarith);(cases bpT x5 4<;>[(cases bpT x3 2<;>linarith);(cases bpT ρ (-1)<;>linarith)])])])]);(cases bpT x4 1<;>[linarith;(cases bpT x5 1<;>[linarith;(cases bpT x6 1<;>linarith)])]);(cases bpT x1 2<;>[linarith;(cases bpT x6 1<;>[linarith;(cases bpT t 3<;>[(cases bpT x2 1<;>linarith);(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT x4 2<;>[linarith;(cases bpT x1 4<;>[(cases bpT x6 2<;>linarith);(cases bpT x5 4<;>[(cases bpT x3 2<;>linarith);(cases bpT ρ (-1)<;>linarith)])])])])])])]);(cases bpT x4 1<;>linarith);(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT t 4<;>linarith)])]);(cases bpT x5 4<;>[linarith;(cases bpT x1 4<;>[linarith;(cases bpT x0 1<;>[(cases bpT a 9<;>[(cases bpT ρ (-1)<;>linarith);linarith]);(cases bpT t 5<;>linarith)])])])]);linarith;linarith])])])]);(rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>[linarith;(cases bpT t 0<;>linarith)]);linarith]);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>[linarith;(cases bpT t 0<;>linarith)]);linarith]);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith;(cases bpT x1 1<;>[(cases bpT x6 0<;>[linarith;(cases bpT t 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>linarith);(cases bpT x2 1<;>linarith)]);(cases bpT x3 0<;>[linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x2 1<;>linarith)])])])]);(cases bpT x3 0<;>[(rcases f17 with f17|f17|f17<;>[(cases bpT x2 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bpT x2 3<;>linarith);linarith]);(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bpT x2 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT t 1<;>linarith);linarith]);linarith]);(cases bpT x2 2<;>linarith);(cases bpT x4 1<;>linarith);(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT x4 2<;>[linarith;(cases bpT x1 4<;>[(cases bpT x3 2<;>linarith);(cases bpT x6 2<;>[linarith;(cases bpT ρ (-1)<;>linarith)])])])]);(cases bpT x4 1<;>[linarith;(cases bpT x2 1<;>linarith)]);(cases bpT x1 2<;>[linarith;(cases bpT ρ 0<;>[(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT t 4<;>linarith)])]);(cases bpT x6 2<;>[linarith;(cases bpT x1 4<;>[linarith;(cases bpT x0 1<;>[(cases bpT a 9<;>[(cases bpT ρ (-1)<;>linarith);linarith]);(cases bpT t 5<;>linarith)])])])]);(cases bpT xC 1<;>[(cases bpT x3 1<;>[linarith;(cases bpT t 3<;>[(cases bpT x6 1<;>[linarith;(cases bpT τ 2<;>linarith)]);linarith])]);(cases bpT x2 2<;>linarith)])])]);(cases bpT x4 1<;>linarith);(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT t 4<;>linarith)])]);(cases bpT x6 2<;>[linarith;(cases bpT x1 4<;>[linarith;(cases bpT x0 1<;>[(cases bpT a 9<;>[(cases bpT ρ (-1)<;>linarith);linarith]);(cases bpT t 5<;>linarith)])])])]);linarith;linarith])])]);(cases bpT x6 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x2 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[linarith;(cases bpT x2 3<;>[linarith;(cases bpT x3 (-4)<;>[(cases bpT x6 (-2)<;>[(rcases f18 with f18|f18|f18<;>[linarith;(cases bpT x2 5<;>linarith);linarith]);linarith]);(cases bpT t 1<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT x4 1<;>[linarith;(cases bpT x1 2<;>[linarith;(cases bpT ρ 2<;>linarith)])])])])])]);linarith])])]);(cases bpT x1 1<;>[(cases bpT t 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>linarith);(cases bpT x2 1<;>linarith)]);(cases bpT x3 0<;>[linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x2 1<;>linarith)])])]);(cases bpT x3 0<;>[(rcases f17 with f17|f17|f17<;>[(cases bpT x2 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bpT x2 3<;>linarith);linarith]);(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bpT x2 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT t 1<;>linarith);linarith]);linarith]);(cases bpT x2 2<;>linarith);(cases bpT x4 1<;>linarith);(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT x4 2<;>[linarith;(cases bpT x1 4<;>[(cases bpT x3 2<;>linarith);(cases bpT ρ (-1)<;>[linarith;(cases bpT x3 2<;>linarith)])])])]);(cases bpT x4 1<;>[linarith;(cases bpT x6 1<;>linarith)]);(cases bpT x1 2<;>[linarith;(cases bpT ρ 0<;>[(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT t 4<;>linarith)])]);(cases bpT x1 4<;>[(cases bpT t 4<;>linarith);(cases bpT x0 1<;>[(cases bpT a 9<;>[(cases bpT ρ (-1)<;>linarith);linarith]);(cases bpT t 5<;>linarith)])])]);(cases bpT x6 1<;>[linarith;(cases bpT x0 1<;>[(cases bpT x1 3<;>[(cases bpT τ 2<;>linarith);linarith]);(cases bpT t 3<;>linarith)])])])]);(cases bpT x4 1<;>linarith);(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT t 4<;>linarith)])]);(cases bpT x1 4<;>[(cases bpT t 4<;>linarith);(cases bpT x0 1<;>[(cases bpT a 9<;>[(cases bpT ρ (-1)<;>linarith);linarith]);(cases bpT t 5<;>linarith)])])]);linarith;linarith])])])])])]);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>[linarith;(cases bpT x1 2<;>[(cases bpT x4 1<;>[(cases bpT x5 0<;>[linarith;(cases bpT x6 0<;>[linarith;(cases bpT ρ 0<;>linarith)])]);linarith]);(cases bpT x6 1<;>[linarith;(cases bpT x3 2<;>[linarith;(cases bpT x4 2<;>[linarith;(cases bpT x6 2<;>[linarith;(cases bpT x3 3<;>[linarith;(cases bpT x1 5<;>[linarith;(cases bpT x4 3<;>[linarith;(cases bpT x5 7<;>[linarith;(cases bpT ρ (-5)<;>linarith)])])])])])])])])])]);(rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>[linarith;(cases bpT x6 0<;>[linarith;(cases bpT t 1<;>[linarith;(cases bpT x1 1<;>[linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[linarith;linarith;(cases bpT x4 1<;>linarith);(cases bpT x1 3<;>[linarith;(cases bpT t 4<;>[(cases bpT x4 2<;>linarith);(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[(cases bpT x5 4<;>linarith);(cases bpT x1 5<;>linarith)])])])]);(cases bpT x4 1<;>linarith);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[(cases bpT x3 1<;>linarith);(cases bpT x1 3<;>[linarith;(cases bpT t 4<;>[(cases bpT x4 2<;>linarith);(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[(cases bpT x5 4<;>linarith);(cases bpT x1 5<;>linarith)])])])])])]);(cases bpT x4 1<;>linarith);(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[(cases bpT x5 4<;>linarith);(cases bpT x1 5<;>linarith)])]);linarith;linarith])])])])]);(cases bpT x2 1<;>[linarith;(rcases f42 with f42|f42|f42|f42|f42|f42|f42|f42<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x5 0<;>[linarith;(cases bpT t 1<;>[linarith;(cases bpT x1 1<;>[linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[linarith;linarith;(cases bpT x4 1<;>linarith);(cases bpT x1 3<;>[linarith;(cases bpT t 4<;>[(cases bpT x4 2<;>linarith);(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[(cases bpT x5 4<;>linarith);(cases bpT x1 5<;>linarith)])])])]);(cases bpT x4 1<;>linarith);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[(cases bpT x6 1<;>linarith);(cases bpT x1 3<;>[linarith;(cases bpT t 4<;>[(cases bpT x4 2<;>linarith);(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[(cases bpT x5 4<;>linarith);(cases bpT x1 5<;>linarith)])])])])])]);(cases bpT x4 1<;>linarith);(cases bpT x6 2<;>[linarith;(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[linarith;(cases bpT x1 5<;>linarith)])])]);linarith;linarith])])])]);(cases bpT t 1<;>[(cases bpT x3 0<;>linarith);(cases bpT x1 1<;>[linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[linarith;linarith;(cases bpT x4 1<;>linarith);(cases bpT x1 3<;>[linarith;(cases bpT t 4<;>[(cases bpT x4 2<;>linarith);(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x1 5<;>linarith)])])])]);(cases bpT x4 1<;>linarith);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[(cases bpT x3 1<;>linarith);(cases bpT x1 3<;>[linarith;(cases bpT t 4<;>[(cases bpT x4 2<;>linarith);(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x1 5<;>linarith)])])])])])]);(cases bpT x4 1<;>linarith);(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x1 5<;>linarith)])]);linarith;linarith])])])])])])]);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT x5 1<;>[(cases bpT x6 0<;>[linarith;(cases bpT x1 1<;>[(cases bpT ρ 0<;>linarith);linarith])]);(cases bpT x4 1<;>[linarith;(cases bpT x3 2<;>linarith)])]);linarith])]);(rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases f42 with f42|f42|f42|f42|f42|f42|f42|f42<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x4 1<;>linarith)])])]
theorem f4Sdeep0k1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2<= j) :
 0<=204134*((8*a+20*ρ-8*τ))+2392831*(H)-25903*(a)-305855*(y)-2366922*(τ)+3223410*(ucQ76 2 τ)+10790*(i)+42687*(m)-190682*((a%2))+2103729:=by
 have hL:=f4Ldeep0k1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFdeep1 s dv info lev)
 linarith only[hL]
theorem f4Ldeep0k2 (H a i m t x0 x1 x2 x3 x4 x5 xA xC y ρ τ φ:ℤ) (hh:bpHdeep2 H a i m t x0 x1 x2 x3 x4 x5 xA xC y ρ τ φ) :
 0<=2392831*H+1607169*a+10790*i+42687*m-190682*x0-1383987*xA+3223410*xC-305855*y+4082680*ρ-3999994*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,f13,f14,f15,f16,f17,⟨f19,f19_1⟩,f20,f21,f22,f26,f27,⟨f36,f36_1⟩,f97,⟨f110,f110_1⟩,_,f112,⟨f113,f113_1⟩,_,⟨gdv,_⟩,⟨g1,_⟩,⟨g2,g2_1⟩,⟨g4,_⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-2392831*H-1607169*a-10790*i-42687*m+190682*x0+1383987*xA-3223410*xC+305855*y-4082680*ρ+3999994*τ-1:=by clear * - bad0;omega
 rcases f21 with f21|f21|f21|f21<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>[linarith;(cases bpT t 1<;>[(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>linarith);(cases bpT x1 1<;>[linarith;(cases bpT t 2<;>[(cases bpT x2 1<;>linarith);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x1 3<;>[linarith;(cases bpT t 4<;>[(cases bpT x2 2<;>linarith);(cases bpT x1 4<;>linarith)])])])])])])])]);linarith]);(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(cases bpT t 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(cases bpT x2 1<;>linarith)]);(cases bpT x2 1<;>[linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bpT x3 1<;>linarith);(cases bpT x3 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[linarith;(cases bpT x3 3<;>linarith);linarith])]);linarith;(cases bpT x2 2<;>[linarith;(cases bpT ρ 0<;>linarith)]);(cases bpT x1 1<;>[(cases bpT ρ 1<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bpT x3 2<;>linarith);linarith;linarith])]);(cases bpT ρ 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x3 1<;>linarith)]);(rcases f17 with f17|f17|f17<;>[(cases bpT x3 2<;>linarith);linarith;linarith])])]);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[linarith;(cases bpT x2 2<;>[linarith;(cases bpT ρ 0<;>linarith)])])]);(rcases f17 with f17|f17|f17<;>[(cases bpT x3 2<;>[(cases bpT x4 1<;>[(cases bpT x1 1<;>linarith);linarith]);linarith]);(cases bpT x3 3<;>linarith);linarith]);linarith;linarith;linarith])])]);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>[linarith;(cases bpT t 1<;>[(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>linarith);(cases bpT x1 1<;>[linarith;(cases bpT t 2<;>[(cases bpT x2 1<;>linarith);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x1 3<;>[linarith;(cases bpT t 4<;>[(cases bpT x2 2<;>linarith);(cases bpT x1 4<;>linarith)])])])])])])])]);(cases bpT x2 1<;>[linarith;(cases bpT x3 1<;>[linarith;(cases bpT x4 1<;>linarith)])])]);(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>[linarith;(cases bpT t 1<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT x0 1<;>[(cases bpT x2 1<;>[linarith;(cases bpT x4 2<;>linarith)]);(cases bpT t 2<;>[linarith;(cases bpT x1 2<;>linarith)])])])])]);linarith])])]
theorem f4Sdeep0k2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2<= j) :
 0<=204134*((8*a+20*ρ-8*τ))+2392831*(H)-25903*(a)-305855*(y)-2366922*(τ)+3223410*(ucQ76 2 τ)+10790*(i)+42687*(m)-190682*((a%2))-1383987*(if (1:ℤ)<= a then (1:ℤ) else 0)+0:=by
 have hL:=f4Ldeep0k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFdeep2 s dv info lev)
 linarith only[hL]
theorem f4Ldeep0k3 (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:bpHdeep3 H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ) :
 0<=2392831*H+1607169*a+10790*i+42687*m-190682*x0+3223410*xC-305855*y+4082680*ρ-3999994*τ-39369:=by
 obtain ⟨⟨f6,f6_1⟩,f9,f10,_,f13,f14,f15,f16,⟨f19,f19_1⟩,⟨f22,f22_1⟩,⟨f25,f25_1⟩,_,_,_,⟨g1,_⟩,⟨_,g6_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-2392831*H-1607169*a-10790*i-42687*m+190682*x0-3223410*xC+305855*y-4082680*ρ+3999994*τ+39368:=by clear * - bad0;omega
 cases bpT x2 1<;>linarith
theorem f4Sdeep0k3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2<= j) :
 0<=204134*((8*a+20*ρ-8*τ))+2392831*(H)-25903*(a)-305855*(y)-2366922*(τ)+3223410*(ucQ76 2 τ)+10790*(i)+42687*(m)-190682*((a%2))-39369:=by
 have hL:=f4Ldeep0k3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFdeep3 s dv info lev)
 linarith only[hL]
theorem f4Ldeep0k4 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:bpHdeep4 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ) :
 0<=2392831*H+1607169*a+10790*i+42687*m-190682*x0+3223410*xC-305855*y+4082680*ρ-3999994*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,f18,⟨f19,f19_1⟩,f20,f24,f31,⟨f33,f33_1⟩,⟨f34,f34_1⟩,⟨f35,f35_1⟩,⟨f37,f37_1⟩,f44,f45,f97,_,⟨_,f113_1⟩,⟨_,f114_1⟩,⟨gdv,_⟩,⟨gC,_⟩,⟨g1,g1_1⟩,⟨g2,g2_1⟩,⟨g4,g4_1⟩,⟨g8,g8_1⟩,⟨g9,_⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-2392831*H-1607169*a-10790*i-42687*m+190682*x0-3223410*xC+305855*y-4082680*ρ+3999994*τ-1:=by clear * - bad0;omega
 rcases f31 with f31|f31|f31<;>[(rcases f44 with f44|f44|f44|f44|f44|f44|f44|f44<;>[linarith;linarith;(cases bpT x6 0<;>[linarith;(rcases f20 with f20|f20<;>[linarith;(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[linarith;(cases bpT x7 0<;>[linarith;(cases bpT x0 1<;>[(cases bpT a 1<;>linarith);linarith])]);(cases bpT x7 0<;>[linarith;(cases bpT a 1<;>linarith)]);linarith])])]);linarith;linarith;linarith;(rcases f20 with f20|f20<;>[linarith;(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45<;>[linarith;linarith;(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[linarith;(cases bpT x6 0<;>[linarith;(cases bpT x7 0<;>[linarith;(cases bpT x0 1<;>[(cases bpT a 1<;>linarith);linarith])])]);(cases bpT x6 0<;>[linarith;(cases bpT x7 0<;>[linarith;(cases bpT a 1<;>linarith)])]);linarith]);linarith;linarith;linarith;(cases bpT x7 0<;>[linarith;(cases bpT a 3<;>[(cases bpT x1 1<;>[(cases bpT t 1<;>[linarith;(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[linarith;(cases bpT x4 0<;>linarith);linarith;linarith])]);(cases bpT x4 0<;>[linarith;(cases bpT x2 1<;>linarith)])]);(cases bpT t 2<;>[linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[linarith;(cases bpT x1 2<;>[linarith;(cases bpT x2 2<;>linarith)]);linarith;(cases bpT x1 3<;>linarith);(cases bpT x4 0<;>[(cases bpT xC 1<;>linarith);linarith]);(cases bpT t 3<;>[linarith;(cases bpT x1 3<;>linarith)]);linarith;linarith;linarith;linarith])])])]);(cases bpT x6 0<;>[linarith;(cases bpT a 3<;>[(cases bpT x1 1<;>[(cases bpT t 1<;>[linarith;(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[linarith;(cases bpT x4 0<;>linarith);linarith;linarith])]);(cases bpT x4 0<;>[linarith;(cases bpT x2 1<;>linarith)])]);(cases bpT t 2<;>[linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[linarith;(cases bpT x1 2<;>[linarith;(cases bpT x2 2<;>linarith)]);linarith;(cases bpT x1 3<;>linarith);(cases bpT x4 0<;>[(cases bpT xC 1<;>linarith);linarith]);(cases bpT t 3<;>[linarith;(cases bpT x1 3<;>linarith)]);linarith;linarith;linarith;linarith])])])])])]);(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45<;>[linarith;linarith;(cases bpT x7 0<;>[linarith;(rcases f20 with f20|f20<;>[linarith;(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[linarith;(cases bpT x0 1<;>[(cases bpT a 1<;>linarith);linarith]);(cases bpT a 1<;>linarith);linarith])])]);linarith;linarith;linarith;(rcases f20 with f20|f20<;>[linarith;(cases bpT x7 0<;>[linarith;(cases bpT a 3<;>[(cases bpT x1 1<;>[(cases bpT t 1<;>[linarith;(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[linarith;(cases bpT x4 0<;>linarith);linarith;linarith])]);(cases bpT x4 0<;>[linarith;(cases bpT x2 1<;>linarith)])]);(cases bpT t 2<;>[linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[linarith;(cases bpT x1 2<;>[linarith;(cases bpT x2 2<;>linarith)]);linarith;(cases bpT x1 3<;>linarith);(cases bpT x4 0<;>[(cases bpT xC 1<;>linarith);linarith]);(cases bpT t 3<;>[linarith;(cases bpT x1 3<;>linarith)]);linarith;linarith;linarith;linarith])])])])]);(cases bpT x3 1<;>[(cases bpT x4 (-1)<;>[(cases bpT xC 1<;>[linarith;(cases bpT x2 2<;>[linarith;(rcases f17 with f17|f17|f17<;>linarith)])]);(rcases f20 with f20|f20<;>[linarith;(cases bpT a 2<;>[(cases bpT t 1<;>[(cases bpT x7 0<;>linarith);(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[linarith;(cases bpT x5 1<;>linarith);(cases bpT x1 1<;>linarith);linarith])]);(cases bpT x1 1<;>[linarith;(cases bpT x5 1<;>[linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[linarith;(cases bpT x1 2<;>[linarith;(cases bpT x2 2<;>linarith)]);linarith;(cases bpT x1 3<;>linarith);(cases bpT x3 0<;>[linarith;(cases bpT x4 0<;>[(cases bpT xC 1<;>linarith);linarith])]);(cases bpT t 3<;>[linarith;(cases bpT x1 3<;>linarith)]);linarith;linarith;linarith;linarith])])])])])]);(cases bpT x2 3<;>[(rcases f20 with f20|f20<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bpT x2 2<;>linarith);linarith;linarith])]);(cases bpT x7 (-2)<;>[(rcases f18 with f18|f18|f18<;>linarith);(rcases f20 with f20|f20<;>[linarith;(cases bpT t 1<;>linarith)])])])])])]);(rcases f20 with f20|f20<;>[(cases bpT x7 1<;>[(cases bpT ρ 0<;>[linarith;(cases bpT x4 1<;>linarith)]);(cases bpT x3 0<;>[(cases bpT x4 2<;>[linarith;(cases bpT x5 2<;>linarith)]);linarith])]);(cases bpT t 1<;>linarith)]);(rcases f20 with f20|f20<;>[(cases bpT x5 1<;>linarith);linarith])]
theorem f4Sdeep0k4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2<= j) :
 0<=204134*((8*a+20*ρ-8*τ))+2392831*(H)-25903*(a)-305855*(y)-2366922*(τ)+3223410*(ucQ76 2 τ)+10790*(i)+42687*(m)-190682*((a%2))+0:=by
 have hL:=f4Ldeep0k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFdeep4 s dv info lev)
 linarith only[hL]
theorem f4Cdeep0 {j:ℕ} (lev:2<=j) :
 uAC676 ⟨204134,2392831,-25903,-305855,-2366922,3223410,0⟩ f4Rdeep0 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 .have v:=f4Sdeep0k0 s div info lev
  norm_num [f4Rdeep0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=f4Sdeep0k1 s div info lev
  norm_num [f4Rdeep0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=f4Sdeep0k2 s div info lev
  by_cases ap : (1:ℤ)<= a <;> norm_num [f4Rdeep0,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 .have v:=f4Sdeep0k3 s div info lev
  norm_num [f4Rdeep0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=f4Sdeep0k4 s div info lev
  norm_num [f4Rdeep0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem f4Edeep0 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U<=W+n0+n1)
 (paid:f4Rdeep0.total
  ((⟨204134,2392831,-25903,-305855,-2366922,3223410,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 f4Rdeep0
   3999991 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[f4Rdeep0,Rate.total, Mix.eval] at paid ⊢
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
