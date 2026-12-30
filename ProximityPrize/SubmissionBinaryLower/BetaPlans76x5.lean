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
 ⟨1887,3044,1157,700,79,6080,18256,19787301423,159309999,990554576,990682424,5939915999411919616,
  ⟨true,176,415887625,3045,1000,427085,5995459821,6409250294,0,0⟩,⟨true,176,415887625,3045,1000,427085,5995459821,9821856994,0,0⟩,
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
private theorem _aw : cfg.checkAW 9567198300 3044 9561955425 3043 10425724567 (-2314) (-914) 158 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-4808483825148987760822) 18320569178314192 28472651087061952 13567883714163688 (-15964111686573126) (-1327116833550586) 311263402009548 977546614294836 (-4589174785813400) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-4809830644350515827192) 18320568493986242 28473065970496478 13568299154334920 (-15963219727220368) (-1326700837007468) 311154073040548 977546614294836 (-4589348634114336) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-4810342488658903026718) 18320394645685306 28473462635950702 13568695819789144 (-15963063049508544) (-1326304171553244) 311126988709620 977546614294836 (-4589000766092648) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-9616967645443713546834) 36641138338133034 56945302145379694 27135767414630104 (-31928223357029826) (-2654233665761366) 622526803704834 1955093227602804 (-9178349566993832) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-9619661283846769679574) 36641136969477134 56946131912248746 27136598294972568 (-31926439438324310) (-2653401672675130) 622308145766834 1955093227602804 (-9178697263595704) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-9620684972463544078626) 36640789272875262 56946925243157194 27137391625881016 (-31926126082900662) (-2652608341766682) 622253977104978 1955093227602804 (-9178001527552328) = true := by decide +kernel
theorem paid_oneBoost76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+285024999999)
  (hGeo:16*n₃+E+2097176<=8*t+12*n₀+7*n₁)
  (hGlo:2*n₃+265680<=t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁<=2*n₃+285680)
  (hn0:0<=n₀)
  (hn1:0<=n₁)
  (hf:0<=f)
  (hr:0<=r₄)
  (hEhi:E<=0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1051574441599)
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
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+285024999999)
  (hGeo:16*n₃+E+2097176<=8*t+12*n₀+7*n₁)
  (hGlo:2*n₃+265680<=t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁<=2*n₃+285680)
  (hn0:0<=n₀)
  (hn1:0<=n₁)
  (hn3:0<=n₃)
  (hEhi:E<=0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1051574441599)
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
  (hG:t+4*n₀+2*n₁<=2*n₃+285680)
  (hn0:0<=n₀)
  (hn3:0<=n₃)
  (hf:0<=f)
  (hr:0<=r₄)
  (hEhi:E<=0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1051574441599)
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
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1051574441599)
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
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5671510)
  (height:mixed q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=289413)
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
private theorem ufcStep0: affineMoments 1048575 2872 5352 2873 = ![4128501,7904703248,0,8288670255919976,17855867898815608298,0,0,0]:=
 uel' (by decide +kernel)
private theorem ufcStep1: affineMoments 1048575 2872 5352 5353 = ![11252301,37201331368,0,39008371858852816,148019184061424689658,0,0,0]:=
 udB_m ufcStep0 (by decide +kernel)
theorem ufc: affineMoments 1048575 2872 5352 8225 = ![15376493,63224296480,3950289528,66295394604714788,322177441281298693712,28118111484020729910,26815554435736,5673604881880]:=
 udB_t ufcStep1 (by decide +kernel)
private theorem ufaStep0: affineMoments 1048575 2871 5348 2872 = ![4125628,7896451992,0,8280018199285404,17831019192161117514,0,0,0]:=
 uel' (by decide +kernel)
private theorem ufaStep1: affineMoments 1048575 2871 5348 5348 = ![11235462,37114315434,0,38917129153590996,147542948251240205664,0,0,0]:=
 udB_m ufaStep0 (by decide +kernel)
private theorem ufaStep2: affineMoments 1048575 2871 5348 5349 = ![11238333,37129669542,0,38933229083267211,147629050675148603484,0,0,0]:=
 udB_s ufaStep1 (by decide +kernel)
private theorem ufaStep3: affineMoments 1048575 2871 5348 8219 = ![15359653,63116651367,3946162465,66182520662210106,321428372510017418184,28070110470682212240,26769777047195,5665700184375]:=
 udB_t ufaStep2 (by decide +kernel)
theorem ufa: affineMoments 1048575 2871 5348 8220 = ![15359654,63116659586,3946165336,66182529280445160,321428443343291327010,28070135213635052274,26769800643944,5665708427016]:=
 udB_s ufaStep3 (by decide +kernel)
private abbrev cfg : BP76Core.Cfg :=
 ⟨1653,2872,1200,835,91,5352,16840,18328206721,194869999,811786737,811907361,5939915999411919616,
  ⟨true,712,11065998433,106,167,427918,7315382446,18379283727,0,0⟩,⟨true,712,11065998433,106,167,427918,7315382446,33101959765,0,0⟩,
  15376493,63224296480,3950289528,66295394604714788,322177441281298693712,28118111484020729910,26815554435736,5673604881880,15359654,63116659586,3946165336,66182529280445160,321428443343291327010,28070135213635052274,26769800643944,5665708427016,4461600,66553460600,4666670372,10858966249131,4672778642,10875861795813,4678891436,10892775047169,4680258467,10898206717009,15538440372,47202458282631,15567030267,47315326921509,11462561832,32311796041434,11428763500,32190684624945,5255744560,12513528366860,5241170207,12470269666218,5247694256,12488820523284⟩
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
private theorem _aw : cfg.checkAW 8623480800 2872 8618237925 2871 9915002759 (-2400) (-730) 182 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-3251993655574564697942) 12468700224010796 18634793601319748 8710257286298456 (-11191333742608010) (-1206934017772000) 248329864216798 875537974108616 (-3347938347600584) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-3253210570986105092092) 12468699655703598 18635181485590612 8710645622916076 (-11190496275849222) (-1206545229142400) 248219382879468 875537974108616 (-3348084355718016) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-3253713931875822568736) 12468553647586166 18635547713840212 8711011851165676 (-11190384881423302) (-1206179000892800) 248191610570540 875537974108616 (-3347792186888048) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-6503987307143234163358) 24937400432661938 37269587179684168 17420514561867172 (-22382667471429876) (-2413868034057200) 496659728127654 1751075947138700 (-6695876691076976) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-6506421137966314951658) 24937399296047542 37270362948225896 17421291235102412 (-22380992537912300) (-2413090456798000) 496438765452994 1751075947138700 (-6696168707311840) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-6507427859745749904946) 24937107279812678 37271095404725096 17422023691601612 (-22380769749060460) (-2412358000298800) 496383220835138 1751075947138700 (-6695584369651904) = true := by decide +kernel
theorem paid_oneBoost76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+285024999999)
  (hGlo:2*n₃+285680<=t+4*n₀+2*n₁)
  (hn0:0<=n₀)
  (hn1:0<=n₁)
  (hf:0<=f)
  (hr:0<=r₄)
  (hEhi:E<=0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1051574441599)
  (hTrade:3936928*n₃+271000*E+979588*tau+1053202355840<=4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄<=n₁)
  (hBXone0:393693*n₃+728414*E+850122*tau+1101014800000<=4000000*t+11839362*n₀+5727531*n₁+107903*f+426875*r₄)
  (hBXone1:393693*n₃+38338*E+1250057*tau+1101013489280<=4000000*t+11839362*n₀+5727531*n₁+107903*f+426875*r₄)
  (hBXone2:1378916761600<=4000000*t+6739800*n₀+4109700*n₁):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,hBXone0,hBXone1,hBXone2])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,hBXone0,hBXone1,hBXone2])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,hBXone0,hBXone1,hBXone2]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,hBXone0,hBXone1,hBXone2]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,hBXone0,hBXone1,hBXone2]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,hBXone0,hBXone1,hBXone2]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,hBXone0,hBXone1,hBXone2]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hNo,hGlo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade,hFourthCount,hBXone0,hBXone1,hBXone2]
theorem paid_j0Boost76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+285024999999)
  (hGlo:2*n₃+285680<=t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁<=2*n₃+300680)
  (hn0:0<=n₀)
  (hn1:0<=n₁)
  (hn3:0<=n₃)
  (hf:0<=f)
  (hr:0<=r₄)
  (hEhi:E<=0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1051574441599)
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
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+285024999999)
  (hGeo:16*n₃+E+2097176<=8*t+12*n₀+7*n₁)
  (hG:t+4*n₀+2*n₁<=2*n₃+300680)
  (hn0:0<=n₀)
  (hn3:0<=n₃)
  (hf:0<=f)
  (hr:0<=r₄)
  (hEhi:E<=0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1051574441599)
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
  (hGlo:2*n₃+285680<=t+4*n₀+2*n₁)
  (hn0:0<=n₀)
  (hn3:0<=n₃)
  (hE:0<=E)
  (hf:0<=f)
  (hr:0<=r₄)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1051574441599)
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
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5671510)
  (height:mixed q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=289413)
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
 ⟨1766,2808,1042,566,74,5646,16878,18312632579,240566399,656610331,656728267,5939915999411919616,
  ⟨true,253,257697005,4548,1000,427085,9044150717,9299750570,0,0⟩,⟨true,253,257697005,4548,1000,427085,9044150717,14078509285,0,0⟩,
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
private theorem _aw : cfg.checkAW 8864653050 2808 8859410175 2807 9586027887 (-2084) (-952) 148 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-2734262011451914239190) 10402428605976381 16397967903311126 7839190335070570 (-9066348460953802) (-713581912169690) 176548754642026 560135889139904 (-2588615633347848) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-2735291807139251615000) 10402428019795630 16398285075382602 7839507989431348 (-9065695200549972) (-713263775858012) 176460817304870 560135889139904 (-2588752094752512) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-2735683290615593496092) 10402291558390966 16398589068429258 7839811982478004 (-9065556332325204) (-712959782811356) 176439228547238 560135889139904 (-2588479026073200) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-5468524018739706265326) 20804857196110039 32795935781648512 15678380658202246 (-18132696908099694) (-1427163823252574) 353097509015136 1120271777426736 (-5177231262753264) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-5470583610114381016946) 20804856023748537 32796570125791464 15679015966923802 (-18131390387292034) (-1426527550629218) 352921634340824 1120271777426736 (-5177504185562592) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-5471366577067064779130) 20804583100939209 32797178111884776 15679623953017114 (-18131112650842498) (-1425919564535906) 352878456825560 1120271777426736 (-5176958048203968) = true := by decide +kernel
theorem paid_oneBoost76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+285024999999)
  (hGlo:2*n₃+300680<=t+4*n₀+2*n₁)
  (hn0:0<=n₀)
  (hn3:0<=n₃)
  (hE:0<=E)
  (hf:0<=f)
  (hr:0<=r₄)
  (hXo:5260150*262144+10000000<=4000000*t+6739800*n₀+4109700*n₁)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1051574441599)
  (hTrade:3936928*n₃+271000*E+979588*tau+1053202355840<=4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hBXone0:393693*n₃+728414*E+850122*tau+1101014800000<=4000000*t+11839362*n₀+5727531*n₁+107903*f+426875*r₄)
  (hBXone1:393693*n₃+38338*E+1250057*tau+1101013489280<=4000000*t+11839362*n₀+5727531*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hXo,hNoDirect,hTrade,hBXone0,hBXone1])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hXo,hNoDirect,hTrade,hBXone0,hBXone1])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hXo,hNoDirect,hTrade,hBXone0,hBXone1]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hXo,hNoDirect,hTrade,hBXone0,hBXone1]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hXo,hNoDirect,hTrade,hBXone0,hBXone1]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hXo,hNoDirect,hTrade,hBXone0,hBXone1]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hXo,hNoDirect,hTrade,hBXone0,hBXone1]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hXo,hNoDirect,hTrade,hBXone0,hBXone1]
theorem paid_j0Boost76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄<=f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+285024999999)
  (hGlo:2*n₃+300680<=t+4*n₀+2*n₁)
  (hn0:0<=n₀)
  (hn3:0<=n₃)
  (hE:0<=E)
  (hf:0<=f)
  (hEhi:E<=0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1051574441599)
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
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+285024999999)
  (hGlo:2*n₃+300680<=t+4*n₀+2*n₁)
  (hn0:0<=n₀)
  (hn3:0<=n₃)
  (hf:0<=f)
  (hr:0<=r₄)
  (hEhi:E<=0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1051574441599)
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
  (hGlo:2*n₃+300680<=t+4*n₀+2*n₁)
  (hn0:0<=n₀)
  (hn3:0<=n₃)
  (hE:0<=E)
  (hf:0<=f)
  (hr:0<=r₄)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1051574441599)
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
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5671510)
  (height:mixed q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=289413)
  (smallOnes:count f.k 1<=262535) (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(2808:ℤ)*G_val f.WF f.k (Az z)+2*(74:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)<=240566399+1)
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
 ⟨2135,2948,1241,483,27,6783,18575,20029374513,247998399,636956825,637080641,5939915999411919616,
  ⟨true,260,276207707,4641,1000,427085,9323001917,9597112472,0,0⟩,⟨true,260,276207707,4641,1000,427085,9323001917,14533810765,0,0⟩,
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
private theorem _aw : cfg.checkAW 10203683325 2948 10198440450 2947 11510469463 (-2482) (-1516) 54 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-3386399852076123721634) 12728879781266760 21411961371614770 10491996918311480 (-11188219324599900) (-421493553374784) 82676655503172 204654228193800 (-2767767871045386) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-3387655175393050861596) 12728879041856910 21412366000168516 10492402181195076 (-11187449690253614) (-421087656537406) 82640856871638 204654228193800 (-2767925781843112) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-3388196525024888023370) 12728721131059184 21412765051224084 10492801232250644 (-11187205950769230) (-420688605481838) 82632174858342 204654228193800 (-2767609799469636) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-6772799698835844494198) 25457759542549470 42823922709613386 20983993820150856 (-22376438631634542) (-842987106087786) 165353310876528 409308456066300 (-5535535737745420) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-6775310345469698774122) 25457758063729770 42824731966720878 20984804345918048 (-22374899362941970) (-842175312413030) 165281713613460 409308456066300 (-5535851559340872) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-6776393044733373097670) 25457442242134318 42825530068832014 20985602448029184 (-22374411883973202) (-841377210301894) 165264349586868 409308456066300 (-5535219594593920) = true := by decide +kernel
theorem paid_oneBoost76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+285024999999)
  (hGlo:2*n₃+285680<=t+4*n₀+2*n₁)
  (hn0:0<=n₀)
  (hn1:0<=n₁)
  (hf:0<=f)
  (hr:0<=r₄)
  (hElo:0+45000<=E)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1051574441599)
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
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+285024999999)
  (hSites:2*E<=t+tau)
  (hGlo:2*n₃+285680<=t+4*n₀+2*n₁)
  (hn0:0<=n₀)
  (hn1:0<=n₁)
  (hn3:0<=n₃)
  (hr:0<=r₄)
  (hElo:0+45000<=E)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1051574441599)
  (hInvoice:3936928*n₃+283376*E+1003588*tau+1049008051840<=4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hTrade:3936928*n₃+280376*E+989188*tau+1050266343040<=4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄<=n₁)
  (hBXzero0:393693*n₃+38338*E+100359*tau+1101014537856<=4000000*t+5516103*n₀+2257692*n₁+107903*f+426875*r₄)
  (hBXzero1:393693*n₃+38338*E+100359*tau+1101015062144<=4000000*t+5189310*n₀+5727531*n₁+107903*f+426875*r₄)
  (hBXzero2:7480163*n₃+38338*E+100359*tau+1101014013568<=4000000*t+5419336*n₀+3014291*n₁+107903*f+426875*r₄)
  (hBPzero0:393693*n₃+586210*E+1659760*tau+1101014013568<=4000000*t+11839362*n₀+4862060*n₁+107903*f+426875*r₄)
  (hBPzero1:393693*n₃+38338*E+763068*tau+1101014013568<=4000000*t+6350769*n₀+2779489*n₁+5679*f+22467*r₄)
  (hBPzero2:393693*n₃+38338*E+1689698*tau+1101014800000<=4000000*t+7440737*n₀+5727531*n₁+107903*f+426875*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hSites,hGlo,hn0,hn1,hn3,hr,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,hBXzero0,hBXzero1,hBXzero2,hBPzero0,hBPzero1,hBPzero2])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hSites,hGlo,hn0,hn1,hn3,hr,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,hBXzero0,hBXzero1,hBXzero2,hBPzero0,hBPzero1,hBPzero2])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hNo,hSites,hGlo,hn0,hn1,hn3,hr,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,hBXzero0,hBXzero1,hBXzero2,hBPzero0,hBPzero1,hBPzero2]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hNo,hSites,hGlo,hn0,hn1,hn3,hr,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,hBXzero0,hBXzero1,hBXzero2,hBPzero0,hBPzero1,hBPzero2]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hNo,hSites,hGlo,hn0,hn1,hn3,hr,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,hBXzero0,hBXzero1,hBXzero2,hBPzero0,hBPzero1,hBPzero2]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hNo,hSites,hGlo,hn0,hn1,hn3,hr,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,hBXzero0,hBXzero1,hBXzero2,hBPzero0,hBPzero1,hBPzero2]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hNo,hSites,hGlo,hn0,hn1,hn3,hr,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,hBXzero0,hBXzero1,hBXzero2,hBPzero0,hBPzero1,hBPzero2]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hNo,hSites,hGlo,hn0,hn1,hn3,hr,hElo,hNoDirect,hInvoice,hTrade,hFourthCount,hBXzero0,hBXzero1,hBXzero2,hBPzero0,hBPzero1,hBPzero2]
theorem paid_j1All76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁<=1125920*n₃+108072*tau+285024999999)
  (hGlo:2*n₃+285680<=t+4*n₀+2*n₁)
  (hn0:0<=n₀)
  (hn1:0<=n₁)
  (hn3:0<=n₃)
  (hf:0<=f)
  (hr:0<=r₄)
  (hElo:0+45000<=E)
  (hLegacy:3936928*n₃+283376*E+1003588*tau+1047959475840<=4000000*t+6291243*n₀+3002490*n₁+56791*f+224671*r₄)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1051574441599)
  (hTrade:3936928*n₃+344000*E+913588*tau+1049008051840<=4000250*t+6291493*n₀+2984740*n₁+76791*f+244671*r₄)
  (hThird:3936928*n₃+271000*E+979588*tau+1051105203840<=4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄<=n₁)
  (hBXj10:393693*n₃+38338*E+611756*tau+1101013751424<=4000000*t+11839362*n₀+1850984*n₁+107903*f+426875*r₄)
  (hBXj11:7480163*n₃+38338*E+100359*tau+1101014275712<=4000000*t+5530656*n₀+1514610*n₁+107903*f+426875*r₄)
  (hBPj10:393693*n₃+728414*E+1782685*tau+1101015586432<=4000000*t+7271588*n₀+4827139*n₁+5679*f+22467*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 .exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn1,hn3,hf,hr,hElo,hLegacy,hNoDirect,hTrade,hThird,hFourthCount,hBXj10,hBXj11,hBPj10])
 .exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn1,hn3,hf,hr,hElo,hLegacy,hNoDirect,hTrade,hThird,hFourthCount,hBXj10,hBXj11,hBPj10])
 rcases hq with rfl | rfl
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hNo,hGlo,hn0,hn1,hn3,hf,hr,hElo,hLegacy,hNoDirect,hTrade,hThird,hFourthCount,hBXj10,hBXj11,hBPj10]
  .rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hNo,hGlo,hn0,hn1,hn3,hf,hr,hElo,hLegacy,hNoDirect,hTrade,hThird,hFourthCount,hBXj10,hBXj11,hBPj10]
  .rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hNo,hGlo,hn0,hn1,hn3,hf,hr,hElo,hLegacy,hNoDirect,hTrade,hThird,hFourthCount,hBXj10,hBXj11,hBPj10]
 .refine ⟨?_,?_,?_⟩
  .rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hNo,hGlo,hn0,hn1,hn3,hf,hr,hElo,hLegacy,hNoDirect,hTrade,hThird,hFourthCount,hBXj10,hBXj11,hBPj10]
  .rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hNo,hGlo,hn0,hn1,hn3,hf,hr,hElo,hLegacy,hNoDirect,hTrade,hThird,hFourthCount,hBXj10,hBXj11,hBPj10]
  .rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hNo,hGlo,hn0,hn1,hn3,hf,hr,hElo,hLegacy,hNoDirect,hTrade,hThird,hFourthCount,hBXj10,hBXj11,hBPj10]
theorem paid_deepY76 (q:ℕ) (hq:q=1\/q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hGlo:2*n₃+285680<=t+4*n₀+2*n₁)
  (hn0:0<=n₀)
  (hn3:0<=n₃)
  (hf:0<=f)
  (hr:0<=r₄)
  (hElo:0+45000<=E)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄<=3936928*n₃+283376*E+1003588*tau+1051574441599)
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
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5671510)
  (height:mixed q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=289413)
  (smallOnes:count f.k 1<=262535) (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(2948:ℤ)*G_val f.WF f.k (Az z)+2*(27:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)<=247998399+1)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_credit cert hq f wfLo wfHi height den red cap ev smallOnes S P Az native credit surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlynewdirectrefund376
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
