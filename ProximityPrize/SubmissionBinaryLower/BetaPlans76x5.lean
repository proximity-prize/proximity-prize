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
 ⟨1887,3044,1157,700,79,6080,18256,19772261543,159309999,948197848,948325696,5939900000000000000,
  ⟨true,610,10815568520,117,194,428051,6263022390,17076493758,0,0⟩,⟨true,610,10815568520,117,194,428051,6263022390,31022562609,0,0⟩,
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
private theorem _aw : cfg.checkAW 9567198300 3044 9561955425 3043 10426328407 (-2314) (-914) 158 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-4592421114454506986822) 17537166669099392 27255140402517072 12987712089717672 (-15281472614158998) (-1270367035235818) 297952291954812 935746114846932 (-4392937420404696) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-4593767520431445725192) 17537165984771442 27255555285951598 12988127529888904 (-15280580654806240) (-1269951038692700) 297842962985812 935746114846932 (-4393111268705632) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-4594279468249974618158) 17536992136470506 27255951951405822 12988524195343128 (-15280423977094416) (-1269554373238476) 297815878654884 935746114846932 (-4392763400683944) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-9184842224065775098034) 35074333319703434 54510280776289934 25975424165738072 (-30562945212201570) (-2540734069131830) 595904583595362 1871492228706996 (-8785874836176424) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-9187535036019652574774) 35074331951047534 54511110543158986 25976255046080536 (-30561161293496054) (-2539902076045594) 595685925657362 1871492228706996 (-8786222532778296) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-9188558931656710360706) 35073984254445662 54511903874067434 25977048376988984 (-30560847938072406) (-2539108745137146) 595631756995506 1871492228706996 (-8785526796734920) = true := by decide +kernel
theorem paid_oneBoost76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284084999999)
  (hGeo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁)
  (hGlo:2*n₃+266160≤t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁≤2*n₃+286160)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hf:0≤f)
  (hr:0≤r₄)
  (hEhi:E≤0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1049217767039)
  (hInvoice:3936928*n₃+279000*E+1003588*tau+1049008051840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hTrade:3936928*n₃+271000*E+979588*tau+1053202355840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄≤n₁):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGeo,hGlo,hn0,hn1,hNoDirect,hInvoice,hFourthCount])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGeo,hGlo,hn0,hn1,hNoDirect,hInvoice,hFourthCount])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hG,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade]
theorem paid_j0Boost76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284084999999)
  (hGeo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁)
  (hGlo:2*n₃+266160≤t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁≤2*n₃+286160)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hEhi:E≤0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1049217767039)
  (hInvoice:3936928*n₃+283376*E+1003588*tau+1049008051840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hTrade:3936928*n₃+280376*E+989188*tau+1050266343040≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄≤n₁):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGeo,hGlo,hn0,hn1,hNoDirect,hInvoice,hFourthCount])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGeo,hGlo,hn0,hn1,hNoDirect,hInvoice,hFourthCount])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hG,hn0,hn3,hEhi,hInvoice,hTrade,hFourthCount]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hG,hn0,hn3,hEhi,hInvoice,hTrade,hFourthCount]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hG,hn0,hn3,hEhi,hInvoice,hTrade,hFourthCount]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hG,hn0,hn3,hEhi,hInvoice,hTrade,hFourthCount]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hG,hn0,hn3,hEhi,hInvoice,hTrade,hFourthCount]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hG,hn0,hn3,hEhi,hInvoice,hTrade,hFourthCount]
theorem paid_j1All76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hGeo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁)
  (hG:t+4*n₀+2*n₁≤2*n₃+286160)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hr:0≤r₄)
  (hEhi:E≤0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1049217767039)
  (hThird:3936928*n₃+271000*E+979588*tau+1051105203840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourth:3856928*n₃+194000*E+1083588*tau+1049008051840≤4000250*t+6371493*n₀+3094740*n₁+56791*f+224671*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hGeo,hG,hn0,hf,hr,hEhi,hNoDirect,hFourth])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hGeo,hG,hn0,hf,hr,hEhi,hNoDirect,hFourth])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hG,hn0,hn3,hEhi,hNoDirect,hThird,hFourth]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hG,hn0,hn3,hEhi,hNoDirect,hThird,hFourth]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hG,hn0,hn3,hEhi,hNoDirect,hThird,hFourth]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hG,hn0,hn3,hEhi,hNoDirect,hThird,hFourth]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hG,hn0,hn3,hEhi,hNoDirect,hThird,hFourth]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hG,hn0,hn3,hEhi,hNoDirect,hThird,hFourth]
theorem paid_deepY76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hGeo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hr:0≤r₄)
  (hElo:0+8000≤E)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1049217767039)
  (hThird:3936928*n₃+383376*E+954588*tau+1048483763840≤4000125*t+6226368*n₀+2925615*n₁+76791*f+244671*r₄)
  (hFourth:3936928*n₃+158376*E+1173588*tau+1048483763840≤4000125*t+6226368*n₀+3144615*n₁+56791*f+224671*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hGeo,hn0,hf,hr,hElo,hNoDirect,hThird,hFourth])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hGeo,hn0,hf,hr,hElo,hNoDirect,hThird,hFourth])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hn0,hn3,hr,hElo,hNoDirect,hThird,hFourth]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hn0,hn3,hr,hElo,hNoDirect,hThird,hFourth]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hn0,hn3,hr,hElo,hNoDirect,hThird,hFourth]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hn0,hn3,hr,hElo,hNoDirect,hThird,hFourth]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hn0,hn3,hr,hElo,hNoDirect,hThird,hFourth]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hn0,hn3,hr,hElo,hNoDirect,hThird,hFourth]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5667430)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤282504)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(3044:ℤ)*G_val f.WF f.k (Az z)+2*(79:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)≤159309999+1)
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
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2872 5751 5751 = ![12395556,43548111600,0,45663445299193800,184980649154053808670,0,0,0]:=by
 apply udB 1048575 2872 5751 2873 1439 0 2872 0 2873 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcStep2:
  affineMoments 1048575 2872 5751 5752 = ![12398428,43564628472,0,45680764474128444,185080251729102946314,0,0,0]:=by
 rw[show (5752:ℕ)=5751+1 by decide,momentsNext,ufcStep1]
 decide +kernel
private theorem ufcStep3:
  affineMoments 1048575 2872 5751 8624 = ![16522620,71233144756,3950288092,74693271040170316,381702003250701914888,29770826260292162702,28391707573344,5673600756252]:=by
 apply udB 1048575 2872 5751 5752 1436 1 2872 2 2870 2 (-2) (by decide) _ _ ufcStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 2872 5751 8624 = ![16522620,71233144756,3950288092,74693271040170316,381702003250701914888,29770826260292162702,28391707573344,5673600756252]:=
 ufcStep3
private theorem ufaStep0:
  affineMoments 1048575 2871 5747 2872 = ![4125628,7896451992,0,8280018199285404,17831019192161117514,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2871 5747 5748 = ![12384062,43486174034,0,45598499136557796,184623907289679119064,0,0,0]:=by
 apply udB 1048575 2871 5747 2872 1438 0 2871 0 2872 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep2:
  affineMoments 1048575 2871 5747 8618 = ![16505382,71117563974,3946163900,74572075954686816,380856177777081669234,29721124513615072230,28344308237560,5665704304260]:=by
 apply udB 1048575 2871 5747 5748 1435 1 2870 2 2870 2 (-2) (by decide) _ _ ufaStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep3:
  affineMoments 1048575 2871 5747 8619 = ![16505382,71117563974,3946163900,74572075954686816,380856177777081669234,29721124513615072230,28344308237560,5665704304260]:=by
 rw[show (8619:ℕ)=8618+1 by decide,momentsNext,ufaStep2]
 decide +kernel
theorem ufa:
  affineMoments 1048575 2871 5747 8619 = ![16505382,71117563974,3946163900,74572075954686816,380856177777081669234,29721124513615072230,28344308237560,5665704304260]:=
 ufaStep3
private abbrev cfg : BP76Core.Cfg :=
 ⟨1789,2872,1082,857,91,5751,17239,18719010343,194869999,775642367,775762991,5939900000000000000,
  ⟨true,745,10696523776,112,161,428084,7656182314,18350608938,0,0⟩,⟨true,745,10696523776,112,161,428084,7656182314,32874210998,0,0⟩,
  16522620,71233144756,3950288092,74693271040170316,381702003250701914888,29770826260292162702,28391707573344,5673600756252,
  16505382,71117563974,3946163900,74572075954686816,380856177777081669234,29721124513615072230,28344308237560,5665704304260,
  4287966,65214664847,
  5539335452,13323718244733,5546068166,13343121092379,5552805540,13362543127575,5554406695,13369050221495,15759933420,48048097014225,15788781228,48162443057718,13148771328,38314863612018,13111989956,38177925973059,6187311240,15219010732530,6171216611,15169307992644,6178377480,15190502763150⟩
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
private theorem _aw : cfg.checkAW 9041862225 2872 9036619350 2871 9822298887 (-2164) (-450) 182 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-3354081760430264038062) 12802202379133692 19985311679228296 9533765143749164 (-11672016685883130) (-910552443281908) 255198359952172 836555114443776 (-3198870380450372) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-3355202593390715366700) 12802201768434558 19985656766603488 9534110729690032 (-11671184239839046) (-910206359120204) 255083385629436 836555114443776 (-3199016388514672) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-3355627965222097197488) 12802055760370258 19985986982408544 9534440945495088 (-11671115572042246) (-909876143315148) 255055613320508 836555114443776 (-3198724219790968) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-6708163516536343035158) 25604404741762002 39970623332690386 19067530275206870 (-23344033356717964) (-1821104885389846) 510396719575288 1673110227809020 (-6397740756776552) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-6710405182457245692434) 25604403520363734 39971313507440770 19068221447088606 (-23342368464629796) (-1820412717066438) 510166770929816 1673110227809020 (-6398032772905152) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-6711255926120009354010) 25604111504235134 39971973939050882 19068881878698718 (-23342231129036196) (-1819752285456326) 510111226311960 1673110227809020 (-6397448435457744) = true := by decide +kernel
theorem paid_oneBoost76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284084999999)
  (hGlo:2*n₃+286160≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hf:0≤f)
  (hr:0≤r₄)
  (hEhi:E≤0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1049217767039)
  (hTrade:3936928*n₃+271000*E+979588*tau+1053202355840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄≤n₁):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn1,hEhi,hNoDirect,hTrade,hFourthCount])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn1,hEhi,hNoDirect,hTrade,hFourthCount])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hNo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hNo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hNo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hNo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hNo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hNo,hn0,hn1,hf,hr,hEhi,hNoDirect,hTrade]
theorem paid_j0Boost76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284084999999)
  (hGlo:2*n₃+286160≤t+4*n₀+2*n₁)
  (hG:t+4*n₀+2*n₁≤2*n₃+301160)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hr:0≤r₄)
  (hEhi:E≤0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1049217767039)
  (hInvoice:3936928*n₃+283376*E+1003588*tau+1049008051840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hTrade:3936928*n₃+280376*E+989188*tau+1050266343040≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄≤n₁):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn1,hEhi,hNoDirect,hInvoice,hFourthCount])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn1,hEhi,hNoDirect,hInvoice,hFourthCount])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hG,hn0,hn3,hf,hr,hEhi,hInvoice,hTrade]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hG,hn0,hn3,hf,hr,hEhi,hInvoice,hTrade]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hG,hn0,hn3,hf,hr,hEhi,hInvoice,hTrade]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hG,hn0,hn3,hf,hr,hEhi,hInvoice,hTrade]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hG,hn0,hn3,hf,hr,hEhi,hInvoice,hTrade]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hG,hn0,hn3,hf,hr,hEhi,hInvoice,hTrade]
theorem paid_j1All76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284084999999)
  (hGeo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁)
  (hG:t+4*n₀+2*n₁≤2*n₃+301160)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hr:0≤r₄)
  (hEhi:E≤0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1049217767039)
  (hThird:3936928*n₃+271000*E+979588*tau+1051105203840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourth:3856928*n₃+194000*E+1083588*tau+1049008051840≤4000250*t+6371493*n₀+3094740*n₁+56791*f+224671*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGeo,hn0,hf,hr,hEhi,hNoDirect,hFourth])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGeo,hn0,hf,hr,hEhi,hNoDirect,hFourth])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hG,hn0,hn3,hf,hr,hEhi,hThird,hFourth]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hG,hn0,hn3,hf,hr,hEhi,hThird,hFourth]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hG,hn0,hn3,hf,hr,hEhi,hThird,hFourth]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hG,hn0,hn3,hf,hr,hEhi,hThird,hFourth]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hG,hn0,hn3,hf,hr,hEhi,hThird,hFourth]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hG,hn0,hn3,hf,hr,hEhi,hThird,hFourth]
theorem paid_deepY76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hGeo:16*n₃+E+2097176≤8*t+12*n₀+7*n₁)
  (hGlo:2*n₃+286160≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hE:0≤E)
  (hf:0≤f)
  (hr:0≤r₄)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1049217767039)
  (hThird:3936928*n₃+383376*E+954588*tau+1048483763840≤4000125*t+6226368*n₀+2925615*n₁+76791*f+244671*r₄)
  (hFourth:3936928*n₃+158376*E+1173588*tau+1048483763840≤4000125*t+6226368*n₀+3144615*n₁+56791*f+224671*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hGeo,hn0,hE,hf,hr,hNoDirect,hThird,hFourth])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hGeo,hn0,hE,hf,hr,hNoDirect,hThird,hFourth])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hGlo,hn0,hn3,hE,hf,hr,hThird,hFourth]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hGlo,hn0,hn3,hE,hf,hr,hThird,hFourth]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hGlo,hn0,hn3,hE,hf,hr,hThird,hFourth]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hGlo,hn0,hn3,hE,hf,hr,hThird,hFourth]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hGlo,hn0,hn3,hE,hf,hr,hThird,hFourth]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hGlo,hn0,hn3,hE,hf,hr,hThird,hFourth]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5667430)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤282504)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(2872:ℤ)*G_val f.WF f.k (Az z)+2*(91:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)≤194869999+1)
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
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufcStep1:
  affineMoments 1048575 2808 5646 5647 = ![11917168,41083506132,0,43079122559680164,171293256447480871734,0,0,0]:=by
 apply udB 1048575 2808 5646 2809 1419 0 2808 0 2809 0 (0) (by decide) _ _ ufcStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcStep2:
  affineMoments 1048575 2808 5646 8455 = ![15859600,67034565708,3692088504,70290747474351192,352224645856249808100,27294555140536312278,26030148454440,5184616760856]:=by
 apply udB 1048575 2808 5646 5647 1404 1 2807 2 2807 2 (-2) (by decide) _ _ ufcStep1
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
  affineMoments 1048575 2808 5646 8455 = ![15859600,67034565708,3692088504,70290747474351192,352224645856249808100,27294555140536312278,26030148454440,5184616760856]:=
 ufcStep2
private theorem ufaStep0:
  affineMoments 1048575 2807 5642 2808 = ![3943836,7380231768,0,7738722836014716,16293880931228984538,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufaStep1:
  affineMoments 1048575 2807 5642 5642 = ![11900291,40992276624,0,42983461605999083,170769181326675365070,0,0,0]:=by
 apply udB 1048575 2807 5642 2808 1417 0 2807 0 2808 0 (0) (by decide) _ _ ufaStep0
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep2:
  affineMoments 1048575 2807 5642 5643 = ![11903098,41008113718,0,43000067982901912,170862874505161126288,0,0,0]:=by
 rw[show (5643:ℕ)=5642+1 by decide,momentsNext,ufaStep1]
 decide +kernel
private theorem ufaStep3:
  affineMoments 1048575 2807 5642 8449 = ![15842722,66923615591,3688143265,70174407987033175,351428482970585780480,27247982162116068346,25985732948161,5177228647031]:=by
 apply udB 1048575 2807 5642 5643 1403 1 2807 2 2805 2 (-2) (by decide) _ _ ufaStep2
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro k hk
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufaStep4:
  affineMoments 1048575 2807 5642 8450 = ![15842723,66923624040,3688146072,70174416846440543,351428557823718632712,27248007030472550322,25985756664504,5177236526280]:=by
 rw[show (8450:ℕ)=8449+1 by decide,momentsNext,ufaStep3]
 decide +kernel
theorem ufa:
  affineMoments 1048575 2807 5642 8450 = ![15842723,66923624040,3688146072,70174416846440543,351428557823718632712,27248007030472550322,25985756664504,5177236526280]:=
 ufaStep4
private abbrev cfg : BP76Core.Cfg :=
 ⟨1766,2808,1042,566,74,5646,16878,18299134063,234950399,643613613,643731549,5939900000000000000,
  ⟨true,898,11260899644,104,135,428110,9226427900,20485230392,0,0⟩,⟨true,898,11260899644,104,135,428110,9226427900,36358330313,0,0⟩,
  15859600,67034565708,3692088504,70290747474351192,352224645856249808100,27294555140536312278,26030148454440,5184616760856,
  15842723,66923624040,3688146072,70174416846440543,351428557823718632712,27248007030472550322,25985756664504,5177236526280,
  4042960,60207197119,
  5286136170,12482722271145,5292649020,12501166852965,5299166443,12519629960008,5300726704,12525847080006,14740761203,43947506053388,14768351208,44054452424970,9754916908,26298577274607,9724413440,26194416970190,5795909840,13944910804020,5780503567,13898368764514,5787357520,13918213880620⟩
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
private theorem _aw : cfg.checkAW 8864653050 2808 8859410175 2807 9586593007 (-2084) (-952) 148 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-2674003622955072106418) 10196525202793267 16073391247125806 7684023896520678 (-8886890948514422) (-699457001066982) 173053729224338 549048752922208 (-2537376956409672) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-2675033087379943477108) 10196524616612516 16073708419197282 7684341550881456 (-8886237688110592) (-699138864755304) 172965791887182 549048752922208 (-2537513417814336) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-2675424653290330716280) 10196388155207852 16074012412243938 7684645543928112 (-8886098819885824) (-698834871708648) 172944203129550 549048752922208 (-2537240349135024) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-5348007241755559530022) 20393050389743811 32146782469277872 15368047781102462 (-17773781883220934) (-1398914001047158) 346107458179760 1098097504991344 (-5074753908876912) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-5350066170605302271402) 20393049217382309 32147416813420824 15368683089824018 (-17772475362413274) (-1398277728423802) 345931583505448 1098097504991344 (-5075026831686240) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-5350849302426076749746) 20392776294572981 32148024799514136 15369291075917330 (-17772197625963738) (-1397669742330490) 345888405990184 1098097504991344 (-5074480694327616) = true := by decide +kernel
theorem paid_oneBoost76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284084999999)
  (hGlo:2*n₃+301160≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hE:0≤E)
  (hf:0≤f)
  (hr:0≤r₄)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1049217767039)
  (hTrade:3936928*n₃+271000*E+979588*tau+1053202355840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 exfalso
 linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade]
theorem paid_j0Boost76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284084999999)
  (hGlo:2*n₃+301160≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hE:0≤E)
  (hf:0≤f)
  (hEhi:E≤0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1049217767039)
  (hInvoice:3936928*n₃+283376*E+1003588*tau+1049008051840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hTrade:3936928*n₃+280376*E+989188*tau+1050266343040≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hGlo,hn0,hn3,hEhi,hNoDirect,hInvoice])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hGlo,hn0,hn3,hEhi,hNoDirect,hInvoice])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hNo,hn0,hn3,hE,hf,hInvoice,hTrade]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hNo,hn0,hn3,hE,hf,hInvoice,hTrade]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hGlo,hn0,hn3,hE,hf,hInvoice,hTrade]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hNo,hn0,hn3,hE,hf,hInvoice,hTrade]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hNo,hn0,hn3,hE,hf,hInvoice,hTrade]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hGlo,hn0,hn3,hE,hf,hInvoice,hTrade]
theorem paid_j1All76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284084999999)
  (hGlo:2*n₃+301160≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hr:0≤r₄)
  (hEhi:E≤0+45000)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1049217767039)
  (hThird:3936928*n₃+271000*E+979588*tau+1051105203840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourth:3856928*n₃+194000*E+1083588*tau+1049008051840≤4000250*t+6371493*n₀+3094740*n₁+56791*f+224671*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hf,hr,hEhi,hNoDirect,hFourth])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hf,hr,hEhi,hNoDirect,hFourth])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hNo,hn0,hn3,hf,hEhi,hThird,hFourth]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hNo,hn0,hn3,hf,hEhi,hThird,hFourth]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hNo,hn0,hn3,hf,hEhi,hThird,hFourth]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hNo,hn0,hn3,hf,hEhi,hThird,hFourth]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hNo,hn0,hn3,hf,hEhi,hThird,hFourth]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hNo,hn0,hn3,hf,hEhi,hThird,hFourth]
theorem paid_deepY76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hGlo:2*n₃+301160≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hE:0≤E)
  (hf:0≤f)
  (hr:0≤r₄)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1049217767039)
  (hThird:3936928*n₃+383376*E+954588*tau+1048483763840≤4000125*t+6226368*n₀+2925615*n₁+76791*f+244671*r₄)
  (hFourth:3936928*n₃+158376*E+1173588*tau+1048483763840≤4000125*t+6226368*n₀+3144615*n₁+56791*f+224671*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hGlo,hn0,hE,hf,hr,hNoDirect,hThird,hFourth])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hGlo,hn0,hE,hf,hr,hNoDirect,hThird,hFourth])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hGlo,hn0,hn3,hE,hNoDirect,hThird,hFourth]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hGlo,hn0,hn3,hE,hNoDirect,hThird,hFourth]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hGlo,hn0,hn3,hE,hNoDirect,hThird,hFourth]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hGlo,hn0,hn3,hE,hNoDirect,hThird,hFourth]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hGlo,hn0,hn3,hE,hNoDirect,hThird,hFourth]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hGlo,hn0,hn3,hE,hNoDirect,hThird,hFourth]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5667430)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤282504)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(2808:ℤ)*G_val f.WF f.k (Az z)+2*(74:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)≤234950399+1)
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
 ⟨2135,2948,1241,483,27,6783,18575,20015805175,242102399,624625534,624749350,5939900000000000000,
  ⟨true,926,10855996191,118,133,428112,9506669996,20360569035,0,0⟩,⟨true,926,10855996191,118,133,428112,9506669996,35968889824,0,0⟩,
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
private theorem _aw : cfg.checkAW 10203683325 2948 10198440450 2947 11511152663 (-2482) (-1516) 54 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-3312915421713745013864) 12482450645358210 20997430794339956 10288874610505216 (-10971617016711822) (-413332926954222) 81075856630716 200692184395500 (-2714184071035954) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-3314170239865862633826) 12482449905948360 20997835422893702 10289279873388812 (-10970847382365536) (-412927030116844) 81040057999182 200692184395500 (-2714341981833680) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-3314711699341245792400) 12482291995150634 20998234473949270 10289678924444380 (-10970603642881152) (-412527979061276) 81031375985886 200692184395500 (-2714025999460204) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-6625830838123776835458) 24964901270732370 41994861555063758 20577749204538328 (-21943234015858386) (-826665853246662) 162151713131616 401384368469700 (-5428368137726556) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-6628340474428012075382) 24964899791912670 41995670812171250 20578559730305520 (-21941694747165814) (-825854059571906) 162080115868548 401384368469700 (-5428683959322008) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-6629423393378778392530) 24964583970317218 41996468914282386 20579357832416656 (-21941207268197046) (-825055957460770) 162062751841956 401384368469700 (-5428051994575056) = true := by decide +kernel
theorem paid_oneBoost76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284084999999)
  (hGlo:2*n₃+286160≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hf:0≤f)
  (hr:0≤r₄)
  (hElo:0+45000≤E)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1049217767039)
  (hTrade:3936928*n₃+271000*E+979588*tau+1053202355840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄≤n₁):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn1,hf,hr,hNoDirect,hTrade])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn1,hf,hr,hNoDirect,hTrade])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hNo,hn0,hf,hr,hElo,hNoDirect,hTrade,hFourthCount]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hNo,hn0,hf,hr,hElo,hNoDirect,hTrade,hFourthCount]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hNo,hn0,hf,hr,hElo,hNoDirect,hTrade,hFourthCount]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hNo,hn0,hf,hr,hElo,hNoDirect,hTrade,hFourthCount]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hNo,hn0,hf,hr,hElo,hNoDirect,hTrade,hFourthCount]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hNo,hn0,hf,hr,hElo,hNoDirect,hTrade,hFourthCount]
theorem paid_j0Boost76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284084999999)
  (hSites:2*E≤t+tau)
  (hGlo:2*n₃+286160≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hr:0≤r₄)
  (hElo:0+45000≤E)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1049217767039)
  (hInvoice:3936928*n₃+283376*E+1003588*tau+1049008051840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hTrade:3936928*n₃+280376*E+989188*tau+1050266343040≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄≤n₁):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hSites,hGlo,hn0,hn1,hNoDirect,hInvoice,hFourthCount])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hSites,hGlo,hn0,hn1,hNoDirect,hInvoice,hFourthCount])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hr_le,hGlo,hn0,hn3,hr,hElo,hNoDirect,hTrade]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hr_le,hGlo,hn0,hn3,hr,hElo,hNoDirect,hTrade]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hr_le,hGlo,hn0,hn3,hr,hElo,hNoDirect,hTrade]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hr_le,hGlo,hn0,hn3,hr,hElo,hNoDirect,hTrade]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hr_le,hGlo,hn0,hn3,hr,hElo,hNoDirect,hTrade]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hr_le,hGlo,hn0,hn3,hr,hElo,hNoDirect,hTrade]
theorem paid_j1All76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284084999999)
  (hGlo:2*n₃+286160≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn1:0≤n₁)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hr:0≤r₄)
  (hElo:0+45000≤E)
  (hLegacy:3936928*n₃+283376*E+1003588*tau+1047959475840≤4000000*t+6291243*n₀+3002490*n₁+56791*f+224671*r₄)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1049217767039)
  (hTrade:3936928*n₃+344000*E+913588*tau+1049008051840≤4000250*t+6291493*n₀+2984740*n₁+76791*f+244671*r₄)
  (hThird:3936928*n₃+271000*E+979588*tau+1051105203840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourthCount:r₄≤n₁):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn1,hr,hLegacy,hNoDirect,hTrade])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn1,hr,hLegacy,hNoDirect,hTrade])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hGlo,hn3,hf,hr,hElo,hNoDirect,hThird,hFourthCount]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hGlo,hn3,hf,hr,hElo,hNoDirect,hThird,hFourthCount]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hGlo,hn3,hf,hr,hElo,hNoDirect,hThird,hFourthCount]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hGlo,hn3,hf,hr,hElo,hNoDirect,hThird,hFourthCount]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hGlo,hn3,hf,hr,hElo,hNoDirect,hThird,hFourthCount]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hGlo,hn3,hf,hr,hElo,hNoDirect,hThird,hFourthCount]
theorem paid_deepY76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hGlo:2*n₃+286160≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hr:0≤r₄)
  (hElo:0+45000≤E)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1049217767039)
  (hThird:3936928*n₃+383376*E+954588*tau+1048483763840≤4000125*t+6226368*n₀+2925615*n₁+76791*f+244671*r₄)
  (hFourth:3936928*n₃+158376*E+1173588*tau+1048483763840≤4000125*t+6226368*n₀+3144615*n₁+56791*f+224671*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 exfalso
 linarith only[hGlo,hn0,hn3,hf,hr,hElo,hNoDirect,hThird,hFourth]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5667430)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤282504)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (credit: ∀ z∈S,(2948:ℤ)*G_val f.WF f.k (Az z)+2*(27:ℤ)*(((uhD f).card:ℤ)-(Az z ∩ uhD f).card)≤242102399+1)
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
 ⟨2147,2624,1329,1064,87,6702,17198,18669562727,221161199,683658072,683768280,5939900000000000000,
  ⟨true,846,10961832744,109,143,428102,8686206206,19645941798,0,0⟩,⟨true,846,10961832744,109,143,428102,8686206206,34949864677,0,0⟩,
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
private theorem _aw : cfg.checkAW 9779010450 2624 9773767575 2623 11915695095 (-2658) (-530) 174 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-3221774845323509950672) 12015090369165216 21543560113886400 10690593189190548 (-12544067124763168) (-155851680757554) 244900918073738 644982168494244 (-2353595358198592) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-3222737972897616350130) 12015089718896617 21543899043111388 10690932705787502 (-12543178794712068) (-155511577141614) 244792777861088 644982168494244 (-2353706709105408) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-3223243728972827282834) 12014978367989801 21544237617705436 10691271280381550 (-12543111283600388) (-155173002547566) 244770613835744 644982168494244 (-2353483879912320) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-6443549685934572260162) 24030180720755605 43087120196260510 21381186362743724 (-25088134231177746) (-311703361287102) 489801835789210 1289964336045060 (-4707190712954496) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-6445475941082785059078) 24030179420218407 43087798054710486 21381865395937632 (-25086357571075546) (-311023154055222) 489585555363910 1289964336045060 (-4707413414768128) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-6446487453233206924486) 24029956718404775 43088475203898582 21382542545125728 (-25086222548852186) (-310346004867126) 489541227313222 1289964336045060 (-4706967756381952) = true := by decide +kernel
theorem paid_oneBoost76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284084999999)
  (hGlo:2*n₃+317460≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hE:0≤E)
  (hf:0≤f)
  (hr:0≤r₄)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1049217767039)
  (hTrade:3936928*n₃+271000*E+979588*tau+1053202355840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 exfalso
 linarith only[hNo,hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade]
theorem paid_j0Boost76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284084999999)
  (hGlo:2*n₃+317460≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hE:0≤E)
  (hf:0≤f)
  (hr:0≤r₄)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1049217767039)
  (hTrade:3936928*n₃+280376*E+989188*tau+1050266343040≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn3,hf,hr,hNoDirect,hTrade])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hNo,hGlo,hn0,hn3,hf,hr,hNoDirect,hTrade])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hTrade]
theorem paid_j1All76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hr_le:r₄≤f)
  (hNo:1000000*t+2284487*n₀+1142110*n₁≤1125920*n₃+108072*tau+284084999999)
  (hGlo:2*n₃+317460≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hf:0≤f)
  (hr:0≤r₄)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1049217767039)
  (hTrade:3936928*n₃+344000*E+913588*tau+1049008051840≤4000250*t+6291493*n₀+2984740*n₁+76791*f+244671*r₄)
  (hThird:3936928*n₃+271000*E+979588*tau+1051105203840≤4000250*t+6291493*n₀+3014740*n₁+56791*f+224671*r₄)
  (hFourth:3856928*n₃+194000*E+1083588*tau+1049008051840≤4000250*t+6371493*n₀+3094740*n₁+56791*f+224671*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold BP76Core.Cfg.AffinePass
 refine ⟨?_,?_,?_⟩
 ·exact BP76Core.aw1_of_check _aw n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hGlo,hn0,hn3,hNoDirect,hTrade,hThird])
 ·exact BP76Core.aw2_of_check _aw t n₀ n₁ n₃ E f tau (by linarith only[hr_le,hNo,hGlo,hn0,hn3,hNoDirect,hTrade,hThird])
 rcases hq with rfl | rfl
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm10]; linarith only[hNo,hGlo,hn0,hf,hr,hNoDirect,hThird,hFourth]
  ·rw [BP76Core.rawMargin_of_check _rm11]; linarith only[hNo,hGlo,hn0,hf,hr,hNoDirect,hThird,hFourth]
  ·rw [BP76Core.rawMargin_of_check _rm12]; linarith only[hNo,hGlo,hn0,hf,hr,hNoDirect,hThird,hFourth]
 ·refine ⟨?_,?_,?_⟩
  ·rw [BP76Core.rawMargin_of_check _rm20]; linarith only[hNo,hGlo,hn0,hf,hr,hNoDirect,hThird,hFourth]
  ·rw [BP76Core.rawMargin_of_check _rm21]; linarith only[hNo,hGlo,hn0,hf,hr,hNoDirect,hThird,hFourth]
  ·rw [BP76Core.rawMargin_of_check _rm22]; linarith only[hNo,hGlo,hn0,hf,hr,hNoDirect,hThird,hFourth]
theorem paid_deepY76 (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hGlo:2*n₃+317460≤t+4*n₀+2*n₁)
  (hn0:0≤n₀)
  (hn3:0≤n₃)
  (hE:0≤E)
  (hf:0≤f)
  (hr:0≤r₄)
  (hNoDirect:4000000*t+6291243*n₀+3002490*n₁+113582*f+449342*r₄≤3936928*n₃+283376*E+1003588*tau+1049217767039)
  (hThird:3936928*n₃+383376*E+954588*tau+1048483763840≤4000125*t+6226368*n₀+2925615*n₁+76791*f+244671*r₄)
  (hFourth:3936928*n₃+158376*E+1173588*tau+1048483763840≤4000125*t+6226368*n₀+3144615*n₁+56791*f+224671*r₄):
  cfg.AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 exfalso
 linarith only[hGlo,hn0,hn3,hE,hf,hr,hNoDirect,hThird,hFourth]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5667430)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤282504)
  (smallOnes:count f.k 1≤262535) (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<81301)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 BP76Core.uzB_gap cert 81301 (by decide) hq f wfLo wfHi height den red cap ev smallOnes S P Az native gap surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uADfEarlynewdirecthigh476

