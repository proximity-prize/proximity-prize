import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
/-! An independent interpolation plan for the logarithmic branch with a fourth-power numerator.
At each regular site we keep the exact mixed-height width for every ordinate. -/
namespace ProximityPrize.SubmissionBinaryLower.uAQh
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
private theorem uwF:affineMoments 1048575 2770 13965 2771 = ![3840606,7092319080,0,7436824933151460,15451863004855446015,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2770 13965 13965 = ![34853583,266593406926,0,279543135176049610,2631873781968746009170,0,0,0]:=by
 apply udB 1048575 2770 13965 2771 5597 0 2770 0 2771 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2770 13965 13966 = ![34856353,266632089976,0,279583697251368295,2632440231350571445195,0,0,0]:=by
 rw[show (13966:ℕ)=13965+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2770 13965 16736 = ![38692803,323752354156,3544239930,339478571179267000,3525919828241699744485,57047682488022883965,54404968505580,4909657883130]:=by
 apply udB 1048575 2770 13965 13966 1385 1 2770 2 2768 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 2769 13961 2770 = ![3837835,7084643410,0,7428776421319045,15429568627079656465,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2769 13961 13962 = ![34834079,266383725390,0,279323268401945389,2629230829057082255785,0,0,0]:=by
 apply udB 1048575 2769 13961 2770 5596 0 2769 0 2770 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2769 13961 16730 = ![38667759,323446135350,3540403480,339157477848779109,3521545452869068004445,56969225724740183740,54330146224000,4902573239720]:=by
 apply udB 1048575 2769 13961 13962 1384 1 2768 2 2768 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2769 13961 16731 = ![38667759,323446135350,3540403480,339157477848779109,3521545452869068004445,56969225724740183740,54330146224000,4902573239720]:=by
 rw[show (16731:ℕ)=16730+1 by decide,momentsNext,ulT]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,863,10629668915,161,147,428098,8866781116,(if q=1 then 19494352879 else 34556414779),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 4676 25045 26740487241 225766006 q (669397898*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uqL:rankKerD 4676 2770=46186476111∧localMoment 4676 2770=191307663202020:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqK:rankKerD 4676 2769=46173723914∧localMoment 4676 2769=191235951347460:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqM:rankKerD 4677 2770=46208553533∧localMoment 4677 2770=191428846781587:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqJ:rankKerD 4675 2769=46151658615∧localMoment 4675 2769=191114863310695:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqQ:rankKerD 5951 2770=78835450836∧localMoment 5951 2770=391731396932745:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqP:rankKerD 5949 2769=78754430180∧localMoment 5949 2769=391195144667105:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqO:rankKerD 5393 2770=63438284811∧localMoment 5393 2770=292178418698223:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqN:rankKerD 5390 2769=63342204845∧localMoment 5390 2769=291587257995500:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQh
namespace ProximityPrize.SubmissionBinaryLower.uAQh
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
def ugzCfg : UgZCore.Cfg :=
  ⟨4676, 2770, 1275, 717, 1, 13965, 25045, 26740487241, 225766006, 669281558, 669397898, 5936200000000000000, true, 170917759450, 3,
   ⟨true,863,10629668915,161,147,428098,8866781116,19494352879,0,0⟩, ⟨true,863,10629668915,161,147,428098,8866781116,34556414779,0,0⟩,
   38692803, 323752354156, 3544239930, 339478571179267000, 3525919828241699744485, 57047682488022883965, 54404968505580, 4909657883130,
   38667759, 323446135350, 3540403480, 339157477848779109, 3521545452869068004445, 56969225724740183740, 54330146224000, 4902573239720,
   46186476111, 191307663202020, 46173723914, 191235951347460, 46151658615, 191114863310695, 46208553533, 191428846781587, 46151658615, 191114863310695, 78835450836, 391731396932745, 78754430180, 391195144667105, 63438284811, 292178418698223, 63342204845, 291587257995500⟩
abbrev affineWeight := ugzCfg.affineWeight
abbrev rawMargin := ugzCfg.rawMargin
abbrev udx := ugzCfg.udx
private theorem _cert : UgZCore.Cert ugzCfg :=
  ⟨ufc, ufa, priced 1 (.inl rfl), priced 2 (.inr rfl), (.inr (by decide +kernel)), by decide +kernel, uqL, uqK, uqJ, uqM, uqJ, uqQ, uqP, uqO, uqN⟩
theorem ugzAw : ugzCfg.checkAW 17547902625 2770 17542659750 2769 19158958239 (-2550) (-1116) (-2548) = true := by decide +kernel
theorem ugzRm10 : ugzCfg.checkRM 1 5 0 (-7386157693287197121902) 25879294387082136 59063735011013612 29528181978697850 (-28439065055262224) 2505484547842 (-2567608116761370) = true := by decide +kernel
theorem ugzRm11 : ugzCfg.checkRM 1 42 0 (-7386872735961991201114) 25879292956375053 59064094002961646 29528542603478010 (-28437924896946062) 2865538958424 (-2567739111690130) = true := by decide +kernel
theorem ugzRm12 : ugzCfg.checkRM 1 42 37 (-7387376213753238396269) 25879161961446293 59064455972019146 29528904572535510 (-28437766482252662) 3227224118624 (-2567476979883960) = true := by decide +kernel
theorem ugzRm20 : ugzCfg.checkRM 2 10 0 (-14772315375538920745856) 51758588735496513 118127469933777106 59056363913276180 (-56878130068032124) 5010969092004 (-5135216229686290) = true := by decide +kernel
theorem ugzRm21 : ugzCfg.checkRM 2 84 0 (-14773745460888508904280) 51758585874082347 118128187917673174 59057085162836500 (-56875849751399800) 5731077913168 (-5135478219543810) = true := by decide +kernel
theorem ugzRm22 : ugzCfg.checkRM 2 84 74 (-14774752416471003294590) 51758323884224827 118128911855788174 59057809100951500 (-56875532922013000) 6454448233568 (-5134953955931470) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤527181) (ec:E+3*n₃≤282503)
  (tight42:1000*t+1317*(n₀+n₁)≤321267000+1145*n₃) (upper:t≤424556) (ht:tau≤t)
  (row:285851331335≤1000000*t+2277384*n₀+1138549*n₁-1095446*n₃-99008*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check ugzAw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 · apply UgZCore.aw2_of_check ugzAw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check ugzRm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check ugzRm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check ugzRm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check ugzRm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check ugzRm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check ugzRm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5667430) (n3:(three f).card≤94168)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<81301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
