import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
/-! An independent interpolation plan for the logarithmic branch with a fourth-power numerator.
At each regular site we keep the exact mixed-height width for every ordinate. -/
namespace ProximityPrize.SubmissionBinaryLower.uAQ5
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
private theorem uwF:affineMoments 1048575 2622 14441 2623 = ![3441376,6015525248,0,6307726379158976,12405720856210916048,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2622 14441 14441 = ![34434081,270429790910,0,283565874372001070,2756072111786757726785,0,0,0]:=by
 apply udB 1048575 2622 14441 2623 5909 0 2622 0 2623 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2622 14441 14442 = ![34436703,270467655212,0,283605577929034589,2756645470853878774664,0,0,0]:=by
 rw[show (14442:ℕ)=14441+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2622 14441 17064 = ![37874145,323113797726,3006042592,338809000807003086,3603490148906994323793,49652048272372483952,47351933989824,3941672918752]:=by
 apply udB 1048575 2622 14441 14442 1311 1 2622 2 2620 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 2621 14437 2622 = ![3438753,6008647742,0,6300514801743779,12386812100228269514,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2621 14437 14438 = ![34414397,270215406194,0,283341075959710651,2753306625597474178154,0,0,0]:=by
 apply udB 1048575 2621 14437 2622 5908 0 2621 0 2622 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2621 14437 17058 = ![37849217,322806507684,3002605150,338486784202811921,3599026318072148527499,49581102569021314355,47284274821560,3935664271010]:=by
 apply udB 1048575 2621 14437 14438 1310 1 2620 2 2620 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2621 14437 17059 = ![37849217,322806507684,3002605150,338486784202811921,3599026318072148527499,49581102569021314355,47284274821560,3935664271010]:=by
 rw[show (17059:ℕ)=17058+1 by decide,momentsNext,ulT]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1521,11201330338,152,91,428154,15633833730,(if q=1 then 26833066916 else 45850316284),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 4844 24929 26603394559 398490568 q (379631346*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uqL:rankKerD 4844 2622=47894928889∧localMoment 4844 2622=200702221852137:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqK:rankKerD 4844 2621=47880724546∧localMoment 4844 2621=200623434104269:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqM:rankKerD 5172 2622=55383440965∧localMoment 5172 2622=243865511693561:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uAHR:rankKerD 4843 2621=47858763585∧localMoment 4843 2621=200500432551582:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqJ:rankKerD 5170 2621=55319454975∧localMoment 5170 2621=243489870129265:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqQ:rankKerD 6009 2622=77050058119∧localMoment 6009 2622=381330415441082:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqP:rankKerD 6007 2621=76970130627∧localMoment 6007 2621=380804239629898:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqO:rankKerD 5757 2622=70140166585∧localMoment 5757 2622=335577544328966:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqN:rankKerD 5754 2621=70038448771∧localMoment 5754 2621=334926279615649:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQ5
namespace ProximityPrize.SubmissionBinaryLower.uAQ5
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
  ⟨4844, 2622, 1165, 913, 328, 14441, 24929, 26603394559, 398490568, 379521222, 379631346, 5936200000000000000, true, 157629091265, 2,
   ⟨true,1521,11201330338,152,91,428154,15633833730,26833066916,0,0⟩, ⟨true,1521,11201330338,152,91,428154,15633833730,45850316284,0,0⟩,
   37874145, 323113797726, 3006042592, 338809000807003086, 3603490148906994323793, 49652048272372483952, 47351933989824, 3941672918752,
   37849217, 322806507684, 3002605150, 338486784202811921, 3599026318072148527499, 49581102569021314355, 47284274821560, 3935664271010,
   47894928889, 200702221852137, 47880724546, 200623434104269, 47858763585, 200500432551582, 55383440965, 243865511693561, 55319454975, 243489870129265, 77050058119, 381330415441082, 76970130627, 380804239629898, 70140166585, 335577544328966, 70038448771, 334926279615649⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, priced 1 (.inl rfl), priced 2 (.inr rfl), (.inr (by decide +kernel)), by decide +kernel, uqL, uqK, uAHR, uqM, uqJ, uqQ, uqP, uqO, uqN⟩
private theorem _aw : _cfg.checkAW 17891835225 2622 17886592350 2621 19193796319 (-2330) (-504) (-1674) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-4136935548330084740268) 14364258129678622 33334169043051292 16665113711815670 (-15816314798595864) 285374793921288 (-1304529545689052) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-4137476266272344713278) 14364256729257593 33334462402773916 16665408696649408 (-15815103941666936) 284729545023118 (-1304640642079602) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-4137874909294326585619) 14364145632867043 33334758744648736 16665705038524228 (-15815039840248520) 284942453305714 (-1304418322113148) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-8273871085760636995604) 28728516221508027 66668337998269226 33330227379719904 (-31632629555516672) 570749587090144 (-2609059087940662) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-8274952521645156941624) 28728513420665969 66668924717714474 33330817349387380 (-31630207841658816) 569459089293804 (-2609281280721762) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-8275749807689120686306) 28728291227884869 66669517401464114 33331410033137020 (-31630079638821984) 569884905858996 (-2608836640788854) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤527181) (ec:E+3*n₃≤282503)
  (tight42:1000*t+1317*(n₀+n₁)≤321267000+1145*n₃) (upper:t≤424556) (ht:tau≤t)
  (width:0≤1301961094-1*t-2330*n₀-2330*n₁-504*n₃-1674*E-2622*tau)
  (row:1≤-288069685107352+1000000000*t+2320632483*n₀+1160179016*n₁-1101088056*n₃+19823068*E-90825385*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,width]
 · apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5667430) (n3:(three f).card≤94168)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<81301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
