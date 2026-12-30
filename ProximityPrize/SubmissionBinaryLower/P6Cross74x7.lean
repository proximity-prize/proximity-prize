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
 ⟨true,1298,11201330338,152,104,427981,13334875583,(if q=1 then 24534108769 else 42401879063),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 4844 24929 26603394559 403670946 q (379631346*q)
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
  ⟨4844,2622,1166,913,327,14441,24929, 26616444617, 409868446,404305834,404415958,5936200000000000000,true,157742114695,2,⟨true,1318,9463561512,180,106,427979,13539413858,23000878218,0,0⟩, ⟨true,1318,9463561512,180,106,427979,13539413858,39233148850,0,0⟩,37874145,323113797726,3006042592,338809000807003086,3603490148906994323793,49652048272372483952,47351933989824,3941672918752,37849217,322806507684,3002605150,338486784202811921,3599026318072148527499,49581102569021314355,47284274821560,3935664271010,47894928889,200702221852137,47880724546,200623434104269,47858763585,200500432551582,55359752578,243725233813868,55295784796,243349754176744,77078141816,381519837281885,76998194440,380993463229637,70140166585,335577544328966,70038448771,334926279615649⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, uqL, uqK, uAHR, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), uqO, uqN⟩
private theorem _aw : _cfg.checkAW 17891835225 2622 17886592350 2621 19196440543 (-2332) (-506) (-1678) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-4422698641302089634364) 15302336287527426 35511084768189124 17753441641889238 (-16849214865183400) 303890109144358 (-1389725211931556) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-4423242063854404546766) 15302334887106397 35511378382469084 17753736881280312 (-16848003753697136) 303248758618506 (-1389836308322106) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-4423641043182951914403) 15302223790715847 35511674978714612 17754033477525840 (-16847939397908012) 303462175642518 (-1389613988355652) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-8845397271666006389556) 30604672537205635 71022169448544890 35506883239867040 (-33698429688691744) 607780217536616 (-2779450420425670) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-8846484116770636214360) 30604669736363577 71022756677104810 35507473718649188 (-33696007465719216) 606497516484912 (-2779672613206770) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-8847282075427730949634) 30604447543582477 71023349869595866 35508066911140244 (-33695878754140968) 606924350532936 (-2779227973273862) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (width:0≤1301961094-1*t-2330*n₀-2330*n₁-504*n₃-1674*E-2622*tau)
  (row:1≤-289084848299538+1000000000*t+2320632483*n₀+1160179016*n₁-1101088056*n₃+19823068*E-90825385*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
