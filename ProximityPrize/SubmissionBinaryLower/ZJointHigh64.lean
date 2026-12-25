import ProximityPrize.SubmissionBinaryLower.Z43Native
import ProximityPrize.SubmissionBinaryLower.ZTilt64

set_option Elab.async false
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.B6445JointHigh64
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402LocalMoments
open B6402SeedCoordinates B6402PrimarySystem B6402MixedDegree B6402FibreSlice B6402ExceptionalSystem B6402ExceptionalSupport
open B6401FactorBound (G_val)
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407NativeLabelAssembly B6407NativePlace B6407ZeroMiddle B6407ZeroMiddleHybrid
open B6407GradedShear B6407MixedGradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407TotalDegree (diagonalTop)
open B6407MixedTotal (regular three)
open B6407GateOrdinary (count same_counts)
open B6407TerminalResultant (planeMap planeValue)
open B6407HybridP64 (linePow eval_linePow)
open B6407IntFarkas (CapWitness)
open B6419ExteriorBreaker
open B6430StrongFourthGates (A6430)
open BetaKernel.Table.ZeroMiddle (tax exceptional finiteOnes finiteOnes_le)
open P64LineOrder P64Caps.Weighted
open scoped Classical BigOperators
set_option maxHeartbeats 3700000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
/-! ### Plan Constants, `64.64` P64 Allowance Receipt, and Moment Receipts -/
def sourceMoments6430R53:Fin 8→ℕ:= ![4130363,8974246927,459788003,9410168077126434,24286104917324317486,1757455872082688320,1676042586837,322426706005]
private theorem srcPrefix1759:
  affineMoments 1048575 1402 2944 1403 = ![984906,920558808,0,965274491819196,1015227446770839393,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem srcPrefix6445:
  affineMoments 1048575 1402 2944 2945 = ![3147561,5621089836,0,5894132299023612,12177439714506921198,0,0,0]:=by
 apply extendPairReceipt 1048575 1402 2944 1403 771 0 1402 0 1403 0 0 (by decide) _ _ srcPrefix1759
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem source6430_receiptR53:
  affineMoments 1048575 1402 2944 4347=sourceMoments6430R53:=by
 apply extendPairReceipt 1048575 1402 2944 2945 701 1 1401 2 1401 2 (-2) (by decide) _ _ srcPrefix6445
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
def cofactorMoments6430R53:Fin 8→ℕ:= ![4121812,8945363211,458805201,9379881342674754,24179409773324519534,1751534378445197824,1670395403741,321508112801]
private theorem cofPrefix1758:
  affineMoments 1048575 1401 2940 1402 = ![983503,918591802,0,963211939486249,1012335748400047699,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofPrefix6440:
  affineMoments 1048575 1401 2940 2940 = ![3139010,5597120130,0,5868998271624880,12105879165992692150,0,0,0]:=by
 apply extendPairReceipt 1048575 1401 2940 1402 769 0 1401 0 1402 0 0 (by decide) _ _ cofPrefix1758
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofPrefix6441:
  affineMoments 1048575 1401 2940 2941 = ![3140411,5601239070,0,5873317288154680,12118577074590304150,0,0,0]:=by
 rw[show (2941:ℕ)=2940+1 by decide,momentsNext,cofPrefix6440]
 decide +kernel
private theorem cofPrefix8197:
  affineMoments 1048575 1401 2940 4341 = ![4121811,8945358870,458803800,9379876790812080,24179390013688651700,1751528001285591550,1670389322000,321506150000]:=by
 apply extendPairReceipt 1048575 1401 2940 2941 700 1 1401 2 1399 2 (-2) (by decide) _ _ cofPrefix6441
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem cofactor6430_receiptR53:
  affineMoments 1048575 1401 2940 4342=cofactorMoments6430R53:=by
 rw[show (4342:ℕ)=4341+1 by decide,momentsNext,cofPrefix8197]
 decide +kernel
theorem exterior_corners6430R53 (t n₀ n₁ v E z r B:ℤ)
  (h₀:0≤n₀) (h₁:0≤n₁) (hv:0≤v) (hE:0≤E) (hr:0≤r) (hb:0≤B)
  (upper:t≤402626) (hzt:z≤t) (supply:z≤r+n₀+v+E+n₁+B)
  (band:23*t+80*n₀+167*n₁+80*(8*t+12*n₀+7*n₁-2097176)≤20971520+780*v ∧ 12*t+20*n₀+21*(n₁+(8*t+12*n₀+7*n₁-2097176))≤8388608+128*v ∧ 1*n₁+2*E+16*v+2*B≤512+(8*t+12*n₀+7*n₁-2097176) ∧ 2*n₁+2*E+16*v+2*B≤1024+(8*t+12*n₀+7*n₁-2097176) ∧ 3*n₁+2*E+16*v+2*B≤1536+(8*t+12*n₀+7*n₁-2097176))
  (cost:2097176+16*v+E+4*B≤8*t+12*n₀+7*n₁):
  0 < -279204876983541228633+1067423490532195*t+1883733123475530*n₀+841581812415430*n₁-951957206113340*v+68148028808038*E-283970643949795*z+283480137827468*r ∧
  0 < -279330529925082303223+1067415712672951*t+1883759390575470*n₀+841615301548700*n₁-951833434019848*v+68076883446764*E-283987619742232*z+283122970294008*r ∧
  0 < -279382436123231488732+1067400555064214*t+1883798299706650*n₀+841654210679880*n₁-951837070387248*v+68098338014424*E-283953631793684*z+283071988423060*r ∧
  0 < -558409753000926425578+2134846977370128*t+3767466240431698*n₀+1683163621918288*n₁-1903914408931974*v+136296057380212*E-567941286916788*z+566960274673536*r ∧
  0 < -558661058884008574758+2134831421651640*t+3767518774631578*n₀+1683230600184828*n₁-1903666864744990*v+136153766657664*E-567975238501662*z+566245939606616*r ∧
  0 < -558764871280306945776+2134801106434166*t+3767596592893938*n₀+1683308418447188*n₁-1903674137479790*v+136196675792984*E-567907262604566*z+566143975864720*r :=by
 rcases band with ⟨room,space,j1,j2,j3⟩<;>refine ⟨?_,?_,?_,?_,?_,?_⟩<;>linarith
abbrev plan6430:Plan:=⟨1465,1402,535,2944,0,288943242,0,0,240,25⟩
def jetcap1Witness (q:ℕ):CapWitness:=
 ⟨true,136,585239626,1000,928,460000,5215346416,(if q=1 then 8405096081 else 14203584970),0,0⟩
def cornerH6430 (q:ℕ) (c:Fin 3):ℕ:= ![5*q,42*q,42*q] c
def cornerS6430 (q:ℕ) (c:Fin 3):ℕ:= ![0,0,37*q] c
private theorem loc_979_1401:
  rankKerD 979 1401=828938880∧localMoment 979 1401=1024376331825:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_980_1402:
  rankKerD 980 1402=831273240∧localMoment 980 1402=1028141191455:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_1030_1401:
  rankKerD 1030 1401=926533925∧localMoment 1030 1401=1172725935585:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_1030_1402:
  rankKerD 1030 1402=927064890∧localMoment 1030 1402=1173834590505:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_1168_1401:
  rankKerD 1168 1401=1222708536∧localMoment 1168 1401=1647636617844:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_1170_1402:
  rankKerD 1170 1402=1228039410∧localMoment 1170 1402=1656856705920:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_1462_1401:
  rankKerD 1462 1401=2020158897∧localMoment 1462 1401=3081468246478:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_1463_1401:
  rankKerD 1463 1401=2023277585∧localMoment 1463 1401=3087464582097:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_1465_1402:
  rankKerD 1465 1402=2030599231∧localMoment 1465 1402=3102038376845:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
def primaryCoeff6430 (c:Fin 6):ℤ × ℤ × ℤ:=
 ![(530965,926533925,-1108654920),
  (2334360,828938880,-3764859630),
  (2334360,828938880,-3764859630),
  (7321646,2023277585,-14573794748),
  (5330874,1222708536,-9220088076),
  (10440334,2020158897,-20570130367)] c
def regularUnits6430:Fin 6→ℤ:= ![0,0,0,1043785,0,0]
def tailColumns6430:Fin 6→ℤ:= ![0,0,0,0,394080,0]
def tailSpectral6430:Fin 6→ℤ:= ![0,0,0,0,2009444880,0]
def exteriorUnits6430:ℕ:=5503551
theorem exteriorUnits_eq6430:
  (∑ i:Fin 701,(plan6430.J+3*plan6430.s+2*i.val+1))=exteriorUnits6430:=by
 have total (a:ℕ):(∑ i:Fin 701,(a+2*i.val+1))=701*(a+1)+2*(701*700/2):=by
  have eq (i:Fin 701):a+2*i.val+1=(a+1)+2*i.val:=by omega
  simp only[eq,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul]
  rw[Finset.sum_fin_eq_sum_range]
  have cutEq:(∑ i∈Finset.range 701,if h:i<701 then (⟨i,h⟩:Fin 701).val else 0) =
    ∑ i∈Finset.range 701,i:=by
   apply Finset.sum_congr rfl
   intro i hi
   simp[Finset.mem_range.mp hi]
  rw[cutEq,Finset.sum_range_id]
  omega
 rw[total]
 decide
private theorem sum_range_quad6430 (n:ℕ) (a b c:ℤ):
  6*(∑ i∈Finset.range n,(a+b*(i:ℤ)+c*(i:ℤ)*(i:ℤ))) =
   6*(n:ℤ)*a+3*(n:ℤ)*((n:ℤ)-1)*b +
    (n:ℤ)*((n:ℤ)-1)*(2*(n:ℤ)-1)*c:=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw[Finset.sum_range_succ,mul_add,ih]
  push_cast
  ring
private theorem tailBill_linear6430 (s J T H depth d:ℕ):
  tailBillZ50 s J T H depth d =
   (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*d))*((T:ℤ)+1) +
   (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*(d*i+J+5*i+1)))*(H:ℤ):=by
 unfold tailBillZ50
 rw[Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i _
 ring
private theorem tail_col_395:
  (∑ i∈Finset.range 240,(((((1402:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ))))=394080:=by
 have h:=sum_range_quad6430 240 1403 2 0
 have eq:(∑ i∈Finset.range 240,(((((1402:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ)))) =
   ∑ i∈Finset.range 240,((1403:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[eq]
 generalize (∑ i∈Finset.range 240,((1403:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem tail_spec_395:
  (∑ i∈Finset.range 240,
   (((((1402:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((2944+1402:ℕ):ℤ)+5*i+1)))) =
   2009444880:=by
 have h:=sum_range_quad6430 240 6098841 17112 12
 have eq:(∑ i∈Finset.range 240,
   (((((1402:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((2944+1402:ℕ):ℤ)+5*i+1)))) =
   ∑ i∈Finset.range 240,((6098841:ℤ)+(17112:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[eq]
 generalize (∑ i∈Finset.range 240,((6098841:ℤ)+(17112:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
def debtFormula6430 (q H:ℕ) (n:Fin 6→ℤ):ℤ:=
 let T:ℤ:=q*plan6430.seed
 ∑ c,n c*((primaryCoeff6430 c).1*(T+1)+(primaryCoeff6430 c).2.1*H+(primaryCoeff6430 c).2.2*q +
  regularUnits6430 c*(T+(plan6430.s:ℤ)*H+1) +
  tailColumns6430 c*(T+1)+tailSpectral6430 c*H)
theorem debt_formula_eq6430 (q H:ℕ) (n:Fin 6→ℕ):
  classDebtZ50 plan6430 q H n=debtFormula6430 q H (fun c=> n c):=by
 unfold classDebtZ50 debtFormula6430
 apply Finset.sum_congr rfl
 intro c _
 have hp:primaryDebt plan6430 q H c =
   (primaryCoeff6430 c).1*(q*plan6430.seed+1) +
   (primaryCoeff6430 c).2.1*H+(primaryCoeff6430 c).2.2*q:=by
  fin_cases c <;>
   norm_num[primaryDebt,primaryCoeff6430,plan6430,Plan.base,classOrder,classPrimary,classMiss,
    loc_979_1401.1,loc_979_1401.2,
    loc_980_1402.1,loc_980_1402.2,
    loc_1030_1401.1,loc_1030_1401.2,
    loc_1030_1402.1,loc_1030_1402.2,
    loc_1168_1401.1,loc_1168_1401.2,
    loc_1170_1402.1,loc_1170_1402.2,
    loc_1462_1401.1,loc_1462_1401.2,
    loc_1463_1401.1,loc_1463_1401.2,
    loc_1465_1402.1,loc_1465_1402.2] <;>
   ring
 have hr:regularDebt plan6430 q H c =
   regularUnits6430 c*(q*plan6430.seed+(plan6430.s:ℤ)*H+1):=by
  fin_cases c
  ·simp[regularDebt,regularUnits6430]
  ·simp[regularDebt,regularUnits6430,Plan.base,classPrimary,classMiss]
  ·simp[regularDebt,regularUnits6430]
  ·change (Fintype.card (B6402RegularSystem.Tests 1465 1402 535 2944
    (q*288943242+1402*H)):ℤ)=1043785*((q:ℤ)*288943242+1402*H+1)
   rw[B6402RegularSystem.card_tests 1465 1402 535 2944 _ (by decide) (by decide)]
   push_cast;ring
  ·simp[regularDebt,regularUnits6430]
  ·simp[regularDebt,regularUnits6430]
 have ht:tailDebtZ50 plan6430 q H c =
   tailColumns6430 c*(q*plan6430.seed+1)+tailSpectral6430 c*H:=by
  fin_cases c
  ·simp[tailDebtZ50,tailColumns6430,tailSpectral6430]
  ·simp[tailDebtZ50,tailColumns6430,tailSpectral6430]
  ·simp[tailDebtZ50,tailColumns6430,tailSpectral6430,tailBillZ50]
  ·simp[tailDebtZ50,tailColumns6430,tailSpectral6430]
  ·change tailBillZ50 1402 (2944+1402) (q*288943242) H 240 1 =
    394080*((q:ℤ)*288943242+1)+2009444880*H
   rw[tailBill_linear6430,tail_col_395,tail_spec_395]
   push_cast;ring
  ·simp[tailDebtZ50,tailColumns6430,tailSpectral6430]
 rw[hp,hr,ht]
 ring
def planWidth6430 (wf:ℤ) (n:Fin 6→ℤ):ℤ:=
 2*(1005*(A6430:ℤ)+(∑ c,n c*classMiss plan6430 c)+585*n 5+
  25*(11350+1048574-wf))-1
def rawMargin6430 (q H h:ℕ) (a:Profile):ℤ:=
 let W:=planWidth6430 a.wf a.counts
 let T:ℤ:=q*plan6430.seed
 momentFormula sourceMoments6430R53 W T q h a.tau 1 -
  momentFormula cofactorMoments6430R53 (W-a.wf) (T-H) q h a.tau 2 -
  2*debtFormula6430 q H a.counts
def exteriorDelta6430 (q H h:ℕ):ℤ:=
 let T:ℤ:=q*plan6430.seed
 1402*(exteriorSlope6412 sourceMoments6430R53 T q h -
     exteriorSlope6412 cofactorMoments6430R53 (T-H) q h) -
 2*(exteriorUnits6430:ℤ)*(T+(plan6430.s:ℤ)*H+1)
def exteriorRaw6430 (q H h:ℕ) (a:Profile) (r:ℤ):ℤ:=
 rawMargin6430 q H h a+exteriorDelta6430 q H h*r
def ExteriorLowerPass6430 (a:Profile) (r:ℤ):Prop:=
 let W:=planWidth6430 a.wf a.counts+1402*r
 1048575*((plan6430.J:ℤ)+plan6430.s)+a.tau*plan6430.s≤ W ∧
 1048575*((plan6430.J:ℤ)+plan6430.s-5)+a.tau*(plan6430.s-1)≤ W-a.wf ∧
 ∀ q:ℕ,q=1∨q=2 → ∀ c:Fin 3,
  0<exteriorRaw6430 q (cornerH6430 q c) (cornerS6430 q c) a r
theorem exterior_pass_of_direct_row (a:Profile) (r B:ℤ) (hb:0≤ B) (upper:a.wf≤5645500)
  (ht:0≤ a.wf-5242874) (hn0:0≤ a.n0) (hn1:0≤ a.n1) (hv:0≤ a.n3)
  (hE:0≤ a.e2) (_hf:0≤ a.e1) (hr:0≤ r) (hfle:a.e1≤ a.n1)
  (hZ:2097176+16*a.n3+a.e2+4*B≤8*(a.wf-5242874)+12*a.n0+7*a.n1)
  (hzt:a.tau≤ a.wf-5242874)
  (hzsup:a.tau≤ r+a.n0+a.n3+a.e2+a.e1+B)
  (hplane:(a.wf-5242874)+2*(a.n0+a.n1)≤504800)
  (hderiv:3*(a.wf-5242874)+4*(a.n0+a.n1)<1048576+2*a.n3)
  (band:23*(a.wf-5242874)+80*a.n0+167*a.n1+80*(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176)≤20971520+780*a.n3 ∧ 12*(a.wf-5242874)+20*a.n0+21*(a.n1+(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176))≤8388608+128*a.n3 ∧ 1*a.n1+2*a.e2+16*a.n3+2*B≤512+(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176) ∧ 2*a.n1+2*a.e2+16*a.n3+2*B≤1024+(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176) ∧ 3*a.n1+2*a.e2+16*a.n3+2*B≤1536+(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176))
  (hEv:a.e2+3*a.n3≤244800):
  ExteriorLowerPass6430 a r:=by
 set t:ℤ:=a.wf-5242874
 have hwf:a.wf=t+5242874:=by dsimp[t];ring
 have hWexp:planWidth6430 a.wf a.counts =
   4992462639-1070*(a.n0+a.n1)-590*a.e2+50*(5493264-a.wf+2*a.n3):=by
  unfold planWidth6430 Profile.counts classMiss plan6430 A6430
  rw[Fin.sum_univ_six]
  simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
  ring
 refine ⟨?_, ?_, ?_⟩
 ·
  dsimp only
  rw[hWexp]
  change 1048575*((2944:ℤ)+1402)+a.tau*1402≤_
  rcases band with ⟨room,space,j1,j2,j3⟩<;>linarith
 ·
  dsimp only
  rw[hWexp,hwf]
  change 1048575*((2944:ℤ)+1402-5)+a.tau*(1402-1)≤_
  rcases band with ⟨room,space,j1,j2,j3⟩<;>linarith
 ·have all:=exterior_corners6430R53 t a.n0 a.n1 a.n3 a.e2 a.tau r B hn0 hn1 hv hE hr hb
   (by linarith only[hwf,upper]) hzt (by linarith only[hzsup,hfle]) band hZ
  obtain ⟨c0,c1,c2,c3,c4,c5⟩:=all
  intro q hq c
  rcases hq with rfl | rfl<;>fin_cases c
  ·have hval:exteriorRaw6430 1 (cornerH6430 1 0) (cornerS6430 1 0) a r =
     -279204876983541228633+1067423490532195*t+1883733123475530*a.n0+841581812415430*a.n1-951957206113340*a.n3+68148028808038*a.e2-283970643949795*a.tau+283480137827468*r :=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430R53,cofactorMoments6430R53,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 1 (cornerH6430 1 0) (cornerS6430 1 0) a r
   rw[hval];exact c0
  ·have hval:exteriorRaw6430 1 (cornerH6430 1 1) (cornerS6430 1 1) a r =
     -279330529925082303223+1067415712672951*t+1883759390575470*a.n0+841615301548700*a.n1-951833434019848*a.n3+68076883446764*a.e2-283987619742232*a.tau+283122970294008*r :=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430R53,cofactorMoments6430R53,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 1 (cornerH6430 1 1) (cornerS6430 1 1) a r
   rw[hval];exact c1
  ·have hval:exteriorRaw6430 1 (cornerH6430 1 2) (cornerS6430 1 2) a r =
     -279382436123231488732+1067400555064214*t+1883798299706650*a.n0+841654210679880*a.n1-951837070387248*a.n3+68098338014424*a.e2-283953631793684*a.tau+283071988423060*r :=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430R53,cofactorMoments6430R53,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 1 (cornerH6430 1 2) (cornerS6430 1 2) a r
   rw[hval];exact c2
  ·have hval:exteriorRaw6430 2 (cornerH6430 2 0) (cornerS6430 2 0) a r =
     -558409753000926425578+2134846977370128*t+3767466240431698*a.n0+1683163621918288*a.n1-1903914408931974*a.n3+136296057380212*a.e2-567941286916788*a.tau+566960274673536*r :=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430R53,cofactorMoments6430R53,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 2 (cornerH6430 2 0) (cornerS6430 2 0) a r
   rw[hval];exact c3
  ·have hval:exteriorRaw6430 2 (cornerH6430 2 1) (cornerS6430 2 1) a r =
     -558661058884008574758+2134831421651640*t+3767518774631578*a.n0+1683230600184828*a.n1-1903666864744990*a.n3+136153766657664*a.e2-567975238501662*a.tau+566245939606616*r :=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430R53,cofactorMoments6430R53,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 2 (cornerH6430 2 1) (cornerS6430 2 1) a r
   rw[hval];exact c4
  ·have hval:exteriorRaw6430 2 (cornerH6430 2 2) (cornerS6430 2 2) a r =
     -558764871280306945776+2134801106434166*t+3767596592893938*a.n0+1683308418447188*a.n1-1903674137479790*a.n3+136196675792984*a.e2-567907262604566*a.tau+566143975864720*r :=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430R53,cofactorMoments6430R53,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 2 (cornerH6430 2 2) (cornerS6430 2 2) a r
   rw[hval];exact c5
end ProximityPrize.SubmissionBinaryLower.B6445JointHigh64
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6445JointHigh64
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402LocalMoments
open B6402SeedCoordinates B6402PrimarySystem B6402MixedDegree B6402FibreSlice B6402ExceptionalSystem B6402ExceptionalSupport
open B6401FactorBound (G_val)
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407NativeLabelAssembly B6407NativePlace B6407ZeroMiddle B6407ZeroMiddleHybrid
open B6407GradedShear B6407MixedGradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407TotalDegree (diagonalTop)
open B6407MixedTotal (regular three)
open B6407GateOrdinary (count same_counts)
open B6407TerminalResultant (planeMap planeValue)
open B6407HybridP64 (linePow eval_linePow)
open B6407IntFarkas (CapWitness)
open B6419ExteriorBreaker
open B6430StrongFourthGates (A6430)
open BetaKernel.Table.ZeroMiddle (tax exceptional finiteOnes finiteOnes_le)
open P64LineOrder P64Caps.Weighted
open B6445Fast49
open scoped Classical BigOperators
set_option maxHeartbeats 3700000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] rankKerD localMoment
section
noncomputable def spatialCap6430 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 (2*(1005*(A6430:ℤ)+(∑ i,(missed plan6430 f i:ℤ))+
  585*(three f).card+25*(11350+1048574-(f.WF:ℤ)))-1).toNat

private theorem spatial_formula64 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (hw:f.WF≤5645500):
 (spatialCap6430 f:ℤ)=
  2*(1005*(A6430:ℤ)+(∑ i,(missed plan6430 f i:ℤ))+
  585*(three f).card+25*(11350+1048574-(f.WF:ℤ)))-1:=by
 unfold spatialCap6430
 apply Int.toNat_of_nonneg
 have h:0≤∑ i,(missed plan6430 f i:ℤ):=Finset.sum_nonneg (fun i _=> Int.natCast_nonneg _)
 unfold A6430
 omega
def NativeExteriorSurplus6430 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (d:K[X][X]) (rho:K[X]):Prop:=
 let S:=plan6430.s
 let J:=plan6430.J
 let T:=q*plan6430.seed
 let H:=mixed q f.F
 let W:=spatialCap6430 f+1402*rho.natDegree
 let R:= ↥(regularSites f)
 let E:= ↥(exceptionalSites f)
 (∑ i,Fintype.card (Seeds (primary plan6430 f i) S q T)) +
  (∑ i:R,Fintype.card (B6402RegularSystem.Tests (primaryTest plan6430 f i.val) S (missed plan6430 f i.val) J (T+S*H))) +
  Fintype.card (ExceptionalRows49 E S (J+S) T H (fun e=> missed plan6430 f e.val)) +
  Fintype.card (ExteriorTests2 701 J S (T+S*H) rho.natDegree) +
  Fintype.card (GradedSlots wY (W-f.WF) (S-1) q (T-H) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY W S q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary plan6430 f i-f.k i) (S-1) q (T-H))) +
  Fintype.card (ExceptionalColumns49 E S (J+S) T H (fun e=> missed plan6430 f e.val) (fun e=> tailDegree f e.val))
def NativeExteriorFactor6430 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (d:K[X][X]) (rho:K[X]):Prop:=
 ∀ u:Global K wY (spatialCap6430 f+2*701*rho.natDegree) plan6430.s q (q*plan6430.seed),
  (changedOrdinate (shearRatio d) (source q (q*plan6430.seed) u)).natDegree≤ plan6430.J →
  exteriorTests2 f.F rho 701 plan6430.J (q*plan6430.seed+plan6430.s*mixed q f.F) u=0 →
  spatialEmbed6411 (rho^(2*701))∣resultant f.F (source q (q*plan6430.seed) u) 1 plan6430.s
private theorem exterior_positive6430 (q H h:ℕ) (hq:q=1∨q=2) (hi:H≤42*q)
  (room:h+5*q≤ H) (a:Profile) (r:ℤ)
  (positive: ∀ c:Fin 3,0<exteriorRaw6430 q (cornerH6430 q c) (cornerS6430 q c) a r):
  0<exteriorRaw6430 q H h a r:=by
 have p₀:0<exteriorRaw6430 q (5*q) 0 a r:=positive 0
 have p₁:0<exteriorRaw6430 q (42*q) 0 a r:=positive 1
 have p₂:0<exteriorRaw6430 q (42*q) (37*q) a r:=positive 2
 have debtLine:37*(q:ℤ)*debtFormula6430 q H a.counts =
   (42*(q:ℤ)-H)*debtFormula6430 q (5*q) a.counts +
   ((H:ℤ)-5*q-h)*debtFormula6430 q (42*q) a.counts +
   h*debtFormula6430 q (42*q) a.counts:=by
  unfold debtFormula6430
  push_cast
  simp only[Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _;ring
 have eq:37*(q:ℤ)*rawMargin6430 q H h a =
   (42*(q:ℤ)-H)*rawMargin6430 q (5*q) 0 a +
   ((H:ℤ)-5*q-h)*rawMargin6430 q (42*q) 0 a +
   h*rawMargin6430 q (42*q) (37*q) a:=by
  unfold rawMargin6430
  push_cast
  have lhs:=moments_line6430 sourceMoments6430R53 q H h (planWidth6430 a.wf a.counts)
   (q*plan6430.seed) a.tau 1 0
  have rhs:=moments_line6430 cofactorMoments6430R53 q H h (planWidth6430 a.wf a.counts-a.wf)
   (q*plan6430.seed) a.tau 2 1
  simp only[zero_mul,sub_zero,one_mul] at lhs rhs
  linear_combination lhs-rhs-2*debtLine
 have delta:37*(q:ℤ)*exteriorDelta6430 q H h =
   (42*(q:ℤ)-H)*exteriorDelta6430 q (5*q) 0 +
   ((H:ℤ)-5*q-h)*exteriorDelta6430 q (42*q) 0 +
   h*exteriorDelta6430 q (42*q) (37*q):=by
  unfold exteriorDelta6430 exteriorSlope6412
  push_cast;ring
 have eq':37*(q:ℤ)*exteriorRaw6430 q H h a r =
   (42*(q:ℤ)-H)*exteriorRaw6430 q (5*q) 0 a r +
   ((H:ℤ)-5*q-h)*exteriorRaw6430 q (42*q) 0 a r +
   h*exteriorRaw6430 q (42*q) (37*q) a r:=by
  unfold exteriorRaw6430
  linear_combination eq+r*delta
 have qp:0<q:=by omega
 have z₀:0≤42*(q:ℤ)-H:=by omega
 have z₁:0≤(H:ℤ)-5*q-h:=by omega
 have z₂:0≤(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0≤37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H∨0<(H:ℤ)-5*q-h∨0<(h:ℤ) by omega) with e | e | e
 ·have:=mul_pos e p₀;have:=mul_nonneg z₁ p₁.le;have:=mul_nonneg z₂ p₂.le;omega
 ·have:=mul_nonneg z₀ p₀.le;have:=mul_pos e p₁;have:=mul_nonneg z₂ p₂.le;omega
 ·have:=mul_nonneg z₀ p₀.le;have:=mul_nonneg z₁ p₁.le;have:=mul_pos e p₂;omega
private theorem width_native6430 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (cap: ∀ i,f.k i≤3) (hi:f.WF≤5645500):
  (spatialCap6430 f:ℤ)=planWidth6430 (f.WF:ℤ) (fun c=> classCount f c):=by
 have hm:(∑ i,(missed plan6430 f i:ℤ))=∑ c,(classCount f c:ℤ)*classMiss plan6430 c:=by
  rw[←sum_class f (fun c=>(classMiss plan6430 c:ℤ))]
  exact Finset.sum_congr rfl fun i _=>congrArg (fun x:ℕ=>(x:ℤ)) (classify_site plan6430 f i (cap i)).2.1.symm
 rw[spatial_formula64 f hi,hm,planWidth6430,(class_counts f cap).2.2.2.2.2]
 rfl
theorem surplus_of_exterior_pass6430 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (height:mixed q f.F≤42*q)
  {z:K} {P:K[X]} {Az:Finset I} (native:NativeAt f z P Az)
  (cap: ∀ i,f.k i≤3) (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (rho:K[X]) (hi:f.WF≤5645500) (pass:ExteriorLowerPass6430 (nativeProfile native d.natDegree) rho.natDegree):
  NativeExteriorSurplus6430 f d rho:=by
 let p:=plan6430
 let H:=mixed q f.F
 let h:=seedDegree d
 let tau:=d.natDegree
 let r:=rho.natDegree
 let W:=spatialCap6430 f+1402*r
 let T:=q*p.seed
 let a:=nativeProfile native tau
 have wEq:(W:ℤ)=planWidth6430 a.wf a.counts+1402*(r:ℤ):=by
  dsimp only[W]
  push_cast
  rw[← counts_native6430 native cap tau,width_native6430 f cap hi]
  simp only[a,nativeProfile,native.weight]
 have aW:a.wf=(f.WF:ℤ):=by simp only[a,nativeProfile,native.weight]
 have aT:a.tau=(tau:ℤ):=rfl
 have hrooms:f.WF≤ W∧1048575*(p.J+p.s)+tau*p.s≤ W ∧
   1048575*(p.J-4+(p.s-1))+tau*(p.s-1)≤ W-f.WF:=by
  have sr:=pass.1
  have cr:=pass.2.1
  rw[← wEq,aT] at sr
  rw[← wEq,aW,aT] at cr
  dsimp only[p,plan6430] at sr cr ⊢
  omega
 obtain ⟨wle,sr,cr⟩:=hrooms
 have hshape:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hseedRooms:H≤ T∧q*(p.J+p.s)+h*p.s≤ T+1 ∧
   q*(p.J-4+(p.s-1))+h*(p.s-1)≤ T-H+1:=by
  dsimp only[T,p,plan6430,H,h] at *
  rcases hq with rfl | rfl<;>omega
 obtain ⟨hT,ss,cs⟩:=hseedRooms
 have pos:=exterior_positive6430 q H h hq height hshape a r (pass.2.2 q hq)
 have src:=(rectangle_bounds 1048575 W p.s q T p.J tau h (by decide) sr ss).1
 have cof:=(rectangle_bounds 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h (by decide) cr cs).2
 have hsrcEq:rectangleDimension 1048575 W p.s q T p.J tau h 1 =
   momentFormula sourceMoments6430R53 W ((q:ℤ)*p.seed) q h tau 1:=by
  change rectangleDimension 1048575 W 1402 q (q*288943242) 2944 tau h 1 =
   momentFormula sourceMoments6430R53 W ((q:ℤ)*288943242) q h tau 1
  have ht:((q*288943242:ℕ):ℤ)=(q:ℤ)*288943242:=by push_cast;rfl
  rw[← ht]
  exact (rectangle_moment_formula 1048575 W 1402 q (q*288943242) 2944 tau h 1 (by decide) (by decide)).trans
   (congrArg (fun m=> momentFormula m W (q*288943242:ℕ) q h tau 1) source6430_receiptR53)
 have hcofEq:rectangleDimension 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h 2 =
   momentFormula cofactorMoments6430R53 ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2:=by
  change rectangleDimension 1048575 (W-f.WF) 1401 q (q*288943242-H) 2940 tau h 2 =
   momentFormula cofactorMoments6430R53 ((W:ℤ)-f.WF) ((q:ℤ)*288943242-H) q h tau 2
  have ht:((q*288943242-H:ℕ):ℤ)=(q:ℤ)*288943242-H:=by
   rw[Nat.cast_sub hT,Nat.cast_mul,Nat.cast_ofNat]
  rw[← Nat.cast_sub wle,← ht]
  exact (rectangle_moment_formula 1048575 (W-f.WF) 1401 q (q*288943242-H) 2940 tau h 2 (by decide) (by decide)).trans
   (congrArg (fun m=> momentFormula m (W-f.WF:ℕ) (q*288943242-H:ℕ) q h tau 2) cofactor6430_receiptR53)
 rw[hsrcEq] at src
 rw[hcofEq] at cof
 have hprim: ∀ i:I,primary p f i≤11000:=by
  intro i;have hi0:=cap i;unfold B6407ZeroMiddleHybrid.primary missed;dsimp only[p,plan6430,Plan.base];interval_cases e0:f.k i<;>split_ifs<;>decide
 have debt:=native_debt_leZ50 p f cap H hT (by decide)
  (fun i=> by have:=hprim i;dsimp only[p,plan6430] at *;rcases hq with rfl | rfl<;>omega)
  (fun i=> by have:=hprim i;have:=Nat.sub_le (primary p f i) (f.k i);dsimp only[p,plan6430] at *;rcases hq with rfl | rfl<;>omega)
 have de:classDebtZ50 p q H (classCount f)≤ debtFormula6430 q H a.counts:=
  le_of_eq ((debt_formula_eq6430 q H (classCount f)).trans
   (congrArg (debtFormula6430 q H) (counts_native6430 native cap tau)))
 have debt':=le_trans debt de
 let extRows:=Fintype.card (ExteriorTests2 701 p.J p.s (T+p.s*H) r)
 have eRows:(extRows:ℤ)=(exteriorUnits6430:ℤ)*((q:ℤ)*p.seed+(p.s:ℤ)*H+1)*r:=by
  dsimp only[extRows,T,p]
  rw[exteriorTests2_card,exteriorUnits_eq6430]
  push_cast;rfl
 have hwfEq:momentFormula sourceMoments6430R53 W ((q:ℤ)*p.seed) q h tau 1 -
   momentFormula cofactorMoments6430R53 ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
   2*debtFormula6430 q H a.counts-2*(extRows:ℤ)=exteriorRaw6430 q H h a r:=by
  unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412 momentFormula
  rw[wEq,← aW,← aT,eRows]
  ring
 have hpos':0 < momentFormula sourceMoments6430R53 W ((q:ℤ)*p.seed) q h tau 1 -
   momentFormula cofactorMoments6430R53 ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
   2*debtFormula6430 q H a.counts-2*(extRows:ℤ):=hwfEq.symm ▸ pos
 dsimp only[NativeExteriorSurplus6430]
 rw[gradedCount_card wY (spatialCap6430 f+1402*rho.natDegree-f.WF) (plan6430.s-1) q
   (q*plan6430.seed-mixed q f.F) (plan6430.J-4) d.natDegree (seedDegree d) (by decide:1<wY),
  gradedCount_card wY (spatialCap6430 f+1402*rho.natDegree) plan6430.s q
   (q*plan6430.seed) plan6430.J d.natDegree (seedDegree d) (by decide:1<wY)]
 dsimp only[p,T,H,h,tau,r,W,extRows,plan6430] at src cof debt' hpos' ⊢
 dsimp only[wY]
 apply Int.ofNat_lt.mp
 simp only[Nat.cast_add]
 linarith only[src,cof,debt',hpos']
end
section
def JetCap1Certificate6430 (u₀ u₁:I→K) (q:ℕ) (S:Finset K) (P:K→K[X]) (Az:K→Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤8552 ∧
  E.card≤2097152*(42*q)+1000000000*q ∧
  (∀ j a,((Q.coeff j).coeff a).natDegree≤289002126*q) ∧
  weightedSupportDegree Q wY≤9144421551 ∧
  (∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0) ∧
  (∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(1005:ℤ)*((Az z).card-(A6430:ℤ))≤142507499)
private theorem band_tight_bounds (wf n0 n1 v E B:ℤ) (hn0:0≤n0) (hn1:0≤n1) (hv:0≤v) (hE:0≤E) (hB:0≤B)
  (hZ:2097176+16*v+E+4*B≤8*(wf-5242874)+12*n0+7*n1)
  (hband:23*(wf-5242874)+80*n0+167*n1+80*(8*(wf-5242874)+12*n0+7*n1-2097176)≤20971520+780*v ∧ 12*(wf-5242874)+20*n0+21*(n1+(8*(wf-5242874)+12*n0+7*n1-2097176))≤8388608+128*v ∧ 1*n1+2*E+16*v+2*B≤512+(8*(wf-5242874)+12*n0+7*n1-2097176) ∧ 2*n1+2*E+16*v+2*B≤1024+(8*(wf-5242874)+12*n0+7*n1-2097176) ∧ 3*n1+2*E+16*v+2*B≤1536+(8*(wf-5242874)+12*n0+7*n1-2097176)):
  wf≤5551000∧v≤23000∧E≤91500:=by
 rcases hband with ⟨room,space,j1,j2,j3⟩<;>refine ⟨?_,?_,?_⟩<;>linarith
private theorem final_price64 (w reg ex3 ex2 wf c lineSum ordSum gap:ℤ)
  (hwt:w+1070*reg ≤
    2*(1005*(A6430:ℤ)+535*reg+240*ex2+585*ex3)-1+1352*(wf-1048574)+567500)
  (hord:(2*1005)*c+2*585*ex3+1352*ordSum≤ lineSum)
  (charge:gap=wf-1048574-ordSum)
  (hg:gap≤72500) (he:ex2≤91500):
  w-lineSum+2*1005*(c-(A6430:ℤ))≤142507499:=by
 linarith only[hwt,hord,charge,hg,he]
private theorem missed_trim49 (a r u e:ℕ)
  (z:a=plan6430.b*r+plan6430.u*u+plan6430.v*e):a=535*r+240*e:=by
 dsimp only[plan6430] at z
 simpa only [Nat.zero_mul,Nat.add_zero] using z
theorem exterior_jetcap1_certificate_6430 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5645500)
  (height:mixed q f.F≤42*q) (kcap: ∀ i,f.k i≤3)
  (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)≤504800)
  (deriv:B6407SmallGateOrdinary.DerivativeGate f)
  (evCap:B6407H16Total.exceptionalCount f+3*(three f).card≤244800)
  (vCap:(three f).card≤81600)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
  (agreement: ∀ t∈S,A6430≤(Az t).card)
  (floor:∀ t∈S,(25:ℤ)*11350≤(25:ℤ)*G_val f.WF f.k (Az t))
  (gap: ∀ t∈S,G_val f.WF f.k (Az t)<72501)
  {z:K} (d:NativeAt f z (P z) (Az z))
  (s:KerD45Syzygy d.D) (mid:d.D.gj 1=0) (mzero:(f.F.coeff 1).coeff 2=0)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (band: ∀ outside:Finset (AlgebraicClosure K),
   (∀ x∈outside,(∀ i:I,B6407ExteriorNative.ι (BinaryIRSProfile.domain i)≠x) ∧
    ((d.D.gj 2).map B6407ExteriorNative.ι).eval x=0∧((d.D.gj 0).map B6407ExteriorNative.ι).eval x=0) →
   23*((d.D.W_F:ℤ)-5242874)+80*(d.D.n0:ℤ)+167*(d.D.n1:ℤ)+80*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)≤20971520+780*(d.D.n3:ℤ) ∧ 12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))≤8388608+128*(d.D.n3:ℤ) ∧ 1*(d.D.n1:ℤ)+2*((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+2*(outside.card:ℤ)≤512+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176) ∧ 2*(d.D.n1:ℤ)+2*((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+2*(outside.card:ℤ)≤1024+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176) ∧ 3*(d.D.n1:ℤ)+2*((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+2*(outside.card:ℤ)≤1536+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (stable:tax d.D=den.natDegree)
  (rho:K[X]) (pn:rho≠0) (away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0)
  (supply:ExteriorLoss6430 d.D rho.natDegree)
  (bad:Finset K) (badCard:bad.card≤1000000000*q)
  (units: ∀ t∈S,t ∉ bad→IsCoprime rho (((evalZContact f.F t).coeff 1).eval (P t)))
  (jetFactor:NativeExteriorFactor6430 f den rho):
  JetCap1Certificate6430 u₀ u₁ q S P Az:=by
 have dcap: ∀ i,d.D.k i≤3:=fun i=> d.orders.symm ▸ kcap i
 obtain ⟨c0,c1,_,c3⟩:=same_counts d kcap
 have hExEq:B6407H16Total.exceptionalCount f=exceptional d.D:=B6407H16Total.exceptional_eq_native d
 have h3eq:(three f).card=count f.k 3:=rfl
 have hPlaneD:(d.D.W_F-5242874)+2*(d.D.n0+d.D.n1)≤504800:=by
  rw[d.weight,c0,c1];exact plane
 have hEvD:exceptional d.D+3*d.D.n3≤244800:=by
  rw[← hExEq,c3,← h3eq];exact evCap
 obtain ⟨B,_,countB,common⟩:=supply
 have hZ:=B6430ZeroMiddleDirect.zero_middle_exterior_row s mid dcap R T normal B common
 have hwD:5242874≤ d.D.W_F:=by rw[d.weight];exact wfLo
 have taxB:tax d.D≤ rho.natDegree+d.D.n0+finiteOnes d.D+exceptional d.D+d.D.n3+B.card:=countB
 have hDegG2:(d.D.gj 2).natDegree≤ d.D.W_F-5242874:=by
  have h:=d.D.natDegree_gj_le 2
  have hw5:(2*((2:Fin 3):ℕ)+1)*wY=5242875:=by decide
  rw[hw5] at h
  have hsub:d.D.W_F+1-5242875=d.D.W_F-5242874:=Nat.succ_sub_succ d.D.W_F 5242874
  exact hsub ▸ h
 have hzt:tax d.D≤ d.D.W_F-5242874:=by
  have hden:(denominator (d.D.gj 2)).natDegree≤(d.D.gj 2).natDegree:=by
   obtain ⟨g,gn,_,fact⟩:=B6407ExteriorHasse.denominator_factor (d.D.gj 2) d.D.g2_ne_zero
   have hdn:denominator (d.D.gj 2)≠0:=fun h=> d.D.g2_ne_zero (by simpa [h] using fact.symm)
   have hd:=congrArg Polynomial.natDegree fact
   rw[Polynomial.natDegree_mul gn hdn] at hd
   omega
  exact hden.trans hDegG2
 have hpass:ExteriorLowerPass6430 (nativeProfile d den.natDegree) rho.natDegree:=by
  apply exterior_pass_of_direct_row (nativeProfile d den.natDegree) rho.natDegree B.card
  ·exact Int.natCast_nonneg _
  ·simp only[nativeProfile,d.weight];omega
  ·simp only[nativeProfile];rw[d.weight];omega
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact_mod_cast finiteOnes_le d.D
  ·simp only[nativeProfile];omega
  ·simp only[nativeProfile,← stable];rw[d.weight] at hzt ⊢;omega
  ·simp only[nativeProfile,← stable];unfold exceptional finiteOnes at taxB;omega
  ·simp only[nativeProfile]
   have hw:5242874≤ d.D.W_F:=by rw[d.weight];exact wfLo
   have h1:((d.D.W_F-5242874:ℕ):ℤ)+2*((d.D.n0:ℤ)+d.D.n1)≤504800:=by
    exact_mod_cast hPlaneD
   rwa [Nat.cast_sub hw] at h1
  ·unfold B6407SmallGateOrdinary.DerivativeGate at deriv
   simp only[nativeProfile,d.weight,c0,c1]
   omega
  ·exact band B common
  ·simp only[nativeProfile];unfold exceptional at hEvD;exact_mod_cast hEvD
 have hsurp:=surplus_of_exterior_pass6430 hq f height d kcap den red rho wfHi hpass
 have hH:mixed q f.F≤ q*plan6430.seed:=
  height.trans (by simpa only [Nat.mul_comm 42 q] using Nat.mul_le_mul_left q (by decide:42≤ plan6430.seed))
 have hwf:wY-1≤ f.WF:=(by decide:wY-1≤5242874).trans wfLo
 obtain ⟨Q,Eold,qn,qd,lossOld,seed,wt,ord,capture⟩:=
  model_exterior_capture_gen plan6430 rfl (by decide) (by decide) (spatialCap6430 f) 701
   f mzero den red hH hwf rho pn away jetFactor
   (by rw[show 2*701=1402 by decide];exact hsurp)
 have qd':Q.natDegree≤8552:=qd.trans (by decide:plan6430.J+4*plan6430.s≤8552)
 let E:=Eold ∪ bad
 have hLoss:E.card≤2097152*(42*q)+1000000000*q:=
  (Finset.card_union_le Eold bad).trans
   (Nat.add_le_add (lossOld.trans (Nat.mul_le_mul_left 2097152 height)) badCard)
 have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree≤289002126*q:=by
  intro j a
  have h2:q*plan6430.seed+plan6430.s*mixed q f.F≤289002126*q:=by
   change q*288943242+1402*mixed q f.F≤289002126*q;omega
  exact (seed j a).trans h2
 have hEx2Eq:(ex2 f).card=B6407H16Total.exceptionalCount f:=by
  have same:nativeExceptionalTwoSites d.D=ex2 f:=(native_representative_marker_sites d).2
  rw[← same,nativeExceptionalTwoSites_fibre]
  exact (B6407H16Total.exceptional_eq_native d).symm
 have hms:(∑ i,missed plan6430 f i)=535*(regular f).card+240*(ex2 f).card:=by
  exact missed_trim49 _ _ _ _ (missed_sum_r0 plan6430 rfl f kcap)
 have hbase3000:plan6430.base=930:=by decide
 have hw1:wY-1=1048574:=by decide
 have htight:(f.WF:ℤ)≤5551000∧((three f).card:ℤ)≤23000∧((ex2 f).card:ℤ)≤91500:=by
  have hb:=band_tight_bounds d.D.W_F d.D.n0 d.D.n1 d.D.n3 (B6407H16Total.nativeExceptional d.D) B.card
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by unfold exceptional finiteOnes at taxB;omega) (band B common)
  rw[d.weight] at hb
  have hEx2D:(ex2 f).card=B6407H16Total.nativeExceptional d.D:=by rw[hEx2Eq];exact hExEq
  rw[hEx2D,h3eq,←c3];exact hb
 have hwtZ:(weightedSupportDegree Q wY:ℤ)+1070*((regular f).card:ℤ) ≤
    2*(1005*(A6430:ℤ)+535*((regular f).card:ℤ)+240*((ex2 f).card:ℤ)+
       585*((three f).card:ℤ))-1+1352*((f.WF:ℤ)-1048574)+567500:=by
  have hfl:1048574≤f.WF:=by omega
  rw[hw1] at wt
  have hs:=Int.ofNat_le.mpr wt
  push_cast [Nat.cast_sub hfl] at hs
  rw[spatial_formula64 f wfHi,←Nat.cast_sum,hms] at hs
  push_cast at hs
  linarith only[hs]
 have hWmax:weightedSupportDegree Q wY≤9144421551:=by
  unfold A6430 at hwtZ
  omega
 have hRoot: ∀ t∈S,t ∉ E→BCHKSSubstitutionVanish.triEval Q t (P t)=0:=by
  intro t ht he
  obtain ⟨b⟩:=native t ht
  have pd:(P t).natDegree≤ wY:=b.message ▸ b.D.hPdeg
  have eq:evalContact (evalZContact f.F t) (P t)=0:=by
   rw[← b.message,← b.contact]
   unfold B6407Table4Common.KerD45Data.F
   exact b.D.hFvan
  have fit (i:I):i∈Az t↔(P t).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval t:=by
   rw[eval_linePow,← b.fitSet,b.fullFits,b.message,b.received]
  exact capture t (fun h=> he (Finset.mem_union_left _ h)) (P t) (Az t) pd eq fit
   (units t ht (fun h=> he (Finset.mem_union_right _ h))) (load_tilt64 plan6430 rfl b kcap
     (agreement t ht) 11350 (spatialCap6430 f) (floor t ht) (spatial_formula64 f wfHi))
 have hDef: ∀ t∈S,(weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az t,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(1005:ℤ)*((Az t).card-(A6430:ℤ))≤142507499:=by
  intro t ht
  obtain ⟨b⟩:=native t ht
  have hg:G_val f.WF f.k (Az t)≤72500:=by have:=gap t ht;omega
  have hcharge:=B6407BetaMarked.charge_identity b kcap
  have hord:=order_sum_zm plan6430 rfl rfl b kcap
   (fun i=> lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) ord
  have hE2le:((ex2 f).card:ℤ)≤91500:=htight.2.2
  change (2*(1005:ℤ))*((Az t).card:ℤ)+2*(585:ℤ)*((three f).card:ℤ) +
   (1352:ℤ)*_≤_ at hord
  exact final_price64 _ _ _ _ _ _ _ _ _ hwtZ hord hcharge hg hE2le
 exact ⟨Q,E,qn,qd',hLoss,hSeed,hWmax,hRoot,hDef⟩
theorem native_jetcap1_certificate_6430 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5645500)
  (height:mixed q f.F≤42*q)
  (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)≤504800)
  (deriv:B6407SmallGateOrdinary.DerivativeGate f)
  (evCap:B6407H16Total.exceptionalCount f+3*(three f).card≤244800)
  (vCap:(three f).card≤81600)
  (geom:B6407SmallGateOrdinary.Geometry f)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
  (agreement: ∀ t∈S,A6430≤(Az t).card)
  (U:Finset K) (sub:U⊆S)
  (floor:∀ t∈U,(25:ℤ)*11350≤(25:ℤ)*G_val f.WF f.k (Az t))
  (gap: ∀ t∈U,G_val f.WF f.k (Az t)<72501)
  {z:K} (hz:z∈S) (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (s:KerD45Syzygy d.D) (mid:d.D.gj 1=0) (clean:MiddleStable f z)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (band: ∀ outside:Finset (AlgebraicClosure K),
   (∀ x∈outside,(∀ i:I,B6407ExteriorNative.ι (BinaryIRSProfile.domain i)≠x) ∧
    ((d.D.gj 2).map B6407ExteriorNative.ι).eval x=0∧((d.D.gj 0).map B6407ExteriorNative.ι).eval x=0) →
   23*((d.D.W_F:ℤ)-5242874)+80*(d.D.n0:ℤ)+167*(d.D.n1:ℤ)+80*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)≤20971520+780*(d.D.n3:ℤ) ∧ 12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))≤8388608+128*(d.D.n3:ℤ) ∧ 1*(d.D.n1:ℤ)+2*((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+2*(outside.card:ℤ)≤512+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176) ∧ 2*(d.D.n1:ℤ)+2*((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+2*(outside.card:ℤ)≤1024+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176) ∧ 3*(d.D.n1:ℤ)+2*((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+2*(outside.card:ℤ)≤1536+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (stable:tax d.D=den.natDegree)
  (large:1000000<S.card):
  JetCap1Certificate6430 u₀ u₁ q U P Az:=by
 let use (t:K) (ht:t∈S):NativeAt f t (P t) (Az t):=
  if eq:t=z then eq ▸ d else (native t ht).some
 have anchor:use z hz=d:=by simp[use]
 have low':LowRepresentative (use z hz):=anchor.symm ▸ low
 have mid':(use z hz).D.gj 1=0:=anchor.symm ▸ mid
 obtain ⟨z₁,h₁,sep⟩:=Finset.exists_mem_ne (s:=S) (by omega) z
 have big:2*(f.WF-5242874)<S.card:=by omega
 have many:mixed q f.F+(f.WF-5242874)/3<S.card:=by rcases hq with rfl | rfl<;>omega
 obtain ⟨rho,mon,degree,simple,countSup,points⟩:=
  native_exterior_family6430 hq S P Az use hz h₁ sep.symm low' geom clean mid' big many den red
 rw[anchor] at degree countSup points
 have mzero:=d.generic_middle_zero clean mid
 obtain ⟨bad,price,units⟩:=native_exterior_units6411 S P Az use z d mzero rho mon
  (fun x hx=> ⟨(points x hx).2.1,(points x hx).2.2.2.1⟩)
 have dmax:=d.D.natDegree_gj_le 2
 change (d.D.gj 2).natDegree≤ d.D.W_F+1-5242875 at dmax
 rw[d.weight] at dmax
 have dr:rho.natDegree≤402626:=by omega
 have cm:rho.natDegree*mixed q f.F≤402626*(42*q):=Nat.mul_le_mul dr height
 have reserve:402626*(42*q)≤1000000000*q:=by
  rw[← Nat.mul_assoc];exact Nat.mul_le_mul_right q (by decide)
 have away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0:=by
  intro i zeros
  have mapped:(rho.map (algebraMap K (AlgebraicClosure K))).eval
    (algebraMap K (AlgebraicClosure K) (BinaryIRSProfile.domain i))=0:=by
   rw[eval_map_apply,zeros,map_zero]
  exact (points _ mapped).1 i rfl
 have jfac:NativeExteriorFactor6430 f den rho:=by
  intro u capU tests
  exact native_exterior_factor_jetcap1 f den red mzero
   (spatialCap6430 f+2*701*rho.natDegree) plan6430.s (q*plan6430.seed) plan6430.J 701
   rho mon simple (fun x hx=> (points x hx).2.2) u capU tests
 have kcap: ∀ i,f.k i≤3:=fun i=> d.orders ▸ low.orderCap i
 exact exterior_jetcap1_certificate_6430 hq f wfLo wfHi height kcap plane deriv evCap vCap U P Az
  (fun t ht=>native t (sub ht)) (fun t ht=>agreement t (sub ht)) floor gap d s mid mzero R T normal band den red stable rho mon.ne_zero away
  countSup bad (price.trans (cm.trans reserve)) (fun t ht=>units t (sub ht)) jfac
