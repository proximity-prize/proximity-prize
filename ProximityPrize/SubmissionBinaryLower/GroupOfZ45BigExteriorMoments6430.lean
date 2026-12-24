import ProximityPrize.SubmissionBinaryLower.Z43Native
import ProximityPrize.SubmissionBinaryLower.Z45ExteriorCommon49

set_option Elab.async false
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.B6445Small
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
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
/-! ### Plan Constants, `64.63` P64 Allowance Receipt, and Moment Receipts -/
def sourceMoments6430R53:Fin 8→ℕ:= ![12701851,49152989170,2192102520,51540580633922770,237770940380156116140,15079282245275230870,14380741601720,2587230044120]
private theorem srcPrefix1759:
  affineMoments 1048575 2360 5380 2361 = ![2788341,4386989840,0,4600085677983080,8143301671449547370,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem srcPrefix6445:
  affineMoments 1048575 2360 5380 5381 = ![9917051,31978662650,0,33532015584632830,125805578169701008070,0,0,0]:=by
 apply extendPairReceipt 1048575 2360 5380 2361 1510 0 2360 0 2361 0 0 (by decide) _ _ srcPrefix1759
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem source6430_receiptR53:
  affineMoments 1048575 2360 5380 7741=sourceMoments6430R53:=by
 apply extendPairReceipt 1048575 2360 5380 5381 1180 1 2359 2 2359 2 (-2) (by decide) _ _ srcPrefix6445
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
def cofactorMoments6430R53:Fin 8→ℕ:= ![12687032,49063925764,2189317720,51447190996802552,237183280309015856984,15049795363274013650,14352620686600,2582848623880]
private theorem cofPrefix1758:
  affineMoments 1048575 2359 5376 2360 = ![2785980,4381417880,0,4594243062812060,8129513099645940170,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofPrefix6440:
  affineMoments 1048575 2359 5376 5376 = ![9902232,31903523244,0,33453226303027812,125397930752008841094,0,0,0]:=by
 apply extendPairReceipt 1048575 2359 5376 2360 1508 0 2359 0 2360 0 0 (by decide) _ _ cofPrefix1758
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofPrefix6441:
  affineMoments 1048575 2359 5376 5377 = ![9904591,31916205228,0,33466524311619351,125469420846196954758,0,0,0]:=by
 rw[show (5377:ℕ)=5376+1 by decide,momentsNext,cofPrefix6440]
 decide +kernel
private theorem cofPrefix8197:
  affineMoments 1048575 2359 5376 7735 = ![12687031,49063918029,2189315361,51447182886077286,237183217572555924474,15049776230073111156,14352602439735,2582843058999]:=by
 apply extendPairReceipt 1048575 2359 5376 5377 1179 1 2359 2 2357 2 (-2) (by decide) _ _ cofPrefix6441
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem cofactor6430_receiptR53:
  affineMoments 1048575 2359 5376 7736=cofactorMoments6430R53:=by
 rw[show (7736:ℕ)=7735+1 by decide,momentsNext,cofPrefix8197]
 decide +kernel
theorem exterior_corners6430R53 (t n₀ n₁ v E z r B:ℤ)
  (h₀:0≤n₀) (h₁:0≤n₁) (hv:0≤v) (hE:0≤E) (hr:0≤r) (hb:0≤B)
  (upper:t≤398826) (hzt:z≤t) (supply:z≤r+n₀+v+E+n₁+B)
  (band:133*(8*t+12*n₀+7*n₁-2097176)+214*n₁+68*n₀≤21555000+1040*v∧(2*n₁+2*E+16*v+4*B≤(8*t+12*n₀+7*n₁-2097176)∨(2*n₁+2*E+16*v+2*B≤2090+(8*t+12*n₀+7*n₁-2097176)∧3*n₁+2*E+16*v+2*B≤4550+(8*t+12*n₀+7*n₁-2097176))∨93*n₁+32*(2*E+16*v+4*B)≤35*(8*t+12*n₀+7*n₁-2097176)))
  (cost:2097176+16*v+E+4*B≤8*t+12*n₀+7*n₁):
  0 < -2775289090517791527074+10605557550069148*t+18225356391840468*n₀+8939979687168352*n₁-10939798820299706*v-115044045848172*E-2327910545514280*z+2325514570358680*r ∧
  0 < -2775875664300424317522+10605557080648964*t+18225544957121174*n₀+8940168663435142*n₁-10939263664592956*v-114903752206100*E-2327991550269920*z+2323811536264920*r ∧
  0 < -2776124642450400813302+10605476075893324*t+18225731043026774*n₀+8940354749340742*n₁-10939263664592956*v-114729000436500*E-2327829437721040*z+2323568367528920*r ∧
  0 < -5550578177715871601154+21211115087451264*t+36450712761878770*n₀+17879959363642270*n₁-21879597627512436*v-230088091558622*E-4655821088243760*z+4651029137934920*r ∧
  0 < -5551751325281137182050+21211114148610896*t+36451089892440182*n₀+17880337316175850*n₁-21878527316098936*v-229807504274478*E-4655983097755040*z+4647623069747400*r ∧
  0 < -5552249281581090173610+21210952139099616*t+36451462064251382*n₀+17880709487987050*n₁-21878527316098936*v-229458000735278*E-4655658872657280*z+4647136732275400*r :=by
 rcases band with ⟨_,band|⟨band,extra⟩|band⟩<;>refine ⟨?_,?_,?_,?_,?_,?_⟩<;>linarith
abbrev plan6430:Plan:=⟨2627,2360,903,5380,0,835940720,0,0,55⟩
def jetcap1Witness (q:ℕ):CapWitness:=
 ⟨true,692,11202147124,90,170,429115,7091242439,(if q=1 then 18291292411 else 33038042224),0,0⟩
def cornerH6430 (q:ℕ) (c:Fin 3):ℕ:= ![5*q,42*q,42*q] c
def cornerS6430 (q:ℕ) (c:Fin 3):ℕ:= ![0,0,37*q] c
private theorem loc_1723_2359:
  rankKerD 1723 2359=4357653084∧localMoment 1723 2359=9259440248877:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_1724_2359:
  rankKerD 1724 2359=4363206950∧localMoment 1724 2359=9273808520875:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_1724_2360:
  rankKerD 1724 2360=4364693900∧localMoment 1724 2360=9279025732775:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_1777_2359:
  rankKerD 1777 2359=4663430856∧localMoment 1777 2359=10057579621656:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_1779_2360:
  rankKerD 1779 2360=4676569970∧localMoment 1779 2360=10093634763395:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2624_2359:
  rankKerD 2624 2359=11135942440∧localMoment 2624 2359=29716282565690:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2625_2359:
  rankKerD 2625 2359=11145546195∧localMoment 2625 2359=29748789821310:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2627_2360:
  rankKerD 2627 2360=11168255518∧localMoment 2627 2360=29828158966782:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
def primaryCoeff6430 (c:Fin 6):ℤ × ℤ × ℤ:=
 ![(1486950,4363206950,-5217211900),
  (7040816,4357653084,-19585483898),
  (7040816,4357653084,-19585483898),
  (22709323,11145546195,-79369145472),
  (13139114,4663430856,-36055141739),
  (32313078,11135942440,-111876401092)] c
def regularUnits6430:Fin 6→ℤ:= ![0,0,0,3060267,0,0]
def tailColumns6430:Fin 6→ℤ:= ![0,0,0,0,132825,0]
def tailSpectral6430:Fin 6→ℤ:= ![0,0,0,0,1049882295,0]
def exteriorUnits6430:ℕ:=16095200
theorem exteriorUnits_eq6430:
  (∑ i:Fin 1180,(plan6430.J+3*plan6430.s+2*i.val+1))=exteriorUnits6430:=by
 have total (a:ℕ):(∑ i:Fin 1180,(a+2*i.val+1))=1180*(a+1)+2*(1180*1179/2):=by
  have eq (i:Fin 1180):a+2*i.val+1=(a+1)+2*i.val:=by omega
  simp only[eq,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul]
  rw[Finset.sum_fin_eq_sum_range]
  have cutEq:(∑ i∈Finset.range 1180,if h:i<1180 then (⟨i,h⟩:Fin 1180).val else 0) =
    ∑ i∈Finset.range 1180,i:=by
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
  (∑ i∈Finset.range 55,(((((2360:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ))))=132825:=by
 have h:=sum_range_quad6430 55 2361 2 0
 have eq:(∑ i∈Finset.range 55,(((((2360:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ)))) =
   ∑ i∈Finset.range 55,((2361:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[eq]
 generalize (∑ i∈Finset.range 55,((2361:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem tail_spec_395:
  (∑ i∈Finset.range 55,
   (((((2360:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((5380+2360:ℕ):ℤ)+5*i+1)))) =
   1049882295:=by
 have h:=sum_range_quad6430 55 18276501 29648 12
 have eq:(∑ i∈Finset.range 55,
   (((((2360:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((5380+2360:ℕ):ℤ)+5*i+1)))) =
   ∑ i∈Finset.range 55,((18276501:ℤ)+(29648:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[eq]
 generalize (∑ i∈Finset.range 55,((18276501:ℤ)+(29648:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)))=v at h ⊢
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
    loc_1723_2359.1,loc_1723_2359.2,
    loc_1724_2359.1,loc_1724_2359.2,
    loc_1724_2360.1,loc_1724_2360.2,
    loc_1777_2359.1,loc_1777_2359.2,
    loc_1779_2360.1,loc_1779_2360.2,
    loc_2624_2359.1,loc_2624_2359.2,
    loc_2625_2359.1,loc_2625_2359.2,
    loc_2627_2360.1,loc_2627_2360.2] <;>
   ring
 have hr:regularDebt plan6430 q H c =
   regularUnits6430 c*(q*plan6430.seed+(plan6430.s:ℤ)*H+1):=by
  fin_cases c
  ·simp[regularDebt,regularUnits6430]
  ·simp[regularDebt,regularUnits6430,Plan.base,classPrimary,classMiss]
  ·simp[regularDebt,regularUnits6430]
  ·change (Fintype.card (B6402RegularSystem.Tests 2627 2360 903 5380
    (q*835940720+2360*H)):ℤ)=3060267*((q:ℤ)*835940720+2360*H+1)
   rw[B6402RegularSystem.card_tests 2627 2360 903 5380 _ (by decide) (by decide)]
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
  ·change tailBillZ50 2360 (5380+2360) (q*835940720) H 55 1 =
    132825*((q:ℤ)*835940720+1)+1049882295*H
   rw[tailBill_linear6430,tail_col_395,tail_spec_395]
   push_cast;ring
  ·simp[tailDebtZ50,tailColumns6430,tailSpectral6430]
 rw[hp,hr,ht]
 ring
def planWidth6430 (n:Fin 6→ℤ):ℤ:=
 2*((plan6430.base:ℤ)*A6430+(∑ c,n c*classMiss plan6430 c) +
  ((plan6430.b:ℤ)+plan6430.boost)*n 5)-1
def rawMargin6430 (q H h:ℕ) (a:Profile):ℤ:=
 let W:=planWidth6430 a.counts
 let T:ℤ:=q*plan6430.seed
 momentFormula sourceMoments6430R53 W T q h a.tau 1 -
  momentFormula cofactorMoments6430R53 (W-a.wf) (T-H) q h a.tau 2 -
  2*debtFormula6430 q H a.counts
def exteriorDelta6430 (q H h:ℕ):ℤ:=
 let T:ℤ:=q*plan6430.seed
 2360*(exteriorSlope6412 sourceMoments6430R53 T q h -
     exteriorSlope6412 cofactorMoments6430R53 (T-H) q h) -
 2*(exteriorUnits6430:ℤ)*(T+(plan6430.s:ℤ)*H+1)
def exteriorRaw6430 (q H h:ℕ) (a:Profile) (r:ℤ):ℤ:=
 rawMargin6430 q H h a+exteriorDelta6430 q H h*r
def ExteriorLowerPass6430 (a:Profile) (r:ℤ):Prop:=
 let W:=planWidth6430 a.counts+2360*r
 1048575*((plan6430.J:ℤ)+plan6430.s)+a.tau*plan6430.s≤ W ∧
 1048575*((plan6430.J:ℤ)+plan6430.s-5)+a.tau*(plan6430.s-1)≤ W-a.wf ∧
 ∀ q:ℕ,q=1∨q=2 → ∀ c:Fin 3,
  0<exteriorRaw6430 q (cornerH6430 q c) (cornerS6430 q c) a r
theorem exterior_pass_of_direct_row (a:Profile) (r B:ℤ) (hb:0≤ B) (upper:a.wf≤5641700)
  (ht:0≤ a.wf-5242874) (hn0:0≤ a.n0) (hn1:0≤ a.n1) (hv:0≤ a.n3)
  (hE:0≤ a.e2) (_hf:0≤ a.e1) (hr:0≤ r) (hfle:a.e1≤ a.n1)
  (hZ:2097176+16*a.n3+a.e2+4*B≤8*(a.wf-5242874)+12*a.n0+7*a.n1)
  (hzt:a.tau≤ a.wf-5242874)
  (hzsup:a.tau≤ r+a.n0+a.n3+a.e2+a.e1+B)
  (hplane:(a.wf-5242874)+2*(a.n0+a.n1)≤501248)
  (hderiv:3*(a.wf-5242874)+4*(a.n0+a.n1)<1048576+2*a.n3)
  (band:133*(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176)+214*a.n1+68*a.n0≤21555000+1040*a.n3∧(2*a.n1+2*a.e2+16*a.n3+4*B≤(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176)∨(2*a.n1+2*a.e2+16*a.n3+2*B≤2090+(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176)∧3*a.n1+2*a.e2+16*a.n3+2*B≤4550+(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176))∨93*a.n1+32*(2*a.e2+16*a.n3+4*B)≤35*(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176)))
  (hEv:a.e2+3*a.n3≤237600):
  ExteriorLowerPass6430 a r:=by
 set t:ℤ:=a.wf-5242874
 have hwf:a.wf=t+5242874:=by dsimp[t];ring
 have hWexp:planWidth6430 a.counts =
   8883117791-1806*(a.n0+a.n1)-1696*a.e2:=by
  unfold planWidth6430 Profile.counts plan6430 Plan.base classMiss A6430
  rw[Fin.sum_univ_six]
  simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
  ring
 refine ⟨?_, ?_, ?_⟩
 ·
  dsimp only
  rw[hWexp]
  change 1048575*((5380:ℤ)+2360)+a.tau*2360≤_
  rcases band with ⟨b,t|⟨t,ex⟩|t⟩<;>linarith
 ·
  dsimp only
  rw[hWexp,hwf]
  change 1048575*((5380:ℤ)+2360-5)+a.tau*(2360-1)≤_
  rcases band with ⟨b,t|⟨t,ex⟩|t⟩<;>linarith
 ·have all:=exterior_corners6430R53 t a.n0 a.n1 a.n3 a.e2 a.tau r B hn0 hn1 hv hE hr hb
   (by linarith only[hwf,upper]) hzt (by linarith only[hzsup,hfle]) band hZ
  obtain ⟨c0,c1,c2,c3,c4,c5⟩:=all
  intro q hq c
  rcases hq with rfl | rfl<;>fin_cases c
  ·have hval:exteriorRaw6430 1 (cornerH6430 1 0) (cornerS6430 1 0) a r =
     -2775289090517791527074+10605557550069148*t+18225356391840468*a.n0+8939979687168352*a.n1-10939798820299706*a.n3-115044045848172*a.e2-2327910545514280*a.tau+2325514570358680*r :=by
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
     -2775875664300424317522+10605557080648964*t+18225544957121174*a.n0+8940168663435142*a.n1-10939263664592956*a.n3-114903752206100*a.e2-2327991550269920*a.tau+2323811536264920*r :=by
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
     -2776124642450400813302+10605476075893324*t+18225731043026774*a.n0+8940354749340742*a.n1-10939263664592956*a.n3-114729000436500*a.e2-2327829437721040*a.tau+2323568367528920*r :=by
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
     -5550578177715871601154+21211115087451264*t+36450712761878770*a.n0+17879959363642270*a.n1-21879597627512436*a.n3-230088091558622*a.e2-4655821088243760*a.tau+4651029137934920*r :=by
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
     -5551751325281137182050+21211114148610896*t+36451089892440182*a.n0+17880337316175850*a.n1-21878527316098936*a.n3-229807504274478*a.e2-4655983097755040*a.tau+4647623069747400*r :=by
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
     -5552249281581090173610+21210952139099616*t+36451462064251382*a.n0+17880709487987050*a.n1-21878527316098936*a.n3-229458000735278*a.e2-4655658872657280*a.tau+4647136732275400*r :=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430R53,cofactorMoments6430R53,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 2 (cornerH6430 2 2) (cornerS6430 2 2) a r
   rw[hval];exact c5
end ProximityPrize.SubmissionBinaryLower.B6445Small
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6445Small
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
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] rankKerD localMoment
section
noncomputable def spatialCap6430 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(plan6430.base*A6430+(∑ i,missed plan6430 f i) +
  (plan6430.b+plan6430.boost)*(three f).card)-1
def NativeExteriorSurplus6430 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (d:K[X][X]) (rho:K[X]):Prop:=
 let S:=plan6430.s
 let J:=plan6430.J
 let T:=q*plan6430.seed
 let H:=mixed q f.F
 let W:=spatialCap6430 f+2360*rho.natDegree
 let R:= ↥(regularSites f)
 let E:= ↥(exceptionalSites f)
 (∑ i,Fintype.card (Seeds (primary plan6430 f i) S q T)) +
  (∑ i:R,Fintype.card (B6402RegularSystem.Tests (primaryTest plan6430 f i.val) S (missed plan6430 f i.val) J (T+S*H))) +
  Fintype.card (ExceptionalRows49 E S (J+S) T H (fun e=> missed plan6430 f e.val)) +
  Fintype.card (ExteriorTests2 1180 J S (T+S*H) rho.natDegree) +
  Fintype.card (GradedSlots wY (W-f.WF) (S-1) q (T-H) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY W S q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary plan6430 f i-f.k i) (S-1) q (T-H))) +
  Fintype.card (ExceptionalColumns49 E S (J+S) T H (fun e=> missed plan6430 f e.val) (fun e=> tailDegree f e.val))
def NativeExteriorFactor6430 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (d:K[X][X]) (rho:K[X]):Prop:=
 ∀ u:Global K wY (spatialCap6430 f+2*1180*rho.natDegree) plan6430.s q (q*plan6430.seed),
  (changedOrdinate (shearRatio d) (source q (q*plan6430.seed) u)).natDegree≤ plan6430.J →
  exteriorTests2 f.F rho 1180 plan6430.J (q*plan6430.seed+plan6430.s*mixed q f.F) u=0 →
  spatialEmbed6411 (rho^(2*1180))∣resultant f.F (source q (q*plan6430.seed) u) 1 plan6430.s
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
  have lhs:=moments_line6430 sourceMoments6430R53 q H h (planWidth6430 a.counts)
   (q*plan6430.seed) a.tau 1 0
  have rhs:=moments_line6430 cofactorMoments6430R53 q H h (planWidth6430 a.counts-a.wf)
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
  (cap: ∀ i,f.k i≤3):
  (spatialCap6430 f:ℤ)=planWidth6430 (fun c=> classCount f c):=by
 exact width_gen49 plan6430 (by decide) (missed plan6430 f) (pointClass f) (classCount f) (three f)
  (fun i=> (classify_site plan6430 f i (cap i)).2.1) (sum_class f (classMiss plan6430))
  (class_counts f cap).2.2.2.2.2.symm
theorem surplus_of_exterior_pass6430 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (height:mixed q f.F≤42*q)
  {z:K} {P:K[X]} {Az:Finset I} (native:NativeAt f z P Az)
  (cap: ∀ i,f.k i≤3) (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (rho:K[X]) (pass:ExteriorLowerPass6430 (nativeProfile native d.natDegree) rho.natDegree):
  NativeExteriorSurplus6430 f d rho:=by
 let p:=plan6430
 let H:=mixed q f.F
 let h:=seedDegree d
 let tau:=d.natDegree
 let r:=rho.natDegree
 let W:=spatialCap6430 f+2360*r
 let T:=q*p.seed
 let a:=nativeProfile native tau
 have wEq:(W:ℤ)=planWidth6430 a.counts+2360*(r:ℤ):=by
  dsimp only[W]
  push_cast
  rw[← counts_native6430 native cap tau,width_native6430 f cap]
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
  change rectangleDimension 1048575 W 2360 q (q*835940720) 5380 tau h 1 =
   momentFormula sourceMoments6430R53 W ((q:ℤ)*835940720) q h tau 1
  have ht:((q*835940720:ℕ):ℤ)=(q:ℤ)*835940720:=by push_cast;rfl
  rw[← ht]
  exact (rectangle_moment_formula 1048575 W 2360 q (q*835940720) 5380 tau h 1 (by decide) (by decide)).trans
   (congrArg (fun m=> momentFormula m W (q*835940720:ℕ) q h tau 1) source6430_receiptR53)
 have hcofEq:rectangleDimension 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h 2 =
   momentFormula cofactorMoments6430R53 ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2:=by
  change rectangleDimension 1048575 (W-f.WF) 2359 q (q*835940720-H) 5376 tau h 2 =
   momentFormula cofactorMoments6430R53 ((W:ℤ)-f.WF) ((q:ℤ)*835940720-H) q h tau 2
  have ht:((q*835940720-H:ℕ):ℤ)=(q:ℤ)*835940720-H:=by
   rw[Nat.cast_sub hT,Nat.cast_mul,Nat.cast_ofNat]
  rw[← Nat.cast_sub wle,← ht]
  exact (rectangle_moment_formula 1048575 (W-f.WF) 2359 q (q*835940720-H) 5376 tau h 2 (by decide) (by decide)).trans
   (congrArg (fun m=> momentFormula m (W-f.WF:ℕ) (q*835940720-H:ℕ) q h tau 2) cofactor6430_receiptR53)
 rw[hsrcEq] at src
 rw[hcofEq] at cof
 have hprim: ∀ i:I,primary p f i≤5500:=by
  intro i;unfold B6407ZeroMiddleHybrid.primary missed;dsimp only[p,plan6430,Plan.base];split_ifs<;>decide
 have debt:=native_debt_leZ50 p f cap H hT (by decide)
  (fun i=> by have:=hprim i;dsimp only[p,plan6430] at *;rcases hq with rfl | rfl<;>omega)
  (fun i=> by have:=hprim i;have:=Nat.sub_le (primary p f i) (f.k i);dsimp only[p,plan6430] at *;rcases hq with rfl | rfl<;>omega)
 have de:classDebtZ50 p q H (classCount f)≤ debtFormula6430 q H a.counts:=
  le_of_eq ((debt_formula_eq6430 q H (classCount f)).trans
   (congrArg (debtFormula6430 q H) (counts_native6430 native cap tau)))
 have debt':=le_trans debt de
 let extRows:=Fintype.card (ExteriorTests2 1180 p.J p.s (T+p.s*H) r)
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
 rw[gradedCount_card wY (spatialCap6430 f+2360*rho.natDegree-f.WF) (plan6430.s-1) q
   (q*plan6430.seed-mixed q f.F) (plan6430.J-4) d.natDegree (seedDegree d) (by decide:1<wY),
  gradedCount_card wY (spatialCap6430 f+2360*rho.natDegree) plan6430.s q
   (q*plan6430.seed) plan6430.J d.natDegree (seedDegree d) (by decide:1<wY)]
 dsimp only[p,T,H,h,tau,r,W,extRows,plan6430] at src cof debt' hpos' ⊢
 dsimp only[wY]
 apply Int.ofNat_lt.mp
 simp only[Nat.cast_add]
 linarith only[src,cof,debt',hpos']
end
section
def JetCap1Certificate6430 (u₀ u₁:I→K) (q:ℕ) (S:Finset K) (P:K→K[X]) (Az:K→Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤14820 ∧
  E.card≤2097152*(42*q)+1000000000*q ∧
  (∀ j a,((Q.coeff j).coeff a).natDegree≤836039840*q) ∧
  weightedSupportDegree Q wY≤15753136639 ∧
  (∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0) ∧
  (∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(1724:ℤ)*((Az z).card-(A6430:ℤ))≤180889999)
private theorem native_load6430 {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (agreement:A6430≤ Az.card):
  spatialCap6430 f < ∑ i,if i∈Az then 2*primary plan6430 f i else 2*missed plan6430 f i:=by
 exact load_gen49 f.k (missed plan6430 f) Az plan6430.base (plan6430.b+plan6430.boost) A6430
  (B6407BetaMarked.all_three_fits d) (by decide) agreement
private theorem band_tight_bounds (wf n0 n1 v E B:ℤ) (hn0:0≤n0) (hn1:0≤n1) (hv:0≤v) (hE:0≤E) (hB:0≤B)
  (hZ:2097176+16*v+E+4*B≤8*(wf-5242874)+12*n0+7*n1)
  (hband:133*(8*(wf-5242874)+12*n0+7*n1-2097176)+214*n1+68*n0≤21555000+1040*v∧
   (2*n1+2*E+16*v+4*B≤(8*(wf-5242874)+12*n0+7*n1-2097176)∨(2*n1+2*E+16*v+2*B≤2090+(8*(wf-5242874)+12*n0+7*n1-2097176)∧3*n1+2*E+16*v+2*B≤4550+(8*(wf-5242874)+12*n0+7*n1-2097176))∨
    93*n1+32*(2*E+16*v+4*B)≤35*(8*(wf-5242874)+12*n0+7*n1-2097176))):
  wf≤5545000∧v≤20000∧E≤89000:=by
 rcases hband with ⟨_,b|⟨b,e⟩|b⟩<;>refine ⟨?_,?_,?_⟩<;>linarith
private theorem final_price49 (w reg ex3 ex2 wf c lineSum ordSum gap:ℤ)
  (hwt:w+1806*reg ≤
    2*(1724*(A6430:ℤ)+903*reg+55*ex2 +
     903*ex3)-1+2360*(wf-1048574))
  (hord:(2*1724)*c+2*903*ex3+2360*ordSum≤ lineSum)
  (charge:gap=wf-1048574-ordSum)
  (hg:gap≤72500) (he:ex2≤89000):
  w-lineSum+2*1724*(c-(A6430:ℤ))≤180889999:=by
 linarith only[hwt,hord,charge,hg,he]
private theorem missed_trim49 (a r u e:ℕ)
  (z:a=plan6430.b*r+plan6430.u*u+plan6430.v*e):a=903*r+55*e:=by
 dsimp only[plan6430] at z
 simpa only [Nat.zero_mul,Nat.add_zero] using z
private theorem jetcap1_wmax_aux (w reg ex3 ex2 wf:ℕ) (hwf:wf≤5545000)
  (he:ex2≤89000) (hv:ex3≤20000)
  (h:w+2*903*reg ≤
   2*(1724*1477860+(903*reg+55*ex2)+(903+0)*ex3)-1 +
   2360*(wf-1048574)):w≤15753136639:=by
 have h1:wf-1048574≤4496426:=by omega
 have hpos:1≤2*(1724*1477860+(903*reg+55*ex2)+(903+0)*ex3):=
  Nat.le_trans (by decide : 1 ≤ 2*(1724*1477860))
   (Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
 have h2:=Nat.sub_add_cancel hpos
 linarith only[h,h1,h2,he,hv]
private theorem jetcap1_wtZ_aux (w reg ex3 ex2 wf:ℕ) (hwf:1048574≤ wf)
  (h:w+2*903*reg ≤
   2*(1724*1477860+(903*reg+55*ex2)+(903+0)*ex3)-1 +
   2360*(wf-1048574)):
  (w:ℤ)+1806*(reg:ℤ) ≤
   2*(1724*(1477860:ℤ)+903*(reg:ℤ)+55*(ex2:ℤ)+903*(ex3:ℤ))-1 +
   2360*((wf:ℤ)-1048574):=by
 have hx:1≤2*(1724*1477860+(903*reg+55*ex2)+(903+0)*ex3):=by
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
   (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _))
 zify [hwf,hx] at h
 linarith only[h]
/-  Core `64.50` single `JetCap1` payer: given ANY exterior locator package `(rho, bad, units, jetFactor)`
and the fourth normal form at anchor `d`, produces the full `JetCap1Certificate6430` at `A = 1,478,901`
with ZERO `ZeroMiddleCases`, ZERO `Witness`/`Remaining`, ZERO tangent/PM bounds. -/
theorem exterior_jetcap1_certificate_6430 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5641700)
  (height:mixed q f.F≤42*q) (kcap: ∀ i,f.k i≤3)
  (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)≤501248)
  (deriv:B6407SmallGateOrdinary.DerivativeGate f)
  (evCap:B6407H16Total.exceptionalCount f+3*(three f).card≤237600)
  (vCap:(three f).card≤79200)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
  (agreement: ∀ t∈S,A6430≤(Az t).card)
  (gap: ∀ t∈S,G_val f.WF f.k (Az t)<72501)
  {z:K} (hz:z∈S) (d:NativeAt f z (P z) (Az z))
  (s:KerD45Syzygy d.D) (mid:d.D.gj 1=0) (mzero:(f.F.coeff 1).coeff 2=0)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (band: ∀ outside:Finset (AlgebraicClosure K),
   (∀ x∈outside,(∀ i:I,B6407ExteriorNative.ι (BinaryIRSProfile.domain i)≠x) ∧
    ((d.D.gj 2).map B6407ExteriorNative.ι).eval x=0∧((d.D.gj 0).map B6407ExteriorNative.ι).eval x=0) →
   133*(8*(((d.D.W_F:ℤ)-5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)+214*(d.D.n1:ℤ)+68*(d.D.n0:ℤ)≤21555000+1040*(d.D.n3:ℤ)∧(2*(d.D.n1:ℤ)+2*((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ)≤(8*(((d.D.W_F:ℤ)-5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)∨(2*(d.D.n1:ℤ)+2*((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+2*(outside.card:ℤ)≤2090+(8*(((d.D.W_F:ℤ)-5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)∧3*(d.D.n1:ℤ)+2*((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+2*(outside.card:ℤ)≤4550+(8*(((d.D.W_F:ℤ)-5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))∨93*(d.D.n1:ℤ)+32*(2*((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ))≤35*(8*(((d.D.W_F:ℤ)-5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)))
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
 have hPlaneD:(d.D.W_F-5242874)+2*(d.D.n0+d.D.n1)≤501248:=by
  rw[d.weight,c0,c1];exact plane
 have hEvD:exceptional d.D+3*d.D.n3≤237600:=by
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
   have h1:((d.D.W_F-5242874:ℕ):ℤ)+2*((d.D.n0:ℤ)+d.D.n1)≤501248:=by
    exact_mod_cast hPlaneD
   rwa [Nat.cast_sub hw] at h1
  ·unfold B6407SmallGateOrdinary.DerivativeGate at deriv
   simp only[nativeProfile,d.weight,c0,c1]
   omega
  ·exact band B common
  ·simp only[nativeProfile];unfold exceptional at hEvD;exact_mod_cast hEvD
 have hsurp:=surplus_of_exterior_pass6430 hq f height d kcap den red rho hpass
 have hH:mixed q f.F≤ q*plan6430.seed:=
  height.trans (by simpa only [Nat.mul_comm 42 q] using Nat.mul_le_mul_left q (by decide:42≤ plan6430.seed))
 have hwf:wY-1≤ f.WF:=(by decide:wY-1≤5242874).trans wfLo
 obtain ⟨Q,Eold,qn,qd,lossOld,seed,wt,ord,capture⟩:=
  model_exterior_capture_gen plan6430 rfl (by decide) (by decide) (spatialCap6430 f) 1180
   f mzero den red hH hwf rho pn away jetFactor
   (by rw[show 2*1180=2360 by decide];exact hsurp)
 have qd':Q.natDegree≤14820:=qd.trans (by decide:plan6430.J+4*plan6430.s≤14820)
 let E:=Eold ∪ bad
 have hLoss:E.card≤2097152*(42*q)+1000000000*q:=
  (Finset.card_union_le Eold bad).trans
   (Nat.add_le_add (lossOld.trans (Nat.mul_le_mul_left 2097152 height)) badCard)
 have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree≤836039840*q:=by
  intro j a
  have h2:q*plan6430.seed+plan6430.s*mixed q f.F≤836039840*q:=by
   change q*835940720+2360*mixed q f.F≤836039840*q;omega
  exact (seed j a).trans h2
 have hEx2Eq:(ex2 f).card=B6407H16Total.exceptionalCount f:=by
  have same:nativeExceptionalTwoSites d.D=ex2 f:=(native_representative_marker_sites d).2
  rw[← same,nativeExceptionalTwoSites_fibre]
  exact (B6407H16Total.exceptional_eq_native d).symm
 have hms:(∑ i,missed plan6430 f i)=903*(regular f).card+55*(ex2 f).card:=by
  exact missed_trim49 _ _ _ _ (missed_sum_r0 plan6430 rfl f kcap)
 have hbase3000:plan6430.base=1724:=by decide
 have hw1:wY-1=1048574:=by decide
 have htight:(f.WF:ℤ)≤5545000∧((three f).card:ℤ)≤20000∧((ex2 f).card:ℤ)≤89000:=by
  have hb:=band_tight_bounds d.D.W_F d.D.n0 d.D.n1 d.D.n3 (B6407H16Total.nativeExceptional d.D) B.card
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by unfold exceptional finiteOnes at taxB;omega) (band B common)
  rw[d.weight] at hb
  have hEx2D:(ex2 f).card=B6407H16Total.nativeExceptional d.D:=by rw[hEx2Eq];exact hExEq
  rw[hEx2D,h3eq,←c3];exact hb
 have hWmax:weightedSupportDegree Q wY≤15753136639:=by
  unfold spatialCap6430 at wt
  rw[hms,hbase3000,hw1] at wt
  dsimp only[plan6430,A6430] at wt
  exact jetcap1_wmax_aux _ _ _ _ _ (by exact_mod_cast htight.1) (by exact_mod_cast htight.2.2) (by exact_mod_cast htight.2.1) wt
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
   (units t ht (fun h=> he (Finset.mem_union_right _ h))) (native_load6430 b (agreement t ht))
 have hDef: ∀ t∈S,(weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az t,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(1724:ℤ)*((Az t).card-(A6430:ℤ))≤180889999:=by
  intro t ht
  obtain ⟨b⟩:=native t ht
  have hg:G_val f.WF f.k (Az t)≤72500:=by have:=gap t ht;omega
  have hcharge:=B6407BetaMarked.charge_identity b kcap
  have hord:=order_sum_zm plan6430 rfl rfl b kcap
   (fun i=> lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) ord
  unfold spatialCap6430 at wt
  rw[hms,hbase3000,hw1] at wt
  dsimp only[plan6430,A6430] at wt
  have hfl:1048574≤ f.WF:=by omega
  have hwtZ:(weightedSupportDegree Q wY:ℤ)+1806*((regular f).card:ℤ) ≤
    2*(1724*(A6430:ℤ)+903*((regular f).card:ℤ)+55*((ex2 f).card:ℤ) +
     903*((three f).card:ℤ))-1+2360*((f.WF:ℤ)-1048574):=
   jetcap1_wtZ_aux _ _ _ _ _ hfl wt
  have hE2le:((ex2 f).card:ℤ)≤89000:=htight.2.2
  change (2*(1724:ℤ))*((Az t).card:ℤ)+2*(903:ℤ)*((three f).card:ℤ) +
   (2360:ℤ)*_≤_ at hord
  exact final_price49 _ _ _ _ _ _ _ _ _ hwtZ hord hcharge hg hE2le
 exact ⟨Q,E,qn,qd',hLoss,hSeed,hWmax,hRoot,hDef⟩
theorem native_jetcap1_certificate_6430 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5641700)
  (height:mixed q f.F≤42*q)
  (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)≤501248)
  (deriv:B6407SmallGateOrdinary.DerivativeGate f)
  (evCap:B6407H16Total.exceptionalCount f+3*(three f).card≤237600)
  (vCap:(three f).card≤79200)
  (geom:B6407SmallGateOrdinary.Geometry f)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
  (agreement: ∀ t∈S,A6430≤(Az t).card)
  (gap: ∀ t∈S,G_val f.WF f.k (Az t)<72501)
  {z:K} (hz:z∈S) (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (s:KerD45Syzygy d.D) (mid:d.D.gj 1=0) (clean:MiddleStable f z)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (band: ∀ outside:Finset (AlgebraicClosure K),
   (∀ x∈outside,(∀ i:I,B6407ExteriorNative.ι (BinaryIRSProfile.domain i)≠x) ∧
    ((d.D.gj 2).map B6407ExteriorNative.ι).eval x=0∧((d.D.gj 0).map B6407ExteriorNative.ι).eval x=0) →
   133*(8*(((d.D.W_F:ℤ)-5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)+214*(d.D.n1:ℤ)+68*(d.D.n0:ℤ)≤21555000+1040*(d.D.n3:ℤ)∧(2*(d.D.n1:ℤ)+2*((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ)≤(8*(((d.D.W_F:ℤ)-5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)∨(2*(d.D.n1:ℤ)+2*((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+2*(outside.card:ℤ)≤2090+(8*(((d.D.W_F:ℤ)-5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)∧3*(d.D.n1:ℤ)+2*((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+2*(outside.card:ℤ)≤4550+(8*(((d.D.W_F:ℤ)-5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))∨93*(d.D.n1:ℤ)+32*(2*((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ))≤35*(8*(((d.D.W_F:ℤ)-5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)))
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (stable:tax d.D=den.natDegree)
  (large:1000000<S.card):
  JetCap1Certificate6430 u₀ u₁ q S P Az:=by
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
 have dr:rho.natDegree≤398826:=by omega
 have cm:rho.natDegree*mixed q f.F≤398826*(42*q):=Nat.mul_le_mul dr height
 have reserve:398826*(42*q)≤1000000000*q:=by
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
   (spatialCap6430 f+2*1180*rho.natDegree) plan6430.s (q*plan6430.seed) plan6430.J 1180
   rho mon simple (fun x hx=> (points x hx).2.2) u capU tests
 have kcap: ∀ i,f.k i≤3:=fun i=> d.orders ▸ low.orderCap i
 exact exterior_jetcap1_certificate_6430 hq f wfLo wfHi height kcap plane deriv evCap vCap S P Az
  native agreement gap hz d s mid mzero R T normal band den red stable rho mon.ne_zero away
  countSup bad (price.trans (cm.trans reserve)) units jfac
