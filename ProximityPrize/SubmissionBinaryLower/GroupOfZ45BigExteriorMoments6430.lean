import ProximityPrize.SubmissionBinaryLower.Z43Native
import ProximityPrize.SubmissionBinaryLower.Z45ExteriorCommon49
set_option autoImplicit false
section
/-! A separate multiplicity schedule for the small residual. -/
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
/-! ### Part 1: Plan Constants, `64.50` P64 Allowance Receipt, and Moment Receipts -/
def sourceMoments6430R53:Fin 8→ℕ:= ![11563221,42781028100,1874492480,44859103592039580,197952727344760013160,12344117804577256880,11772282338880,2099901142080]
private theorem srcPrefix1759:
  affineMoments 1048575 2240 5160 2241 = ![2512161,3751493760,0,3933720693645120,6609634195497212880,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem srcPrefix6445:
  affineMoments 1048575 2240 5160 5161 = ![9054421,27961127620,0,29319330192698620,105423378799583402680,0,0,0]:=by
 apply extendPairReceipt 1048575 2240 5160 2241 1460 0 2240 0 2241 0 0 (by decide) _ _ srcPrefix1759
 ·intro j hj
  constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
 ·intro j hj
  constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
 ·decide +kernel
theorem source6430_receiptR53:
  affineMoments 1048575 2240 5160 7401=sourceMoments6430R53:=by
 apply extendPairReceipt 1048575 2240 5160 5161 1120 1 2239 2 2239 2 (-2) (by decide) _ _ srcPrefix6445
 ·intro j hj
  constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
 ·intro j hj
  constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
 ·decide +kernel
def cofactorMoments6430R53:Fin 8→ℕ:= ![11549102,42699918574,1871983680,44774054192398432,197440904072431797554,12318763456613619600,11748102520000,2096154665920]
private theorem cofPrefix1758:
  affineMoments 1048575 2239 5156 2240 = ![2509920,3746473920,0,3928457017427040,6597843560768713680,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofPrefix6440:
  affineMoments 1048575 2239 5156 5156 = ![9040302,27892562094,0,29247434115348672,105066887498549615394,0,0,0]:=by
 apply extendPairReceipt 1048575 2239 5156 2240 1458 0 2239 0 2240 0 0 (by decide) _ _ cofPrefix1758
 ·intro j hj
  constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
 ·intro j hj
  constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
 ·decide +kernel
private theorem cofPrefix6441:
  affineMoments 1048575 2239 5156 5157 = ![9042541,27904106378,0,29259539160438531,105129301111032928398,0,0,0]:=by
 rw [show (5157:ℕ)=5156+1 by decide,momentsNext,cofPrefix6440]
 decide +kernel
private theorem cofPrefix8197:
  affineMoments 1048575 2239 5156 7395 = ![11549101,42699911179,1871981441,44774046438188546,197440846730049690584,12318746094937684846,11748085962595,2096149652799]:=by
 apply extendPairReceipt 1048575 2239 5156 5157 1119 1 2239 2 2237 2 (-2) (by decide) _ _ cofPrefix6441
 ·intro j hj
  constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
 ·intro j hj
  constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
 ·decide +kernel
theorem cofactor6430_receiptR53:
  affineMoments 1048575 2239 5156 7396=cofactorMoments6430R53:=by
 rw [show (7396:ℕ)=7395+1 by decide,momentsNext,cofPrefix8197]
 decide +kernel
/-- Each exterior corner uses the same number of discarded roots in both inequalities. -/
theorem exterior_corners6430R53 (t n₀ n₁ v E z r B:ℤ)
  (h₀:0≤n₀) (h₁:0≤n₁) (hv:0≤v) (hE:0≤E) (hr:0≤r) (hb:0≤B)
  (upper:t≤280000) (hzt:z≤t) (supply:z≤r+n₀+v+E+n₁+B)
  (band:143*(8*(t)+12*n₀+7*n₁-2097176)+95*n₁+800*n₀≤10485688+(32*E+1112*v)∧4*n₁+5*E+32*v+4*B≤37200+3*(8*(t)+12*n₀+7*n₁-2097176)∧127*n₁+64*(E+16*v+4*B)≤2097152+65*(8*(t)+12*n₀+7*n₁-2097176)∧127*n₁+128*(2*E+16*v+4*B)≤2097152+129*(8*(t)+12*n₀+7*n₁-2097176)∧6*n₁+7*E+40*v+4*B≤55800+4*(8*(t)+12*n₀+7*n₁-2097176)∧381*n₁+128*(E+16*v+4*B)≤6291456+131*(8*(t)+12*n₀+7*n₁-2097176))
  (cost:2097176+16*v+E+4*B≤8*t+12*n₀+7*n₁):
  0 < -1753454765911332980450+6783299215381018*t+11640690893719390*n₀+5714655234072610*n₁ - 6655093286860620*v+377992352130080*E - 1473523845008320*z+1471844525990720*r ∧
  0 < -1753907900407007758580+6783298788064244*t+11640828348786286*n₀+5714793062451820*n₁ - 6654684173039890*v+377814687985400*E - 1473593108404480*z+1470388249964480*r ∧
  0 < -1754069272551652049300+6783229524668084*t+11640963874162286*n₀+5714928587827820*n₁ - 6654684173039890*v+377897302769400*E - 1473454488786560*z+1470180320620480*r ∧
  0 < -3506909528837560655072+13566598419212934*t+23281381767619750*n₀+11429310458415712*n₁ - 13310186562390310*v+755984703616612*E - 2947047687507840*z+2943689049474880*r ∧
  0 < -3507815797828910211332+13566597564579386*t+23281656677753542*n₀+11429586115174132*n₁ - 13309368334748850*v+755629375327252*E - 2947186214300160*z+2940776497422400*r ∧
  0 < -3508138542118198792772+13566459037787066*t+23281927728505542*n₀+11429857165926132*n₁ - 13309368334748850*v+755794604895252*E - 2946908975064320*z+2940360638734400*r:=by
 refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
abbrev plan6430:Plan:=⟨2377,2240,730,5160,0,587348000,0,0,285⟩
def jetcap1Witness (q:ℕ):CapWitness:=
 ⟨true,936,(if q=1 then 7841010672 else 5832946963),(if q=1 then 122 else 164),(if q=1 then 133 else 138),(if q=1 then 429953 else 429948),9566392199,(if q=1 then 7852559691 else 11778976516),0,0⟩
def cornerH6430 (q:ℕ) (c:Fin 3):ℕ:= ![5*q,42*q,42*q] c
def cornerS6430 (q:ℕ) (c:Fin 3):ℕ:= ![0,0,37*q] c
private theorem loc_1479_1872:
  rankKerD 1647 2240=3785934744∧localMoment 1647 2240=7663037049468:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_1479_1871:
  rankKerD 1647 2239=3784577616∧localMoment 1647 2239=7658507860956:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_1478_1871:
  rankKerD 1646 2239=3779532855∧localMoment 1646 2239=7646074035390:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2110_1872:
  rankKerD 2377 2240=8571596813∧localMoment 2377 2240=21114514632672:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2108_1871:
  rankKerD 2375 2239=8552487780∧localMoment 2375 2239=21053108715840:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2107_1871:
  rankKerD 2374 2239=8544357835∧localMoment 2374 2239=21027852486410:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_1874_1872:
  rankKerD 1932 2240=5386474604∧localMoment 1932 2240=11814613663643:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_1872_1871:
  rankKerD 1930 2239=5372225445∧localMoment 1930 2239=11774436760515:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] rankKerD localMoment
/-! ### Part 2: Exact Debt & Exterior Margin Formulas at `A = 1478661` -/
def primaryCoeff6430 (c:Fin 6):ℤ × ℤ × ℤ:=
 ![(1357128,3784577616, -4529188512),
  (6401889,3779532855, -16963014078),
  (6401889,3779532855, -16963014078),
  (19109033,8552487780, -61405916832),
  (14249159,5372225445, -40176903128),
  (27238978,8544357835, -86662146262)] c
def regularUnits6430:Fin 6→ℤ:= ![0,0,0,2464480,0,0]
def tailColumns6430:Fin 6→ℤ:= ![0,0,0,0,719625,0]
def tailSpectral6430:Fin 6→ℤ:= ![0,0,0,0,5962213965,0]
def exteriorUnits6430:ℕ:=14560000
theorem exteriorUnits_eq6430:
  (∑ i:Fin 1120,(plan6430.J+3*plan6430.s+2*i.val+1))=exteriorUnits6430:=by
 have total (a:ℕ):(∑ i:Fin 1120,(a+2*i.val+1))=1120*(a+1)+2*(1120*1119/2):=by
  have eq (i:Fin 1120):a+2*i.val+1=(a+1)+2*i.val:=by omega
  simp only [eq,Finset.sum_add_distrib, ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul]
  rw [Finset.sum_fin_eq_sum_range]
  have cutEq:(∑ i∈Finset.range 1120,if h:i < 1120 then (⟨i,h⟩:Fin 1120).val else 0) =
    ∑ i∈Finset.range 1120,i:=by
   apply Finset.sum_congr rfl
   intro i hi
   simp [Finset.mem_range.mp hi]
  rw [cutEq,Finset.sum_range_id]
  omega
 rw [total]
 decide
private theorem sum_range_quad6430 (n:ℕ) (a b c:ℤ):
  6*(∑ i∈Finset.range n,(a+b*(i:ℤ)+c*(i:ℤ)*(i:ℤ))) =
   6*(n:ℤ)*a+3*(n:ℤ)*((n:ℤ) - 1)*b +
    (n:ℤ)*((n:ℤ) - 1)*(2*(n:ℤ) - 1)*c:=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw [Finset.sum_range_succ,mul_add,ih]
  push_cast
  ring
private theorem tailBill_linear6430 (s J T H depth d:ℕ):
  tailBillZ50 s J T H depth d =
   (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*d))*((T:ℤ)+1) +
   (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*(d*i+J+5*i+1)))*(H:ℤ):=by
 unfold tailBillZ50
 rw [Finset.sum_mul,Finset.sum_mul, ← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i _
 ring
private theorem tail_col_395:
  (∑ i∈Finset.range 285,(((((2240:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ))))=719625:=by
 have h:=sum_range_quad6430 285 2241 2 0
 have eq:(∑ i∈Finset.range 285,(((((2240:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ)))) =
   ∑ i∈Finset.range 285,((2241:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw [eq]
 generalize (∑ i∈Finset.range 285,((2241:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem tail_spec_395:
  (∑ i∈Finset.range 285,
   (((((2240:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((5160+2240:ℕ):ℤ)+5*i+1)))) =
   5962213965:=by
 have h:=sum_range_quad6430 285 16585641 28248 12
 have eq:(∑ i∈Finset.range 285,
   (((((2240:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((5160+2240:ℕ):ℤ)+5*i+1)))) =
   ∑ i∈Finset.range 285,((16585641:ℤ)+(28248:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw [eq]
 generalize (∑ i∈Finset.range 285,((16585641:ℤ)+(28248:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)))=v at h ⊢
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
   norm_num [primaryDebt,primaryCoeff6430,plan6430,Plan.base,classOrder,classPrimary,classMiss,
    loc_1479_1872.1,loc_1479_1872.2,loc_1479_1871.1,loc_1479_1871.2,
    loc_1478_1871.1,loc_1478_1871.2,loc_2110_1872.1,loc_2110_1872.2,
    loc_2108_1871.1,loc_2108_1871.2,loc_2107_1871.1,loc_2107_1871.2,
    loc_1874_1872.1,loc_1874_1872.2,loc_1872_1871.1,loc_1872_1871.2] <;>
   ring
 have hr:regularDebt plan6430 q H c =
   regularUnits6430 c*(q*plan6430.seed+(plan6430.s:ℤ)*H+1):=by
  fin_cases c
  ·simp [regularDebt,regularUnits6430]
  ·simp [regularDebt,regularUnits6430,Plan.base,classPrimary,classMiss]
  ·simp [regularDebt,regularUnits6430]
  ·change (Fintype.card (B6402RegularSystem.Tests 2377 2240 730 5160
    (q*587348000+2240*H)):ℤ)=2464480*((q:ℤ)*587348000+2240*H+1)
   rw [B6402RegularSystem.card_tests 2377 2240 730 5160 _ (by decide) (by decide)]
   push_cast;ring
  ·simp [regularDebt,regularUnits6430]
  ·simp [regularDebt,regularUnits6430]
 have ht:tailDebtZ50 plan6430 q H c =
   tailColumns6430 c*(q*plan6430.seed+1)+tailSpectral6430 c*H:=by
  fin_cases c
  ·simp [tailDebtZ50,tailColumns6430,tailSpectral6430]
  ·simp [tailDebtZ50,tailColumns6430,tailSpectral6430]
  ·simp [tailDebtZ50,tailColumns6430,tailSpectral6430,tailBillZ50]
  ·simp [tailDebtZ50,tailColumns6430,tailSpectral6430]
  ·change tailBillZ50 2240 (5160+2240) (q*587348000) H 285 1 =
    719625*((q:ℤ)*587348000+1)+5962213965*H
   rw [tailBill_linear6430,tail_col_395,tail_spec_395]
   push_cast;ring
  ·simp [tailDebtZ50,tailColumns6430,tailSpectral6430]
 rw [hp,hr,ht]
 ring
def planWidth6430 (n:Fin 6→ℤ):ℤ:=
 2*((plan6430.base:ℤ)*A6430+(∑ c,n c*classMiss plan6430 c) +
  ((plan6430.b:ℤ)+plan6430.boost)*n 5) - 1
def rawMargin6430 (q H h:ℕ) (a:Profile):ℤ:=
 let W:=planWidth6430 a.counts
 let T:ℤ:=q*plan6430.seed
 momentFormula sourceMoments6430R53 W T q h a.tau 1 -
  momentFormula cofactorMoments6430R53 (W - a.wf) (T - H) q h a.tau 2 -
  2*debtFormula6430 q H a.counts
def exteriorDelta6430 (q H h:ℕ):ℤ:=
 let T:ℤ:=q*plan6430.seed
 2240*(exteriorSlope6412 sourceMoments6430R53 T q h -
     exteriorSlope6412 cofactorMoments6430R53 (T - H) q h) -
 2*(exteriorUnits6430:ℤ)*(T+(plan6430.s:ℤ)*H+1)
def exteriorRaw6430 (q H h:ℕ) (a:Profile) (r:ℤ):ℤ:=
 rawMargin6430 q H h a+exteriorDelta6430 q H h*r
def ExteriorLowerPass6430 (a:Profile) (r:ℤ):Prop:=
 let W:=planWidth6430 a.counts+2240*r
 1048575*((plan6430.J:ℤ)+plan6430.s)+a.tau*plan6430.s≤ W ∧
 1048575*((plan6430.J:ℤ)+plan6430.s - 5)+a.tau*(plan6430.s - 1)≤ W - a.wf ∧
 ∀ q:ℕ,q=1∨q=2 → ∀ c:Fin 3,
  0 < exteriorRaw6430 q (cornerH6430 q c) (cornerS6430 q c) a r
/-! ### Part 3: Direct Closure of `ExteriorLowerPass6430` from `(Z)` Alone -/
/-- The same common-root count B appears in both the resultant and locator bounds. -/
theorem exterior_pass_of_direct_row (a:Profile) (r B:ℤ) (hb:0≤ B) (upper:a.wf≤5522874)
  (ht:0≤ a.wf - 5242874) (hn0:0≤ a.n0) (hn1:0≤ a.n1) (hv:0≤ a.n3)
  (hE:0≤ a.e2) (_hf:0≤ a.e1) (hr:0≤ r) (hfle:a.e1≤ a.n1)
  (hZ:2097176+16*a.n3+a.e2+4*B≤8*(a.wf - 5242874)+12*a.n0+7*a.n1)
  (hzt:a.tau≤ a.wf - 5242874)
  (hzsup:a.tau≤ r+a.n0+a.n3+a.e2+a.e1+B)
  (hplane:(a.wf - 5242874)+2*(a.n0+a.n1)≤480220)
  (hderiv:3*(a.wf - 5242874)+4*(a.n0+a.n1) < 1048576+2*a.n3)
  (band:143*(8*(a.wf - 5242874)+12*a.n0+7*a.n1-2097176)+95*a.n1+800*a.n0≤10485688+(32*a.e2+1112*a.n3)∧4*a.n1+5*a.e2+32*a.n3+4*B≤37200+3*(8*(a.wf - 5242874)+12*a.n0+7*a.n1-2097176)∧127*a.n1+64*(a.e2+16*a.n3+4*B)≤2097152+65*(8*(a.wf - 5242874)+12*a.n0+7*a.n1-2097176)∧127*a.n1+128*(2*a.e2+16*a.n3+4*B)≤2097152+129*(8*(a.wf - 5242874)+12*a.n0+7*a.n1-2097176)∧6*a.n1+7*a.e2+40*a.n3+4*B≤55800+4*(8*(a.wf - 5242874)+12*a.n0+7*a.n1-2097176)∧381*a.n1+128*(a.e2+16*a.n3+4*B)≤6291456+131*(8*(a.wf - 5242874)+12*a.n0+7*a.n1-2097176))
  (hEv:a.e2+3*a.n3≤94500):
  ExteriorLowerPass6430 a r:=by
 set t:ℤ:=a.wf - 5242874
 have hwf:a.wf=t+5242874:=by dsimp [t];ring
 have hWexp:planWidth6430 a.counts =
   7932551253 - 1460*(a.n0+a.n1) - 890*a.e2:=by
  unfold planWidth6430 Profile.counts plan6430 Plan.base classMiss A6430
  rw [Fin.sum_univ_six]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
  ring
 refine ⟨?_, ?_, ?_⟩
 ·-- Source room: 1048575 * (5160 + 2240) + 2240 * tau ≤ planWidth6430 + 2240 * r
  dsimp only
  rw [hWexp]
  change 1048575*((5160:ℤ)+2240)+a.tau*2240≤_
  linarith
 ·-- Cofactor room: 1048575 * (5160 + 2240 - 5) + 2239 * tau ≤ planWidth6430 + 2240 * r - wf
  dsimp only
  rw [hWexp,hwf]
  change 1048575*((5160:ℤ)+2240 - 5)+a.tau*(2240 - 1)≤_
  linarith
 ·have all:=exterior_corners6430R53 t a.n0 a.n1 a.n3 a.e2 a.tau r B hn0 hn1 hv hE hr hb
   (by linarith only [hwf,upper]) hzt (by linarith only [hzsup,hfle]) band hZ
  obtain ⟨c0,c1,c2,c3,c4,c5⟩:=all
  intro q hq c
  rcases hq with rfl | rfl <;> fin_cases c
  ·have hval:exteriorRaw6430 1 (cornerH6430 1 0) (cornerS6430 1 0) a r =
     -1753454765911332980450+6783299215381018*t+11640690893719390*a.n0+5714655234072610*a.n1 - 6655093286860620*a.n3+377992352130080*a.e2 - 1473523845008320*a.tau+1471844525990720*r:=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw [hWexp,hwf,Fin.sum_univ_six]
    simp only [Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430R53,cofactorMoments6430R53,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0 < exteriorRaw6430 1 (cornerH6430 1 0) (cornerS6430 1 0) a r
   rw [hval];exact c0
  ·have hval:exteriorRaw6430 1 (cornerH6430 1 1) (cornerS6430 1 1) a r =
     -1753907900407007758580+6783298788064244*t+11640828348786286*a.n0+5714793062451820*a.n1 - 6654684173039890*a.n3+377814687985400*a.e2 - 1473593108404480*a.tau+1470388249964480*r:=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw [hWexp,hwf,Fin.sum_univ_six]
    simp only [Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430R53,cofactorMoments6430R53,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0 < exteriorRaw6430 1 (cornerH6430 1 1) (cornerS6430 1 1) a r
   rw [hval];exact c1
  ·have hval:exteriorRaw6430 1 (cornerH6430 1 2) (cornerS6430 1 2) a r =
     -1754069272551652049300+6783229524668084*t+11640963874162286*a.n0+5714928587827820*a.n1 - 6654684173039890*a.n3+377897302769400*a.e2 - 1473454488786560*a.tau+1470180320620480*r:=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw [hWexp,hwf,Fin.sum_univ_six]
    simp only [Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430R53,cofactorMoments6430R53,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0 < exteriorRaw6430 1 (cornerH6430 1 2) (cornerS6430 1 2) a r
   rw [hval];exact c2
  ·have hval:exteriorRaw6430 2 (cornerH6430 2 0) (cornerS6430 2 0) a r =
     -3506909528837560655072+13566598419212934*t+23281381767619750*a.n0+11429310458415712*a.n1 - 13310186562390310*a.n3+755984703616612*a.e2 - 2947047687507840*a.tau+2943689049474880*r:=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw [hWexp,hwf,Fin.sum_univ_six]
    simp only [Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430R53,cofactorMoments6430R53,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0 < exteriorRaw6430 2 (cornerH6430 2 0) (cornerS6430 2 0) a r
   rw [hval];exact c3
  ·have hval:exteriorRaw6430 2 (cornerH6430 2 1) (cornerS6430 2 1) a r =
     -3507815797828910211332+13566597564579386*t+23281656677753542*a.n0+11429586115174132*a.n1 - 13309368334748850*a.n3+755629375327252*a.e2 - 2947186214300160*a.tau+2940776497422400*r:=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw [hWexp,hwf,Fin.sum_univ_six]
    simp only [Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430R53,cofactorMoments6430R53,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0 < exteriorRaw6430 2 (cornerH6430 2 1) (cornerS6430 2 1) a r
   rw [hval];exact c4
  ·have hval:exteriorRaw6430 2 (cornerH6430 2 2) (cornerS6430 2 2) a r =
     -3508138542118198792772+13566459037787066*t+23281927728505542*a.n0+11429857165926132*a.n1 - 13309368334748850*a.n3+755794604895252*a.e2 - 2946908975064320*a.tau+2940360638734400*r:=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw [hWexp,hwf,Fin.sum_univ_six]
    simp only [Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430R53,cofactorMoments6430R53,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0 < exteriorRaw6430 2 (cornerH6430 2 2) (cornerS6430 2 2) a r
   rw [hval];exact c5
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
/-! ### Part 4: Surplus, Capture, and Priced Certificate at `A = 1478661` -/
noncomputable def spatialCap6430 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(plan6430.base*A6430+(∑ i,missed plan6430 f i) +
  (plan6430.b+plan6430.boost)*(three f).card) - 1
def NativeExteriorSurplus6430 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (d:K[X][X]) (rho:K[X]):Prop:=
 let S:=plan6430.s
 let J:=plan6430.J
 let T:=q*plan6430.seed
 let H:=mixed q f.F
 let W:=spatialCap6430 f+2240*rho.natDegree
 let R:= ↥(regularSites f)
 let E:= ↥(exceptionalSites f)
 (∑ i,Fintype.card (Seeds (primary plan6430 f i) S q T)) +
  (∑ i:R,Fintype.card (B6402RegularSystem.Tests (primaryTest plan6430 f i.val) S (missed plan6430 f i.val) J (T+S*H))) +
  Fintype.card (ExceptionalRows49 E S (J+S) T H (fun e=> missed plan6430 f e.val)) +
  Fintype.card (ExteriorTests2 1120 J S (T+S*H) rho.natDegree) +
  Fintype.card (GradedSlots wY (W - f.WF) (S - 1) q (T - H) (J - 4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY W S q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary plan6430 f i - f.k i) (S - 1) q (T - H))) +
  Fintype.card (ExceptionalColumns49 E S (J+S) T H (fun e=> missed plan6430 f e.val) (fun e=> tailDegree f e.val))
def NativeExteriorFactor6430 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (d:K[X][X]) (rho:K[X]):Prop:=
 ∀ u:Global K wY (spatialCap6430 f+2*1120*rho.natDegree) plan6430.s q (q*plan6430.seed),
  (changedOrdinate (shearRatio d) (source q (q*plan6430.seed) u)).natDegree≤ plan6430.J →
  exteriorTests2 f.F rho 1120 plan6430.J (q*plan6430.seed+plan6430.s*mixed q f.F) u=0 →
  spatialEmbed6411 (rho^(2*1120)) ∣ resultant f.F (source q (q*plan6430.seed) u) 1 plan6430.s
private theorem exterior_positive6430 (q H h:ℕ) (hq:q=1∨q=2) (hi:H≤42*q)
  (room:h+5*q≤ H) (a:Profile) (r:ℤ)
  (positive: ∀ c:Fin 3,0 < exteriorRaw6430 q (cornerH6430 q c) (cornerS6430 q c) a r):
  0 < exteriorRaw6430 q H h a r:=by
 have p₀:0 < exteriorRaw6430 q (5*q) 0 a r:=positive 0
 have p₁:0 < exteriorRaw6430 q (42*q) 0 a r:=positive 1
 have p₂:0 < exteriorRaw6430 q (42*q) (37*q) a r:=positive 2
 have debtLine:37*(q:ℤ)*debtFormula6430 q H a.counts =
   (42*(q:ℤ) - H)*debtFormula6430 q (5*q) a.counts +
   ((H:ℤ) - 5*q - h)*debtFormula6430 q (42*q) a.counts +
   h*debtFormula6430 q (42*q) a.counts:=by
  unfold debtFormula6430
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _;ring
 have eq:37*(q:ℤ)*rawMargin6430 q H h a =
   (42*(q:ℤ) - H)*rawMargin6430 q (5*q) 0 a +
   ((H:ℤ) - 5*q - h)*rawMargin6430 q (42*q) 0 a +
   h*rawMargin6430 q (42*q) (37*q) a:=by
  unfold rawMargin6430
  push_cast
  have lhs:=moments_line6430 sourceMoments6430R53 q H h (planWidth6430 a.counts)
   (q*plan6430.seed) a.tau 1 0
  have rhs:=moments_line6430 cofactorMoments6430R53 q H h (planWidth6430 a.counts - a.wf)
   (q*plan6430.seed) a.tau 2 1
  simp only [zero_mul,sub_zero,one_mul] at lhs rhs
  linear_combination lhs - rhs - 2*debtLine
 have delta:37*(q:ℤ)*exteriorDelta6430 q H h =
   (42*(q:ℤ) - H)*exteriorDelta6430 q (5*q) 0 +
   ((H:ℤ) - 5*q - h)*exteriorDelta6430 q (42*q) 0 +
   h*exteriorDelta6430 q (42*q) (37*q):=by
  unfold exteriorDelta6430 exteriorSlope6412
  push_cast;ring
 have eq':37*(q:ℤ)*exteriorRaw6430 q H h a r =
   (42*(q:ℤ) - H)*exteriorRaw6430 q (5*q) 0 a r +
   ((H:ℤ) - 5*q - h)*exteriorRaw6430 q (42*q) 0 a r +
   h*exteriorRaw6430 q (42*q) (37*q) a r:=by
  unfold exteriorRaw6430
  linear_combination eq+r*delta
 have qp:0 < q:=by omega
 have z₀:0≤42*(q:ℤ) - H:=by omega
 have z₁:0≤(H:ℤ) - 5*q - h:=by omega
 have z₂:0≤(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0≤37*(q:ℤ)) bad
 rcases (show 0 < 42*(q:ℤ) - H∨0 < (H:ℤ) - 5*q - h∨0 < (h:ℤ) by omega) with e | e | e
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
 let W:=spatialCap6430 f+2240*r
 let T:=q*p.seed
 let a:=nativeProfile native tau
 have wEq:(W:ℤ)=planWidth6430 a.counts+2240*(r:ℤ):=by
  dsimp only [W]
  push_cast
  rw [← counts_native6430 native cap tau,width_native6430 f cap]
 have aW:a.wf=(f.WF:ℤ):=by simp only [a,nativeProfile,native.weight]
 have aT:a.tau=(tau:ℤ):=rfl
 have hrooms:f.WF≤ W∧1048575*(p.J+p.s)+tau*p.s≤ W ∧
   1048575*(p.J - 4+(p.s - 1))+tau*(p.s - 1)≤ W - f.WF:=by
  have sr:=pass.1
  have cr:=pass.2.1
  rw [← wEq,aT] at sr
  rw [← wEq,aW,aT] at cr
  dsimp only [p,plan6430] at sr cr ⊢
  omega
 obtain ⟨wle,sr,cr⟩:=hrooms
 have hshape:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hseedRooms:H≤ T∧q*(p.J+p.s)+h*p.s≤ T+1 ∧
   q*(p.J - 4+(p.s - 1))+h*(p.s - 1)≤ T - H+1:=by
  dsimp only [T,p,plan6430,H,h] at *
  rcases hq with rfl | rfl <;> omega
 obtain ⟨hT,ss,cs⟩:=hseedRooms
 have pos:=exterior_positive6430 q H h hq height hshape a r (pass.2.2 q hq)
 have src:=(rectangle_bounds 1048575 W p.s q T p.J tau h (by decide) sr ss).1
 have cof:=(rectangle_bounds 1048575 (W - f.WF) (p.s - 1) q (T - H) (p.J - 4) tau h (by decide) cr cs).2
 have hsrcEq:rectangleDimension 1048575 W p.s q T p.J tau h 1 =
   momentFormula sourceMoments6430R53 W ((q:ℤ)*p.seed) q h tau 1:=by
  change rectangleDimension 1048575 W 2240 q (q*587348000) 5160 tau h 1 =
   momentFormula sourceMoments6430R53 W ((q:ℤ)*587348000) q h tau 1
  have ht:((q*587348000:ℕ):ℤ)=(q:ℤ)*587348000:=by push_cast;rfl
  rw [← ht]
  exact (rectangle_moment_formula 1048575 W 2240 q (q*587348000) 5160 tau h 1 (by decide) (by decide)).trans
   (congrArg (fun m=> momentFormula m W (q*587348000:ℕ) q h tau 1) source6430_receiptR53)
 have hcofEq:rectangleDimension 1048575 (W - f.WF) (p.s - 1) q (T - H) (p.J - 4) tau h 2 =
   momentFormula cofactorMoments6430R53 ((W:ℤ) - f.WF) ((q:ℤ)*p.seed - H) q h tau 2:=by
  change rectangleDimension 1048575 (W - f.WF) 2239 q (q*587348000 - H) 5156 tau h 2 =
   momentFormula cofactorMoments6430R53 ((W:ℤ) - f.WF) ((q:ℤ)*587348000 - H) q h tau 2
  have ht:((q*587348000 - H:ℕ):ℤ)=(q:ℤ)*587348000 - H:=by
   rw [Nat.cast_sub hT,Nat.cast_mul,Nat.cast_ofNat]
  rw [← Nat.cast_sub wle, ← ht]
  exact (rectangle_moment_formula 1048575 (W - f.WF) 2239 q (q*587348000 - H) 5156 tau h 2 (by decide) (by decide)).trans
   (congrArg (fun m=> momentFormula m (W - f.WF:ℕ) (q*587348000 - H:ℕ) q h tau 2) cofactor6430_receiptR53)
 rw [hsrcEq] at src
 rw [hcofEq] at cof
 have hprim: ∀ i:I,primary p f i≤5500:=by
  intro i;unfold B6407ZeroMiddleHybrid.primary missed;dsimp only [p,plan6430,Plan.base];split_ifs <;> decide
 have debt:=native_debt_leZ50 p f cap H hT (by decide)
  (fun i=> by have:=hprim i;dsimp only [p,plan6430] at *;rcases hq with rfl | rfl <;> omega)
  (fun i=> by have:=hprim i;have:=Nat.sub_le (primary p f i) (f.k i);dsimp only [p,plan6430] at *;rcases hq with rfl | rfl <;> omega)
 have de:classDebtZ50 p q H (classCount f)≤ debtFormula6430 q H a.counts:=
  le_of_eq ((debt_formula_eq6430 q H (classCount f)).trans
   (congrArg (debtFormula6430 q H) (counts_native6430 native cap tau)))
 have debt':=le_trans debt de
 let extRows:=Fintype.card (ExteriorTests2 1120 p.J p.s (T+p.s*H) r)
 have eRows:(extRows:ℤ)=(exteriorUnits6430:ℤ)*((q:ℤ)*p.seed+(p.s:ℤ)*H+1)*r:=by
  dsimp only [extRows,T,p]
  rw [exteriorTests2_card,exteriorUnits_eq6430]
  push_cast;rfl
 have hwfEq:momentFormula sourceMoments6430R53 W ((q:ℤ)*p.seed) q h tau 1 -
   momentFormula cofactorMoments6430R53 ((W:ℤ) - f.WF) ((q:ℤ)*p.seed - H) q h tau 2 -
   2*debtFormula6430 q H a.counts - 2*(extRows:ℤ)=exteriorRaw6430 q H h a r:=by
  unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412 momentFormula
  rw [wEq, ← aW, ← aT,eRows]
  ring
 have hpos':0 < momentFormula sourceMoments6430R53 W ((q:ℤ)*p.seed) q h tau 1 -
   momentFormula cofactorMoments6430R53 ((W:ℤ) - f.WF) ((q:ℤ)*p.seed - H) q h tau 2 -
   2*debtFormula6430 q H a.counts - 2*(extRows:ℤ):=hwfEq.symm ▸ pos
 dsimp only [NativeExteriorSurplus6430]
 rw [gradedCount_card wY (spatialCap6430 f+2240*rho.natDegree - f.WF) (plan6430.s - 1) q
   (q*plan6430.seed - mixed q f.F) (plan6430.J - 4) d.natDegree (seedDegree d) (by decide:1 < wY),
  gradedCount_card wY (spatialCap6430 f+2240*rho.natDegree) plan6430.s q
   (q*plan6430.seed) plan6430.J d.natDegree (seedDegree d) (by decide:1 < wY)]
 dsimp only [p,T,H,h,tau,r,W,extRows,plan6430] at src cof debt' hpos' ⊢
 dsimp only [wY]
 apply Int.ofNat_lt.mp
 simp only [Nat.cast_add]
 linarith only [src,cof,debt',hpos']
end
section
/-- Priced `JetCap1` certificate at `A = 1,478,901` (`4,600,0,0,0,0,0 * q` via
`jetcap1_allowance_receipt`). -/
def JetCap1Certificate6430 (u₀ u₁:I→K) (q:ℕ) (S:Finset K) (P:K→K[X]) (Az:K→Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤14120 ∧
  E.card≤2097152*(42*q)+10000000000000000*q ∧
  (∀ j a,((Q.coeff j).coeff a).natDegree≤587442080*q) ∧
  weightedSupportDegree Q wY≤14947006333 ∧
  (∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0) ∧
  (∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(1647:ℤ)*((Az z).card - (A6430:ℤ))≤200808999)
private theorem native_load6430 {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (agreement:A6430≤ Az.card):
  spatialCap6430 f < ∑ i,if i∈Az then 2*primary plan6430 f i else 2*missed plan6430 f i:=by
 exact load_gen49 f.k (missed plan6430 f) Az plan6430.base (plan6430.b+plan6430.boost) A6430
  (B6407BetaMarked.all_three_fits d) (by decide) agreement
private theorem final_price49 (w reg ex3 ex2 wf c lineSum ordSum gap:ℤ)
  (hwt:w+1460*reg ≤
    2*(1647*(A6430:ℤ)+730*reg+285*ex2 +
     730*ex3) - 1+2240*(wf - 1048574))
  (hord:(2*1647)*c+2*730*ex3+2240*ordSum≤ lineSum)
  (charge:gap=wf - 1048574 - ordSum)
  (hg:gap≤65600) (he:ex2≤94500):
  w - lineSum+2*1647*(c - (A6430:ℤ))≤200808999:=by
 linarith only [hwt,hord,charge,hg,he]
private theorem missed_trim49 (a r u e:ℕ)
  (z:a=plan6430.b*r+plan6430.u*u+plan6430.v*e):a=730*r+285*e:=by
 dsimp only [plan6430] at z
 simpa only [Nat.zero_mul,Nat.add_zero] using z
private theorem jetcap1_wmax_aux (w reg ex3 ex2 wf:ℕ) (hwf:wf≤5522874)
  (hev:ex2+3*ex3≤94500) (hv:ex3≤31500)
  (h:w+2*730*reg ≤
   2*(1647*1478661+(730*reg+285*ex2)+(730+0)*ex3) - 1 +
   2240*(wf - 1048574)):w≤14947006333:=by omega
private theorem jetcap1_wtZ_aux (w reg ex3 ex2 wf:ℕ) (hwf:1048574≤ wf)
  (h:w+2*730*reg ≤
   2*(1647*1478661+(730*reg+285*ex2)+(730+0)*ex3) - 1 +
   2240*(wf - 1048574)):
  (w:ℤ)+1460*(reg:ℤ) ≤
   2*(1647*(1478661:ℤ)+730*(reg:ℤ)+285*(ex2:ℤ)+730*(ex3:ℤ)) - 1 +
   2240*((wf:ℤ) - 1048574):=by
 have hx:1≤2*(1647*1478661+(730*reg+285*ex2)+(730+0)*ex3):=by
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
   (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _))
 zify [hwf,hx] at h
 linarith only [h]
/-- Core `64.50` single `JetCap1` payer: given ANY exterior locator package `(rho, bad, units, jetFactor)`
and the fourth normal form at anchor `d`, produces the full `JetCap1Certificate6430` at `A = 1,478,901`
with ZERO `ZeroMiddleCases`, ZERO `Witness`/`Remaining`, ZERO tangent/PM bounds. -/
theorem exterior_jetcap1_certificate_6430 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5522874)
  (height:mixed q f.F≤42*q) (kcap: ∀ i,f.k i≤3)
  (plane:(f.WF - 5242874)+2*(count f.k 0+count f.k 1)≤480220)
  (deriv:B6407SmallGateOrdinary.DerivativeGate f)
  (evCap:B6407H16Total.exceptionalCount f+3*(three f).card≤94500)
  (vCap:(three f).card≤31500)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
  (agreement: ∀ t∈S,A6430≤(Az t).card)
  (gap: ∀ t∈S,G_val f.WF f.k (Az t) < 65601)
  {z:K} (hz:z∈S) (d:NativeAt f z (P z) (Az z))
  (s:KerD45Syzygy d.D) (mid:d.D.gj 1=0) (mzero:(f.F.coeff 1).coeff 2=0)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (band: ∀ outside:Finset (AlgebraicClosure K),
   (∀ x∈outside,(∀ i:I,B6407ExteriorNative.ι (BinaryIRSProfile.domain i)≠x) ∧
    ((d.D.gj 2).map B6407ExteriorNative.ι).eval x=0∧((d.D.gj 0).map B6407ExteriorNative.ι).eval x=0) →
   143*(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)+95*(d.D.n1:ℤ)+800*(d.D.n0:ℤ)≤10485688+(32*((B6407H16Total.nativeExceptional d.D):ℤ)+1112*(d.D.n3:ℤ))∧4*(d.D.n1:ℤ)+5*((B6407H16Total.nativeExceptional d.D):ℤ)+32*(d.D.n3:ℤ)+4*(outside.card:ℤ)≤37200+3*(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)∧127*(d.D.n1:ℤ)+64*(((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ))≤2097152+65*(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)∧127*(d.D.n1:ℤ)+128*(2*((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ))≤2097152+129*(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)∧6*(d.D.n1:ℤ)+7*((B6407H16Total.nativeExceptional d.D):ℤ)+40*(d.D.n3:ℤ)+4*(outside.card:ℤ)≤55800+4*(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)∧381*(d.D.n1:ℤ)+128*(((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ))≤6291456+131*(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (stable:tax d.D=den.natDegree)
  (rho:K[X]) (pn:rho≠0) (away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0)
  (supply:ExteriorLoss6430 d.D rho.natDegree)
  (bad:Finset K) (badCard:bad.card≤10000000000000000*q)
  (units: ∀ t∈S,t ∉ bad→IsCoprime rho (((evalZContact f.F t).coeff 1).eval (P t)))
  (jetFactor:NativeExteriorFactor6430 f den rho):
  JetCap1Certificate6430 u₀ u₁ q S P Az:=by
 have dcap: ∀ i,d.D.k i≤3:=fun i=> d.orders.symm ▸ kcap i
 obtain ⟨c0,c1,_,c3⟩:=same_counts d kcap
 have hExEq:B6407H16Total.exceptionalCount f=exceptional d.D:=B6407H16Total.exceptional_eq_native d
 have h3eq:(three f).card=count f.k 3:=rfl
 have hPlaneD:(d.D.W_F - 5242874)+2*(d.D.n0+d.D.n1)≤480220:=by
  rw [d.weight,c0,c1];exact plane
 have hEvD:exceptional d.D+3*d.D.n3≤94500:=by
  rw [← hExEq,c3, ← h3eq];exact evCap
 obtain ⟨B,_,countB,common⟩:=supply
 have hZ:=B6430ZeroMiddleDirect.zero_middle_exterior_row s mid dcap R T normal B common
 have hwD:5242874≤ d.D.W_F:=by rw [d.weight];exact wfLo
 have taxB:tax d.D≤ rho.natDegree+d.D.n0+finiteOnes d.D+exceptional d.D+d.D.n3+B.card:=countB
 have hDegG2:(d.D.gj 2).natDegree≤ d.D.W_F - 5242874:=by
  have h:=d.D.natDegree_gj_le 2
  have hw5:(2*((2:Fin 3):ℕ)+1)*wY=5242875:=by decide
  rw [hw5] at h
  have hsub:d.D.W_F+1 - 5242875=d.D.W_F - 5242874:=Nat.succ_sub_succ d.D.W_F 5242874
  exact hsub ▸ h
 have hzt:tax d.D≤ d.D.W_F - 5242874:=by
  have hden:(denominator (d.D.gj 2)).natDegree≤(d.D.gj 2).natDegree:=by
   obtain ⟨g,gn,_,fact⟩:=B6407ExteriorHasse.denominator_factor (d.D.gj 2) d.D.g2_ne_zero
   have hdn:denominator (d.D.gj 2)≠0:=fun h=> d.D.g2_ne_zero (by simpa [h] using fact.symm)
   have hd:=congrArg Polynomial.natDegree fact
   rw [Polynomial.natDegree_mul gn hdn] at hd
   omega
  exact hden.trans hDegG2
 have hpass:ExteriorLowerPass6430 (nativeProfile d den.natDegree) rho.natDegree:=by
  apply exterior_pass_of_direct_row (nativeProfile d den.natDegree) rho.natDegree B.card
  ·exact Int.natCast_nonneg _
  ·simp only [nativeProfile,d.weight];omega
  ·simp only [nativeProfile];rw [d.weight];omega
  ·simp only [nativeProfile];exact Int.natCast_nonneg _
  ·simp only [nativeProfile];exact Int.natCast_nonneg _
  ·simp only [nativeProfile];exact Int.natCast_nonneg _
  ·simp only [nativeProfile];exact Int.natCast_nonneg _
  ·simp only [nativeProfile];exact Int.natCast_nonneg _
  ·exact Int.natCast_nonneg _
  ·simp only [nativeProfile];exact_mod_cast finiteOnes_le d.D
  ·simp only [nativeProfile];omega
  ·simp only [nativeProfile, ← stable];rw [d.weight] at hzt ⊢;omega
  ·simp only [nativeProfile, ← stable];unfold exceptional finiteOnes at taxB;omega
  ·simp only [nativeProfile]
   have hw:5242874≤ d.D.W_F:=by rw [d.weight];exact wfLo
   have h1:((d.D.W_F - 5242874:ℕ):ℤ)+2*((d.D.n0:ℤ)+d.D.n1)≤480220:=by
    exact_mod_cast hPlaneD
   rwa [Nat.cast_sub hw] at h1
  ·unfold B6407SmallGateOrdinary.DerivativeGate at deriv
   simp only [nativeProfile,d.weight,c0,c1]
   omega
  ·exact band B common
  ·simp only [nativeProfile];unfold exceptional at hEvD;exact_mod_cast hEvD
 have hsurp:=surplus_of_exterior_pass6430 hq f height d kcap den red rho hpass
 have hH:mixed q f.F≤ q*plan6430.seed:=
  height.trans (by simpa only [Nat.mul_comm 42 q] using Nat.mul_le_mul_left q (by decide:42≤ plan6430.seed))
 have hwf:wY - 1≤ f.WF:=(by decide:wY - 1≤5242874).trans wfLo
 obtain ⟨Q,Eold,qn,qd,lossOld,seed,wt,ord,capture⟩:=
  model_exterior_capture_gen plan6430 rfl (by decide) (by decide) (spatialCap6430 f) 1120
   f mzero den red hH hwf rho pn away jetFactor
   (by rw [show 2*1120=2240 by decide];exact hsurp)
 have qd':Q.natDegree≤14120:=qd.trans (by decide:plan6430.J+4*plan6430.s≤14120)
 let E:=Eold ∪ bad
 have hLoss:E.card≤2097152*(42*q)+10000000000000000*q:=
  (Finset.card_union_le Eold bad).trans
   (Nat.add_le_add (lossOld.trans (Nat.mul_le_mul_left 2097152 height)) badCard)
 have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree≤587442080*q:=by
  intro j a
  have h2:q*plan6430.seed+plan6430.s*mixed q f.F≤587442080*q:=by
   change q*587348000+2240*mixed q f.F≤587442080*q;omega
  exact (seed j a).trans h2
 have hEx2Eq:(ex2 f).card=B6407H16Total.exceptionalCount f:=by
  have same:nativeExceptionalTwoSites d.D=ex2 f:=(native_representative_marker_sites d).2
  rw [← same,nativeExceptionalTwoSites_fibre]
  exact (B6407H16Total.exceptional_eq_native d).symm
 have hms:(∑ i,missed plan6430 f i)=730*(regular f).card+285*(ex2 f).card:=by
  exact missed_trim49 _ _ _ _ (missed_sum_r0 plan6430 rfl f kcap)
 have hbase3000:plan6430.base=1647:=by decide
 have hw1:wY - 1=1048574:=by decide
 have hWmax:weightedSupportDegree Q wY≤14947006333:=by
  unfold spatialCap6430 at wt
  rw [hms,hbase3000,hw1] at wt
  dsimp only [plan6430,A6430] at wt
  have hev':(ex2 f).card+3*(three f).card≤94500:=by rw [hEx2Eq];exact evCap
  exact jetcap1_wmax_aux _ _ _ _ _ wfHi hev' vCap wt
 have hRoot: ∀ t∈S,t ∉ E→BCHKSSubstitutionVanish.triEval Q t (P t)=0:=by
  intro t ht he
  obtain ⟨b⟩:=native t ht
  have pd:(P t).natDegree≤ wY:=b.message ▸ b.D.hPdeg
  have eq:evalContact (evalZContact f.F t) (P t)=0:=by
   rw [← b.message, ← b.contact]
   unfold B6407Table4Common.KerD45Data.F
   exact b.D.hFvan
  have fit (i:I):i∈Az t↔(P t).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval t:=by
   rw [eval_linePow, ← b.fitSet,b.fullFits,b.message,b.received]
  exact capture t (fun h=> he (Finset.mem_union_left _ h)) (P t) (Az t) pd eq fit
   (units t ht (fun h=> he (Finset.mem_union_right _ h))) (native_load6430 b (agreement t ht))
 have hDef: ∀ t∈S,(weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az t,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(1647:ℤ)*((Az t).card - (A6430:ℤ))≤200808999:=by
  intro t ht
  obtain ⟨b⟩:=native t ht
  have hg:G_val f.WF f.k (Az t)≤65600:=by have:=gap t ht;omega
  have hcharge:=B6407BetaMarked.charge_identity b kcap
  have hord:=order_sum_zm plan6430 rfl rfl b kcap
   (fun i=> lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) ord
  unfold spatialCap6430 at wt
  rw [hms,hbase3000,hw1] at wt
  dsimp only [plan6430,A6430] at wt
  have hfl:1048574≤ f.WF:=by omega
  have hwtZ:(weightedSupportDegree Q wY:ℤ)+1460*((regular f).card:ℤ) ≤
    2*(1647*(A6430:ℤ)+730*((regular f).card:ℤ)+285*((ex2 f).card:ℤ) +
     730*((three f).card:ℤ)) - 1+2240*((f.WF:ℤ) - 1048574):=
   jetcap1_wtZ_aux _ _ _ _ _ hfl wt
  have hE2le:((ex2 f).card:ℤ)≤94500:=by rw [hEx2Eq];omega
  change (2*(1647:ℤ))*((Az t).card:ℤ)+2*(730:ℤ)*((three f).card:ℤ) +
   (2240:ℤ)*_≤_ at hord
  exact final_price49 _ _ _ _ _ _ _ _ _ hwtZ hord hcharge hg hE2le
 exact ⟨Q,E,qn,qd',hLoss,hSeed,hWmax,hRoot,hDef⟩
/-- End-to-end native `JetCap1` certificate using `native_exterior_family6430` +
`native_exterior_units6411` + `native_exterior_factor_jetcap1` + `ZeroMiddleDirect6430`. -/
theorem native_jetcap1_certificate_6430 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5522874)
  (height:mixed q f.F≤42*q)
  (plane:(f.WF - 5242874)+2*(count f.k 0+count f.k 1)≤480220)
  (deriv:B6407SmallGateOrdinary.DerivativeGate f)
  (evCap:B6407H16Total.exceptionalCount f+3*(three f).card≤94500)
  (vCap:(three f).card≤31500)
  (geom:B6407SmallGateOrdinary.Geometry f)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
  (agreement: ∀ t∈S,A6430≤(Az t).card)
  (gap: ∀ t∈S,G_val f.WF f.k (Az t) < 65601)
  {z:K} (hz:z∈S) (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (s:KerD45Syzygy d.D) (mid:d.D.gj 1=0) (clean:MiddleStable f z)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (band: ∀ outside:Finset (AlgebraicClosure K),
   (∀ x∈outside,(∀ i:I,B6407ExteriorNative.ι (BinaryIRSProfile.domain i)≠x) ∧
    ((d.D.gj 2).map B6407ExteriorNative.ι).eval x=0∧((d.D.gj 0).map B6407ExteriorNative.ι).eval x=0) →
   143*(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)+95*(d.D.n1:ℤ)+800*(d.D.n0:ℤ)≤10485688+(32*((B6407H16Total.nativeExceptional d.D):ℤ)+1112*(d.D.n3:ℤ))∧4*(d.D.n1:ℤ)+5*((B6407H16Total.nativeExceptional d.D):ℤ)+32*(d.D.n3:ℤ)+4*(outside.card:ℤ)≤37200+3*(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)∧127*(d.D.n1:ℤ)+64*(((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ))≤2097152+65*(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)∧127*(d.D.n1:ℤ)+128*(2*((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ))≤2097152+129*(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)∧6*(d.D.n1:ℤ)+7*((B6407H16Total.nativeExceptional d.D):ℤ)+40*(d.D.n3:ℤ)+4*(outside.card:ℤ)≤55800+4*(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)∧381*(d.D.n1:ℤ)+128*(((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ))≤6291456+131*(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (stable:tax d.D=den.natDegree)
  (large:1000000 < S.card):
  JetCap1Certificate6430 u₀ u₁ q S P Az:=by
 let use (t:K) (ht:t∈S):NativeAt f t (P t) (Az t):=
  if eq:t=z then eq ▸ d else (native t ht).some
 have anchor:use z hz=d:=by simp [use]
 have low':LowRepresentative (use z hz):=anchor.symm ▸ low
 have mid':(use z hz).D.gj 1=0:=anchor.symm ▸ mid
 obtain ⟨z₁,h₁,sep⟩:=Finset.exists_mem_ne (s:=S) (by omega) z
 have big:2*(f.WF - 5242874) < S.card:=by omega
 have many:mixed q f.F+(f.WF - 5242874)/3 < S.card:=by rcases hq with rfl | rfl <;> omega
 obtain ⟨rho,mon,degree,simple,countSup,points⟩:=
  native_exterior_family6430 hq S P Az use hz h₁ sep.symm low' geom clean mid' big many den red
 rw [anchor] at degree countSup points
 have mzero:=d.generic_middle_zero clean mid
 obtain ⟨bad,price,units⟩:=native_exterior_units6411 S P Az use z d mzero rho mon
  (fun x hx=> ⟨(points x hx).2.1,(points x hx).2.2.2.1⟩)
 have dmax:=d.D.natDegree_gj_le 2
 change (d.D.gj 2).natDegree≤ d.D.W_F+1 - 5242875 at dmax
 rw [d.weight] at dmax
 have dr:rho.natDegree≤280000:=by omega
 have cm:rho.natDegree*mixed q f.F≤280000*(42*q):=Nat.mul_le_mul dr height
 have reserve:280000*(42*q)≤10000000000000000*q:=by
  rw [← Nat.mul_assoc];exact Nat.mul_le_mul_right q (by decide)
 have away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0:=by
  intro i zeros
  have mapped:(rho.map (algebraMap K (AlgebraicClosure K))).eval
    (algebraMap K (AlgebraicClosure K) (BinaryIRSProfile.domain i))=0:=by
   rw [eval_map_apply,zeros,map_zero]
  exact (points _ mapped).1 i rfl
 have jfac:NativeExteriorFactor6430 f den rho:=by
  intro u capU tests
  exact native_exterior_factor_jetcap1 f den red mzero
   (spatialCap6430 f+2*1120*rho.natDegree) plan6430.s (q*plan6430.seed) plan6430.J 1120
   rho mon simple (fun x hx=> (points x hx).2.2) u capU tests
 have kcap: ∀ i,f.k i≤3:=fun i=> d.orders ▸ low.orderCap i
 exact exterior_jetcap1_certificate_6430 hq f wfLo wfHi height kcap plane deriv evCap vCap S P Az
  native agreement gap hz d s mid mzero R T normal band den red stable rho mon.ne_zero away
  countSup bad (price.trans (cm.trans reserve)) units jfac
end
end ProximityPrize.SubmissionBinaryLower.B6445Small
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6445Big
open B6407GradedShear B6407HomogeneousShear
open B6407TotalDegree (diagonalTop)
set_option maxHeartbeats 1500000
def sourceMoments6430:Fin 8→ℕ:= ![9280409,30836480085,1322363971,32334352854880124,128221939533780964200,7833236431497128136,7470365409177,1318728216085]
private theorem srcPrefix1759:
  affineMoments 1048575 1994 4652 1995 = ![1991010,2646715960,0,2775278864399020,4151123361424834165,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem srcPrefix6445:
  affineMoments 1048575 1994 4652 4653 = ![7292391,20265856378,0,21250263744051526,68825520558709198168,0,0,0]:=by
 apply extendPairReceipt 1048575 1994 4652 1995 1329 0 1994 0 1995 0 0 (by decide) _ _ srcPrefix1759
 ·intro j hj
  constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
 ·intro j hj
  constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
 ·decide +kernel
theorem source6430_receipt:
  affineMoments 1048575 1994 4652 6647=sourceMoments6430:=by
 apply extendPairReceipt 1048575 1994 4652 4653 997 1 1993 2 1993 2 (-2) (by decide) _ _ srcPrefix6445
 ·intro j hj
  constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
 ·intro j hj
  constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
 ·decide +kernel
def cofactorMoments6430:Fin 8→ℕ:= ![9267782,30771354265,1320375953,32266063565393478,127852726892098068782,7815229777632090616,7453192905705,1316085476161]
private theorem cofPrefix1758:
  affineMoments 1048575 1993 4648 1994 = ![1989015,2642737930,0,2771107603580785,4142805867353273575,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofPrefix6440:
  affineMoments 1048575 1993 4648 4648 = ![7279764,20210670648,0,21192397382448612,68567096696138240998,0,0,0]:=by
 apply extendPairReceipt 1048575 1993 4648 1994 1327 0 1993 0 1994 0 0 (by decide) _ _ cofPrefix1758
 ·intro j hj
  constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
 ·intro j hj
  constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
 ·decide +kernel
private theorem cofPrefix6441:
  affineMoments 1048575 1993 4648 4649 = ![7281757,20219934112,0,21202110817227384,68612244740989973254,0,0,0]:=by
 rw [show (4649:ℕ)=4648+1 by decide,momentsNext,cofPrefix6440]
 decide +kernel
private theorem cofPrefix8197:
  affineMoments 1048575 1993 4648 6641 = ![9267781,30771347624,1320373960,32266056601808896,127852680646932859720,7815215899208018690,7453179670192,1316081504112]:=by
 apply extendPairReceipt 1048575 1993 4648 4649 996 1 1993 2 1991 2 (-2) (by decide) _ _ cofPrefix6441
 ·intro j hj
  constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
 ·intro j hj
  constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
 ·decide +kernel
theorem cofactor6430_receipt:
  affineMoments 1048575 1993 4648 6642=cofactorMoments6430:=by
 rw [show (6642:ℕ)=6641+1 by decide,momentsNext,cofPrefix8197]
 decide +kernel
/-- Each exterior corner uses the same number of discarded roots in both inequalities. -/
theorem exterior_corners6430 (t n₀ n₁ v E z r B:ℤ)
  (h₀:0≤ n₀) (h₁:0≤ n₁) (hv:0≤ v) (hE:0≤ E) (hr:0≤ r) (hb:0≤ B)
  (upper:t≤280000) (hzt:z≤ t) (supply:z≤ r+n₀+v+E+n₁+B)
  (band:143*(8*(t)+12*n₀+7*n₁-2097176)+95*n₁+800*n₀≤10485688+(32*E+1112*v)∧(15*n₁+8*(E+16*v+4*B)≤9*(8*(t)+12*n₀+7*n₁-2097176)∨(280*n₁+48*E+136*(E+16*v+4*B)≤4194352+144*(8*(t)+12*n₀+7*n₁-2097176)∧150*n₁+48*E+72*(E+16*v+4*B)≤48+210*(8*(t)+12*n₀+7*n₁-2097176)∧63*n₁+64*(2*E+16*v+4*B)≤2097152+65*(8*(t)+12*n₀+7*n₁-2097176)∧840*n₁+144*E+272*(E+16*v+4*B)≤12583056+296*(8*(t)+12*n₀+7*n₁-2097176)∧150*n₁+48*E+48*(E+16*v+4*B)≤48+186*(8*(t)+12*n₀+7*n₁-2097176))))
  (cost:2097176+16*v+E+4*B≤8*t+12*n₀+7*n₁):
  0 < -1326961033979560864951+5130826465760607*t+8792008928252910*n₀+4320264315113856*n₁ - 5047680700908642*v+394165995329494*E - 1100601920578311*z+1099239879465904*r ∧
  0 < -1327291237020526470139+5130826122852673*t+8792109853482210*n₀+4320365539202146*n₁ - 5047378883016728*v+393781388443372*E - 1100650774488572*z+1098212562721808*r ∧
  0 < -1327411812012555048400+5130777268942412*t+8792209596321306*n₀+4320465282041242*n₁ - 5047378883016728*v+393816989869716*E - 1100552993111384*z+1098065890729804*r ∧
  0 < -2653922065562466706498+10261652922253432*t+17584017840624994*n₀+8640528622424156*n₁ - 10095361392699602*v+788331989946940*E - 2201203839168604*z+2198479756945784*r ∧
  0 < -2654582471644397916874+10261652236437564*t+17584219691083594*n₀+8640731070600736*n₁ - 10094757756915774*v+787562776174696*E - 2201301546989126*z+2196425123457592*r ∧
  0 < -2654823621628455073396+10261554528617042*t+17584419176761786*n₀+8640930556278928*n₁ - 10094757756915774*v+787633979027384*E - 2201105984234750*z+2196131779473584*r:=by
 rcases band with ⟨left,h|h⟩ <;> refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
end ProximityPrize.SubmissionBinaryLower.B6445Big
end
