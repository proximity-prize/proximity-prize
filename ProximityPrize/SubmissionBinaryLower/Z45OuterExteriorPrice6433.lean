import ProximityPrize.SubmissionBinaryLower.BlockZ50Capture
import ProximityPrize.SubmissionBinaryLower.Z45OuterExteriorMoments6430
import ProximityPrize.SubmissionBinaryLower.ExteriorPlanDefs6412
import ProximityPrize.SubmissionBinaryLower.BetaKernelZeroMiddleProfile
/-! A separate multiplicity schedule for the large residual. -/
namespace ProximityPrize.SubmissionBinaryLower.B6445Outer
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
/-! ### Part 1: Plan Constants, `64.51` P64 Allowance Receipt, and Moment Receipts -/
abbrev plan6430:Plan:=⟨3134,1888,780,7046,0,480083000,0,0,302⟩
def jetcap1Witness (q:ℕ):CapWitness:=
 ⟨true,1145,(if q=1 then 9579310987 else 7184483241),(if q=1 then 105 else 140),(if q=1 then 110 else 114),(if q=1 then 429976 else 429972),11703619317,(if q=1 then 9605324070 else 14408120142),0,0⟩
theorem jetcap1_allowance_receipt (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 2354 14598 15716164079 245740603 q (480162296*q)
   (5620000000000000000*q) (jetcap1Witness q)=true:=by
 rcases hq with rfl | rfl <;> decide +kernel
def cornerH6430 (q:ℕ) (c:Fin 3):ℕ:= ![5*q,42*q,42*q] c
def cornerS6430 (q:ℕ) (c:Fin 3):ℕ:= ![0,0,37*q] c
private theorem loc_2149_1758:
  rankKerD 2354 1888=7393173195∧localMoment 2354 1888=16955769987930:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2149_1757:
  rankKerD 2354 1887=7390292549∧localMoment 2354 1887=16945949511702:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2148_1757:
  rankKerD 2353 1887=7383187527∧localMoment 2353 1887=16925038148824:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2890_1758:
  rankKerD 3134 1888=14087726385∧localMoment 3134 1888=39288989984550:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2888_1757:
  rankKerD 3132 1887=14061941690∧localMoment 3132 1887=39193230853436:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2887_1757:
  rankKerD 3131 1887=14051899718∧localMoment 3131 1887=39156210319808:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2406_1758:
  rankKerD 2656 1888=9712550560∧localMoment 2656 1888=24122609855912:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2404_1757:
  rankKerD 2654 1887=9692240399∧localMoment 2654 1887=24055770402602:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] rankKerD localMoment
/-! ### Part 2: Exact Debt & Exterior Margin Formulas at `A = 1478661` -/
def primaryCoeff6430 (c:Fin 6):ℤ × ℤ × ℤ:=
 ![(2880646,7390292549, -9820476228),
  (9985668,7383187527, -30731839106),
  (9985668,7383187527, -30731839106),
  (25784695,14061941690, -95759131114),
  (20310161,9692240399, -66839453310),
  (35826667,14051899718, -132779664742)] c
def regularUnits6430:Fin 6→ℤ:= ![0,0,0,2687880,0,0]
def tailColumns6430:Fin 6→ℤ:= ![0,0,0,0,661380,0]
def tailSpectral6430:Fin 6→ℤ:= ![0,0,0,0,6534199746,0]
def exteriorUnits6430:ℕ:=12889376
theorem exteriorUnits_eq6430:
  (∑ i:Fin 944,(plan6430.J+3*plan6430.s+2*i.val+1))=exteriorUnits6430:=by
 have total (a:ℕ):(∑ i:Fin 944,(a+2*i.val+1))=944*(a+1)+2*(944*943/2):=by
  have eq (i:Fin 944):a+2*i.val+1=(a+1)+2*i.val:=by omega
  simp only [eq,Finset.sum_add_distrib, ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul]
  rw [Finset.sum_fin_eq_sum_range]
  have cutEq:(∑ i∈Finset.range 944,if h:i < 944 then (⟨i,h⟩:Fin 944).val else 0) =
    ∑ i∈Finset.range 944,i:=by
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
private theorem tail_col_257:
  (∑ i∈Finset.range 302,(((((1888:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ))))=661380:=by
 have h:=sum_range_quad6430 302 1889 2 0
 have eq:(∑ i∈Finset.range 302,(((((1888:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ)))) =
   ∑ i∈Finset.range 302,((1889:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw [eq]
 generalize (∑ i∈Finset.range 302,((1889:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem tail_spec_257:
  (∑ i∈Finset.range 302,
   (((((1888:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((7046+1888:ℕ):ℤ)+5*i+1)))) =
   6534199746:=by
 have h:=sum_range_quad6430 302 16878215 29204 12
 have eq:(∑ i∈Finset.range 302,
   (((((1888:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((7046+1888:ℕ):ℤ)+5*i+1)))) =
   ∑ i∈Finset.range 302,((16878215:ℤ)+(29204:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw [eq]
 generalize (∑ i∈Finset.range 302,((16878215:ℤ)+(29204:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)))=v at h ⊢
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
    loc_2149_1758.1,loc_2149_1758.2,loc_2149_1757.1,loc_2149_1757.2,
    loc_2148_1757.1,loc_2148_1757.2,loc_2890_1758.1,loc_2890_1758.2,
    loc_2888_1757.1,loc_2888_1757.2,loc_2887_1757.1,loc_2887_1757.2,
    loc_2406_1758.1,loc_2406_1758.2,loc_2404_1757.1,loc_2404_1757.2] <;>
   ring
 have hr:regularDebt plan6430 q H c =
   regularUnits6430 c*(q*plan6430.seed+(plan6430.s:ℤ)*H+1):=by
  fin_cases c
  ·simp [regularDebt,regularUnits6430]
  ·simp [regularDebt,regularUnits6430,Plan.base,classPrimary,classMiss]
  ·simp [regularDebt,regularUnits6430]
  ·change (Fintype.card (B6402RegularSystem.Tests 3134 1888 780 7046
    (q*480083000+1888*H)):ℤ)=2687880*((q:ℤ)*480083000+1888*H+1)
   rw [B6402RegularSystem.card_tests 3134 1888 780 7046 _ (by decide) (by decide)]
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
  ·change tailBillZ50 1888 (7046+1888) (q*480083000) H 302 1 =
    661380*((q:ℤ)*480083000+1)+6534199746*H
   rw [tailBill_linear6430,tail_col_257,tail_spec_257]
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
 momentFormula sourceMoments6430 W T q h a.tau 1 -
  momentFormula cofactorMoments6430 (W - a.wf) (T - H) q h a.tau 2 -
  2*debtFormula6430 q H a.counts
def exteriorDelta6430 (q H h:ℕ):ℤ:=
 let T:ℤ:=q*plan6430.seed
 1888*(exteriorSlope6412 sourceMoments6430 T q h -
     exteriorSlope6412 cofactorMoments6430 (T - H) q h) -
 2*(exteriorUnits6430:ℤ)*(T+(plan6430.s:ℤ)*H+1)
def exteriorRaw6430 (q H h:ℕ) (a:Profile) (r:ℤ):ℤ:=
 rawMargin6430 q H h a+exteriorDelta6430 q H h*r
def ExteriorLowerPass6430 (a:Profile) (r:ℤ):Prop:=
 let W:=planWidth6430 a.counts+1888*r
 1048575*((plan6430.J:ℤ)+plan6430.s)+a.tau*plan6430.s≤ W ∧
 1048575*((plan6430.J:ℤ)+plan6430.s - 5)+a.tau*(plan6430.s - 1)≤ W - a.wf ∧
 ∀ q:ℕ,q=1∨q=2 → ∀ c:Fin 3,
  0 < exteriorRaw6430 q (cornerH6430 q c) (cornerS6430 q c) a r
/-! ### Part 3: Direct Closure of `ExteriorLowerPass6430` from `(Z)` Alone -/
/-- The same common-root count B appears in both the resultant and locator bounds. -/
theorem exterior_pass_of_direct_row (a:Profile) (r B:ℤ) (hb:0≤ B) (upper:a.wf≤5621000)
  (ht:0≤ a.wf - 5242874) (hn0:0≤ a.n0) (hn1:0≤ a.n1) (hv:0≤ a.n3)
  (hE:0≤ a.e2) (_hf:0≤ a.e1) (hr:0≤ r) (hfle:a.e1≤ a.n1)
  (hZ:2097176+16*a.n3+a.e2+4*B≤8*(a.wf - 5242874)+12*a.n0+7*a.n1)
  (hzt:a.tau≤ a.wf - 5242874)
  (hzsup:a.tau≤ r+a.n0+a.n3+a.e2+a.e1+B)
  (hplane:(a.wf - 5242874)+2*(a.n0+a.n1)≤480220)
  (hderiv:3*(a.wf - 5242874)+4*(a.n0+a.n1) < 1048576+2*a.n3)
  (band:10485688+(32*a.e2+1112*a.n3)≤143*(8*(a.wf - 5242874)+12*a.n0+7*a.n1-2097176)+95*a.n1+800*a.n0)
  (hEv:a.e2+3*a.n3≤201801):
  ExteriorLowerPass6430 a r:=by
 set t:ℤ:=a.wf - 5242874
 have hwf:a.wf=t+5242874:=by dsimp [t];omega
 have hWexp:planWidth6430 a.counts =
   10233093107 - 1560*(a.n0+a.n1) - 956*a.e2:=by
  unfold planWidth6430 Profile.counts plan6430 Plan.base classMiss A6430
  rw [Fin.sum_univ_six]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
  ring
 refine ⟨?_, ?_, ?_⟩
 ·-- Source room: 1048575 * (7046 + 1888) + 1888 * tau ≤ planWidth6430 + 1888 * r
  dsimp only
  rw [hWexp]
  change 1048575*((7046:ℤ)+1888)+a.tau*1888≤_
  omega
 ·-- Cofactor room: 1048575 * (7046 + 1888 - 5) + 1887 * tau ≤ planWidth6430 + 1888 * r - wf
  dsimp only
  rw [hWexp,hwf]
  change 1048575*((7046:ℤ)+1888 - 5)+a.tau*(1888 - 1)≤_
  omega
 ·have all:=exterior_corners6430 t a.n0 a.n1 a.n3 a.e2 a.tau r B hn0 hn1 hv hE hr hb
   (by omega) hzt (by omega) band hZ
  obtain ⟨c0,c1,c2,c3,c4,c5⟩:=all
  intro q hq c
  rcases hq with rfl | rfl <;> fin_cases c
  ·have hval:exteriorRaw6430 1 (cornerH6430 1 0) (cornerS6430 1 0) a r =
     -1714077453762089995604+6382002214617948*t+13640371963931656*a.n0+6818413289845588*a.n1 - 7061024225318808*a.n3+502810033214886*a.e2 - 855624809934816*a.tau+854428388550720*r:=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw [hWexp,hwf,Fin.sum_univ_six]
    simp only [Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430,cofactorMoments6430,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0 < exteriorRaw6430 1 (cornerH6430 1 0) (cornerS6430 1 0) a r
   rw [hval];exact c0
  ·have hval:exteriorRaw6430 1 (cornerH6430 1 1) (cornerS6430 1 1) a r =
     -1714319002304753877910+6382001722752417*t+13640473884830290*a.n0+6818515736515850*a.n1 - 7060647953122320*a.n3+502555165972140*a.e2 - 855666277783680*a.tau+853556230173536*r:=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw [hWexp,hwf,Fin.sum_univ_six]
    simp only [Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430,cofactorMoments6430,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0 < exteriorRaw6430 1 (cornerH6430 1 1) (cornerS6430 1 1) a r
   rw [hval];exact c1
  ·have hval:exteriorRaw6430 1 (cornerH6430 1 2) (cornerS6430 1 2) a r =
     -1714463050942180664422+6381960254903553*t+13640576757570130*a.n0+6818618609255690*a.n1 - 7060647953122320*a.n3+502618208497324*a.e2 - 855583276141888*a.tau+853431727780704*r:=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw [hWexp,hwf,Fin.sum_univ_six]
    simp only [Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430,cofactorMoments6430,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0 < exteriorRaw6430 1 (cornerH6430 1 2) (cornerS6430 1 2) a r
   rw [hval];exact c2
  ·have hval:exteriorRaw6430 2 (cornerH6430 2 0) (cornerS6430 2 0) a r =
     -3428154903954209026334+12764004415942233*t+27280743899450774*a.n0+13636826565488682*a.n1 - 14122048435929432*a.n3+1005620065382436*a.e2 - 1711249618087360*a.tau+1708856775321056*r:=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw [hWexp,hwf,Fin.sum_univ_six]
    simp only [Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430,cofactorMoments6430,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0 < exteriorRaw6430 2 (cornerH6430 2 0) (cornerS6430 2 0) a r
   rw [hval];exact c3
  ·have hval:exteriorRaw6430 2 (cornerH6430 2 1) (cornerS6430 2 1) a r =
     -3428638001039536790946+12764003432211171*t+27280947741248042*a.n0+13637031458829206*a.n1 - 14121295891536456*a.n3+1005110330896944*a.e2 - 1711332553785088*a.tau+1707112458566688*r:=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw [hWexp,hwf,Fin.sum_univ_six]
    simp only [Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430,cofactorMoments6430,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0 < exteriorRaw6430 2 (cornerH6430 2 1) (cornerS6430 2 1) a r
   rw [hval];exact c4
  ·have hval:exteriorRaw6430 2 (cornerH6430 2 2) (cornerS6430 2 2) a r =
     -3428926098314390363970+12763920496513443*t+27281153486727722*a.n0+13637237204308886*a.n1 - 14121295891536456*a.n3+1005236415947312*a.e2 - 1711166550501504*a.tau+1706863453781024*r:=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw [hWexp,hwf,Fin.sum_univ_six]
    simp only [Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430,cofactorMoments6430,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0 < exteriorRaw6430 2 (cornerH6430 2 2) (cornerS6430 2 2) a r
   rw [hval];exact c5
end ProximityPrize.SubmissionBinaryLower.B6445Outer
