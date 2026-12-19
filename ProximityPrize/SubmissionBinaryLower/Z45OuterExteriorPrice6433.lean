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
abbrev plan6430:Plan:=⟨3564,2124,879,8046,0,421419000,0,0,337⟩
def jetcap1Witness (q:ℕ):CapWitness:=
 ⟨true,1304,(if q=1 then 10845431555 else 8192592182),(if q=1 then 105 else 139),(if q=1 then 98 else 102),(if q=1 then 429908 else 429904),13332027962,(if q=1 then 10939311048 else 16409119248),0,0⟩
theorem jetcap1_allowance_receipt (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 2685 16542 17793424913 279884519 q (421508208*q)
   (5620000000000000000*q) (jetcap1Witness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
def cornerH6430 (q:ℕ) (c:Fin 3):ℕ:= ![5*q,42*q,42*q] c
def cornerS6430 (q:ℕ) (c:Fin 3):ℕ:= ![0,0,37*q] c
private theorem loc_2149_1758:
  rankKerD 2685 2124=10859355795∧localMoment 2685 2124=28268915599145:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2149_1757:
  rankKerD 2685 2123=10855592199∧localMoment 2685 2123=28254410613121:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2148_1757:
  rankKerD 2684 2123=10846443630∧localMoment 2684 2123=28223802183115:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2890_1758:
  rankKerD 3564 2124=20547144420∧localMoment 3564 2124=64973053314015:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2888_1757:
  rankKerD 3562 2123=20513994953∧localMoment 3562 2123=64833435218297:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2887_1757:
  rankKerD 3561 2123=20501121765∧localMoment 3561 2123=64779562818017:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2406_1758:
  rankKerD 3022 2124=14185510747∧localMoment 3022 2124=39942524938333:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2404_1757:
  rankKerD 3020 2123=14159383974∧localMoment 3020 2123=39845000339291:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] rankKerD localMoment
/-! ### Part 2: Exact Debt & Exterior Margin Formulas at `A = 1478581` -/
def primaryCoeff6430 (c:Fin 6):ℤ × ℤ × ℤ:=
 ![(3763596,10855592199,-14504986024),
  (12912165,10846443630,-45113416030),
  (12912165,10846443630,-45113416030),
  (33149467,20513994953,-139618095718),
  (26126773,14159383974,-97524599042),
  (46022655,20501121765,-193490495998)] c
def regularUnits6430:Fin 6→ℤ:= ![0,0,0,3446559,0,0]
def tailColumns6430:Fin 6→ℤ:= ![0,0,0,0,829357,0]
def tailSpectral6430:Fin 6→ℤ:= ![0,0,0,0,9309654319,0]
def exteriorUnits6430:ℕ:=16439760
theorem exteriorUnits_eq6430:
  (∑ i:Fin 1062,(plan6430.J+3*plan6430.s+2*i.val+1))=exteriorUnits6430:=by
 have total (a:ℕ):(∑ i:Fin 1062,(a+2*i.val+1))=1062*(a+1)+2*(1062*1061/2):=by
  have eq (i:Fin 1062):a+2*i.val+1=(a+1)+2*i.val:=by omega
  simp only [eq,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul]
  rw [Finset.sum_fin_eq_sum_range]
  have cutEq:(∑ i∈Finset.range 1062,if h:i<1062 then (⟨i,h⟩:Fin 1062).val else 0) =
    ∑ i∈Finset.range 1062,i:=by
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
 rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i _
 ring
private theorem tail_col_257:
  (∑ i∈Finset.range 337,(((((2124:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ))))=829357:=by
 have h:=sum_range_quad6430 337 2125 2 0
 have eq:(∑ i∈Finset.range 337,(((((2124:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ)))) =
   ∑ i∈Finset.range 337,((2125:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw [eq]
 generalize (∑ i∈Finset.range 337,((2125:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem tail_spec_257:
  (∑ i∈Finset.range 337,
   (((((2124:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((8046+2124:ℕ):ℤ)+5*i+1)))) =
   9309654319:=by
 have h:=sum_range_quad6430 337 21613375 33092 12
 have eq:(∑ i∈Finset.range 337,
   (((((2124:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((8046+2124:ℕ):ℤ)+5*i+1)))) =
   ∑ i∈Finset.range 337,((21613375:ℤ)+(33092:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw [eq]
 generalize (∑ i∈Finset.range 337,((21613375:ℤ)+(33092:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)))=v at h ⊢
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
  ·change (Fintype.card (B6402RegularSystem.Tests 3564 2124 879 8046
    (q*421419000+2124*H)):ℤ)=3446559*((q:ℤ)*421419000+2124*H+1)
   rw [B6402RegularSystem.card_tests 3564 2124 879 8046 _ (by decide) (by decide)]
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
  ·change tailBillZ50 2124 (8046+2124) (q*421419000) H 337 1 =
    829357*((q:ℤ)*421419000+1)+9309654319*H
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
 2124*(exteriorSlope6412 sourceMoments6430 T q h -
     exteriorSlope6412 cofactorMoments6430 (T - H) q h) -
 2*(exteriorUnits6430:ℤ)*(T+(plan6430.s:ℤ)*H+1)
def exteriorRaw6430 (q H h:ℕ) (a:Profile) (r:ℤ):ℤ:=
 rawMargin6430 q H h a+exteriorDelta6430 q H h*r
def ExteriorLowerPass6430 (a:Profile) (r:ℤ):Prop:=
 let W:=planWidth6430 a.counts+2124*r
 1048575*((plan6430.J:ℤ)+plan6430.s)+a.tau*plan6430.s≤ W ∧
 1048575*((plan6430.J:ℤ)+plan6430.s - 5)+a.tau*(plan6430.s - 1)≤ W - a.wf ∧
 ∀ q:ℕ,q=1∨q=2 → ∀ c:Fin 3,
  0<exteriorRaw6430 q (cornerH6430 q c) (cornerS6430 q c) a r
/-! ### Part 3: Direct Closure of `ExteriorLowerPass6430` from `(Z)` Alone -/
/-- The same common-root count B appears in both the resultant and locator bounds. -/
theorem exterior_pass_of_direct_row (a:Profile) (r B:ℤ) (hb:0≤ B) (upper:a.wf≤5622500)
  (ht:0≤ a.wf - 5242874) (hn0:0≤ a.n0) (hn1:0≤ a.n1) (hv:0≤ a.n3)
  (hE:0≤ a.e2) (_hf:0≤ a.e1) (hr:0≤ r) (hfle:a.e1≤ a.n1)
  (hZ:2097176+16*a.n3+a.e2+4*B≤8*(a.wf - 5242874)+12*a.n0+7*a.n1)
  (hzt:a.tau≤ a.wf - 5242874)
  (hzsup:a.tau≤ r+a.n0+a.n3+a.e2+a.e1+B)
  (hplane:(a.wf - 5242874)+2*(a.n0+a.n1)≤482480)
  (hderiv:3*(a.wf - 5242874)+4*(a.n0+a.n1)<1048576+2*a.n3)
  (band:16777120+(48*a.e2+1668*a.n3)≤214*(8*(a.wf - 5242874)+12*a.n0+7*a.n1-2097176)+150*a.n1+1150*a.n0)
  (hEv:a.e2+3*a.n3≤205380):
  ExteriorLowerPass6430 a r:=by
 set t:ℤ:=a.wf - 5242874
 have hwf:a.wf=t+5242874:=by dsimp [t];omega
 have hWexp:planWidth6430 a.counts =
   11626773185 - 1758*(a.n0+a.n1) - 1084*a.e2:=by
  unfold planWidth6430 Profile.counts plan6430 Plan.base classMiss A6430
  rw [Fin.sum_univ_six]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
  ring
 refine ⟨?_, ?_, ?_⟩
 ·-- Source room: 1048575 * (8046 + 2124) + 2124 * tau ≤ planWidth6430 + 2124 * r
  dsimp only
  rw [hWexp]
  change 1048575*((8046:ℤ)+2124)+a.tau*2124≤_
  omega
 ·-- Cofactor room: 1048575 * (8046 + 2124 - 5) + 2123 * tau ≤ planWidth6430 + 2124 * r - wf
  dsimp only
  rw [hWexp,hwf]
  change 1048575*((8046:ℤ)+2124 - 5)+a.tau*(2124 - 1)≤_
  omega
 ·have all:=exterior_corners6430 t a.n0 a.n1 a.n3 a.e2 a.tau r B hn0 hn1 hv hE hr hb
   (by omega) hzt (by omega) band hZ
  obtain ⟨c0,c1,c2,c3,c4,c5⟩:=all
  intro q hq c
  rcases hq with rfl | rfl<;>fin_cases c
  ·have hval:exteriorRaw6430 1 (cornerH6430 1 0) (cornerS6430 1 0) a r =
     -1937296653585468177854+7197459292661890*t+15417936060236428*a.n0+7707235751462992*a.n1 - 7944940073509658*a.n3+568645240540888*a.e2 - 950570036106384*a.tau+949257557258112*r:=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw [hWexp,hwf,Fin.sum_univ_six]
    simp only [Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430,cofactorMoments6430,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 1 (cornerH6430 1 0) (cornerS6430 1 0) a r
   rw [hval];exact c0
  ·have hval:exteriorRaw6430 1 (cornerH6430 1 1) (cornerS6430 1 1) a r =
     -1937639874943625765630+7197458660727383*t+15418081557534302*a.n0+7707381925754972*a.n1 - 7944397404536362*a.n3+568283266685524*a.e2 - 950629084405200*a.tau+948015850433220*r:=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw [hWexp,hwf,Fin.sum_univ_six]
    simp only [Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430,cofactorMoments6430,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 1 (cornerH6430 1 1) (cornerS6430 1 1) a r
   rw [hval];exact c1
  ·have hval:exteriorRaw6430 1 (cornerH6430 1 2) (cornerS6430 1 2) a r =
     -1937844104659797471824+7197399612428567*t+15418228281015950*a.n0+7707528649236620*a.n1 - 7944397404536362*a.n3+568373737819828*a.e2 - 950510904347112*a.tau+947838580424676*r:=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw [hWexp,hwf,Fin.sum_univ_six]
    simp only [Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430,cofactorMoments6430,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 1 (cornerH6430 1 2) (cornerS6430 1 2) a r
   rw [hval];exact c2
  ·have hval:exteriorRaw6430 2 (cornerH6430 2 0) (cornerS6430 2 0) a r =
     -3874593302574530899396+14394918568244469*t+30835872083887074*a.n0+15414471484637340*a.n1 - 15889880128166058*a.n3+1137290479732428*a.e2 - 1901140069957080*a.tau+1898515112262660*r:=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw [hWexp,hwf,Fin.sum_univ_six]
    simp only [Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430,cofactorMoments6430,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 2 (cornerH6430 2 0) (cornerS6430 2 0) a r
   rw [hval];exact c3
  ·have hval:exteriorRaw6430 2 (cornerH6430 2 1) (cornerS6430 2 1) a r =
     -3875279745290846074948+14394917304375455*t+30836163078482822*a.n0+15414763833221300*a.n1 - 15888794790219466*a.n3+1136566532021700*a.e2 - 1901258166554712*a.tau+1896031698612876*r:=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw [hWexp,hwf,Fin.sum_univ_six]
    simp only [Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430,cofactorMoments6430,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 2 (cornerH6430 2 1) (cornerS6430 2 1) a r
   rw [hval];exact c4
  ·have hval:exteriorRaw6430 2 (cornerH6430 2 2) (cornerS6430 2 2) a r =
     -3875688204723189487336+14394799207777823*t+30836456525446118*a.n0+15415057280184596*a.n1 - 15888794790219466*a.n3+1136747474290308*a.e2 - 1901021806438536*a.tau+1895677158595788*r:=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw [hWexp,hwf,Fin.sum_univ_six]
    simp only [Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430,cofactorMoments6430,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 2 (cornerH6430 2 2) (cornerS6430 2 2) a r
   rw [hval];exact c5
