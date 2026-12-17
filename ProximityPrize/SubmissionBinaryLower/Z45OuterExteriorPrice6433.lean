import ProximityPrize.SubmissionBinaryLower.BlockZ50Capture
import ProximityPrize.SubmissionBinaryLower.Z45OuterExteriorMoments6430
import ProximityPrize.SubmissionBinaryLower.GroupOfExteriorGraphCapture6411
import ProximityPrize.SubmissionBinaryLower.GroupOfExteriorGraphCapture6411
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleHybridDebt6407
import ProximityPrize.SubmissionBinaryLower.ExteriorPlanDefs6412
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleHybridDebt6407
import ProximityPrize.SubmissionBinaryLower.BetaKernelZeroMiddleProfile
import ProximityPrize.SubmissionBinaryLower.NativePlaceZeroMiddleSimple6407
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleHybridDebt6407
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleHybridDebt6407
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432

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
open B6430StrongFourthGates (A6430 allowance6430)
open BetaKernel.Table.ZeroMiddle (tax exceptional finiteOnes finiteOnes_le)
open P64LineOrder P64Caps.Weighted
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

/-! ### Part 1: Plan Constants, `64.51` P64 Allowance Receipt, and Moment Receipts -/

abbrev plan6430:Plan:=⟨3203,1926,798,7222,0,497500000,0,0,285⟩

def jetcap1Witness (q:ℕ):CapWitness:=
  ⟨true, 1105,8547292502,120,115,430051,11292480128,9277239142*q, 0, 0⟩

theorem jetcap1_allowance_receipt (q:ℕ) (hq:q=1∨q=2):
    Binary6407NativeCaps.allowance 2405 14926 16026412735 237373649 q (497580892*q)
      (5620000000000000000*q) (jetcap1Witness q)=true:=by
  rcases hq with rfl | rfl <;> decide +kernel

def cornerH6430 (q:ℕ) (c:Fin 3):ℕ:= ![5*q,42*q,42*q] c
def cornerS6430 (q:ℕ) (c:Fin 3):ℕ:= ![0,0,37*q] c

private theorem loc_2149_1758:
    rankKerD 2405 1926=7875337965∧localMoment 2405 1926=18443028262100:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_2149_1757:
    rankKerD 2405 1925=7872329790∧localMoment 2405 1925=18432561023890:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_2148_1757:
    rankKerD 2404 1925=7864921910∧localMoment 2404 1925=18410294151495:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_2890_1758:
    rankKerD 3203 1926=15017467890∧localMoment 3203 1926=42782196173802:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_2888_1757:
    rankKerD 3201 1925=14990562576∧localMoment 3201 1925=42680123484350:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_2887_1757:
    rankKerD 3200 1925=14980089300∧localMoment 3200 1925=42640675067375:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_2406_1758:
    rankKerD 2690 1926=10144434720∧localMoment 2690 1926=25577423355975:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_2404_1757:
    rankKerD 2688 1925=10123516116∧localMoment 2688 1925=25507557829103:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

attribute [local irreducible] rankKerD localMoment

/-! ### Part 2: Exact Debt & Exterior Margin Formulas at `A = 1478741` -/

def primaryCoeff6430 (c:Fin 6):ℤ × ℤ × ℤ:=
  ![(3008175,7872329790, -10467238210),
    (10416055,7864921910, -32734110605),
    (10416055,7864921910, -32734110605),
    (26905314,14990562576, -102072689452),
    (20918604,10123516116, -69865526872),
    (37378590,14980089300, -141521106427)] c

def regularUnits6430:Fin 6→ℤ:= ![0,0,0,2824920,0,0]
def tailColumns6430:Fin 6→ℤ:= ![0,0,0,0,630135,0]
def tailSpectral6430:Fin 6→ℤ:= ![0,0,0,0,6325128975,0]

def exteriorUnits6430:ℕ:=13446369

theorem exteriorUnits_eq6430:
    (∑ i:Fin 963,(plan6430.J+3*plan6430.s+2*i.val+1))=exteriorUnits6430:=by
  have total (a:ℕ):(∑ i:Fin 963,(a+2*i.val+1))=963*(a+1)+2*(963*962/2):=by
    have eq (i:Fin 963):a+2*i.val+1=(a+1)+2*i.val:=by omega
    simp only [eq,Finset.sum_add_distrib, ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    rw [Finset.sum_fin_eq_sum_range]
    have cutEq:(∑ i∈Finset.range 963,if h:i < 963 then (⟨i,h⟩:Fin 963).val else 0) =
        ∑ i∈Finset.range 963,i:=by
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
    (∑ i∈Finset.range 285,(((((1926:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ))))=630135:=by
  have h:=sum_range_quad6430 285 1927 2 0
  have eq:(∑ i∈Finset.range 285,(((((1926:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ)))) =
      ∑ i∈Finset.range 285,((1927:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
    apply Finset.sum_congr rfl;intro i _;ring
  rw [eq]
  generalize (∑ i∈Finset.range 285,((1927:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
  norm_num at h
  omega

private theorem tail_spec_257:
    (∑ i∈Finset.range 285,
      (((((1926:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((7222+1926:ℕ):ℤ)+5*i+1)))) =
      6325128975:=by
  have h:=sum_range_quad6430 285 17630123 29860 12
  have eq:(∑ i∈Finset.range 285,
      (((((1926:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((7222+1926:ℕ):ℤ)+5*i+1)))) =
      ∑ i∈Finset.range 285,((17630123:ℤ)+(29860:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)):=by
    apply Finset.sum_congr rfl;intro i _;push_cast;ring
  rw [eq]
  generalize (∑ i∈Finset.range 285,((17630123:ℤ)+(29860:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)))=v at h ⊢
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
    · simp [regularDebt,regularUnits6430]
    · simp [regularDebt,regularUnits6430,Plan.base,classPrimary,classMiss]
    · simp [regularDebt,regularUnits6430]
    · change (Fintype.card (B6402RegularSystem.Tests 3203 1926 798 7222
        (q*497500000+1926*H)):ℤ)=2824920*((q:ℤ)*497500000+1926*H+1)
      rw [B6402RegularSystem.card_tests 3203 1926 798 7222 _ (by decide) (by decide)]
      push_cast;ring
    · simp [regularDebt,regularUnits6430]
    · simp [regularDebt,regularUnits6430]
  have ht:tailDebtZ50 plan6430 q H c =
      tailColumns6430 c*(q*plan6430.seed+1)+tailSpectral6430 c*H:=by
    fin_cases c
    · simp [tailDebtZ50,tailColumns6430,tailSpectral6430]
    · simp [tailDebtZ50,tailColumns6430,tailSpectral6430]
    · simp [tailDebtZ50,tailColumns6430,tailSpectral6430,tailBillZ50]
    · simp [tailDebtZ50,tailColumns6430,tailSpectral6430]
    · change tailBillZ50 1926 (7222+1926) (q*497500000) H 285 1 =
        630135*((q:ℤ)*497500000+1)+6325128975*H
      rw [tailBill_linear6430,tail_col_257,tail_spec_257]
      push_cast;ring
    · simp [tailDebtZ50,tailColumns6430,tailSpectral6430]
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
  1926*(exteriorSlope6412 sourceMoments6430 T q h -
          exteriorSlope6412 cofactorMoments6430 (T - H) q h) -
  2*(exteriorUnits6430:ℤ)*(T+(plan6430.s:ℤ)*H+1)

def exteriorRaw6430 (q H h:ℕ) (a:Profile) (r:ℤ):ℤ:=
  rawMargin6430 q H h a+exteriorDelta6430 q H h*r

def ExteriorLowerPass6430 (a:Profile) (r:ℤ):Prop:=
  let W:=planWidth6430 a.counts+1926*r
  1048575*((plan6430.J:ℤ)+plan6430.s)+a.tau*plan6430.s≤ W ∧
  1048575*((plan6430.J:ℤ)+plan6430.s - 5)+a.tau*(plan6430.s - 1)≤ W - a.wf ∧
  ∀ q:ℕ,q=1∨q=2 → ∀ c:Fin 3,
    0 < exteriorRaw6430 q (cornerH6430 q c) (cornerS6430 q c) a r

/-! ### Part 3: Direct Closure of `ExteriorLowerPass6430` from `(Z)` Alone -/

/-- The same common-root count B appears in both the resultant and locator bounds. -/
theorem exterior_pass_of_direct_row (a:Profile) (r B:ℤ) (hb:0≤ B) (upper:a.wf≤5618000)
    (ht:0≤ a.wf - 5242874) (hn0:0≤ a.n0) (hn1:0≤ a.n1) (hv:0≤ a.n3)
    (hE:0≤ a.e2) (_hf:0≤ a.e1) (hr:0≤ r) (hfle:a.e1≤ a.n1)
    (hZ:2097176+16*a.n3+a.e2+4*B≤8*(a.wf - 5242874)+12*a.n0+7*a.n1)
    (hzt:a.tau≤ a.wf - 5242874)
    (hzsup:a.tau≤ r+a.n0+a.n3+a.e2+a.e1+B)
    (hplane:(a.wf - 5242874)+2*(a.n0+a.n1)≤477960)
    (hderiv:3*(a.wf - 5242874)+4*(a.n0+a.n1) < 1048576+2*a.n3)
    (band:10485688+(32*a.e2+1024*a.n3)≤143*(8*(a.wf - 5242874)+12*a.n0+7*a.n1-2097176)+95*a.n1+800*a.n0)
    (hEv:a.e2+3*a.n3≤198165):
    ExteriorLowerPass6430 a r:=by
  set t:ℤ:=a.wf - 5242874
  have hwf:a.wf=t+5242874:=by dsimp [t];omega
  have hWexp:planWidth6430 a.counts =
      10459798801 - 1596*(a.n0+a.n1) - 1026*a.e2:=by
    unfold planWidth6430 Profile.counts plan6430 Plan.base classMiss A6430
    rw [Fin.sum_univ_six]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
  refine ⟨?_, ?_, ?_⟩
  · -- Source room: 1048575 * (7222 + 1926) + 1926 * tau ≤ planWidth6430 + 1926 * r
    dsimp only
    rw [hWexp]
    change 1048575*((7222:ℤ)+1926)+a.tau*1926≤_
    omega
  · -- Cofactor room: 1048575 * (7222 + 1926 - 5) + 1925 * tau ≤ planWidth6430 + 1926 * r - wf
    dsimp only
    rw [hWexp,hwf]
    change 1048575*((7222:ℤ)+1926 - 5)+a.tau*(1926 - 1)≤_
    omega
  · have all:=exterior_corners6430 t a.n0 a.n1 a.n3 a.e2 a.tau r B hn0 hn1 hv hE hr hb
      (by omega) hzt (by omega) band hZ
    obtain ⟨c0,c1,c2,c3,c4,c5⟩:=all
    intro q hq c
    rcases hq with rfl | rfl <;> fin_cases c
    · have hval:exteriorRaw6430 1 (cornerH6430 1 0) (cornerS6430 1 0) a r =
          -1853788684807747000709+6915278440677195*t+14737845350368566*a.n0+7367049343376396*a.n1 - 7609980825770802*a.n3+522354947947512*a.e2 - 922717570267095*a.tau+921450449215890*r:=by
        unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
          momentFormula debtFormula6430 cornerH6430 cornerS6430
        rw [hWexp,hwf,Fin.sum_univ_six]
        simp only [Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
          tailSpectral6430,sourceMoments6430,cofactorMoments6430,exteriorUnits6430,
          Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
        ring
      change 0 < exteriorRaw6430 1 (cornerH6430 1 0) (cornerS6430 1 0) a r
      rw [hval];exact c0
    · have hval:exteriorRaw6430 1 (cornerH6430 1 1) (cornerS6430 1 1) a r =
          -1854047788064039677787+6915277926370350*t+14737953884768190*a.n0+7367158425959140*a.n1 - 7609577431850298*a.n3+522121989916512*a.e2 - 922761593424648*a.tau+920524573904004*r:=by
        unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
          momentFormula debtFormula6430 cornerH6430 cornerS6430
        rw [hWexp,hwf,Fin.sum_univ_six]
        simp only [Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
          tailSpectral6430,sourceMoments6430,cofactorMoments6430,exteriorUnits6430,
          Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
        ring
      change 0 < exteriorRaw6430 1 (cornerH6430 1 1) (cornerS6430 1 1) a r
      rw [hval];exact c1
    · have hval:exteriorRaw6430 1 (cornerH6430 1 2) (cornerS6430 1 2) a r =
          -1854199675149520035602+6915233903212797*t+14738063410756566*a.n0+7367267951947516*a.n1 - 7609577431850298*a.n3+522192399480468*a.e2 - 922673478484236*a.tau+920392401564648*r:=by
        unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
          momentFormula debtFormula6430 cornerH6430 cornerS6430
        rw [hWexp,hwf,Fin.sum_univ_six]
        simp only [Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
          tailSpectral6430,sourceMoments6430,cofactorMoments6430,exteriorUnits6430,
          Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
        ring
      change 0 < exteriorRaw6430 1 (cornerH6430 1 2) (cornerS6430 1 2) a r
      rw [hval];exact c2
    · have hval:exteriorRaw6430 2 (cornerH6430 2 0) (cornerS6430 2 0) a r =
          -3707577365889706081624+13830556867454205*t+29475690671113314*a.n0+14734098671944734*a.n1 - 15219961636244892*a.n3+1044709894845084*a.e2 - 1845435138679452*a.tau+1842900896578968*r:=by
        unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
          momentFormula debtFormula6430 cornerH6430 cornerS6430
        rw [hWexp,hwf,Fin.sum_univ_six]
        simp only [Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
          tailSpectral6430,sourceMoments6430,cofactorMoments6430,exteriorUnits6430,
          Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
        ring
      change 0 < exteriorRaw6430 2 (cornerH6430 2 0) (cornerS6430 2 0) a r
      rw [hval];exact c3
    · have hval:exteriorRaw6430 2 (cornerH6430 2 1) (cornerS6430 2 1) a r =
          -3708095572402291435780+13830555838840515*t+29475907739912562*a.n0+14734316837110222*a.n1 - 15219154848403884*a.n3+1044243978783084*a.e2 - 1845523184994558*a.tau+1841049145955196*r:=by
        unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
          momentFormula debtFormula6430 cornerH6430 cornerS6430
        rw [hWexp,hwf,Fin.sum_univ_six]
        simp only [Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
          tailSpectral6430,sourceMoments6430,cofactorMoments6430,exteriorUnits6430,
          Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
        ring
      change 0 < exteriorRaw6430 2 (cornerH6430 2 1) (cornerS6430 2 1) a r
      rw [hval];exact c4
    · have hval:exteriorRaw6430 2 (cornerH6430 2 2) (cornerS6430 2 2) a r =
          -3708399346573252151410+13830467792525409*t+29476126791889314*a.n0+14734535889086974*a.n1 - 15219154848403884*a.n3+1044384797910996*a.e2 - 1845346955113734*a.tau+1840784801276484*r:=by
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
