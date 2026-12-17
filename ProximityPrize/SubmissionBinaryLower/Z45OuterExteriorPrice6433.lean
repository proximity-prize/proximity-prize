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

abbrev plan6430:Plan:=⟨2890,1758,741,6444,0,452740000,0,0,257⟩

def jetcap1Witness (q:ℕ):CapWitness:=
  ⟨true,994,8351879501,111,125,430121,10155720173,8351934758*q,0,0⟩

theorem jetcap1_allowance_receipt (q:ℕ) (hq:q=1∨q=2):
    Binary6407NativeCaps.allowance 2149 13476 14485495471 213554706 q (452813836*q)
      (5620000000000000000*q) (jetcap1Witness q)=true:=by
  rcases hq with rfl | rfl <;> decide +kernel

def cornerH6430 (q:ℕ) (c:Fin 3):ℕ:= ![5*q,42*q,42*q] c
def cornerS6430 (q:ℕ) (c:Fin 3):ℕ:= ![0,0,37*q] c

private theorem loc_2149_1758:
    rankKerD 2149 1758=5707720445∧localMoment 2149 1758=12035688547190:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_2149_1757:
    rankKerD 2149 1757=5705333634∧localMoment 2149 1757=12028164437492:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_2148_1757:
    rankKerD 2148 1757=5699324302∧localMoment 2148 1757=12011937470309:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_2890_1758:
    rankKerD 2890 1758=11129379584∧localMoment 2890 1758=28699271588581:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_2888_1757:
    rankKerD 2888 1757=11107336432∧localMoment 2888 1757=28623593081229:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_2887_1757:
    rankKerD 2887 1757=11098729515∧localMoment 2887 1757=28594284675986:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_2406_1758:
    rankKerD 2406 1758=7369370650∧localMoment 2406 1758=16729434731757:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem loc_2404_1757:
    rankKerD 2404 1757=7352442894∧localMoment 2404 1757=16678576435557:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

attribute [local irreducible] rankKerD localMoment

/-! ### Part 2: Exact Debt & Exterior Margin Formulas at `A = 1478821` -/

def primaryCoeff6430 (c:Fin 6):ℤ × ℤ × ℤ:=
  ![(2386811,5705333634, -7524109698),
    (8396143,5699324302, -23751076881),
    (8396143,5699324302, -23751076881),
    (22043152,11107336432, -75678507352),
    (16927756,7352442894, -50858296200),
    (30650069,11098729515, -104986912595)] c

def regularUnits6430:Fin 6→ℤ:= ![0,0,0,2343783,0,0]
def tailColumns6430:Fin 6→ℤ:= ![0,0,0,0,517855,0]
def tailSpectral6430:Fin 6→ℤ:= ![0,0,0,0,4662651541,0]

def exteriorUnits6430:ℕ:=11072763

theorem exteriorUnits_eq6430:
    (∑ i:Fin 879,(plan6430.J+3*plan6430.s+2*i.val+1))=exteriorUnits6430:=by
  have total (a:ℕ):(∑ i:Fin 879,(a+2*i.val+1))=879*(a+1)+2*(879*878/2):=by
    have eq (i:Fin 879):a+2*i.val+1=(a+1)+2*i.val:=by omega
    simp only [eq,Finset.sum_add_distrib, ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    rw [Finset.sum_fin_eq_sum_range]
    have cutEq:(∑ i∈Finset.range 879,if h:i < 879 then (⟨i,h⟩:Fin 879).val else 0) =
        ∑ i∈Finset.range 879,i:=by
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
    (∑ i∈Finset.range 257,(((((1758:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ))))=517855:=by
  have h:=sum_range_quad6430 257 1759 2 0
  have eq:(∑ i∈Finset.range 257,(((((1758:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ)))) =
      ∑ i∈Finset.range 257,((1759:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
    apply Finset.sum_congr rfl;intro i _;ring
  rw [eq]
  generalize (∑ i∈Finset.range 257,((1759:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
  norm_num at h
  omega

private theorem tail_spec_257:
    (∑ i∈Finset.range 257,
      (((((1758:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((6444+1758:ℕ):ℤ)+5*i+1)))) =
      4662651541:=by
  have h:=sum_range_quad6430 257 14429077 26960 12
  have eq:(∑ i∈Finset.range 257,
      (((((1758:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((6444+1758:ℕ):ℤ)+5*i+1)))) =
      ∑ i∈Finset.range 257,((14429077:ℤ)+(26960:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)):=by
    apply Finset.sum_congr rfl;intro i _;push_cast;ring
  rw [eq]
  generalize (∑ i∈Finset.range 257,((14429077:ℤ)+(26960:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)))=v at h ⊢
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
    · change (Fintype.card (B6402RegularSystem.Tests 2890 1758 741 6444
        (q*452740000+1758*H)):ℤ)=2343783*((q:ℤ)*452740000+1758*H+1)
      rw [B6402RegularSystem.card_tests 2890 1758 741 6444 _ (by decide) (by decide)]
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
    · change tailBillZ50 1758 (6444+1758) (q*452740000) H 257 1 =
        517855*((q:ℤ)*452740000+1)+4662651541*H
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
  1758*(exteriorSlope6412 sourceMoments6430 T q h -
          exteriorSlope6412 cofactorMoments6430 (T - H) q h) -
  2*(exteriorUnits6430:ℤ)*(T+(plan6430.s:ℤ)*H+1)

def exteriorRaw6430 (q H h:ℕ) (a:Profile) (r:ℤ):ℤ:=
  rawMargin6430 q H h a+exteriorDelta6430 q H h*r

def ExteriorLowerPass6430 (a:Profile) (r:ℤ):Prop:=
  let W:=planWidth6430 a.counts+1758*r
  1048575*((plan6430.J:ℤ)+plan6430.s)+a.tau*plan6430.s≤ W ∧
  1048575*((plan6430.J:ℤ)+plan6430.s - 5)+a.tau*(plan6430.s - 1)≤ W - a.wf ∧
  ∀ q:ℕ,q=1∨q=2 → ∀ c:Fin 3,
    0 < exteriorRaw6430 q (cornerH6430 q c) (cornerS6430 q c) a r

/-! ### Part 3: Direct Closure of `ExteriorLowerPass6430` from `(Z)` Alone -/

/-- The same common-root count B appears in both the resultant and locator bounds. -/
theorem exterior_pass_of_direct_row (a:Profile) (r B:ℤ) (hb:0≤ B) (upper:a.wf≤5616000)
    (ht:0≤ a.wf - 5242874) (hn0:0≤ a.n0) (hn1:0≤ a.n1) (hv:0≤ a.n3)
    (hE:0≤ a.e2) (_hf:0≤ a.e1) (hr:0≤ r) (hfle:a.e1≤ a.n1)
    (hZ:2097176+16*a.n3+a.e2+4*B≤8*(a.wf - 5242874)+12*a.n0+7*a.n1)
    (hzt:a.tau≤ a.wf - 5242874)
    (hzsup:a.tau≤ r+a.n0+a.n3+a.e2+a.e1+B)
    (hplane:(a.wf - 5242874)+2*(a.n0+a.n1)≤475600)
    (hderiv:3*(a.wf - 5242874)+4*(a.n0+a.n1) < 1048576+2*a.n3)
    (band:10485688+(24*a.e2+900*a.n3)≤143*(8*(a.wf - 5242874)+12*a.n0+7*a.n1-2097176)+95*a.n1+800*a.n0)
    (hEv:a.e2+3*a.n3≤194529):
    ExteriorLowerPass6430 a r:=by
  set t:ℤ:=a.wf - 5242874
  have hwf:a.wf=t+5242874:=by dsimp [t];omega
  have hWexp:planWidth6430 a.counts =
      9463951921 - 1482*(a.n0+a.n1) - 968*a.e2:=by
    unfold planWidth6430 Profile.counts plan6430 Plan.base classMiss A6430
    rw [Fin.sum_univ_six]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
  refine ⟨?_, ?_, ?_⟩
  · -- Source room: 1048575 * (6444 + 1758) + 1758 * tau ≤ planWidth6430 + 1758 * r
    dsimp only
    rw [hWexp]
    change 1048575*((6444:ℤ)+1758)+a.tau*1758≤_
    omega
  · -- Cofactor room: 1048575 * (6444 + 1758 - 5) + 1757 * tau ≤ planWidth6430 + 1758 * r - wf
    dsimp only
    rw [hWexp,hwf]
    change 1048575*((6444:ℤ)+1758 - 5)+a.tau*(1758 - 1)≤_
    omega
  · have all:=exterior_corners6430 t a.n0 a.n1 a.n3 a.e2 a.tau r B hn0 hn1 hv hE hr hb
      (by omega) hzt (by omega) band hZ
    obtain ⟨c0,c1,c2,c3,c4,c5⟩:=all
    intro q hq c
    rcases hq with rfl | rfl <;> fin_cases c
    · have hval:exteriorRaw6430 1 (cornerH6430 1 0) (cornerS6430 1 0) a r =
          -1370324932763655330535+5124996621210825*t+10879476006446794*a.n0+5438178569095816*a.n1 - 5671042680261472*a.n3+379788624884870*a.e2 - 699600110119595*a.tau+698573006911788*r:=by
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
          -1370526302612668037543+5124996202368679*t+10879559938011510*a.n0+5438262945351100*a.n1 - 5670737135931578*a.n3+379620919013356*a.e2 - 699633586357884*a.tau+697868853520260*r:=by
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
          -1370645910508729299966+5124962726130390*t+10879644672004698*a.n0+5438347679344288*a.n1 - 5670737135931578*a.n3+379676264833468*a.e2 - 699566576705872*a.tau+697768339107288*r:=by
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
          -2740649862500917936200+10249993231101592*t+21758951988863290*a.n0+10876357126179998*a.n1 - 11342085347996676*a.n3+759577248930892*a.e2 - 1399200218693908*a.tau+1397146012280052*r:=by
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
          -2741052602198943350216+10249992393417300*t+21759119851992722*a.n0+10876525878690566*a.n1 - 11341474259336888*a.n3+759241837187864*a.e2 - 1399267171170486*a.tau+1395737705496996*r:=by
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
          -2741291817991065875062+10249925440940722*t+21759289319979098*a.n0+10876695346676942*a.n1 - 11341474259336888*a.n3+759352528828088*a.e2 - 1399133151866462*a.tau+1395536676671052*r:=by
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
