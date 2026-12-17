import ProximityPrize.SubmissionBinaryLower.BlockZ50Capture
import ProximityPrize.SubmissionBinaryLower.Z45OuterExteriorMoments6430
import ProximityPrize.SubmissionBinaryLower.GroupOfExteriorGraphCapture6411
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleHybridDebt6407
import ProximityPrize.SubmissionBinaryLower.ExteriorPlanDefs6412
import ProximityPrize.SubmissionBinaryLower.BetaKernelZeroMiddleProfile
import ProximityPrize.SubmissionBinaryLower.NativePlaceZeroMiddleSimple6407
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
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
abbrev plan6430:Plan:=⟨2883,1758,741,6428,0,452740000,0,0,257⟩
def jetcap1Witness (q:ℕ):CapWitness:=
  ⟨true,994,9257332245,100,124,430122,10155720173,9257387423*q,0,0⟩
theorem jetcap1_allowance_receipt (q:ℕ) (hq:q=1∨q=2):
    Binary6407NativeCaps.allowance 2142 13476 14464787351 213550080 q (452813836*q)
      (5620000000000000000*q) (jetcap1Witness q)=true:=by
  rcases hq with rfl | rfl <;> decide +kernel
def cornerH6430 (q:ℕ) (c:Fin 3):ℕ:= ![5*q,42*q,42*q] c
def cornerS6430 (q:ℕ) (c:Fin 3):ℕ:= ![0,0,37*q] c
private theorem loc_2142_1758:
    rankKerD 2142 1758=5665711198∧localMoment 2142 1758=11922352183357:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2142_1757:
    rankKerD 2142 1757=5663342125∧localMoment 2142 1757=11914892530401:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2141_1757:
    rankKerD 2141 1757=5657357398∧localMoment 2141 1757=11898771118668:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2883_1758:
    rankKerD 2883 1758=11069127658∧localMoment 2883 1758=28494138064020:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2881_1757:
    rankKerD 2881 1757=11047161828∧localMoment 2881 1757=28418860206288:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2880_1757:
    rankKerD 2880 1757=11038579516∧localMoment 2880 1757=28389693722685:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2399_1758:
    rankKerD 2399 1758=7321034320∧localMoment 2399 1758=16587322794440:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2397_1757:
    rankKerD 2397 1757=7304177110∧localMoment 2397 1757=16536781674316:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] rankKerD localMoment
def primaryCoeff6430 (c:Fin 6):ℤ × ℤ × ℤ:=
  ![(2369073,5663342125, -7459652956),
    (8353800,5657357398, -23581064689),
    (8353800,5657357398, -23581064689),
    (21965830,11047161828, -75277857732),
    (16857210,7304177110, -50541120124),
    (30548142,11038579516, -104444341335)] c
def regularUnits6430:Fin 6→ℤ:= ![0,0,0,2342301,0,0]
def tailColumns6430:Fin 6→ℤ:= ![0,0,0,0,517855,0]
def tailSpectral6430:Fin 6→ℤ:= ![0,0,0,0,4654365861,0]
def exteriorUnits6430:ℕ:=11058699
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
      (((((1758:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((6428+1758:ℕ):ℤ)+5*i+1)))) =
      4654365861:=by
  have h:=sum_range_quad6430 257 14400933 26928 12
  have eq:(∑ i∈Finset.range 257,
      (((((1758:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((6428+1758:ℕ):ℤ)+5*i+1)))) =
      ∑ i∈Finset.range 257,((14400933:ℤ)+(26928:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)):=by
    apply Finset.sum_congr rfl;intro i _;push_cast;ring
  rw [eq]
  generalize (∑ i∈Finset.range 257,((14400933:ℤ)+(26928:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)))=v at h ⊢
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
        loc_2142_1758.1,loc_2142_1758.2,loc_2142_1757.1,loc_2142_1757.2,
        loc_2141_1757.1,loc_2141_1757.2,loc_2883_1758.1,loc_2883_1758.2,
        loc_2881_1757.1,loc_2881_1757.2,loc_2880_1757.1,loc_2880_1757.2,
        loc_2399_1758.1,loc_2399_1758.2,loc_2397_1757.1,loc_2397_1757.2] <;>
      ring
  have hr:regularDebt plan6430 q H c =
      regularUnits6430 c*(q*plan6430.seed+(plan6430.s:ℤ)*H+1):=by
    fin_cases c
    · simp [regularDebt,regularUnits6430]
    · simp [regularDebt,regularUnits6430,Plan.base,classPrimary,classMiss]
    · simp [regularDebt,regularUnits6430]
    · change (Fintype.card (B6402RegularSystem.Tests 2883 1758 741 6428
        (q*452740000+1758*H)):ℤ)=2342301*((q:ℤ)*452740000+1758*H+1)
      rw [B6402RegularSystem.card_tests 2883 1758 741 6428 _ (by decide) (by decide)]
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
    · change tailBillZ50 1758 (6428+1758) (q*452740000) H 257 1 =
        517855*((q:ℤ)*452740000+1)+4654365861*H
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
theorem exterior_pass_of_direct_row (a:Profile) (r B:ℤ) (hb:0≤ B) (upper:a.wf≤5616000)
    (ht:0≤ a.wf - 5242874) (hn0:0≤ a.n0) (hn1:0≤ a.n1) (hv:0≤ a.n3)
    (hE:0≤ a.e2) (_hf:0≤ a.e1) (hr:0≤ r) (hfle:a.e1≤ a.n1)
    (hZ:2097176+16*a.n3+a.e2+4*B≤8*(a.wf - 5242874)+12*a.n0+7*a.n1)
    (hzt:a.tau≤ a.wf - 5242874)
    (hzsup:a.tau≤ r+a.n0+a.n3+a.e2+a.e1+B)
    (hplane:(a.wf - 5242874)+2*(a.n0+a.n1)≤475594)
    (hderiv:3*(a.wf - 5242874)+4*(a.n0+a.n1) < 1048576+2*a.n3)
    (band:10485688+(24*a.e2+800*a.n3)≤143*(8*(a.wf - 5242874)+12*a.n0+7*a.n1-2097176)+95*a.n1+800*a.n0)
    (hEv:a.e2+3*a.n3≤194520):
    ExteriorLowerPass6430 a r:=by
  set t:ℤ:=a.wf - 5242874
  have hwf:a.wf=t+5242874:=by dsimp [t];omega
  have hWexp:planWidth6430 a.counts =
      9443248427 - 1482*(a.n0+a.n1) - 968*a.e2:=by
    unfold planWidth6430 Profile.counts plan6430 Plan.base classMiss A6430
    rw [Fin.sum_univ_six]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
  refine ⟨?_, ?_, ?_⟩
  · -- Source room: 1048575 * (6428 + 1758) + 1758 * tau ≤ planWidth6430 + 1758 * r
    dsimp only
    rw [hWexp]
    change 1048575*((6428:ℤ)+1758)+a.tau*1758≤_
    omega
  · -- Cofactor room: 1048575 * (6428 + 1758 - 5) + 1757 * tau ≤ planWidth6430 + 1758 * r - wf
    dsimp only
    rw [hWexp,hwf]
    change 1048575*((6428:ℤ)+1758 - 5)+a.tau*(1758 - 1)≤_
    omega
  · have all:=exterior_corners6430 t a.n0 a.n1 a.n3 a.e2 a.tau r B hn0 hn1 hv hE hr hb
      (by omega) hzt (by omega) band hZ
    obtain ⟨c0,c1,c2,c3,c4,c5⟩:=all
    intro q hq c
    rcases hq with rfl | rfl <;> fin_cases c
    · have hval:exteriorRaw6430 1 (cornerH6430 1 0) (cornerS6430 1 0) a r =
          -1366502044307378001693+5112265778101601*t+10834917647427332*a.n0+5415899334168614*a.n1 - 5650105576318116*a.n3+379323213137458*a.e2 - 699600134844107*a.tau+698573435202780*r:=by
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
          -1366704186679194964049+5112265360299895*t+10835001582578754*a.n0+5415983712189834*a.n1 - 5649800226605336*a.n3+379156053503160*a.e2 - 699633611082396*a.tau+697869282331620*r:=by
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
          -1366823570087692764876+5112231884061606*t+10835086316571942*a.n0+5416068446183022*a.n1 - 5649800226605336*a.n3+379211399323272*a.e2 - 699566601430384*a.tau+697768767918648*r:=by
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
          -2733004085596806130354+10224531544911264*t+21669835270922786*a.n0+10831798656374804*a.n1 - 11300211140156210*a.n3+758646425437096*a.e2 - 1399200268142932*a.tau+1397146868862036*r:=by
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
          -2733408370340440055066+10224530709307852*t+21670003141225630*a.n0+10831967412417244*a.n1 - 11299600440730650*a.n3+758312106168500*a.e2 - 1399267220619510*a.tau+1395738563119716*r:=by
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
          -2733647137157435656720+10224463756831274*t+21670172609212006*a.n0+10832136880403620*a.n1 - 11299600440730650*a.n3+758422797808724*a.e2 - 1399133201315486*a.tau+1395537534293772*r:=by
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
