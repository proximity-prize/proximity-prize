import ProximityPrize.SubmissionBinaryLower.Z45ExteriorCommon49
import ProximityPrize.SubmissionBinaryLower.ExteriorPlanDefs6412
import ProximityPrize.SubmissionBinaryLower.BetaKernelZeroMiddleProfile
set_option linter.all false


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6445Fast49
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
attribute [local irreducible] rankKerD localMoment
/-- Increasing the primary requirement at the sites of orders zero and one
allows us to use the lower bound on the gap when checking the spatial load. -/
theorem load_tilt64 {u₀ u₁:I→K} {q:ℕ} (p:Plan) (boost:p.boost=0)
  {f:Model u₀ u₁ q} {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az)
  (cap:∀ i,f.k i≤3) (agreement:A6430≤Az.card) (g W:ℕ)
  (low:(p.tilt:ℤ)*g≤(p.tilt:ℤ)*G_val f.WF f.k Az)
  (width:(W:ℤ)=2*(((p.base:ℤ)+3*p.tilt)*A6430+(∑ i,(missed p f i:ℤ))+
    ((p.b:ℤ)+2*p.tilt)*(three f).card+(p.tilt:ℤ)*((g:ℤ)+1048574-f.WF))-1):
  W < ∑ i,if i∈Az then 2*primary p f i else 2*missed p f i:=by
 have charge:=B6407BetaMarked.charge_identity d cap
 rw[charge] at low
 let k:ℤ:=p.tilt
 let a:ℤ:=(p.base:ℤ)+3*k
 let b:ℤ:=(p.b:ℤ)+2*k
 have split (i:I):
    ((if i∈Az then 2*primary p f i else 2*missed p f i:ℕ):ℤ)=
    2*(missed p f i:ℤ)+(if i∈Az then 2*a-2*k*(2*(f.k i:ℤ)-1) else 0)+
    (if i∈three f then 2*b else 0):=by
  by_cases h:i∈Az
  · have ht:i∈three f↔f.k i=3:=by simp[three]
    have hi:=cap i
    simp only [ht]
    unfold B6407ZeroMiddleHybrid.primary a b k
    interval_cases v:f.k i<;>norm_num[h,boost]<;>ring
  have neg:i∉three f:=fun e=>h (B6407BetaMarked.all_three_fits d e)
  simp[h,neg]
 have eq:((∑ i,if i∈Az then 2*primary p f i else 2*missed p f i:ℕ):ℤ)=
    2*(∑ i,(missed p f i:ℤ))+
     ((Az.card:ℤ)*(2*a)-2*k*(∑ i∈Az,(2*(f.k i:ℤ)-1)))+ (three f).card*(2*b):=by
  rw[Nat.cast_sum]
  simp only [split,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum]
 have agree:((A6430:ℤ)*a)≤(Az.card:ℤ)*a:=
  mul_le_mul_of_nonneg_right (by exact_mod_cast agreement) (by unfold a k;positivity)
 suffices h:(W:ℤ)<((∑ i,if i∈Az then 2*primary p f i else 2*missed p f i:ℕ):ℤ) by exact_mod_cast h
 rw[eq,width]
 dsimp only [a,b,k] at agree ⊢
 linarith only [low,agree]
end ProximityPrize.SubmissionBinaryLower.B6445Fast49
