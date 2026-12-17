import ProximityPrize.SubmissionBinaryLower.FourthMotionCharge48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6401FactorBound (G_val)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402LocalMoments
open B6407TotalDegree B6407MixedGradedShear B6407GradedShear
open B6407HomogeneousShear (cut)
open B6407MixedTotal (regular three interpolate)
open B6407GateOrdinary (count)
open B6407HybridP64 (linePow eval_linePow)
open B6407IntFarkas (CapWitness)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

attribute [local irreducible] rankKerD localMoment

open Tangent47
namespace Motion48

variable {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
noncomputable def workload (U:Finset I) (L dt B:ℕ):=gate2Weight f U L+8288*dt+B
noncomputable def effective (U:Finset I) (L dt B:ℕ):=workload f U L dt B +2072*(f.WF-1048574)
noncomputable def exceptional:=(Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f).card
theorem part (kcap:∀i,f.k i≤3):
    count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptional f=2097152:=by
  let exc2:=Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f
  have h3eq:(three f).card=count f.k 3:=rfl
  have hpart:count f.k 0+count f.k 1+count f.k 3+(regular f).card+exc2.card=2097152:=by
    have hp: ∀ i:I,
        (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
        (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
        (if f.k i=2∧i ∉ regular f then 1 else 0)=1:=by
      intro i
      have hk:=kcap i
      have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
      interval_cases hki:f.k i
      · simp [notreg (by decide)]
      · simp [notreg (by decide)]
      · by_cases hr:i∈regular f <;> simp [hr]
      · simp [notreg (by decide)]
    have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=> hp i)
    simp only [Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
      Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at hs
    have hreg:(Finset.univ.filter fun i:I=> i∈regular f)=regular f:=by ext i;simp
    rw [hreg] at hs
    exact hs
  exact hpart

end Motion48
end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
