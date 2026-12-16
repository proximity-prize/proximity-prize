import ProximityPrize.SubmissionBinaryLower.FourthNatFrame48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000

local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀

open B6407Prefix B6430Wall1R B6401QuotInterp N47 B6402HardFactor B6402MixedDegree B6407NativeLabelAssembly
open Family47 Projective47 Pole48
namespace Motion48
noncomputable section
set_option maxHeartbeats 850000
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
open Family47.S47
theorem unramified (R:KerD45Data) {N T:K[X]} (x:L₀)
    (an:zmap x (R.gj 2)≠0) (rn:zmap x R.ResY≠0)
    (nt:zmap x N≠0 ∨ zmap x T≠0) (ct:liftC R N T=0) :
    zmap x (liftH R N T)≠0 := by
  intro zero
  by_cases tx:zmap x T=0
  · have ne :=nt.resolve_right (not_not.mpr tx)
    apply mul_ne_zero an (pow_ne_zero 4 ne)
    simpa [liftH,tx] using zero
  have t0:T≠0:=fun e=>tx (by rw [e,map_zero])
  have fz:zmap x (liftF R N T)=0:=by
    unfold liftC at ct
    have e:=congrArg (zmap x) ct
    rw [map_add,map_mul,map_mul,zero,mul_zero,add_zero,map_zero] at e
    exact (mul_eq_zero.mp e).resolve_left tx
  rw [←fval _ t0,←eval_map_apply] at fz
  rw [←hval _ t0,←eval_map_apply] at zero
  have fd:(sc R.f0 T 5).natDegree≤5:=by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,zero_add,natDegree_scaleRoots]
    exact R.f0_natDegree_le
  have hd:(sc R.f1 T 4).natDegree≤4:=by
    rw [hsc,natDegree_scaleRoots,R.f1_natDegree_eq]
  have e:=P64Resultant.fixed_resultant_eq_zero_of_common_root
    (natDegree_map_le.trans fd) (natDegree_map_le.trans hd) (by decide) fz zero
  rw [resultant_map_map] at e
  have h:=scaled R T 0
  rw [taylor_zero,taylor_zero] at h
  rw [h,map_mul,map_pow] at e
  exact mul_ne_zero (pow_ne_zero 20 tx) rn e
end
end Motion48


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
