import ProximityPrize.SubmissionBinaryLower.FourthNatUnits48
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
namespace Shift
variable {R:KerD45Data} {r t c b J j:K[X]} (s:Shift D R r t c b J j)
include s

theorem carry_h {μ V:K[X]} (vm:c*μ-b=r*V) :
    C (J*c^4)*pull μ r D.f1 = C (r^4)*(C j*hstar R t (C c*X+C V)) := by
  apply Polynomial.funext
  intro W
  simp only [pull,eval_mul,eval_C,eval_X,eval_add,eval_comp,taylor_eval]
  rw [s.herr,hstar_eval _ s.tn,eval_add,eval_mul,eval_C,eval_X,eval_C,
    show c*(r*W+μ)-b=r*(c*W+V) by linear_combination vm,hscale]
  ring

theorem carry_f {μ V L M:K[X]} (vm:c*μ-b=r*V)
    (lm:-(b.derivative*c+b*c.derivative)-c^2*L=r*M) :
    C (J*t*c^6)*(pull μ r D.f0-C L*pull μ r D.f1)=
    C (r^5)*(C j*(C (t*c)*fstar R t (C c*X+C V)+
    hstar R t (C c*X+C V)*(C (t.derivative*c-t*c.derivative)*(C c*X+C V)+C (t*M)))) := by
  apply Polynomial.funext
  intro W
  let B:=c*W+V
  let Y₁:=r*W+μ
  have E:c*Y₁-b=r*B:=by unfold Y₁ B;linear_combination vm
  have fe:=s.ferr Y₁
  have he:=s.herr Y₁
  rw [E,hscale,fscale] at fe
  rw [E,hscale] at he
  have ce : (t.derivative*c-t*c.derivative)*(r*B)-t*(b.derivative*c+b*c.derivative)=
      r*((t.derivative*c-t*c.derivative)*B+t*M)+t*c^2*L:=by linear_combination t*lm
  rw [ce] at fe
  simp only [pull,eval_mul,eval_C,eval_X,eval_add,eval_comp,taylor_eval,
    hstar_eval _ s.tn,fstar_eval _ s.tn,eval_sub]
  change J*t*c^6*(D.f0.eval Y₁-L*D.f1.eval Y₁)=
      r^5*(j*(t*c*liftF R B t+liftH R B t*((t.derivative*c-t*c.derivative)*B+t*M)))
  linear_combination fe-(L*t*c^2)*he
end Shift
end
end Motion48


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
