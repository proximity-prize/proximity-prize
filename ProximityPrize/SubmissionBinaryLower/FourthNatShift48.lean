import ProximityPrize.SubmissionBinaryLower.FourthNatBatch48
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
open Family47.LinearJet.Pencil.Reduced.Equiv Family47.S47
structure Shift (D R:KerD45Data) (r t c b J j:K[X]) : Prop where
  rn : r≠0
  dr : r.derivative=0
  tn : t≠0
  cn : c≠0
  rt : IsCoprime r t
  rc : IsCoprime r c
  rJ : IsCoprime r J
  rz : IsCoprime r R.ResY
  ra : IsCoprime r (R.gj 2)
  ct : ChartNative47 D
  h : ∀W:K[X],J*liftH D (W+b) c=j*liftH R W (r*t)
  f : ∀W:K[X],J*(r*t*c)*liftF D (W+b) c=j*(r*t*c)*liftF R W (r*t)+
      j*liftH R W (r*t)*(error47 (r*t) b c).eval W

namespace Shift
variable {R:KerD45Data} {r t c b J j:K[X]} (s:Shift D R r t c b J j)
def eps (t c b:K[X]) (Y₁:K[X][X]) :=
  C (t.derivative*c-t*c.derivative)*Y₁-C (t*(b.derivative*c+b*c.derivative))
def hstar (R:KerD45Data) (t:K[X]) (B:K[X][X]) := (sc R.f1 t 4).comp B
def fstar (R:KerD45Data) (t:K[X]) (B:K[X][X]) := (sc R.f0 t 5).comp B
theorem hscale (D:KerD45Data) (r B t:K[X]) :
    liftH D (r*B) (r*t)=r^4*liftH D B t := by unfold liftH;ring
theorem fscale (D:KerD45Data) (r B t:K[X]) :
    liftF D (r*B) (r*t)=r^5*liftF D B t := by unfold liftF;ring
theorem hstar_eval (R:KerD45Data) {t:K[X]} (tn:t≠0) (B:K[X][X]) (x:K[X]) :
    (hstar R t B).eval x=liftH R (B.eval x) t := by rw [hstar,eval_comp,hval _ tn]
theorem fstar_eval (R:KerD45Data) {t:K[X]} (tn:t≠0) (B:K[X][X]) (x:K[X]) :
    (fstar R t B).eval x=liftF R (B.eval x) t := by rw [fstar,eval_comp,fval _ tn]

include s
theorem herr (w:K[X]) : J*c^4*D.f1.eval w=j*liftH R (c*w-b) (r*t) := by
  have E:=s.h (c*w-b)
  rw [sub_add_cancel,show liftH D (c*w) c=c^4*D.f1.eval w by
    rw [←hOne,←hscale,mul_one],←mul_assoc] at E
  exact E
theorem ferr (w:K[X]) :
    J*t*c^6*D.f0.eval w=j*(t*c*liftF R (c*w-b) (r*t)+liftH R (c*w-b) (r*t)*
    ((t.derivative*c-t*c.derivative)*(c*w-b)-t*(b.derivative*c+b*c.derivative))) := by
  have E:=s.f (c*w-b)
  rw [sub_add_cancel,show liftF D (c*w) c=c^5*D.f0.eval w by
    rw [←fOne,←fscale,mul_one]] at E
  have et (W:K[X]) : (error47 (r*t) b c).eval W=r*((t.derivative*c-t*c.derivative)*W-
      t*(b.derivative*c+b*c.derivative)):=by
    simp only [error47,eval_add,eval_sub,eval_mul,eval_C,eval_X,derivative_mul,s.dr]
    ring
  rw [et] at E
  apply mul_left_cancel₀ s.rn
  linear_combination E

theorem hbase : C (J*c^4)*D.f1=C j*hstar R (r*t) (C c*X-C b) := by
  apply Polynomial.funext
  intro W
  rw [eval_mul,eval_C,eval_mul,eval_C,hstar_eval _ (mul_ne_zero s.rn s.tn),eval_sub,
    eval_mul,eval_C,eval_X,eval_C,s.herr]
theorem fbase : C (J*t*c^6)*D.f0=C j*(C (t*c)*fstar R (r*t) (C c*X-C b)+
    hstar R (r*t) (C c*X-C b)*eps t c b (C c*X-C b)) := by
  apply Polynomial.funext
  intro W
  simp only [eps,eval_mul,eval_C,eval_add,eval_sub,eval_X,
    hstar_eval _ (mul_ne_zero s.rn s.tn),fstar_eval _ (mul_ne_zero s.rn s.tn)]
  exact s.ferr W
end Shift
end
end Motion48


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
