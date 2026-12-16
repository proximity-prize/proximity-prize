import ProximityPrize.SubmissionBinaryLower.GroupOfFourthPencilData47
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
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section

def liftH (D:KerD45Data) (B C:K[X]) :=
  D.gj 2*B^4+D.gj 1*B^2*C^2+D.gj 0*C^4

def liftF (D:KerD45Data) (B C:K[X]) :=
  Mi D 0*C^5+Mi D 1*B^2*C^3+Mi D 2*B^4*C+
    (D.gj 0).derivative*B*C^4+(D.gj 1).derivative*B^3*C^2+(D.gj 2).derivative*B^5

def liftC (D:KerD45Data) (B C:K[X]) :=
  C*liftF D B C + (B.derivative*C+B*C.derivative)*liftH D B C

theorem hOne (D:KerD45Data) (B:K[X]) : liftH D B 1=D.f1.eval B := by
  rw [D.f1_eq_sum,Fin.sum_univ_three]
  norm_num [liftH]
  ring

theorem fOne (D:KerD45Data) (B:K[X]) : liftF D B 1=D.f0.eval B := by
  rw [D.f0_eq_sum,Fin.sum_univ_three]
  norm_num [liftF,Mi,gj_derivative]
  ring

theorem cOne (D:KerD45Data) (B:K[X]) :
    liftC D B 1=D.f0.eval B+B.derivative*D.f1.eval B := by
  simp [liftC,fOne,hOne]

namespace Pin
variable (x:Pin f w g P Az)
include x

theorem hform (p:j.Pencil) (z:K) (h:z∈S) (B C:K[X]) :
    j.h z*p.form z B C = liftH (x.d z h).D B C := by
  rw [liftH,←x.a z h,←x.b z h,←x.c z h,j.ea z h,p.br z h,
    show f.c z=j.h z*j.Pz z from j.ec z h,LinearJet.Pencil.form]
  ring

theorem cform (p:j.Pencil) (z:K) (h:z∈S) (B C:K[X]) :
    p.con w z B C = liftC (x.d z h).D B C := by
  rw [LinearJet.Pencil.con,x.m0 z h,x.m1 z h,x.m2 z h,
    show j.h z*C*B*p.form z B C=C*B*(j.h z*p.form z B C) by ring,x.hform p z h]
  simp only [liftC,liftF,liftH,derivative_mul,derivative_add,derivative_square,derivative_fourth]
  ring

theorem conmsg (p:j.Pencil) (z:K) (h:z∈S) : p.con w z (w.P z) 1=0 := by
  rw [x.cform p z h,cOne,x.msg z h]
  let d:=x.d z h
  have hv : evalContact d.D.F d.D.P = 0 := by
    unfold KerD45Data.F
    exact d.D.hFvan
  rw [N47.shape47 d] at hv
  simp only [evalContact, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      eval_add, eval_mul, eval_C, eval_X, Polynomial.coe_evalRingHom] at hv
  simpa [d,mul_comm] using hv

end Pin

namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
theorem down (y:K) (B:K[X]) :
    p.r y*v.t*(p.r u.z*v.t*B+v.u u.z y)+v.u u.z y*u.denom y=u.denom u.z*u.denom y*B := by
  unfold denom
  linear_combination p.r y*v.t*v.u u.z y*CharTwo.two_eq_zero (R:=K[X])

theorem imagecon (x:Pin f w g P Az) {y:K} (hy:y∈u.V) :
    p.con w u.z (u.numer y) (u.denom y)=0 := by
  have E:=u.pull y hy (u.numer y) (u.denom y)
  rw [show p.r y*v.t*u.numer y+v.u u.z y*u.denom y=u.denom u.z*u.denom y*w.P y from
    u.down y (w.P y),show p.r u.z*v.t*u.denom y=u.denom u.z*u.denom y*1 by rw [mul_one];rfl,
    p.con_mul,x.conmsg p y (u.good y hy).mem,mul_zero,mul_zero] at E
  have xn (a:K) (h:p.Good a) : p.xh a ≠ 0 := mul_ne_zero (j.hn a h.mem) h.rn
  exact (mul_eq_zero.mp E.symm).resolve_left (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (xn _ u.hz) (xn _ (u.good y hy)))
      (pow_ne_zero 4 (u.good y hy).rn)) (pow_ne_zero 6 v.tn))
end LinearJet.Pencil.Reduced.Equiv

end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
