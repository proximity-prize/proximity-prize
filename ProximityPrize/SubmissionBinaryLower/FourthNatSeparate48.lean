import ProximityPrize.SubmissionBinaryLower.FourthNatRoute48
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
open Family47.LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w) (x:Pin f w g P Az)

theorem flat_side {a b:K[X]} (cp:IsCoprime a b) (h:(a*b).derivative=0) :
    a.derivative=0 := by
  rw [derivative_mul] at h
  have dv:a∣a.derivative:=cp.dvd_of_dvd_mul_right ⟨-b.derivative,by linear_combination h⟩
  by_contra n
  have lo:=natDegree_le_of_dvd dv n
  have ne:a≠0:=by intro z;rw [z,map_zero] at n;contradiction
  exact (not_lt_of_ge lo) (natDegree_derivative_lt (by
    by_contra! p
    have hm:a.natDegree=0:=by omega
    exact n (by rw [eq_C_of_natDegree_eq_zero hm,derivative_C])))

theorem split_flat (h:(p.r₀*p.r₁).derivative=0) :
    p.r₀.derivative=0 ∧ p.r₁.derivative=0 :=
  ⟨flat_side p.cop h,flat_side p.cop.symm (by rw [mul_comm];exact h)⟩

theorem point_flat {R:KerD45Data} {n e t:K[X]} (cn:IsCoprime n e)
    (an:IsCoprime e (R.gj 2)) (tn:IsCoprime e t)
    (c:liftC R n (e*t)=0) {ξ:L₀} (rt:zmap ξ e=0) : zmap ξ e.derivative=0 := by
  have nz:=((zcop _ _).mp cn ξ).resolve_right (not_not.mpr rt)
  have az:=((zcop _ _).mp an ξ).resolve_left (not_not.mpr rt)
  have tz:=((zcop _ _).mp tn ξ).resolve_left (not_not.mpr rt)
  have h:=congrArg (zmap ξ) c
  rw [liftC,derivative_mul] at h
  simp only [liftH,map_mul,map_add,map_pow,rt,zero_mul,zero_pow (by decide:2≠0),
    zero_pow (by decide:4≠0),mul_zero,add_zero,zero_add,map_zero] at h
  by_contra ne
  exact mul_ne_zero (mul_ne_zero nz (mul_ne_zero ne tz)) (mul_ne_zero az (pow_ne_zero _ nz)) h

include x in
theorem full_gap {B:K→ K[X]} {y:K} (hy:u.Admit B g y)
    (cop:IsCoprime (p.r y) (p.r₀*p.r₁).derivative) :
    (gap u y).natDegree=(p.r u.z).natDegree := by
  obtain ⟨n,e,cp,re,ne⟩:=split_gap u hy.mem
  have ct:=u.imagecon x hy.mem
  have hn:gap u y*e≠0:=by rw [←re];exact hy.good.rn
  have gn:=left_ne_zero_of_mul hn
  have ea:=hy.sa
  have et:=hy.st
  rw [x.a _ u.hz.mem,re] at ea
  rw [re] at et
  rw [x.cform p _ u.hz.mem,ne,denom,re,mul_assoc,Shift.cscale] at ct
  have val:=(mul_eq_zero.mp ct).resolve_left (pow_ne_zero _ gn)
  have cq:IsCoprime e 0:=by
    apply (zcop _ _).mpr
    intro ξ
    left
    intro ex
    have d:=point_flat cp ea.of_mul_left_right et.of_mul_left_right val ex
    have z:=(zcop _ _).mp cop ξ
    have m:(p.r₀*p.r₁).derivative=(p.r y*p.r₁).derivative:=by
      rw [LinearJet.Pencil.r,add_mul,mul_assoc,←sq,derivative_add,derivative_mul (f:=LinearJet.x q y),
        LinearJet.x,derivative_C,derivative_square]
      ring
    rw [m,re,derivative_mul,derivative_mul] at z
    simp [map_mul,map_add,ex,d] at z
  have ed:e.natDegree=0:=natDegree_eq_zero_of_isUnit (isCoprime_zero_right.mp cq)
  rw [u.same y hy.mem,re,natDegree_mul gn (right_ne_zero_of_mul hn),ed,add_zero]
end
end Motion48


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
