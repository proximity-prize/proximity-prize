import ProximityPrize.SubmissionBinaryLower.GroupOfFourthShiftPrimalPark47
import ProximityPrize.SubmissionBinaryLower.PackOfFourthVAB47
set_option autoImplicit false
section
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

variable {D:KerD45Data}

attribute [local irreducible] Ndom
set_option maxHeartbeats 480000
namespace Twin.Cool.Link.Root.Scale
variable {S:KerD45Syzygy D} {f:Twin S} {p:Cool f} {v:Link p}
variable {s:Root v} {b:Bridge v} {h:Small s b} {y:b.Fuse} (w:Scale h y)

noncomputable def lead (y:b.Fuse):=weight y*p.n*loc (off S)*b.H*b.U

namespace Park
variable {w:Scale h y} (r:Park w)

end Park
end Twin.Cool.Link.Root.Scale

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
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

variable {D:KerD45Data}

attribute [local irreducible] Ndom
set_option maxHeartbeats 550000
namespace Twin.Cool.Link.Root
variable {S:KerD45Syzygy D} {f:Twin S} {p:Cool f} {v:Link p}
variable {s:Root v} {b:Bridge v} (y:b.Fuse) (j:Jet s)
theorem Jet.d0:
  C f.γ*f.E*y.D0=p.α^2*s.V^2+p.β^2*j.ZZ:=by
   apply mul_left_cancel₀ (mul_ne_zero p.nn (pow_ne_zero 2 p.an))
   have x:=j.top
   unfold T at x
   have e:=y.norm
   unfold Uden at e
   have g:C f.γ*C f.γ=C f.μ:=by rw [←pow_two,←map_pow,f.mg]
   linear_combination -C f.γ*f.E*e-p.n*p.β^2*x-
     C f.μ*D.gj 2*f.E*s.vnz-p.n*s.V^2*p.a4+
     D.gj 2*f.E^2*loc (low D)*loc (off S)*f.Δ*f.Z0*g

theorem Jet.jhj:
    C f.γ*D.gj 2*j.J^2=f.E*delta S+p.β^2*y.D0:=by
   apply mul_left_cancel₀ (mul_ne_zero (show C f.γ≠0 from f.γn) f.en)
   have g:C f.γ*C f.γ=C f.μ:=by rw [←pow_two,←map_pow,f.mg]
   have d:=j.adr
   unfold a at d
   linear_combination d-p.β^2*j.d0 y+D.gj 2*f.E*j.J^2*g

theorem hjet (N1:K[X]) (e:N1^2=(f.E*p.n*loc (low D)).derivative):
   p.β*y.h=y.g*(f.Δ*N1+C y.θ*b.H*j.J):=by
  have t:D.gj 2*N1^2=f.E*b.H^2+p.β^4*p.n*loc (low D):=by
    have d:=f.js
    rw [p.jj,←pow_mul] at d
    change p.β^4=(D.gj 2*f.E).derivative at d
    rw [e,b.HH,d]
    simp only [derivative_mul]
    linear_combination -f.E*(D.gj 2).derivative*p.n*loc (low D)*CharTwo.two_eq_zero (R:=K[X])
  apply sq_inj47
  apply mul_left_cancel₀ D.g2_ne_zero
  rw [mul_pow,mul_pow,add_pow_char _ _ 2,mul_pow,mul_pow,mul_pow (C y.θ),y.ht,f.dd]
  linear_combination p.β^2*y.ah-y.g^2*delta S*t-y.g^2*b.H^2*j.jhj y-
    y.g^2*f.E*b.H^2*delta S*CharTwo.two_eq_zero (R:=K[X])
end Twin.Cool.Link.Root

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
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

variable {D:KerD45Data}

attribute [local irreducible] Ndom
set_option maxHeartbeats 440000
namespace Twin.Cool.Link.Root
variable {S:KerD45Syzygy D} {f:Twin S} {p:Cool f} {v:Link p}
variable {s:Root v} {b:Bridge v} {j:Jet s} (y:b.Fuse) (r:j.Low)
structure Pair (r:j.Low) where
   N1:K[X]
   N0:K[X]
   n1:N1^2=(f.E*p.n*loc (low D)).derivative
   n0:N0^2=(r.m0*(f.E*p.n*loc (low D))).derivative

theorem pair:Nonempty (Pair r):=by
   obtain ⟨N1,n1⟩:=(derivative_eq_zero_iff_sq _).mp (derivative_twice_zero (f.E*p.n*loc (low D)))
   obtain ⟨N0,n0⟩:=(derivative_eq_zero_iff_sq _).mp (derivative_twice_zero (r.m0*(f.E*p.n*loc (low D))))
   exact ⟨⟨N1,N0,n1.symm,n0.symm⟩⟩

namespace Pair
variable {r:j.Low} (q:Pair r)
theorem hlow (b:Bridge v):
   C f.γ*f.E*b.H=r.u^2*q.N1+p.β^2*q.N0:=by
   have e:C f.μ*f.E^2*(D.gj 2*(p.n*loc (low D))) =
    r.u^4*(f.E*p.n*loc (low D))+p.β^4*(r.m0*(f.E*p.n*loc (low D))):=by
     have w:=r.lowA
     unfold a at w
     linear_combination f.E*p.n*loc (low D)*w
   have t:=congrArg derivative e
   rw [derivative_mul,derivative_mul,derivative_C,derivative_square,mul_zero,zero_mul,zero_add,zero_mul,
      zero_add,←b.HH,derivative_add,derivative_mul (f:=r.u^4),derivative_fourth,zero_mul,zero_add,
      derivative_mul (f:=p.β^4),derivative_fourth,zero_mul,zero_add,←q.n1,←q.n0] at t
   apply sq_inj47
   rw [mul_pow,mul_pow,←map_pow,f.mg,add_pow_char _ _ 2]
   linear_combination t

theorem hh:
   C y.θ*f.E*y.h=y.g*(p.β*j.J*q.N0+(p.β*r.t+r.u*s.V)*q.N1):=by
   have et:C y.θ*f.E*f.Δ=p.β^2*r.t+p.β*r.u*s.V+r.u^2*j.J:=by
      have m:=sq_inj47 (y.ht.trans j.ht.symm)
      rw [m];exact r.lowDelta
   apply mul_left_cancel₀ p.bn
   linear_combination C y.θ*f.E*hjet y j q.N1 q.n1+y.g*q.N1*et+
     y.g*f.E*b.H*j.J*y.ht+y.g*j.J*q.hlow b+
     y.g*r.u^2*q.N1*j.J*CharTwo.two_eq_zero (R:=K[X])

end Pair
end Twin.Cool.Link.Root

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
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

variable {D:KerD45Data}

attribute [local irreducible] Ndom
set_option maxHeartbeats 480000
namespace Twin.Cool.Link.Root
variable {S:KerD45Syzygy D} {f:Twin S} {p:Cool f} {v:Link p}
section
variable (s:Root v)

variable {s:Root v} (j:Jet s)

variable {j:Jet s} (r:j.Low)

end
section
variable {s:Root v} {b:Bridge v} {j:Jet s}

variable {r:j.Low} (q:Pair r)

variable (y:b.Fuse)

end
end Twin.Cool.Link.Root
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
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

variable {D:KerD45Data}

attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000

local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀

namespace Twin
variable {S:KerD45Syzygy D} (f:Twin S)

namespace Cool.Link.Root
variable {f} {p:f.Cool} {v:p.Link} (s:v.Root) {b:v.Bridge} (y:b.Fuse)

end Cool.Link.Root
end Twin

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
