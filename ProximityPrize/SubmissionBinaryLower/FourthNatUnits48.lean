import ProximityPrize.SubmissionBinaryLower.FourthNatShift48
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

theorem jcop : IsCoprime r j := by
  apply (zcop _ _).mpr
  intro x
  by_contra! h
  have u {V:K[X]} (a:IsCoprime r V) := ((zcop _ _).mp a x).resolve_left (not_not.mpr h.1)
  have he:=congrArg (fun p:K[X][X]=>p.map (zmap x)) s.hbase
  have fe:=congrArg (fun p:K[X][X]=>p.map (zmap x)) s.fbase
  have uz {L:K[X]} (n:IsCoprime r L) : (C (zmap x L):L₀[X])≠0:=C_ne_zero.mpr (u n)
  simp only [Polynomial.map_mul,map_C,h.2,C_0,zero_mul] at fe he
  exact (Projective47.nat_prim s.ct x).elim
    (fun p=>p ((mul_eq_zero.mp fe).resolve_left (uz ((s.rJ.mul_right s.rt).mul_right s.rc.pow_right))))
    (fun p=>p ((mul_eq_zero.mp he).resolve_left (uz (s.rJ.mul_right s.rc.pow_right))))

theorem fit_mu : ∃μ V:K[X],c*μ-b=r*V := by
  obtain ⟨a,k,h⟩:=s.rc
  exact ⟨k*b,-a*b,by linear_combination b*h⟩

theorem fit_eps : ∃L W:K[X], -(b.derivative*c+b*c.derivative)-c^2*L=r*W := by
  obtain ⟨a,k,h⟩:=show IsCoprime r (c^2) from s.rc.pow_right
  let e:=b.derivative*c+b*c.derivative
  refine ⟨-k*e,-a*e,?_⟩
  change -e-c^2*(-k*e)=r*(-a*e)
  linear_combination e*h
end Shift
end
end Motion48


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
