import ProximityPrize.SubmissionBinaryLower.FourthNatPass48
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
def gap (y:K) := EuclideanDomain.gcd (p.r y) (u.numer y)

theorem split_gap {y:K} (hy:y∈u.V) : ∃n e:K[X],IsCoprime n e ∧
    p.r y=gap u y*e ∧ u.numer y=gap u y*n := by
  obtain ⟨e,he⟩:=show gap u y∣p.r y from EuclideanDomain.gcd_dvd_left _ _
  obtain ⟨n,hn⟩:=show gap u y∣u.numer y from EuclideanDomain.gcd_dvd_right _ _
  refine ⟨n,e,?_,he,hn⟩
  have gn:gap u y≠0:=left_ne_zero_of_mul (show gap u y*e≠0 by rw [←he];exact (u.good y hy).rn)
  refine ⟨EuclideanDomain.gcdB (p.r y) (u.numer y),EuclideanDomain.gcdA (p.r y) (u.numer y),?_⟩
  apply mul_left_cancel₀ gn
  rw [mul_one]
  have z:=EuclideanDomain.gcd_eq_gcd_ab (p.r y) (u.numer y)
  change gap u y=_ at z
  linear_combination - EuclideanDomain.gcdA (p.r y) (u.numer y)*he -
    EuclideanDomain.gcdB (p.r y) (u.numer y)*hn - z

theorem image {y:K} (hy:y∈u.V) :
    u.numer y=u.denom u.z*(x.d y (u.good y hy).mem).D.P-v.u u.z y := by
  rw [←x.msg,sub_eq_add_neg,CharTwo.neg_eq]
  rfl

theorem bridge {B:K→ K[X]} {y:K} (hy:u.Admit B g y)
    (clean:IsCoprime (p.r y) (x.d u.z u.hz.mem).D.ResY) (dr:(p.r y).derivative=0) :
    Shift (x.d y hy.good.mem).D (x.d u.z u.hz.mem).D (p.r y) v.t
      (u.denom u.z) (v.u u.z y) (j.h u.z) (j.h y) := by
  have z:=hy.sa
  have a:=z
  rw [j.ea _ u.hz.mem] at z
  rw [x.a _ u.hz.mem] at a
  exact ⟨hy.good.rn,dr,v.tn,mul_ne_zero u.hz.rn v.tn,hy.st,hy.sr.mul_right hy.st,
    z.of_mul_right_left,clean,a,x.chart _ _,u.hbridge x hy.mem,u.fbridge x hy.mem⟩

end
end Motion48


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
