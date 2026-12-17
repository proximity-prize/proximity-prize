import ProximityPrize.SubmissionBinaryLower.BlockDarbouxNativeFour51
import ProximityPrize.SubmissionBinaryLower.FourthConPin47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveRes47
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxRank51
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
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51 hiding derivative_square
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)

include N in
theorem ratio51 (a b:K[X]) (y:RatK) (eq:φ a=φ b*y):
    (φ b)^2*d.d1 y=φ (a.derivative*b+a*b.derivative) ∧
    (φ b)^3*d.d2 y=φ (hasseDeriv 2 a*b^2+a.derivative*b*b.derivative +
       a*b.derivative^2+a*b*hasseDeriv 2 b):=by
  have d1:=congrArg d.d1 eq
  have d2:=congrArg d.d2 eq
  rw [d.m1,N.map1,N.map1,hasseDeriv_one] at d1
  rw [d.m2,N.map2,N.map2,N.map1,hasseDeriv_one] at d2
  simp only [map_add,map_mul,map_pow,eq]
  constructor
  · linear_combination -φ b*d1 - (φ b*y*φ b.derivative)*CharTwo.two_eq_zero (R:=RatK)
  · linear_combination -(φ b)^2*d2+φ b*φ b.derivative*d1-
      ((φ b)^2*y*φ (hasseDeriv 2 b)+φ b*φ a.derivative*φ b.derivative)*
        CharTwo.two_eq_zero (R:=RatK)

theorem hom51 (D:KerD45Data) (a b:K[X]) (y:RatK) (eq:φ a=φ b*y):
    φ (liftH D a b)=φ b^4*E(y) D.f1∧φ (liftF D a b)=φ b^5*E(y) D.f0:=by
  rw [nativeQuintic51,nativeQuartic51,quartic_dx]
  simp only [Darboux51.quartic,liftH,liftF,map_add,map_mul,map_pow,evC,evX,eq]
  constructor <;> ring

include N in
theorem homogeneousD51 (D:KerD45Data) {a b:K[X]} (bn:b≠0) (y:RatK)
    (eq:φ a=φ b*y) (z:liftC D a b=0):
    E(y) D.f0=E(y) D.f1*d.d1 y:=by
  obtain ⟨eh,ef⟩:=hom51 D a b y eq
  have hn:φ b≠0:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective K[X] RatK)).mpr bn
  apply mul_left_cancel₀ (pow_ne_zero 6 hn)
  have f:=congrArg φ z
  rw [liftC,map_add,map_mul,map_mul,eh,ef,←(ratio51 N a b y eq).1,map_zero] at f
  linear_combination f-(φ b^6*E(y) D.f1*d.d1 y)*CharTwo.two_eq_zero (R:=RatK)

namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)

theorem tagEq51 {y:K} (hy:y∈u.V):φ (u.numer y)=φ (u.denom y)*u.tag47 y:=by
  have hn:φ (u.denom y)≠0:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective K[X] RatK)).mpr (u.dn hy)
  rw [tag47,mul_div_cancel₀ _ hn]

include N in
theorem tagD51 (x:Pin f w g P Az) {y:K} (hy:y∈u.V):
    let D:=(x.d u.z u.hz.mem).D
    E(u.tag47 y) D.f0=E(u.tag47 y) D.f1*d.d1 (u.tag47 y):=by
  have e:=u.imagecon x hy
  rw [x.cform p u.z u.hz.mem] at e
  exact homogeneousD51 N _ (u.dn hy) (u.tag47 y) (u.tagEq51 hy) e

end LinearJet.Pencil.Reduced.Equiv

end
end Family47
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
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51 hiding derivative_square
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)

namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)

end LinearJet.Pencil.Reduced.Equiv

end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
