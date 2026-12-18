import ProximityPrize.SubmissionBinaryLower.FourthNatBridge48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open B6407Prefix B6430Wall1R B6401QuotInterp N47 B6402HardFactor B6402MixedDegree B6407NativeLabelAssembly
open Family47 Projective47 Pole48
namespace Motion48
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
open Family47.LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w) (x:Pin f w g P Az)
theorem fa {y:K} (hy:y∈u.V) (dr:(p.r y).derivative=0) (dz:(p.r u.z).derivative=0):
  (f.a y*f.a u.z).derivative=0:=by
 have E:=u.flat y hy
 rw [LinearJet.Pencil.d,LinearJet.Pencil.xh,LinearJet.Pencil.xh,
  show j.h u.z*p.r u.z*(j.h y*p.r y)=j.h y*j.h u.z*(p.r y*p.r u.z) by ring,
  derivative_mul,derivative_mul (f:=p.r y),dr,dz] at E
 simp only [zero_mul,mul_zero,zero_add,add_zero] at E
 have h:=(mul_eq_zero.mp E).resolve_right (mul_ne_zero (u.good y hy).rn u.hz.rn)
 rw [j.ea _ (u.good y hy).mem,j.ea _ u.hz.mem,
  show j.h y*j.A*(j.h u.z*j.A)=j.h y*j.h u.z*j.A^2 by ring,
  derivative_mul,h,derivative_square]
 ring
def gain (lite:Bool) (y:K):=5*Pole48.Count.factor53 lite*(p.r u.z).natDegree -
    4*Pole48.Count.factor53 lite*(gap u y).natDegree
theorem compose (lite:Bool) {B:K→ K[X]} {y:K} (hy:u.Admit B g y)
  (clean:IsCoprime (p.r y) (x.d u.z u.hz.mem).D.ResY)
  (dr:(p.r y).derivative=0) (dz:(p.r u.z).derivative=0):
  ∃μ b e h:K[X],Nonempty (Pole48.Frame (p.r y) (f.a u.z) μ (evalZContact g.F y)) ∧
  p.r y=b*e∧b∣P y-μ∧IsCoprime (p.r y) h ∧
  ((evalZContact g.F y).coeff 1).eval (P y)=b^4*h ∧
  gain u lite y≤Pole48.Count.factor53 lite*(p.r u.z).natDegree+4*Pole48.Count.factor53 lite*e.natDegree:=by
 have s:=bridge u x hy clean dr
 obtain ⟨μ,V,vm⟩:=s.fit_mu
 have af:=fa u hy.mem dr dz
 have ca:=hy.sa
 rw [j.ea _ u.hz.mem] at ca
 have ac:=s.jcop.mul_right ca.of_mul_right_right
 rw [←j.ea _ hy.good.mem,x.a _ hy.good.mem] at ac
 rw [x.a _ hy.good.mem] at af
 have fr:=s.frame vm ac af
 have ct:=u.imagecon x hy.mem
 rw [x.cform p _ u.hz.mem,image u x hy.mem] at ct
 obtain ⟨n,e,cp,re,ne⟩:=split_gap u hy.mem
 rw [image u x hy.mem] at ne
 obtain ⟨hit,h,hc,he⟩:=s.journey vm cp re ne ct
 rw [←(x.d y hy.good.mem).contact]
 rw [(x.d y hy.good.mem).message] at hit he
 refine ⟨μ,gap u y,e,h,fr,re,hit,hc,?_,?_⟩
 ·rw [←KerD45Data.f1]
  exact he
 ·have eq:=congrArg Polynomial.natDegree re
  have hn:gap u y*e≠0:=by rw [←re];exact hy.good.rn
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at eq
  rw [gain,u.same _ hy.mem]
  cases lite <;> norm_num [Pole48.Count.factor53] <;> omega
end
end Motion48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
