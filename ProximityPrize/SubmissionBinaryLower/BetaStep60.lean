import ProximityPrize.SubmissionBinaryLower.BetaCorr60
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] Ndom
namespace Jet60
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
variable {x:F} {f g h:FractionRing F[X]} {i j k:ℤ}
variable {A T V W J R U:FractionRing F[X]} {z t b:ℤ}
set_option linter.unusedSectionVars false
theorem Ge.deven (v:Ge x f i) (m:i%2=0):Ge x (∂ f) i:=by
 by_cases a:∂ f=0
 ·exact Or.inl a
 have n:f≠0:=by intro z;rw[z] at a;exact a (by simpa using (rationalDerivative_square (0:Q)))
 have d:=rational_derivative_lower_order x n a
 have h:=v.low n
 right
 omega
theorem Test.shift (C:Test x A T V W J z t b) (da:∂ A=0)
 (sq:R^2=T*A) (r:2*i=t+z):
 Test x R T (V+A) (W+R) J i t b:=by
 have e:At x R i:=At.sqRoot (by rw[sq];exact C.tf.prod C.af) r.symm
 refine ⟨e,C.tf,?_,C.jf,?_,?_,C.tp,C.bp⟩
 ·rw[rationalDerivative_add,da,add_zero];exact C.zf
 ·rw[C.wf];ring
 ·intro n _
  have eq:(W+R)^2+T*(V+A)=W^2+T*V:=by
   rw[add_sq,(CharTwo.two_eq_zero:(2:Q)=0),zero_mul,zero_mul,add_zero,sq,mul_add,add_add_add_comm,
    CharTwo.add_self_eq_zero,add_zero]
  rw[eq]
  exact C.base.weak (min_le_left ..)
theorem Test.extra (C:Test x A T V W J z t b) (da:∂ A=0)
 (sq:R^2=T*A) (r:2*i=t+z)
 (u:3≤t+min i 0) (v:3≤b) (dr:∂ R=0):
 Ge x (∂ V) 1:=by
 have a:=(C.shift da sq r).mark dr u v
 rwa [rationalDerivative_add,da,add_zero] at a
theorem Test.outside (C:Test x A T V W J (-4) 4 6) (da:∂ A=0) (dt:∂ T=0)
 (sq:R^2=T*A) (dr:∂ R≠0):2≤ord x (∂ R/R):=by
 have D:=C.shift da sq (i:=0) (by decide)
 have e:=C.base.deven (by decide)
 rw[rationalDerivative_add,rationalDerivative_square,zero_add,rationalDerivative_mul,
   dt,zero_mul,zero_add,mul_comm] at e
 have dv:Ge x (∂ (V+A)) 2:=by rw[rationalDerivative_add,da,add_zero];exact e.left C.tf
 have w:=D.wlo.deven (by decide)
 rw[D.wf,rationalDerivative_add,rationalDerivative_add R J] at w
 have b:Ge x (∂ R) 2:=(w.transp dv).cancel (C.jf.deven (by decide))
 rw[ord_div _ dr D.af.1,D.af.2,sub_zero]
 exact b.low dr
