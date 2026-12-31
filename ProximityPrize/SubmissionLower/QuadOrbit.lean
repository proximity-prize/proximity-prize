import ProximityPrize.SubmissionLower.QuadReject
import ProximityPrize.SubmissionLower.QuadCompress
import ProximityPrize.SubmissionLower.QuadPush
import Mathlib.Algebra.MvPolynomial.Funext

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400
set_option Elab.async false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Rank
open MvPolynomial
variable{k:Type} [Field k]
open Aster71.Plane.Quad
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => RingHom.comp (algebraMap E Φ) ν
local notation "pc" => Polynomial.C
def orbit(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ):Six k →+* Polynomial Φ:=
 eval₂Hom (RingHom.comp pc (RingHom.comp κ pc))
  ![pc (κ Polynomial.X),pc (φ (X 0)),pc (φ (X 1)),Polynomial.X,pc (φ (X 2)),pc (φ (X 3))]

theorem orbit_lower(P:Aux k):orbit φ (axes (lower P))=back φ (map ν P):=by
 induction P using MvPolynomial.induction_on with
 | C p=>
  rw[lower_C,map_C,back_C]
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>simp only[axes,map_add] at *;rw[hp,hq]
  | monomial n t=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,insert_C,insert_X]
   simp[axes,orbit]
 | add p q hp hq=>simp only[axes,map_add] at *;rw[hp,hq]
 | mul_X p i hp=>
  simp only[axes,map_mul] at *
  rw[hp,lower_X,rename_X,map_X,back_X]
  fin_cases i<;>simp[orbit]

def Aligned(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ)(G:B E)(P Q:Form k):Prop:=
 ∃a:Φ,a≠0∧orbit φ (baseRow P Q)=pc a*G.map (frontMap φ)


theorem aligned_lower{G:B E}{P Q:Aux k}{r:Polynomial k}(hr:r≠0)
  (hd:level (some 2) G=1)
  (hp:headP G*C (ν r)=map ν P)(hq:headQ G*C (ν r)=map ν Q):
  Aligned φ G (lower P) (lower Q):=by
 refine⟨κ r,(map_ne_zero_iff κ ((algebraMap E Φ).injective.comp (IsFractionRing.injective (Polynomial k) E))).mpr hr,?_⟩
 rw[baseRow,map_sub,map_mul,orbit_lower,orbit_lower,←hp,←hq,map_mul,map_mul,
  back_C,read_head hd,show orbit φ (X 4:Six k)=pc (φ (X 2)) from by simp[orbit],
  RingHom.comp_apply]
 ring

theorem aligned_shrink{G:B E}{P Q:Form k}{α:k}
  (ht:Aligned φ G ((X 0-C α)*P) ((X 0-C α)*Q)):
  Aligned φ G P Q:=by
 obtain⟨a,ha₀,h⟩:=ht
 let c:=κ (Polynomial.X-Polynomial.C α)
 have hn:c≠0:=(map_ne_zero_iff κ ((algebraMap E Φ).injective.comp
  (IsFractionRing.injective (Polynomial k) E))).mpr (Polynomial.X_sub_C_ne_zero α)
 have hr:orbit φ (baseRow ((X 0-C α)*P) ((X 0-C α)*Q)) =
   pc c*orbit φ (baseRow P Q):=by
  have ha:orbit φ (axes (X 0-C α:Form k))=pc c:=by
   simp[orbit,axes,c]
  rw[baseRow,baseRow]
  simp only[axes,map_mul] at ha ⊢
  simp only[map_sub,map_mul] at ha ⊢;rw[ha]
  ring
 rw[hr] at h
 refine⟨c⁻¹*a,mul_ne_zero (inv_ne_zero hn) ha₀,?_⟩
 rw[map_mul,mul_assoc,←h,←mul_assoc,←map_mul,inv_mul_cancel₀ hn,map_one,one_mul]

end Aster71.Plane.QuadTaylor.Rank
end
