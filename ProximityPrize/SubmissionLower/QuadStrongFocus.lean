import ProximityPrize.SubmissionLower.QuadPoleHead
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import ProximityPrize.SubmissionLower.QuadRead
import ProximityPrize.SubmissionLower.QuadCoeff
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Funext
import ProximityPrize.SubmissionLower.QuadCompress
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.AdjoinRoot
import ProximityPrize.SubmissionLower.QuadLift
import ProximityPrize.SubmissionLower.QuadRayCoeffs
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Algebra.TrivSqZeroExt.Basic
import ProximityPrize.SubmissionLower.QuadTangent
import ProximityPrize.SubmissionLower.QuadClear
import Mathlib.Algebra.BigOperators.Fin
import ProximityPrize.SubmissionLower.QuadStrong
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Rank
section
set_option linter.all false
open MvPolynomial
variable{k:Type} [Field k]
abbrev Six(k:Type) [Field k]:=MvPolynomial (Fin 6) k

def axes(P:Form k):Six k:=rename (fun i:Fin 4=>(i.castSucc).castSucc) P

def D(F:Six k):Six k:=
 pderiv 0 F+X 2*pderiv 1 F+X 4*pderiv 2 F+X 5*pderiv 4 F

def baseRow(P Q:Form k):Six k:=axes Q*X 4-axes P

def see(β y v z a b:k):Six k →+* k:=eval ![β,y,v,z,a,b]

def rowMinor(F G:Six k):Six k:=
 pderiv 3 F*pderiv 3 (pderiv 3 G)-pderiv 3 G*pderiv 3 (pderiv 3 F)

def Good(P Q:Form k)(β y v z:k):Prop:=
 let F:=baseRow P Q
 (∀a b:k,let ε:=see β y v z a b
   ε F=0∧ε (D F)=0∧ε (D (D F))=0∧ε (axes Q)=0∧ε (D (axes Q))=0) ∧
 ∃u u₂ u₁ u₀ w w₂ w₁ w₀:k,u≠0∧u₂≠0∧w≠0∧w₂≠0 ∧
  ∀a b:k,see β y v z a b (D (D (D F))*rowMinor F (D F)) =
   (u*b+u₂*a^2+u₁*a+u₀)*(w*b+w₂*a^2+w₁*a+w₀)

def Regular(P Q:Form k)(β:k):Prop:=
 ∀A:MvPolynomial (Fin 2) k,A≠0 →
  ∃y v z:k,eval ![y,v] A≠0∧Good P Q β y v z

end
section
open MvPolynomial
variable{k:Type} [Field k]
def push:MvPolynomial (Fin 4) (Polynomial k) →+* Six k:=
 eval₂Hom (Polynomial.eval₂RingHom C (MvPolynomial.X 0)) ![MvPolynomial.X 1,MvPolynomial.X 2,MvPolynomial.X 4,MvPolynomial.X 5]
end
end Aster71.Plane.QuadTaylor.Rank
end
end
section
set_option autoImplicit false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Rank
section
set_option linter.all false
open MvPolynomial
variable{k:Type} [Field k]
def drift(a:k)(F:Form k):=pderiv 0 F+X 2*pderiv 1 F+C a*pderiv 2 F

def basic(P Q:Form k)(a:k):=Q*C a-P

def step(P Q:Form k)(a b:k):=drift a (basic P Q a)+C b*Q

def quad(P Q:Form k)(a b:k):=
 drift a (drift a (basic P Q a))+C b*(2*drift a Q-pderiv 2 P)

def cube(P Q:Form k)(a b:k):=
 drift a (quad P Q a b)+C b *
  (pderiv 2 (drift a (basic P Q a))+drift a (drift a Q-pderiv 2 P))

end
section
open MvPolynomial
variable{k:Type} [Field k]
def ScalarGood(P Q:Form k)(β y v z:k):Prop:=
 let ε:=eval ![β,y,v,z]
 (∀a b:k,ε (basic P Q a)=0∧ε (step P Q a b)=0∧ε (quad P Q a b)=0 ∧
   ε Q=0∧ε (drift a Q)=0) ∧
 ∃u u₂ u₁ u₀ w w₂ w₁ w₀:k,u≠0∧u₂≠0∧w≠0∧w₂≠0 ∧
  ∀a b:k,ε (cube P Q a b) *
    (ε (pderiv 3 (basic P Q a))*ε (pderiv 3 (pderiv 3 (step P Q a b))) -
     ε (pderiv 3 (step P Q a b))*ε (pderiv 3 (pderiv 3 (basic P Q a)))) =
   (u*b+u₂*a^2+u₁*a+u₀)*(w*b+w₂*a^2+w₁*a+w₀)

def ScalarRegular(P Q:Form k)(β:k):Prop:=
 ∀A:MvPolynomial (Fin 2) k,A≠0 →
  ∃y v z:k,eval ![y,v] A≠0∧ScalarGood P Q β y v z

end
section
set_option Elab.async false
set_option linter.all false
open MvPolynomial
variable{k:Type} [Field k]
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
def side(F:Form k):=pderiv 0 F+X 2*pderiv 1 F

theorem side_add(P Q:Form k):side (P+Q)=side P+side Q:=by
 simp only[side,map_add]
 ring

theorem side_scale(x:k)(P:Form k):side (C x*P)=C x*side P:=by
 simp only[side,pderiv_mul,pderiv_C]
 ring

theorem drift_eq(a:k)(P:Form k):drift a P=side P+C a*pderiv 2 P:=rfl

theorem pd2_side(P:Form k):pderiv 2 (side P) =
  side (pderiv 2 P)+pderiv 1 P:=by
 simp only[side,map_add,pderiv_mul,pderiv_X_self,pderiv_comm (2:Fin 4) 0,
  pderiv_comm (2:Fin 4) 1]
 ring

theorem pd1_side(P:Form k):pderiv 1 (side P)=side (pderiv 1 P):=by
 simp only[side,map_add,pderiv_mul,pderiv_X_of_ne (by decide:(2:Fin 4)≠1),
  pderiv_comm (1:Fin 4) 0]
 ring

theorem pd3_side(P:Form k):pderiv 3 (side P)=side (pderiv 3 P):=by
 simp only[side,map_add,pderiv_mul,pderiv_X_of_ne (by decide:(2:Fin 4)≠3),
  pderiv_comm (3:Fin 4) 0,pderiv_comm (3:Fin 4) 1]
 ring

theorem drift_sub(a:k)(P Q:Form k):drift a (P-Q)=drift a P-drift a Q:=by
 simp only[drift,map_sub]
 ring

theorem drift_add(a:k)(P Q:Form k):drift a (P+Q)=drift a P+drift a Q:=by
 simp only[drift,map_add]
 ring

theorem drift_C(a b:k)(P:Form k):drift a (C b*P)=C b*drift a P:=by
 simp only[drift,pderiv_mul,pderiv_C]
 ring

theorem drift_right(a b:k)(P:Form k):drift a (P*C b)=drift a P*C b:=by
 rw[mul_comm,drift_C,mul_comm]

theorem drift_two(a:k)(P:Form k):drift a (2*P)=2*drift a P:=by
 rw[two_mul,drift_add,two_mul]

theorem drift_square(a:k)(P:Form k):
  drift a (drift a P)=side (side P)+C a*side (pderiv 2 P) +
   C a*(side (pderiv 2 P)+pderiv 1 P) +
   C a*(C a*pderiv 2 (pderiv 2 P)):=by
 simp only[drift_eq,side_add,side_scale,map_add,pd2_side,pderiv_mul,pderiv_C]
 ring



theorem drift_cube(a:k)(P:Form k):
  drift a (drift a (drift a P)) =
   side (side (side P)) +
    3*C a*(side (side (pderiv 2 P))+side (pderiv 1 P)) +
    3*C a^2*(side (pderiv 2 (pderiv 2 P))+pderiv 1 (pderiv 2 P)) +
    C a^3*pderiv 2 (pderiv 2 (pderiv 2 P)):=by
 rw[drift_square]
 simp only[drift_eq,side_add,side_scale,map_add,pd2_side,pd1_side,
  pderiv_mul,pderiv_C,pderiv_comm (2:Fin 4) 1,map_zero,zero_mul,mul_zero,zero_add,add_zero]
 ring

variable{ε:Form k →+* k}

structure Moment(P Q:Form k) (ε:Form k →+* k) (d t m h:k):Prop where
 qv:pderiv 2 Q=0
 q₀:ε Q=0
 q₁:ε (side Q)=0
 qy:ε (pderiv 1 Q)=0
 q₂:ε (side (side Q))=2*d
 q₁y:ε (side (pderiv 1 Q))=t
 p₀:ε P=0
 p₁:ε (side P)=0
 p₂:ε (side (side P))=0
 py:ε (pderiv 1 P)= -2*d
 pyv:ε (pderiv 1 (pderiv 2 P))= -2*t
 pv:ε (pderiv 2 P)=0
 pvv:ε (pderiv 2 (pderiv 2 P))=0
 pvvv:ε (pderiv 2 (pderiv 2 (pderiv 2 P)))=0
 pv₁:ε (side (pderiv 2 P))=2*d
 pvv₁:ε (side (pderiv 2 (pderiv 2 P)))=4*t
 qs:ε (pderiv 3 Q)=0
 qss:ε (pderiv 3 (pderiv 3 Q))=2*h*m^2
 qs₁:ε (side (pderiv 3 Q))= -m*t
 ps:ε (pderiv 3 P)=2*m*d
 psV:ε (pderiv 2 (pderiv 3 P))=2*m*t
 scalar:∀a,ε (C a)=a

variable{P Q:Form k}{d t m h:k}

private theorem side_zero:side (0:Form k)=0:=by simp[side]

theorem Moment.drift₁(hM:Moment P Q ε d t m h)(a:k):
  ε (drift a Q)=0∧ε (drift a P)=0:=by
 simp[drift_eq,hM.qv,hM.q₁,hM.p₁,hM.pv]

theorem Moment.drift₂(hM:Moment P Q ε d t m h)(a:k):
  ε (drift a (drift a Q))=2*d∧ε (drift a (drift a P))=2*d*a:=by
 simp only[drift_square,map_add,map_mul,hM.scalar,hM.qv,map_zero,side_zero,
  hM.q₂,hM.qy,hM.p₂,hM.py,hM.pvv,hM.pv₁]
 constructor<;>ring



theorem Moment.initial(hM:Moment P Q ε d t m h)(a b:k):
  ε (basic P Q a)=0∧ε (step P Q a b)=0∧ε (quad P Q a b)=0 ∧
   ε Q=0∧ε (drift a Q)=0:=by
 obtain⟨hq,hp⟩:=hM.drift₁ a
 obtain⟨hh,hg⟩:=hM.drift₂ a
 simp only[basic,step,quad,drift_sub,drift_right,map_sub,map_mul,map_add,map_ofNat,
  hM.scalar,hM.q₀,hM.p₀,hM.pv,hq,hp,hh,hg]
 exact⟨by ring,by ring,by ring,trivial,trivial⟩

theorem Moment.drift₃(hM:Moment P Q ε d t m h)(a:k):
  ε (drift a (drift a (drift a Q)))=ε (side (side (side Q)))+3*a*t ∧
  ε (drift a (drift a (drift a P))) =
   ε (side (side (side P))) +
    3*a*(ε (side (side (pderiv 2 P)))+ε (side (pderiv 1 P)))+6*a^2*t:=by
 simp only[drift_cube,map_add,map_mul,hM.scalar,hM.qv,map_zero,side_zero,
  hM.q₁y,hM.pvv₁,hM.pyv,hM.pvvv,map_ofNat,map_pow]
 constructor<;>ring



theorem Moment.top(hM:Moment P Q ε d t m h)(a b:k):
  ε (cube P Q a b)=2*d*b+(-3*t)*a^2 +
   (ε (side (side (side Q))) -
    3*(ε (side (side (pderiv 2 P)))+ε (side (pderiv 1 P))))*a -
   ε (side (side (side P))):=by
 obtain⟨hq,hp⟩:=hM.drift₃ a
 obtain⟨hh,hg⟩:=hM.drift₂ a
 have hpd:ε (drift a (pderiv 2 P))=2*d:=by
  simp[drift_eq,hM.pv₁,hM.pvv]
 have hc:ε (pderiv 2 (drift a (basic P Q a)))=0:=by
  simp only[basic,drift_sub,drift_right]
  simp only[drift_eq,map_sub,map_add,pd2_side,pderiv_mul,
   pderiv_C,map_mul,hM.qv,map_zero,side_zero,hM.qy,hM.py,hM.pvv,hM.pv₁]
  ring
 rw[cube,map_add,map_mul,map_add,hc]
 simp only[quad,basic,drift_sub,drift_right,drift_add,drift_C,drift_two,
  map_mul,map_sub,map_add,map_ofNat,hq,hp,hh,hg,hpd,hM.scalar]
 ring



theorem Moment.row(hM:Moment P Q ε d t m h)(a b:k):
  let ps:=ε (side (pderiv 3 P))
  let pss:=ε (pderiv 3 (pderiv 3 P))
  let pss₁:=ε (side (pderiv 3 (pderiv 3 P)))
  let ds:=ε (side (pderiv 3 (pderiv 3 Q))) -
   ε (pderiv 2 (pderiv 3 (pderiv 3 P)))
  ε (pderiv 3 (basic P Q a))*ε (pderiv 3 (pderiv 3 (step P Q a b))) -
   ε (pderiv 3 (step P Q a b))*ε (pderiv 3 (pderiv 3 (basic P Q a))) =
   (-4*h*m^3*d)*b+6*h*m^3*t*a^2+(-2*m*d*ds-3*m*t*pss+2*h*m^2*ps)*a +
   (2*m*d*pss₁-ps*pss):=by
 have hQ:drift a Q=side Q:=by simp[drift_eq,hM.qv]
 simp only[step,basic,drift_sub,drift_right,hQ]
 simp only[drift_eq,map_sub,map_add,map_mul,pd3_side,pderiv_mul,pderiv_C,
  pderiv_comm (3:Fin 4) 2,map_zero,mul_zero,zero_mul,add_zero,zero_add,
  hM.scalar,hM.psV,hM.qss,hM.qs,hM.qs₁,hM.ps]
 ring


theorem Moment.good{β y v z:k} [CharP k 2130706433]
  (hM:Moment P Q (eval ![β,y,v,z]) d t m h)
  (hd:d≠0)(ht:t≠0)(hm:m≠0)(hh:h≠0):ScalarGood P Q β y v z:=by
 let ε:=eval ![β,y,v,z]
 let ps:=ε (side (pderiv 3 P))
 let pss:=ε (pderiv 3 (pderiv 3 P))
 let pss₁:=ε (side (pderiv 3 (pderiv 3 P)))
 let ds:=ε (side (pderiv 3 (pderiv 3 Q)))-ε (pderiv 2 (pderiv 3 (pderiv 3 P)))
 let u₁:=ε (side (side (side Q))) -
    3*(ε (side (side (pderiv 2 P)))+ε (side (pderiv 1 P)))
 refine⟨hM.initial,2*d, -3*t,u₁, -ε (side (side (side P))),
   -4*h*m^3*d,6*h*m^3*t, -2*m*d*ds-3*m*t*pss+2*h*m^2*ps,
   2*m*d*pss₁-ps*pss, ?_,?_,?_,?_,?_⟩
 · exact mul_ne_zero (by
    have hh:((2:ℕ):k)≠0:=fun hx=>(by decide:¬2130706433∣2)
     ((CharP.cast_eq_zero_iff k 2130706433 2).mp hx)
    simpa using hh) hd
 · refine mul_ne_zero (neg_ne_zero.mpr ?_) ht
   have hk:((3:ℕ):k)≠0:=fun hx=>(by decide:¬2130706433∣3)
    ((CharP.cast_eq_zero_iff k 2130706433 3).mp hx)
   simpa using hk
 · refine mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ?_) hh)
    (pow_ne_zero _ hm)) hd
   have hk:((4:ℕ):k)≠0:=fun hx=>(by decide:¬2130706433∣4)
    ((CharP.cast_eq_zero_iff k 2130706433 4).mp hx)
   simpa using hk
 · refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ hh) (pow_ne_zero _ hm)) ht
   have hk:((6:ℕ):k)≠0:=fun hx=>(by decide:¬2130706433∣6)
    ((CharP.cast_eq_zero_iff k 2130706433 6).mp hx)
   simpa using hk
 · intro a b
   exact congrArg₂ (· * ·) ((hM.top a b).trans (sub_eq_add_neg ..)) (hM.row a b)

end
end Aster71.Plane.QuadTaylor.Rank
end
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

noncomputable section
namespace Aster71.Plane.QuadTaylor.Ray
open MvPolynomial Rank
local notation "Pc" => Polynomial.C
local notation "Px" => Polynomial.X
variable{k:Type} [Field k]
def chart(β y v z:k):Form k →+* Polynomial (Polynomial k):=
 eval₂Hom (Polynomial.C.comp Pc) ![Pc (Pc β)+Px,Pc (Pc y),Pc (Pc v),Pc (Pc z)+Px*Pc Px]

def chartJet(P Q:Form k):Form k:=
 Q^2*side P+P*Q*pderiv 2 P-P*Q*side Q





structure ChartValues(P Q:Form k) (ε:Form k →+* k) (l a p q b b':k):Prop where
 p₀:ε P=0
 q₀:ε Q=0
 p₁:ε (side P)=0
 q₁:ε (side Q)=0
 qy:ε (pderiv 1 Q)=0
 qz:ε (pderiv 3 Q)=0
 pv:ε (pderiv 2 P)=0
 pv₁:ε (pderiv 2 (side P))=0
 py:ε (pderiv 1 P)+l*ε (pderiv 3 P)=0
 pyv:ε (pderiv 1 (pderiv 2 P))+l*ε (pderiv 3 (pderiv 2 P))=0
 qyz:ε (pderiv 1 (pderiv 3 Q))+l*ε (pderiv 3 (pderiv 3 Q))=0
 qxy:ε (pderiv 0 (pderiv 1 Q))+l*ε (pderiv 0 (pderiv 3 Q))=0
 pz:ε (pderiv 3 P)=a*b
 pvz:ε (pderiv 3 (pderiv 2 P))=a*b'
 qzz:ε (pderiv 3 (pderiv 3 Q))=2*a
 qxz:ε (pderiv 0 (pderiv 3 Q))=a*p
 qxx:ε (pderiv 0 (pderiv 0 Q))=2*a*q



end Aster71.Plane.QuadTaylor.Ray
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Quad
open Polynomial
variable{Φ:Type} [Field Φ]
variable{U V P Q R f:Polynomial Φ}{F:Subfield Φ}
variable{δ:Derivation ℤ Φ Φ}
set_option maxHeartbeats 2400000
def wr(p q r:Polynomial Φ):Polynomial Φ:=
 r*(derivative p*derivative (derivative q)-derivative q*derivative (derivative p)) -
 q*(derivative p*derivative (derivative r)-derivative r*derivative (derivative p)) +
 p*(derivative q*derivative (derivative r)-derivative r*derivative (derivative q))

private theorem wr_expand(A B C₀:Polynomial Φ)
  (a b c d e u g i j:Φ):
  wr (C a*A+C b*B+C c*C₀) (C d*A+C e*B+C u*C₀) (C g*A+C i*B+C j*C₀) =
   C (a*(e*j-u*i)-d*(b*j-c*i)+g*(b*u-c*e))*wr A B C₀:=by
 simp only[wr,derivative_add,derivative_C_mul,map_mul,map_sub,map_add]
 ring

private theorem det_zero{A B C₀:Polynomial Φ}{a b c d e u g i j:Φ}
  (hc:∀t,A.coeff t∈F)(ha:A≠0)
  (hm:f.Monic)(ht:¬ ∀t,IsAlgebraic F (f.coeff t))
  (hp:f∣C a*A+C b*B+C c*C₀)
  (hq:f∣C d*A+C e*B+C u*C₀)
  (hr:f∣C g*A+C i*B+C j*C₀):
  a*(e*j-u*i)-d*(b*j-c*i)+g*(b*u-c*e)=0:=by
 by_contra h
 let m:=a*(e*j-u*i)-d*(b*j-c*i)+g*(b*u-c*e)
 have he:f∣C m*A:=by
  have hh:=dvd_add (dvd_sub (dvd_mul_of_dvd_right hp (C (e*j-u*i)))
   (dvd_mul_of_dvd_right hq (C (b*j-c*i)))) (dvd_mul_of_dvd_right hr (C (b*u-c*e)))
  convert hh using 1
  simp only[m,map_mul,map_sub,map_add]
  ring
 have hA:f∣A:=by
  have hh:=dvd_mul_of_dvd_right he (C m⁻¹)
  rwa[←mul_assoc,←map_mul,inv_mul_cancel₀ h,map_one,one_mul] at hh
 exact ht (coeff_algebraic ha hA hm hc)

theorem flat_rows(hU:QuietRow F δ U)(hV:QuietRow F δ V)(hm:f.Monic)
  (ht:¬ ∀t,IsAlgebraic F (f.coeff t))
  (hP:Pencil U V P)(hQ:Pencil U V Q)(hR:Pencil U V R)
  (hp:f∣P)(hq:f∣Q)(hr:f∣R):wr P Q R=0:=by
 obtain⟨a,b,c,rfl⟩:=hP
 obtain⟨d,e,u,rfl⟩:=hQ
 obtain⟨g,i,j,rfl⟩:=hR
 simp only[mul_assoc (C b),mul_assoc (C e),mul_assoc (C i)] at hp hq hr ⊢
 rw[wr_expand]
 by_cases h:U=0
 · simp[h,wr]
 have he:=det_zero (A:=U^2) (fun t=>by rw[sq];exact(hU.mul hU t).1)
  (pow_ne_zero 2 h) hm ht hp hq hr
 rw[he,map_zero,zero_mul]

end Aster71.Plane.Quad
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Rank
section
open MvPolynomial Aster71.Plane.Quad
variable{k Φ:Type} [Field k][Field Φ]
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
def det3(P Q R:Six k):Six k:=
 R*rowMinor P Q-Q*rowMinor P R+P*rowMinor Q R

def fstDet(P Q:Form k):Six k:=
 det3 (baseRow P Q) (D (baseRow P Q)) (axes Q)

def sndDet(P Q:Form k):Six k:=
 det3 (baseRow P Q) (D (baseRow P Q)) (D (D (baseRow P Q)))

theorem D_add(A B:Six k):D (A+B)=D A+D B:=by
 simp only[D,map_add]
 ring

theorem D_sub(A B:Six k):D (A-B)=D A-D B:=by
 simp only[D,map_sub]
 ring

theorem D_mul(A B:Six k):D (A*B)=A*D B+B*D A:=by
 simp only[D,pderiv_mul]
 ring

theorem wr_linear(P Q R S:Polynomial Φ)(a:Φ):
  wr P Q (R+Polynomial.C a*S)=wr P Q R+Polynomial.C a*wr P Q S:=by
 simp only[wr,Polynomial.derivative_add,Polynomial.derivative_C_mul]
 ring

theorem wr_read{ψ:Six k →+* Polynomial Φ}
  (hψ:∀T,ψ (pderiv 3 T)=Polynomial.derivative (ψ T))
  (P Q R:Six k):ψ (det3 P Q R)=wr (ψ P) (ψ Q) (ψ R):=by
 simp only[wr,det3,rowMinor,map_sub,map_add,map_mul,hψ]

theorem psi_partial{ψ:Six k →+* Polynomial Φ}
  (hc:∀a,Polynomial.derivative (ψ (C a))=0)
  (hx:∀i,ψ (pderiv 3 (X i))=Polynomial.derivative (ψ (X i)))(T:Six k):
  ψ (pderiv 3 T)=Polynomial.derivative (ψ T):=by
 induction T using MvPolynomial.induction_on with
 | C a=>rw[pderiv_C,map_zero,hc]
 | add A B ha hb=>rw[map_add,map_add,map_add,Polynomial.derivative_add,ha,hb]
 | mul_X A i ha=>simp only[pderiv_mul,map_mul,map_add,ha,hx,Polynomial.derivative_mul]

theorem psi_der{ψ:Six k →+* Polynomial Φ}
  (T:Derivation ℤ (Polynomial Φ) (Polynomial Φ))
  (s:Φ)(hc:∀a,T (ψ (C a))=0)
  (hx:∀i,T (ψ (X i))=ψ (D (X i))+Polynomial.C s*ψ (pderiv 5 (X i)))(P:Six k):
  T (ψ P)=ψ (D P)+Polynomial.C s*ψ (pderiv 5 P):=by
 induction P using MvPolynomial.induction_on with
 | C c=>simp[hc,D,pderiv_C]
 | add P Q hp hq=>rw[D_add,map_add,map_add,map_add,map_add,map_add,hp,hq];ring
 | mul_X P i h=>
  rw[D_mul,pderiv_mul,map_mul,T.leibniz,smul_eq_mul,smul_eq_mul,h,hx]
  simp only[map_mul,map_add]
  ring


theorem axes_extra(P:Form k):
  pderiv 4 (axes P)=0∧pderiv 5 (axes P)=0:=by
 induction P using MvPolynomial.induction_on with
 | C c=>simp[axes]
 | add p q hp hq=>
  simp only[axes,map_add] at *
  simp[hp,hq]
 | mul_X p i hp=>
  unfold axes at *
  rw[map_mul,rename_X]
  fin_cases i<;>simp[pderiv_mul,hp,pderiv_X,Pi.single_apply]

theorem dr5(P:Six k):pderiv 5 (D P)=D (pderiv 5 P)+pderiv 4 P:=by
 simp only[D,map_add,pderiv_mul]
 rw[pderiv_comm 5 0 P,pderiv_comm 5 1 P,pderiv_comm 5 2 P,pderiv_comm 5 4 P]
 simp[pderiv_X,Pi.single_apply]
<;>ring


theorem base5(P Q:Form k):pderiv 5 (baseRow P Q)=0:=by
 simp[baseRow,pderiv_mul,(axes_extra P).2,(axes_extra Q).2,pderiv_X,Pi.single_apply]

theorem base4(P Q:Form k):pderiv 4 (baseRow P Q)=axes Q:=by
 simp[baseRow,pderiv_mul,(axes_extra P).1,(axes_extra Q).1,pderiv_X,Pi.single_apply]

theorem D_zero:D (0:Six k)=0:=by simp[D]

theorem redirect{ψ:Six k →+* Polynomial Φ}
  (T:Derivation ℤ (Polynomial Φ) (Polynomial Φ))(s:Φ)
  (hψ:∀R,ψ (pderiv 3 R)=Polynomial.derivative (ψ R))
  (hδ:∀R,T (ψ R)=ψ (D R)+Polynomial.C s*ψ (pderiv 5 R))
  (P Q:Form k)
  (h:wr (ψ (baseRow P Q)) (T (ψ (baseRow P Q))) (T (T (ψ (baseRow P Q))))=0):
  ψ (sndDet P Q)+Polynomial.C s*ψ (fstDet P Q)=0:=by
 have h₁:T (ψ (baseRow P Q))=ψ (D (baseRow P Q)):=by
  rw[hδ,base5,map_zero,mul_zero,add_zero]
 rw[h₁,hδ,dr5,base5,D_zero,zero_add,base4,wr_linear] at h
 rw[sndDet,fstDet,wr_read hψ,wr_read hψ]
 exact h

end
section
open MvPolynomial
variable{k:Type} [Field k]
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 6400
def freeze(a b:k):Six k →+* Form k:=
 eval₂Hom C ![X 0,X 1,X 2,X 3,C a,C b]

theorem freeze_part(a b:k)(j:Fin 4)(F:Six k):
  freeze a b (pderiv j.castSucc.castSucc F)=pderiv j (freeze a b F):=by
 induction F using MvPolynomial.induction_on with
 | C c=>simp[freeze]
 | add F G hF hG=>simp only[map_add,hF,hG]
 | mul_X F i hF=>
  have hx:freeze a b (pderiv j.castSucc.castSucc (X i))=pderiv j (freeze a b (X i)):=by
   rw[freeze,eval₂Hom_X']
   fin_cases j<;>fin_cases i<;>simp[pderiv_X,Pi.single_apply]
  simp only[pderiv_mul,map_add,map_mul,hF,hx]

theorem freeze_axes(a b:k)(P:Form k):freeze a b (axes P)=P:=by
 unfold axes
 induction P using MvPolynomial.induction_on with
 | C c=>simp[freeze]
 | add p q hp hq=>simp only[map_add,hp,hq]
 | mul_X p i h=>
  rw[map_mul,map_mul,h,rename_X,freeze,eval₂Hom_X']
  fin_cases i<;>rfl

theorem see_eq(β y v z a b:k)(F:Six k):
  see β y v z a b F=eval ![β,y,v,z] (freeze a b F):=by
 suffices see β y v z a b=(eval ![β,y,v,z]).comp (freeze a b) from DFunLike.congr_fun this F
 ext i
 · simp[see,freeze]
 · fin_cases i<;>simp[see,freeze]

theorem freeze_D(a b:k)(F:Six k):
  freeze a b (D F)=drift a (freeze a b F)+C b*freeze a b (pderiv 4 F):=by
 unfold D drift
 simp only[map_add,map_mul]
 rw[←freeze_part a b 0,←freeze_part a b 1,←freeze_part a b 2]
 congr 1
 · simp[freeze]
 · simp[freeze]

theorem freeze_Q(a b:k)(Q:Form k):
  freeze a b (D (axes Q))=drift a Q:=by
 rw[freeze_D,freeze_axes,(axes_extra Q).1,map_zero,mul_zero,add_zero]

theorem dr4(F:Six k):pderiv 4 (D F)=D (pderiv 4 F)+pderiv 2 F:=by
 simp only[D,map_add,pderiv_mul]
 rw[pderiv_comm 4 0 F,pderiv_comm 4 1 F,pderiv_comm 4 2 F]
 simp[pderiv_X,Pi.single_apply]
<;>ring

theorem freeze_row(P Q:Form k)(a b:k):freeze a b (baseRow P Q)=basic P Q a:=by
 rw[baseRow,map_sub,map_mul,freeze_axes,freeze_axes]
 simp[basic,freeze]

theorem freeze_step(P Q:Form k)(a b:k):
  freeze a b (D (baseRow P Q))=step P Q a b:=by
 rw[freeze_D,base4,freeze_axes,freeze_row,step]

theorem freeze_quad(P Q:Form k)(a b:k)(h:degreeOf 2 Q=0):
  freeze a b (D (D (baseRow P Q)))=quad P Q a b:=by
 have h₀:pderiv 2 Q=0:=
  pderiv_eq_zero_of_notMem_vars (fun hm=>mem_vars_iff_degreeOf_ne_zero.mp hm h)
 rw[freeze_D,dr4,base4,map_add,freeze_Q,freeze_step]
 rw[show(2:Fin 6)=(2:Fin 4).castSucc.castSucc from rfl,freeze_part,freeze_row]
 simp only[step,drift,basic,quad,map_add,map_sub,pderiv_mul,h₀,pderiv_C]
 ring

theorem freeze_cube(P Q:Form k)(a b:k)(h:degreeOf 2 Q=0):
  freeze a b (D (D (D (baseRow P Q))))=cube P Q a b:=by
 have h₀:pderiv 2 Q=0:=
  pderiv_eq_zero_of_notMem_vars (fun hm=>mem_vars_iff_degreeOf_ne_zero.mp hm h)
 rw[freeze_D,dr4,freeze_quad _ _ _ _ h,map_add,freeze_D,dr4,base4,map_add,freeze_Q]
 have ha (F:Six k):freeze a b (pderiv 2 F)=pderiv 2 (freeze a b F):=freeze_part a b 2 F
 rw[ha,freeze_row,ha,freeze_step,map_add,dr4,(axes_extra Q).1,D_zero,
   zero_add,map_add,ha,freeze_axes,h₀,pderiv_comm 4 2,base4,ha,freeze_axes,h₀]
 simp only[cube,step,basic,pderiv_mul,pderiv_C,map_add,map_zero,map_neg,map_sub,h₀,zero_mul,
  mul_zero,add_zero,zero_add,zero_sub,sub_eq_add_neg]
<;>ring

theorem ScalarGood.good{P Q:Form k}(h:degreeOf 2 Q=0)
  {β y v z:k}(hg:ScalarGood P Q β y v z):
  Good P Q β y v z:=by
 simp only[Good,see_eq,freeze_row,freeze_step,freeze_quad _ _ _ _ h,freeze_axes,freeze_Q,
  rowMinor,map_sub,map_mul,freeze_cube _ _ _ _ h]
 have hs (a b:k) (G:Six k):freeze a b (pderiv 3 G)=pderiv 3 (freeze a b G):=
  freeze_part _ _ 3 _
 simpa only[ScalarGood,hs,freeze_row,freeze_step] using hg

theorem ScalarRegular.regular{P Q:Form k}(h:degreeOf 2 Q=0)
  {β:k}(hg:ScalarRegular P Q β):Regular P Q β:=by
 intro A ha
 obtain⟨y,v,z,hn,hg⟩:=hg A ha
 exact⟨y,v,z,hn,hg.good h⟩
end
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400
theorem part_low(P:Six k)(i j:Fin 6):
  degreeOf i (pderiv j P)≤degreeOf i P-(if i=j then 1 else 0):=by
 rw[degreeOf_eq_sup]
 refine Finset.sup_le fun t ht=> ?_
 have ht':t+Finsupp.single j 1∈P.support:=by
  rw[mem_support_iff,coeff_pderiv] at ht
  exact mem_support_iff.mpr (left_ne_zero_of_mul ht)
 have h:=le_degreeOf_of_mem_support i ht'
 rw[Finsupp.add_apply,Finsupp.single_apply] at h
 split_ifs at h ⊢<;>omega

theorem part_le(P:Six k)(i j:Fin 6):
  degreeOf i (pderiv j P)≤degreeOf i P:=
 (part_low P i j).trans (Nat.sub_le ..)

theorem leaf_zero{i:Fin 6}{P:Six k}(h:degreeOf i P≤0):pderiv i P=0:=
 pderiv_eq_zero_of_notMem_vars (fun hi=>mem_vars_iff_degreeOf_ne_zero.mp hi
  (Nat.eq_zero_of_le_zero h))

theorem grade_axes(P:Form k):degreeOf 5 (axes P)≤0∧degreeOf 4 (axes P)≤0:=by
 unfold axes
 induction P using MvPolynomial.induction_on with
 | C c=>simp
 | add P Q hp hq=>
  rw[map_add]
  exact⟨(degreeOf_add_le ..).trans (max_le hp.1 hq.1),
   (degreeOf_add_le ..).trans (max_le hp.2 hq.2)⟩
 | mul_X P i hp=>
  rw[map_mul,rename_X]
  constructor<;>refine(degreeOf_mul_le ..).trans ?_
  · fin_cases i<;>simp[degreeOf_X]<;>exact Nat.eq_zero_of_le_zero hp.1
  · fin_cases i<;>simp[degreeOf_X]<;>exact Nat.eq_zero_of_le_zero hp.2

theorem grade_row(P Q:Form k):degreeOf 5 (baseRow P Q)≤0:=by
 apply(degreeOf_sub_le ..).trans
 apply max_le _ (grade_axes P).1
 apply(degreeOf_mul_le ..).trans
 simpa[degreeOf_X] using (grade_axes Q).1

theorem grade_D(F:Six k){n:ℕ}(h:degreeOf 5 F≤n)
  (hp:degreeOf 5 (pderiv 4 F)+1≤n):degreeOf 5 (D F)≤n:=by
 have hx (i j:Fin 6) (hi:i≠5):degreeOf 5 (X i*pderiv j F)≤n:=by
  apply(degreeOf_mul_le ..).trans
  rw[degreeOf_X_of_ne hi.symm,zero_add]
  exact(part_le ..).trans h
 unfold D
 refine(degreeOf_add_le ..).trans (max_le
  ((degreeOf_add_le ..).trans (max_le
   ((degreeOf_add_le ..).trans (max_le ((part_le ..).trans h) (hx _ _ (by decide))))
    (hx _ _ (by decide)))) ?_)
 exact(degreeOf_mul_le ..).trans (by rw[degreeOf_X_self,add_comm];exact hp)

theorem grade_pair(P Q:Form k):
  degreeOf 5 (D (baseRow P Q))≤1∧degreeOf 5 (D (D (baseRow P Q)))≤1:=by
 have h₀:=grade_row P Q
 have h₁:=grade_D (baseRow P Q) (n:=1) (by omega)
  (by rw[base4];exact Nat.add_le_add_right (grade_axes Q).1 1)
 refine⟨h₁,grade_D _ h₁ ?_⟩
 rw[dr4,base4]
 have ha:degreeOf 5 (D (axes Q))≤0:=by
  unfold D
  rw[(axes_extra Q).1,mul_zero,add_zero]
  refine(degreeOf_add_le ..).trans (max_le
   ((degreeOf_add_le ..).trans (max_le ((part_le ..).trans (grade_axes Q).1) ?_)) ?_)
  all_goals
   refine(degreeOf_mul_le ..).trans ?_
   rw[degreeOf_X_of_ne (by decide),zero_add]
   exact(part_le ..).trans (grade_axes Q).1
 exact Nat.add_le_add_right ((degreeOf_add_le ..).trans
  (max_le ha ((part_le ..).trans h₀))) 1


theorem grade_minor(F G:Six k):
  degreeOf 5 (rowMinor F G)≤degreeOf 5 F+degreeOf 5 G:=by
 unfold rowMinor
 refine(degreeOf_sub_le ..).trans (max_le
  ((degreeOf_mul_le ..).trans (Nat.add_le_add (part_le ..) ((part_le ..).trans (part_le ..)))) ?_)
 rw[add_comm]
 exact(degreeOf_mul_le ..).trans (Nat.add_le_add (part_le ..) ((part_le ..).trans (part_le ..)))

theorem grade_det(F G H:Six k):
  degreeOf 5 (det3 F G H)≤degreeOf 5 F+degreeOf 5 G+degreeOf 5 H:=by
 unfold det3
 refine(degreeOf_add_le ..).trans (max_le
  ((degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_)
   ((degreeOf_mul_le ..).trans ?_))) ((degreeOf_mul_le ..).trans ?_))
 all_goals
  refine(Nat.add_le_add_left (grade_minor ..) _).trans ?_
  omega

theorem grade_second(P Q:Form k):degreeOf 5 (sndDet P Q)≤2:=by
 obtain⟨h,h'⟩:=grade_pair P Q
 exact(grade_det ..).trans (Nat.add_le_add (Nat.add_le_add (grade_row P Q) h) h')

theorem grade_first(P Q:Form k):degreeOf 5 (fstDet P Q)≤0:=by
 let F:=baseRow P Q
 let G:=pderiv 0 F+X 2*pderiv 1 F+X 4*pderiv 2 F
 have hF:=grade_row P Q
 have hG:degreeOf 5 G≤0:=by
  refine(degreeOf_add_le ..).trans (max_le
   ((degreeOf_add_le ..).trans (max_le ((part_le ..).trans hF) ?_)) ?_)
  all_goals
   refine(degreeOf_mul_le ..).trans ?_
   rw[degreeOf_X_of_ne (by decide),zero_add]
   exact(part_le ..).trans hF
 have eq:D F=G+X 5*axes Q:=by unfold D G F;rw[base4]
 have hdet:fstDet P Q=det3 F G (axes Q):=by
  change det3 F (D F) (axes Q)=_
  rw[eq]
  simp only[det3,rowMinor,pderiv_mul,map_add,pderiv_X_of_ne (show(5:Fin 6)≠3 by decide),
   zero_mul,zero_add]
  ring
 rw[hdet]
 exact(grade_det ..).trans (Nat.add_le_add (Nat.add_le_add hF hG) (grade_axes Q).1)

end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
theorem triple_zero(P:Six k)(h:degreeOf 5 P≤2):
  pderiv 5 (pderiv 5 (pderiv 5 P))=0:=by
 apply leaf_zero
 have h₁:=part_low P 5 5
 have h₂:=part_low (pderiv 5 P) 5 5
 have h₃:=part_low (pderiv 5 (pderiv 5 P)) 5 5
 simp only[if_true] at h₁ h₂ h₃
 omega

theorem drop_last[CharP k 2130706433](P:Six k)(h:degreeOf 5 P≤3)
  (hz:pderiv 5 (pderiv 5 (pderiv 5 P))=0):degreeOf 5 P≤2:=by
 rw[degreeOf_eq_sup]
 refine Finset.sup_le fun t ht=> ?_
 by_contra! hu
 have he:=(le_degreeOf_of_mem_support 5 ht).trans h
 have ht₃:t 5=3:=by omega
 let a:=Finsupp.single (5:Fin 6) (1:ℕ)
 let x:=t-Finsupp.single (5:Fin 6) 3
 have h₀:x 5=0:=by simp[x,Finsupp.tsub_apply,ht₃]
 have h₁:a 5=1:=Finsupp.single_eq_same
 have h₂:x+a+a+a=t:=by
  rw[add_assoc,add_assoc,←add_assoc a]
  have ha:a+a+a=Finsupp.single 5 3:=by
   rw[show a=Finsupp.single 5 1 from rfl,←Finsupp.single_add,←Finsupp.single_add]
  rw[ha]
  exact tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr ht₃.ge)
 have hf:=congrArg (fun S:Six k=>S.coeff x) hz
 rw[coeff_pderiv,coeff_pderiv,coeff_pderiv,show(0:Six k).coeff x=0 from by simp] at hf
 have hne (j:ℕ) (hj:j≤2):(j:k)+1≠0:=by
  rw[←Nat.cast_add_one,ne_eq,CharP.cast_eq_zero_iff k 2130706433]
  exact fun hh=>(show j+1<2130706433 by omega).not_ge (Nat.le_of_dvd (by omega) hh)
 rw[show Finsupp.single (5:Fin 6) 1=a from rfl,h₂] at hf
 exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mem_support_iff.mp ht)
  (hne _ (by simp only[Finsupp.add_apply,h₀,h₁];decide)))
  (hne _ (by simp only[Finsupp.add_apply,h₀,h₁];decide)))
  (hne _ (by omega)) hf

def cancel(H B:Six k):=pderiv 5 H*B-H*pderiv 5 B

theorem cancel_deg[CharP k 2130706433](H B:Six k)(hh:degreeOf 5 H≤2)
  (hb:degreeOf 5 B≤2):degreeOf 5 (cancel H B)≤2:=by
 apply drop_last
 · have hh':=part_low H 5 5
   have hb':=part_low B 5 5
   simp only[if_true] at hh' hb'
   exact(degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans (by omega))
    ((degreeOf_mul_le ..).trans (by omega)))
 simp only[cancel,pderiv_mul,map_sub,map_add,triple_zero _ hh,triple_zero _ hb,map_zero]
 ring

def defect(P Q:Form k)(H:Six k):=
 cancel H (sndDet P Q)-fstDet P Q*D H

theorem defect_degree[CharP k 2130706433](P Q:Form k)(H:Six k)
  (hh:degreeOf 5 H≤2)(ht:degreeOf 5 (pderiv 4 H)≤1):
  degreeOf 5 (defect P Q H)≤2:=
 (degreeOf_sub_le ..).trans (max_le (cancel_deg _ _ hh (grade_second P Q))
  ((degreeOf_mul_le ..).trans (Nat.add_le_add (grade_first P Q) (grade_D H hh (by omega)))))

end
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400
section
abbrev Surface2(k:Type) [Field k]:=MvPolynomial (Fin 2) k

def plane(β y v z:k):Six k →+* Surface2 k:=
 eval₂Hom C ![C β,C y,C v,C z,X 0,X 1]

def pin(z:k):Six k →+* Six k:=
 eval₂Hom C ![X 0,X 1,X 2,C z,X 4,X 5]

theorem plane_see(β y v z a b:k)(P:Six k):
  eval ![a,b] (plane β y v z P)=see β y v z a b P:=by
 induction P using MvPolynomial.induction_on with
 | C c=>simp[plane,see]
 | add P Q hp hq=>rw[map_add,map_add,map_add,hp,hq]
 | mul_X P i h=>
  rw[map_mul,map_mul,map_mul,h]
  fin_cases i<;>simp[plane,see]

theorem plane_pin(β y v z:k)(P:Six k):
  plane β y v z (pin z P)=plane β y v z P:=by
 induction P using MvPolynomial.induction_on with
 | C c=>simp[pin]
 | add P Q hp hq=>rw[map_add,map_add,map_add,hp,hq]
 | mul_X P i h=>
  rw[map_mul,map_mul,map_mul,h]
  fin_cases i<;>simp[plane,pin]

theorem pin_D(z:k)(P:Six k):D (pin z P)=pin z (D P):=by
 induction P using MvPolynomial.induction_on with
 | C c=>simp[pin,D]
 | add P Q hp hq=>rw[map_add,D_add,D_add,map_add,hp,hq]
 | mul_X P i h=>
  rw[map_mul,D_mul,D_mul,map_add,map_mul,map_mul,h]
  fin_cases i<;>simp[pin,D,pderiv_X,Pi.single_apply]

theorem plane4(β y v z:k)(P:Six k):
  plane β y v z (pderiv 4 P)=pderiv 0 (plane β y v z P):=by
 induction P using MvPolynomial.induction_on with
 | C c=>simp[plane]
 | add P Q hp hq=>rw[map_add,map_add,map_add,map_add,hp,hq]
 | mul_X P i h=>
  simp only[pderiv_mul,map_add,map_mul,h]
  fin_cases i<;>simp[plane,pderiv_X,Pi.single_apply]

theorem plane5(β y v z:k)(P:Six k):
  plane β y v z (pderiv 5 P)=pderiv 1 (plane β y v z P):=by
 induction P using MvPolynomial.induction_on with
 | C c=>simp[plane]
 | add P Q hp hq=>rw[map_add,map_add,map_add,map_add,hp,hq]
 | mul_X P i h=>
  simp only[pderiv_mul,map_add,map_mul,h]
  fin_cases i<;>simp[plane,pderiv_X,Pi.single_apply]


theorem grade_image{n m:ℕ}(j:Fin n)(i:Fin m)
  (φ:MvPolynomial (Fin n) k →+* MvPolynomial (Fin m) k)
  (hc:∀t,degreeOf i (φ (C t))≤0)
  (hx:∀a,degreeOf i (φ (X a))≤ if j=a then 1 else 0)
  (P:MvPolynomial (Fin n) k):degreeOf i (φ P)≤degreeOf j P:=by
 conv_lhs=>rw[P.as_sum,map_sum]
 refine(degreeOf_sum_le ..).trans (Finset.sup_le fun t ht=> ?_)
 rw[monomial_eq,Finsupp.prod,map_mul,map_prod]
 refine(degreeOf_mul_le ..).trans ?_
 rw[Nat.eq_zero_of_le_zero (hc _),zero_add]
 refine(degreeOf_prod_le ..).trans ?_
 refine(Finset.sum_le_sum (g:=fun a=>if j=a then t a else 0) ?_).trans ?_
 · intro a ha
   rw[map_pow]
   apply(degreeOf_pow_le ..).trans
   have h:=hx a
   split_ifs at h ⊢
   · simpa using Nat.mul_le_mul_left (t a) h
   · simp[Nat.eq_zero_of_le_zero h]
 rw[Finset.sum_ite_eq]
 split
 · exact le_degreeOf_of_mem_support _ ht
 · exact Nat.zero_le _

theorem grade_pin(z:k)(P:Six k):degreeOf 5 (pin z P)≤degreeOf 5 P:=
 grade_image _ _ _ (fun t=>by simp[pin]) (fun i=>by
  fin_cases i<;>simp[pin,degreeOf_X]) P

theorem grade_plane(β y v z:k)(P:Six k):
  degreeOf 1 (plane β y v z P)≤degreeOf 5 P:=
 grade_image _ _ _ (fun t=>by simp[plane]) (fun i=>by
  fin_cases i<;>simp[plane,degreeOf_X]) P

theorem surface_ext[Infinite k](F G:Surface2 k)
  (h:∀a b,eval ![a,b] F=eval ![a,b] G):F=G:=by
 apply MvPolynomial.funext
 intro x
 have he: ![x 0,x 1]=x:=by funext i;fin_cases i<;>rfl
 simpa only[he] using h (x 0) (x 1)

end
section
theorem unbalanced{F G H M N U L:Surface2 k}(hn:F≠0)(hp:U≠0)
  (hf:degreeOf 0 F≤3)(hg:degreeOf 0 G≤2)(hh:degreeOf 0 H≤0)
  (hm:degreeOf 0 M=4)(hm':degreeOf 0 N≤2)(hu:degreeOf 0 U≤0)
  (h₀:G*M=F*(N+L))(h₁:H*M=F*U+G*L)(h₂:H*N=G*U+H*L):False:=by
 have ht:H≠0:=by
  intro hz
  rw[hz,zero_mul,zero_mul,add_zero] at h₂
  have hz':=(mul_eq_zero.mp h₂.symm).resolve_right hp
  rw[hz,hz',zero_mul,zero_mul,add_zero] at h₁
  exact mul_ne_zero hn hp h₁.symm
 have hl:degreeOf 0 L≤2:=by
  by_cases hL:L=0
  · simp[hL]
  have he:degreeOf 0 (H*L)≤2:=by
   rw[eq_sub_of_add_eq' h₂.symm]
   exact(degreeOf_sub_le ..).trans (max_le
    ((degreeOf_mul_le ..).trans (by omega)) ((degreeOf_mul_le ..).trans (by omega)))
  rw[degreeOf_mul_eq ht hL] at he
  omega
 have hz:M≠0:=fun e=>by simp[e] at hm
 have hg':degreeOf 0 G≤1:=by
  by_cases hG:G=0
  · simp[hG]
  have he:degreeOf 0 (G*M)≤5:=by
   rw[h₀]
   refine(degreeOf_mul_le ..).trans ?_
   have hw:degreeOf 0 (N+L)≤2:=(degreeOf_add_le ..).trans (max_le hm' hl)
   omega
  rw[degreeOf_mul_eq hG hz] at he
  omega
 have he:degreeOf 0 (H*M)≤3:=by
  rw[h₁]
  exact(degreeOf_add_le ..).trans (max_le
   ((degreeOf_mul_le ..).trans (by omega)) ((degreeOf_mul_le ..).trans (by omega)))
 rw[degreeOf_mul_eq ht hz] at he
 omega

def hook(a b c d:k):Surface2 k:=
 C a*X 1+C b*X 0^2+C c*X 0+C d

theorem hook_degree{a b c d:k}(hb:b≠0):
  degreeOf 0 (hook a b c d)=2:=by
 have h₁:degreeOf 0 (C a*X 1:Surface2 k)≤0:=
  (degreeOf_mul_le ..).trans (by simp[degreeOf_X])
 have h₂:degreeOf 0 (C b*X 0^2:Surface2 k)=2:=by
  rw[degreeOf_mul_eq (C_ne_zero.mpr hb) (pow_ne_zero 2 (X_ne_zero _))]
  simp
 have h₃:degreeOf 0 (C c*X 0:Surface2 k)≤1:=
  (degreeOf_mul_le ..).trans (by simp)
 have h₄:degreeOf 0 (C b*X 0^2+C a*X 1:Surface2 k)=2:=by
  rw[degreeOf_add_eq_of_degreeOf_lt (by omega),h₂]
 have h₅:degreeOf 0 (C b*X 0^2+C a*X 1+C c*X 0:Surface2 k)=2:=by
  rw[degreeOf_add_eq_of_degreeOf_lt (by omega),h₄]
 rw[hook,add_comm (C a*X 1),degreeOf_add_eq_of_degreeOf_lt (by simp[h₅]),h₅]

theorem hook_d(a b c d:k):pderiv 1 (hook a b c d)=C a:=by
 simp[hook,pderiv_mul,pderiv_X,Pi.single_apply,pow_two]


theorem cannot_balance[CharP k 2130706433]{F L:Surface2 k}
  (hn:F≠0)(h₀:degreeOf 0 F≤3)(h₁:degreeOf 0 (pderiv 1 F)≤2)
  (h₂:degreeOf 0 (pderiv 1 (pderiv 1 F))≤0)
  (h₃:pderiv 1 (pderiv 1 (pderiv 1 F))=0)(hl:pderiv 1 L=0)
  {a b c d e f g h:k}(ha:a≠0)(hb:b≠0)(he:e≠0)(hf:f≠0)
  (hw:pderiv 1 F*(hook a b c d*hook e f g h)
     - F*pderiv 1 (hook a b c d*hook e f g h)=F*L):False:=by
 let M:=hook a b c d*hook e f g h
 have hd:degreeOf 0 M=4:=by
  have hu:=hook_degree (a:=a) (c:=c) (d:=d) hb
  have hv:=hook_degree (a:=e) (c:=g) (d:=h) hf
  rw[show M= _*_ from rfl,degreeOf_mul_eq (fun hh=>by simp[hh] at hu)
   (fun hh=>by simp[hh] at hv),hu,hv]
 have hd':degreeOf 0 (pderiv 1 M)≤2:=by
  simp only[M,pderiv_mul,hook_d]
  exact(degreeOf_add_le ..).trans (max_le
   ((degreeOf_mul_le ..).trans (by simp[hook_degree hb,hook_degree hf]))
   ((degreeOf_mul_le ..).trans (by simp[hook_degree hb,hook_degree hf])))
 have hu:pderiv 1 (pderiv 1 M)=C (2*a*e):=by
  simp only[M,pderiv_mul,hook_d,map_add,pderiv_C,map_ofNat,map_mul]
  ring
 have ht:(2:k)≠0:=by
  change ((2:ℕ):k)≠0
  rw[ne_eq,CharP.cast_eq_zero_iff k 2130706433]
  decide
 have hh:pderiv 1 (pderiv 1 F)*M=F*pderiv 1 (pderiv 1 M)+pderiv 1 F*L:=by
  change pderiv 1 F*M-F*pderiv 1 M=F*L at hw
  have hv:=congrArg (pderiv 1) hw
  simp only[map_sub,pderiv_mul,hl] at hv
  linear_combination hv
 refine unbalanced (G:=pderiv 1 F) (H:=pderiv 1 (pderiv 1 F)) (M:=M)
  (N:=pderiv 1 M) (U:=pderiv 1 (pderiv 1 M)) (L:=L) hn
  (by rw[hu];exact C_ne_zero.mpr (mul_ne_zero (mul_ne_zero ht ha) he))
  h₀ h₁ h₂ hd hd' (by rw[hu,degreeOf_C]) ?_ hh ?_
 · change pderiv 1 F*M-F*pderiv 1 M=F*L at hw
   linear_combination hw
 · have hv:=congrArg (pderiv 1) hh
   simp only[map_add,pderiv_mul,hl,h₃,hu,pderiv_C] at hv
   rw[hu]
   linear_combination hv

end
end
end
end Aster71.Plane.QuadTaylor.Rank
end
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400
noncomputable section
namespace Aster71.Plane.QuadTaylor.Rank
open MvPolynomial
variable{k:Type} [Field k]
variable{β y v z:k}{P Q:Form k}{H:Six k}
theorem Good.reduced[Infinite k](h:Good P Q β y v z):
  let ε:=plane β y v z
  ε (fstDet P Q)=0∧ε (D (fstDet P Q))=0∧ε (sndDet P Q)=0 ∧
  ∃u u₂ u₁ u₀ w w₂ w₁ w₀:k,u≠0∧u₂≠0∧w≠0∧w₂≠0 ∧
   ε (D (sndDet P Q))=hook u u₂ u₁ u₀*hook w w₂ w₁ w₀:=by
 obtain⟨hs,u,u₂,u₁,u₀,w,w₂,w₁,w₀,hu,hu',hw,hw',he⟩:=h
 refine⟨?_,?_,?_,u,u₂,u₁,u₀,w,w₂,w₁,w₀,hu,hu',hw,hw',?_⟩
 all_goals
  apply surface_ext
  intro a b
  rw[plane_see]
  obtain⟨h₀,h₁,h₂,h₃,h₄⟩:=hs a b
  simp only[fstDet,sndDet,det3,D_add,D_sub,D_mul,map_add,map_sub,map_mul,h₀,h₁,h₂,h₃,h₄,
   map_zero,mul_zero,zero_mul,add_zero,sub_zero]
 rw[zero_add,mul_comm]
 simpa only[hook,map_mul,map_add,map_pow,eval_X,eval_C,Matrix.cons_val_zero,
  Matrix.cons_val_one] using he a b

theorem pin_quotient[CharP k 2130706433](hh:degreeOf 5 H=2)
  (ht:degreeOf 5 (pderiv 4 H)≤1)(h:H∣pin z (defect P Q H)):
  ∃K,pin z (defect P Q H)=H*K∧pderiv 5 K=0:=by
 obtain⟨K,hK⟩:=h
 refine⟨K,hK,?_⟩
 have hn:H≠0:=fun he=>by simp[he] at hh
 by_cases hk:K=0
 · rw[hk,map_zero]
 have hg:=(grade_pin z _).trans (defect_degree P Q H hh.le ht)
 rw[hK,degreeOf_mul_eq hn hk,hh] at hg
 exact leaf_zero (by omega)


theorem Good.reject[Infinite k][CharP k 2130706433](h:Good P Q β y v z)
  (hh:degreeOf 5 H=2)(ht:degreeOf 5 (pderiv 4 H)≤1)
  (hdiv:H∣pin z (defect P Q H))
  (hn:plane β y v z H≠0)
  (h₀:degreeOf 0 (plane β y v z H)≤3)
  (h₁:degreeOf 0 (pderiv 1 (plane β y v z H))≤2)
  (h₂:degreeOf 0 (pderiv 1 (pderiv 1 (plane β y v z H)))≤0):False:=by
 obtain⟨ha,hd,hb,a,b,c,d,e,f,g,i,hu,hv,hw,hx,hm⟩:=h.reduced
 obtain⟨K,hK,hk⟩:=pin_quotient hh ht hdiv
 have h₃:pderiv 1 (pderiv 1 (pderiv 1 (plane β y v z H)))=0:=by
  rw[←plane5,←plane5,←plane5,triple_zero _ hh.le,map_zero]
 have hk':plane β y v z K=0:=by
  have hs:=congrArg (plane β y v z) hK
  rw[plane_pin,defect,cancel] at hs
  simp only[map_sub,map_mul,ha,hb,plane5,map_zero,mul_zero,zero_mul,sub_zero] at hs
  exact(mul_eq_zero.mp hs.symm).resolve_left hn
 have hl:pderiv 1 (plane β y v z (D K))=0:=by
  rw[←plane5,dr5,hk,D_zero,zero_add,plane4,hk',map_zero]
 refine cannot_balance (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) (f:=f) (g:=g) (h:=i)
  hn h₀ h₁ h₂ h₃ hl hu hv hw hx ?_
 have ht':D (pderiv 5 (sndDet P Q)) =
   pderiv 5 (D (sndDet P Q))-pderiv 4 (sndDet P Q):=by
  rw[dr5,add_sub_cancel_right]
 have hs:=congrArg (plane β y v z) (congrArg D hK)
 rw[pin_D,plane_pin,defect,cancel] at hs
 simp only[D_sub,D_mul,ht',map_sub,map_mul,map_add,plane4,plane5,
  ha,hd,hb,hm,hk',zero_mul,mul_zero,map_zero,add_zero,zero_add,sub_zero] at hs
 simpa only[mul_comm,mul_left_comm,mul_assoc,pderiv_mul,map_sub] using hs

end Aster71.Plane.QuadTaylor.Rank
end
end
section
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
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Quad
set_option backward.isDefEq.respectTransparency false
section
open Polynomial Submodule Module
variable{Φ:Type} [Field Φ]{U V P Q R S T:Polynomial Φ}
set_option maxHeartbeats 360000
set_option maxRecDepth 6500
def layers(U V:Polynomial Φ)(n:ℕ):Submodule Φ (Polynomial Φ):=
 span Φ (Set.range (fun i:Fin (n+1)=>U^(n-i.val)*V^i.val))

theorem in_layers(n i:ℕ)(hi:i≤n):
  U^(n-i)*V^i∈layers U V n:=subset_span ⟨⟨i,by omega⟩,rfl⟩

theorem Pencil.layer(hp:Pencil U V P):P∈layers U V 2:=by
 obtain⟨a,b,c,rfl⟩:=hp
 have h0:U^2∈layers U V 2:=by
  simpa using in_layers (U:=U) (V:=V) 2 0 (by decide)
 have h1:U*V∈layers U V 2:=by
  simpa using in_layers (U:=U) (V:=V) 2 1 (by decide)
 have h2:V^2∈layers U V 2:=by
  simpa using in_layers (U:=U) (V:=V) 2 2 (by decide)
 rw[mul_assoc (C b),C_mul',C_mul',C_mul']
 exact add_mem (add_mem (smul_mem _ _ h0) (smul_mem _ _ h1)) (smul_mem _ _ h2)

theorem mul_layers{m n:ℕ}(hp:P∈layers U V m)(hq:Q∈layers U V n):
  P*Q∈layers U V (m+n):=by
 unfold layers at hp hq
 refine span_induction₂ (p:=fun x y _ _=>x*y∈layers U V (m+n))
  ?_ (by simp) (by simp) ?_ ?_ ?_ ?_ hp hq
 · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
   rw[mul_mul_mul_comm,←pow_add,←pow_add,show m-i.val+(n-j.val)=m+n-(i.val+j.val) by omega]
   exact in_layers _ _ (by omega)
 · intros x y z _ _ _ hx hy
   rw[add_mul]
   exact add_mem hx hy
 · intros x y z _ _ _ hy hz
   rw[mul_add]
   exact add_mem hy hz
 · intros a x y _ _ h
   rw[smul_mul_assoc]
   exact smul_mem _ _ h
 · intros a x y _ _ h
   rw[mul_smul_comm]
   exact smul_mem _ _ h

theorem layers_le{n:ℕ}{u:Fin (n+1)→ Polynomial Φ}
  (hu:LinearIndependent Φ u)(hx:∀i,u i∈layers U V n):
  layers U V n≤ span Φ (Set.range u):=by
 have h:span Φ (Set.range u)≤layers U V n:=by
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact hx i
 unfold layers at *
 letI:=FiniteDimensional.span_of_finite Φ (Set.finite_range (fun i:Fin (n+1)=>U^(n-i.val)*V^i.val))
 exact(eq_of_le_of_finrank_le h ((finrank_range_le_card _).trans_eq
  (linearIndependent_iff_card_eq_finrank_span.mp hu))).ge


def pair₅(P Q R:Polynomial Φ):Fin 5→ Polynomial Φ:=
 ![Q^2,Q*P,P^2,Q*R,P*R]

def pair₇(P Q R:Polynomial Φ):Fin 7→ Polynomial Φ:=
 ![Q^3,Q^2*P,Q*P^2,P^3,Q^2*R,Q*P*R,P^2*R]

theorem span_five(hp:Pencil U V P)(hq:Pencil U V Q)(hr:Pencil U V R)
  (hi:LinearIndependent Φ (pair₅ P Q R)):
  R^2∈span Φ (Set.range (pair₅ P Q R)):=by
 refine layers_le (U:=U) (V:=V) (n:=4) hi ?_ ?_
 · intro i
   fin_cases i
   · change Q^2∈_;rw[sq];exact mul_layers (m:=2) (n:=2) hq.layer hq.layer
   · exact mul_layers (m:=2) (n:=2) hq.layer hp.layer
   · change P^2∈_;rw[sq];exact mul_layers (m:=2) (n:=2) hp.layer hp.layer
   · exact mul_layers (m:=2) (n:=2) hq.layer hr.layer
   · exact mul_layers (m:=2) (n:=2) hp.layer hr.layer
 · rw[sq]
   exact mul_layers (m:=2) (n:=2) hr.layer hr.layer

theorem span_seven(hp:Pencil U V P)(hq:Pencil U V Q)(hr:Pencil U V R)
  (ht:T∈layers U V 6)(hi:LinearIndependent Φ (pair₇ P Q R)):
  T∈span Φ (Set.range (pair₇ P Q R)):=by
 refine layers_le (U:=U) (V:=V) (n:=6) hi ?_ ht
 have h₁:P^2∈layers U V 4:=by rw[sq];exact mul_layers (m:=2) (n:=2) hp.layer hp.layer
 have h₂:Q^2∈layers U V 4:=by rw[sq];exact mul_layers (m:=2) (n:=2) hq.layer hq.layer
 intro i
 fin_cases i
 · change Q^3∈_
   rw[pow_succ]
   exact mul_layers (m:=4) (n:=2) h₂ hq.layer
 · exact mul_layers (m:=4) (n:=2) h₂ hp.layer
 · exact mul_layers (m:=2) (n:=4) hq.layer h₁
 · change P^3∈_
   rw[pow_succ]
   exact mul_layers (m:=4) (n:=2) h₁ hp.layer
 · exact mul_layers (m:=4) (n:=2) h₂ hr.layer
 · exact mul_layers (m:=4) (n:=2) (mul_layers (m:=2) (n:=2) hq.layer hp.layer) hr.layer
 · exact mul_layers (m:=4) (n:=2) h₁ hr.layer

end
section
open MvPolynomial
variable{Φ:Type} [Field Φ]{U V:Polynomial Φ}
open Aster71.Plane.QuadTaylor Rank
variable{k:Type} [Field k]{P Q:Form k}
variable{F:Subfield Φ}{δ:Derivation ℤ Φ Φ}
  {T:Derivation ℤ (Polynomial Φ) (Polynomial Φ)}
local notation "pc" => Polynomial.C
variable{ι:k →+* Φ}{x y v a:Φ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
section
def focus(ι:k →+* Φ)(x y v:Φ):Form k →+* Polynomial Φ:=
 eval₂Hom (Polynomial.C.comp ι) ![pc x,pc y,pc v,Polynomial.X]

theorem focus_coeff
  (hc:∀c,ι c∈F)(hx:x∈F)(hy:y∈F)(hv:v∈F)
  (P:Form k)(n:ℕ):(focus ι x y v P).coeff n∈F:=by
 have hC (a:Φ) (ha:a∈F) (i:ℕ):(pc a).coeff i∈F:=by
  rw[Polynomial.coeff_C]
  split
  · exact ha
  · exact F.zero_mem
 induction P using MvPolynomial.induction_on generalizing n with
 | C a=>
  rw[focus,eval₂Hom_C,RingHom.comp_apply]
  exact hC _ (hc _) _
 | add P Q hp hq=>rw[map_add,Polynomial.coeff_add];exact F.add_mem (hp n) (hq n)
 | mul_X P i hp=>
  rw[map_mul,Polynomial.coeff_mul]
  refine F.sum_mem fun j _=>F.mul_mem (hp _) ?_
  rw[focus,eval₂Hom_X']
  fin_cases i
  · exact hC _ hx _
  · exact hC _ hy _
  · exact hC _ hv _
  · simp[Polynomial.coeff_X,apply_ite]

theorem focus_derivative(hT:∀r,T (pc r)=pc (δ r))(h₀:T Polynomial.X=0)
  (hc:∀c,δ (ι c)=0)(hx:δ x=1)(hy:δ y=v)(hv:δ v=a)
  (P:Form k):T (focus ι x y v P) =
    focus ι x y v (side P)+pc a*focus ι x y v (pderiv 2 P):=by
 induction P using MvPolynomial.induction_on with
 | C c=>simp[focus,hT,hc,side]
 | add P Q hp hq=>
  rw[map_add,map_add,hp,hq,side_add,map_add,map_add,map_add]
  ring
 | mul_X P i hp=>
  have hX (j:Fin 4):T (focus ι x y v (X j)) =
    focus ι x y v (side (X j))+pc a*focus ι x y v (pderiv 2 (X j)):=by
   fin_cases j<;>simp[focus,hT,h₀,hc,hx,hy,hv,side,pderiv_X,Pi.single_apply]
  rw[map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,hp,hX]
  simp only[side,map_add,pderiv_mul,map_mul]
  ring


theorem focus_data
  (hU:QuietRow F δ U)(hV:QuietRow F δ V)
  (hc:∀c,ι c∈F)(hx:x∈F)(hy:y∈F)(hv:v∈F)(ha:a∉F)
  (hT:∀r,T (pc r)=pc (δ r))(h₀:T Polynomial.X=0)
  (hδ:∀R i,(T R).coeff i=δ (R.coeff i))
  (hc₀:∀c,δ (ι c)=0)(hx₀:δ x=1)(hy₀:δ y=v)(hv₀:δ v=a)
  (hp:Pencil U V (focus ι x y v P))(hq:Pencil U V (focus ι x y v Q)):
  Pencil U V (focus ι x y v (pderiv 1 P)) ∧
   focus ι x y v (Ray.chartJet P Q)∈layers U V 6:=by
 have aux (R:Form k) (h:Pencil U V (focus ι x y v R)):
   Pencil U V (focus ι x y v (side R))∧Pencil U V (focus ι x y v (pderiv 2 R)):=by
  have hh:=h.differentiate hU hV (hδ _)
  rw[focus_derivative hT h₀ hc₀ hx₀ hy₀ hv₀] at hh
  exact Pencil.separate hU hV ha (focus_coeff hc hx hy hv _) (focus_coeff hc hx hy hv _) hh
 obtain⟨hp₀,hp₁⟩:=aux _ hp
 obtain⟨hq₀,hq₁⟩:=aux _ hq
 constructor
 · have hh:=(aux _ hp₀).2.sub (aux _ hp₁).1
   rwa[pd2_side,map_add,add_sub_cancel_left] at hh
 · have hm:=mul_layers (m:=2) (n:=2) hp.layer hq.layer
   simp only[Ray.chartJet,map_sub,map_add,map_mul,map_pow,sq]
   refine sub_mem (add_mem ?_ ?_) ?_
   · exact mul_layers (m:=4) (n:=2) (mul_layers (m:=2) (n:=2) hq.layer hq.layer) hp₀.layer
   · exact mul_layers (m:=4) (n:=2) hm hp₁.layer
   · exact mul_layers (m:=4) (n:=2) hm hq₀.layer

variable{E:Type} [Field E][Algebra E Φ]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}
local notation "κ" => RingHom.comp (algebraMap E Φ) (algebraMap (Polynomial k) E)

theorem focus_back(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ)(P:Form k):
  focus (RingHom.comp κ pc) (κ Polynomial.X) (φ (X 0)) (φ (X 1)) P =
   back φ (map (algebraMap (Polynomial k) E) (restore P)):=by
 induction P using MvPolynomial.induction_on with
 | C a=>simp[focus,restore,back_C]
 | add P Q hp hq=>simp only[map_add,hp,hq]
 | mul_X P i hp=>
  rw[map_mul,map_mul,map_mul,map_mul,hp]
  cases i using Fin.cases
  · simp[focus,restore,back_C]
  · rw[show restore (X (Fin.succ _):Form k)=X _ from eval₂Hom_X' ..,map_X,back_X]
    rename_i i
    fin_cases i<;>simp[focus]

end
section
def Ranked(ι:k →+* Φ)(x y v:Φ)(P Q:Form k):Prop:=
 let ε:=focus ι x y v
 let p:=ε P
 let q:=ε Q
 let r:=ε (pderiv 1 P)
 let t:=ε (Ray.chartJet P Q)
 (LinearIndependent Φ (pair₅ p q r)→ r^2∈Submodule.span Φ (Set.range (pair₅ p q r))) ∧
 (LinearIndependent Φ (pair₇ p q r)→t∈Submodule.span Φ (Set.range (pair₇ p q r)))

variable{E:Type} [Field E][Algebra E Φ]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}
local notation "κ" => RingHom.comp (algebraMap E Φ) (algebraMap (Polynomial k) E)

theorem ranked_of_marked
  (hU:QuietRow F δ U)(hV:QuietRow F δ V)
  (hc:∀c:E,algebraMap E Φ c∈F)
  (hy:φ (X 0)∈F)(hv:φ (X 1)∈F)(ha:φ (X 2)∉F)
  (hT:∀r,T (pc r)=pc (δ r))(h₀:T Polynomial.X=0)
  (hδ:∀R i,(T R).coeff i=δ (R.coeff i))
  (hd:∀p:Polynomial k,δ (κ p)=κ p.derivative)
  (hy₀:δ (φ (X 0))=φ (X 1))(hv₀:δ (φ (X 1))=φ (X 2))
  (hp:Marked φ U V P)(hq:Marked φ U V Q):
  Ranked (RingHom.comp κ pc) (κ Polynomial.X) (φ (X 0)) (φ (X 1)) P Q:=by
 have hp':Pencil U V (focus (RingHom.comp κ pc) (κ Polynomial.X) (φ (X 0)) (φ (X 1)) P):=by
  rw[focus_back];exact hp
 have hq':Pencil U V (focus (RingHom.comp κ pc) (κ Polynomial.X) (φ (X 0)) (φ (X 1)) Q):=by
  rw[focus_back];exact hq
 obtain⟨hr,ht⟩:=focus_data hU hV (ι:=RingHom.comp κ pc) (fun c=>hc _)
  (x:=κ Polynomial.X) (hc _) hy hv ha hT h₀ hδ
  (fun c=>by rw[RingHom.comp_apply,hd,Polynomial.derivative_C,map_zero])
  (by rw[hd,Polynomial.derivative_X,map_one]) hy₀ hv₀ hp' hq'
 exact⟨span_five hp' hq' hr,span_seven hp' hq' hr ht⟩
end
end
end Aster71.Plane.Quad
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Ray
open Polynomial Aster71.Plane
variable{k:Type} [Field k]
def Data(P Q:Form k):Prop:=
 ∃(Φ L:Type) (_:Field Φ) (_:Field L) (ι:k →+* L) (x y v:L)
  (ν:L →+* Φ)(V W:Φ)(E B₂:L)(B D:Polynomial L),
  Function.Injective (MvPolynomial.eval₂Hom ι ![x,y,v]:
   MvPolynomial (Fin 3) k →+* L) ∧
  (∀U T:Polynomial L,eval₂ ν V U*W+eval₂ ν V T=0→U=0∧T=0) ∧
  E≠0∧B.natDegree≤2∧D.natDegree≤3∧B.coeff 2=B₂ ∧
  ν E*W^2=eval₂ ν V B*W-eval₂ ν V D ∧
  (∃A C:MvPolynomial (Fin 2) (Polynomial k),
   let M:=MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom ι x) ![y,v]
   A≠0∧MvPolynomial.degreeOf 1 A≤1∧MvPolynomial.degreeOf 1 C=0 ∧
    ∀z:L,E*z=B₂→M A*z=M C) ∧
  Quad.Ranked (ν.comp ι) (ν x) (ν y) (ν v) P Q ∧
  ∃(K:Type) (_:Field K) (ρ:Φ →+* K) (z₀:K),
   let ev:=eval₂ ρ z₀
   let M:=Quad.focus (ν.comp ι) (ν x) (ν y) (ν v)
   ev (M Q)≠0∧ev (M P)=ρ V*ev (M Q) ∧
    ev (M (chartJet P Q))=ρ W*(ev (M Q))^3

end Aster71.Plane.QuadTaylor.Ray
end
noncomputable section
namespace Aster71.Plane.Quad
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Aster71.Plane.QuadTaylor Rank
variable{Φ k E:Type} [Field Φ][Field k][Field E][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}
 {P Q:Form k}{G:B E}{f:Polynomial Φ}
 {F:Subfield Φ}{δ:Derivation ℤ Φ Φ}
 {T:Derivation ℤ (Polynomial Φ) (Polynomial Φ)}
local notation "pc" => Polynomial.C
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => RingHom.comp (algebraMap E Φ) ν
local notation "μ" => focus (RingHom.comp κ pc) (κ Polynomial.X) (φ (X 0)) (φ (X 1))
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
theorem orbit_focus(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ)(P:Form k):
  orbit φ (axes P)=focus (RingHom.comp κ pc) (κ Polynomial.X) (φ (X 0)) (φ (X 1)) P:=by
 induction P using MvPolynomial.induction_on with
 | C a=>simp[orbit,axes,focus]
 | add P Q hp hq=>simp only[axes,map_add] at *;rw[hp,hq]
 | mul_X P i hp=>
  simp only[axes,map_mul] at *
  rw[hp,rename_X]
  fin_cases i<;>simp[orbit,focus]

theorem lower_restore(P:Form k):lower (restore P)=P:=by
 induction P using MvPolynomial.induction_on with
 | C c=>simp[restore,lower_C,insert_C]
 | add P Q hp hq=>rw[map_add,map_add,hp,hq]
 | mul_X P i hp=>
  rw[map_mul,map_mul,hp]
  cases i using Fin.cases
  · simp[restore,lower_C,insert_X]
  · simp[restore,lower_X]

theorem mk_focus_ne(hc:∀c:E,algebraMap E Φ c∈F)
  (hy:φ (X 0)∈F)(hv:φ (X 1)∈F)
  (hinj:Function.Injective (frontMap φ))
  (hm:f.Monic)(ht:¬∀i,IsAlgebraic F (f.coeff i))(hQ:Q≠0):
  AdjoinRoot.mk f (μ Q)≠0:=by
 intro h
 rw[focus_back] at h
 have hz:=back_faithful hc hy hv hinj hm ht h
 have hw:restore Q=0:=by
  apply MvPolynomial.map_injective ν (IsFractionRing.injective ..)
  rw[hz,map_zero]
 exact hQ ((lower_restore Q).symm.trans (by rw[hw,map_zero]))

def Rooted(ι:k →+* Φ)(x y v a b:Φ)(P Q:Form k):Prop:=
 ∃(K:Type) (_:Field K) (ρ:Φ →+* K) (z₀:K),
  let M:=focus ι x y v
  let ev:=Polynomial.eval₂ ρ z₀
  ev (M Q)≠0∧ev (M P)=ρ a*ev (M Q) ∧
  ev (M (Ray.chartJet P Q))=ρ b*(ev (M Q))^3

theorem mk_is_eval(f:Polynomial Φ)[Fact (Irreducible f)]:
  Polynomial.eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f) =
   (AdjoinRoot.mk f:Polynomial Φ→ AdjoinRoot f):=by
 have he:Polynomial.eval₂RingHom (AdjoinRoot.of f) (AdjoinRoot.root f)=AdjoinRoot.mk f:=by
  ext
  · rename_i x
    change Polynomial.eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f) (pc x)=AdjoinRoot.of f x
    rw[Polynomial.eval₂_C]
  · change Polynomial.eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f) Polynomial.X=AdjoinRoot.root f
    rw[Polynomial.eval₂_X]
 exact congrArg DFunLike.coe he

theorem rooted_of_aligned(h:Aligned φ G P Q)
  (hc:∀c:E,algebraMap E Φ c∈F)
  (hy:φ (X 0)∈F)(hv:φ (X 1)∈F)
  (hinj:Function.Injective (frontMap φ))
  (hm:f.Monic)(ht:¬∀i,IsAlgebraic F (f.coeff i))(hi:Irreducible f)
  (hs:f∣G.map (frontMap φ))(hf:T f=0)
  (hT:∀r,T (pc r)=pc (δ r))(h₀:T Polynomial.X=0)
  (hd:∀p:Polynomial k,δ (κ p)=κ p.derivative)
  (hy₀:δ (φ (X 0))=φ (X 1))(hv₀:δ (φ (X 1))=φ (X 2))
  (hw₀:δ (φ (X 2))=φ (X 3))(hQ:Q≠0)(hdeg:Q.degreeOf 2=0):
  Rooted (RingHom.comp κ pc) (κ Polynomial.X) (φ (X 0)) (φ (X 1))
   (φ (X 2)) (φ (X 3)) P Q:=by
 letI:Fact (Irreducible f):=⟨hi⟩
 refine⟨AdjoinRoot f,inferInstance,AdjoinRoot.of f,AdjoinRoot.root f,?_⟩
 dsimp only
 rw[mk_is_eval]
 refine⟨mk_focus_ne hc hy hv hinj hm ht hQ,?_⟩
 have hq:pderiv 2 Q=0:=
  pderiv_eq_zero_of_notMem_vars (fun h'=>mem_vars_iff_degreeOf_ne_zero.mp h' hdeg)
 have hh:f∣μ Q*pc (φ (X 2))-μ P:=by
  obtain⟨a,_,he⟩:=h
  rw[baseRow,map_sub,map_mul,orbit_focus,orbit_focus,
   show orbit φ (X 4:Six k)=pc (φ (X 2)) from by simp[orbit]] at he
  rw[he]
  exact dvd_mul_of_dvd_right hs _
 have hh':f∣T (μ Q*pc (φ (X 2))-μ P):=by
  obtain⟨g,hg⟩:=hh
  rw[hg,Derivation.leibniz,hf,smul_zero,add_zero,smul_eq_mul]
  exact dvd_mul_right ..
 have e₀:=AdjoinRoot.mk_eq_zero.mpr hh
 have e₁:=AdjoinRoot.mk_eq_zero.mpr hh'
 have hd' (R:Form k):=focus_derivative (ι:=RingHom.comp κ pc)
  (x:=κ Polynomial.X) hT h₀
  (fun c=>by rw[RingHom.comp_apply,hd,Polynomial.derivative_C,map_zero])
  (by rw[hd,Polynomial.derivative_X,map_one]) hy₀ hv₀ R
 rw[map_sub,map_mul,sub_eq_zero] at e₀
 rw[map_sub,Derivation.leibniz,hT,hw₀,hd',hd',hq,map_zero,mul_zero,add_zero,
  smul_eq_mul,smul_eq_mul] at e₁
 simp only[map_sub,map_mul,map_add] at e₁
 constructor
 · rw[←e₀,mul_comm];rfl
 · change AdjoinRoot.mk f (μ (Ray.chartJet P Q)) =
    AdjoinRoot.mk f (pc (φ (X 3)))*(AdjoinRoot.mk f (μ Q))^3
   simp only[Ray.chartJet,map_sub,map_mul,map_add,map_pow,←e₀]
   linear_combination -(AdjoinRoot.mk f (μ Q))^2*e₁

end Aster71.Plane.Quad
end
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Aster71.Plane.QuadTaylor.Ray
open MvPolynomial
def chartJetFull{k:Type} [Field k](P Q:Form k):Form k:=
 chartJet P Q-P^2*pderiv 2 Q
end Aster71.Plane.QuadTaylor.Ray

namespace Aster71.Plane.Quad
open MvPolynomial
variable{Φ:Type} [Field Φ]{U V:Polynomial Φ}

open Aster71.Plane.QuadTaylor Rank
variable{k:Type} [Field k]{P Q:Form k}
variable{F:Subfield Φ}{δ:Derivation ℤ Φ Φ}
  {T:Derivation ℤ (Polynomial Φ) (Polynomial Φ)}
local notation "pc" => Polynomial.C
variable{ι:k →+* Φ}{x y v a:Φ}


theorem focus_data_full
  (hU:QuietRow F δ U)(hV:QuietRow F δ V)
  (hc:∀c,ι c∈F)(hx:x∈F)(hy:y∈F)(hv:v∈F)(ha:a∉F)
  (hT:∀r,T (pc r)=pc (δ r))(h₀:T Polynomial.X=0)
  (hδ:∀R i,(T R).coeff i=δ (R.coeff i))
  (hc₀:∀c,δ (ι c)=0)(hx₀:δ x=1)(hy₀:δ y=v)(hv₀:δ v=a)
  (hp:Pencil U V (focus ι x y v P))(hq:Pencil U V (focus ι x y v Q)):
  Pencil U V (focus ι x y v (pderiv 1 P)) ∧
   focus ι x y v (Ray.chartJetFull P Q)∈layers U V 6:=by
 obtain⟨hr,ht⟩:=focus_data hU hV hc hx hy hv ha hT h₀ hδ hc₀ hx₀ hy₀ hv₀ hp hq
 have hq₂:=hq.differentiate hU hV (hδ _)
 rw[focus_derivative hT h₀ hc₀ hx₀ hy₀ hv₀] at hq₂
 have hq':=(Pencil.separate hU hV ha (focus_coeff hc hx hy hv _)
  (focus_coeff hc hx hy hv _) hq₂).2
 refine⟨hr,?_⟩
 rw[Ray.chartJetFull,map_sub,map_mul,map_pow,sq]
 exact sub_mem ht (mul_layers (m:=4) (n:=2) (mul_layers (m:=2) (n:=2) hp.layer hp.layer) hq'.layer)

def RankedFull(ι:k →+* Φ)(x y v:Φ)(P Q:Form k):Prop:=
 let ε:=focus ι x y v
 let p:=ε P
 let q:=ε Q
 let r:=ε (pderiv 1 P)
 let t:=ε (Ray.chartJetFull P Q)
 (LinearIndependent Φ (pair₅ p q r)→ r^2∈Submodule.span Φ (Set.range (pair₅ p q r))) ∧
 (LinearIndependent Φ (pair₇ p q r)→t∈Submodule.span Φ (Set.range (pair₇ p q r)))

variable{E:Type} [Field E][Algebra E Φ]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}
local notation "κ" => RingHom.comp (algebraMap E Φ) (algebraMap (Polynomial k) E)

theorem ranked_full_of_marked
  (hU:QuietRow F δ U)(hV:QuietRow F δ V)
  (hc:∀c:E,algebraMap E Φ c∈F)
  (hy:φ (X 0)∈F)(hv:φ (X 1)∈F)(ha:φ (X 2)∉F)
  (hT:∀r,T (pc r)=pc (δ r))(h₀:T Polynomial.X=0)
  (hδ:∀R i,(T R).coeff i=δ (R.coeff i))
  (hd:∀p:Polynomial k,δ (κ p)=κ p.derivative)
  (hy₀:δ (φ (X 0))=φ (X 1))(hv₀:δ (φ (X 1))=φ (X 2))
  (hp:Marked φ U V P)(hq:Marked φ U V Q):
  RankedFull (RingHom.comp κ pc) (κ Polynomial.X) (φ (X 0)) (φ (X 1)) P Q:=by
 have hp':Pencil U V (focus (RingHom.comp κ pc) (κ Polynomial.X) (φ (X 0)) (φ (X 1)) P):=by
  rw[focus_back];exact hp
 have hq':Pencil U V (focus (RingHom.comp κ pc) (κ Polynomial.X) (φ (X 0)) (φ (X 1)) Q):=by
  rw[focus_back];exact hq
 obtain⟨hr,ht⟩:=focus_data_full hU hV (ι:=RingHom.comp κ pc) (fun c=>hc _)
  (x:=κ Polynomial.X) (hc _) hy hv ha hT h₀ hδ
  (fun c=>by rw[RingHom.comp_apply,hd,Polynomial.derivative_C,map_zero])
  (by rw[hd,Polynomial.derivative_X,map_one]) hy₀ hv₀ hp' hq'
 exact⟨span_five hp' hq' hr,span_seven hp' hq' hr ht⟩
variable{G:B E}{f:Polynomial Φ}
local notation "μ" => focus (RingHom.comp κ pc) (κ Polynomial.X) (φ (X 0)) (φ (X 1))

def RootedFull(ι:k →+* Φ)(x y v a b:Φ)(P Q:Form k):Prop:=
 ∃(K:Type) (_:Field K) (ρ:Φ →+* K) (z₀:K),
  let M:=focus ι x y v
  let ev:=Polynomial.eval₂ ρ z₀
  ev (M Q)≠0∧ev (M P)=ρ a*ev (M Q) ∧
  ev (M (Ray.chartJetFull P Q))=ρ b*(ev (M Q))^3

theorem rooted_full_of_aligned(h:Aligned φ G P Q)
  (hc:∀c:E,algebraMap E Φ c∈F)
  (hy:φ (X 0)∈F)(hv:φ (X 1)∈F)
  (hinj:Function.Injective (frontMap φ))
  (hm:f.Monic)(ht:¬∀i,IsAlgebraic F (f.coeff i))(hi:Irreducible f)
  (hs:f∣G.map (frontMap φ))(hf:T f=0)
  (hT:∀r,T (pc r)=pc (δ r))(h₀:T Polynomial.X=0)
  (hd:∀p:Polynomial k,δ (κ p)=κ p.derivative)
  (hy₀:δ (φ (X 0))=φ (X 1))(hv₀:δ (φ (X 1))=φ (X 2))
  (hw₀:δ (φ (X 2))=φ (X 3))(hQ:Q≠0):
  RootedFull (RingHom.comp κ pc) (κ Polynomial.X) (φ (X 0)) (φ (X 1))
   (φ (X 2)) (φ (X 3)) P Q:=by
 letI:Fact (Irreducible f):=⟨hi⟩
 refine⟨AdjoinRoot f,inferInstance,AdjoinRoot.of f,AdjoinRoot.root f,?_⟩
 dsimp only
 rw[mk_is_eval]
 refine⟨mk_focus_ne hc hy hv hinj hm ht hQ,?_⟩
 have hh:f∣μ Q*pc (φ (X 2))-μ P:=by
  obtain⟨a,_,he⟩:=h
  rw[baseRow,map_sub,map_mul,orbit_focus,orbit_focus,
   show orbit φ (X 4:Six k)=pc (φ (X 2)) from by simp[orbit]] at he
  rw[he]
  exact dvd_mul_of_dvd_right hs _
 have hh':f∣T (μ Q*pc (φ (X 2))-μ P):=by
  obtain⟨g,hg⟩:=hh
  rw[hg,Derivation.leibniz,hf,smul_zero,add_zero,smul_eq_mul]
  exact dvd_mul_right ..
 have e₀:=AdjoinRoot.mk_eq_zero.mpr hh
 have e₁:=AdjoinRoot.mk_eq_zero.mpr hh'
 have hd' (R:Form k):=focus_derivative (ι:=RingHom.comp κ pc)
  (x:=κ Polynomial.X) hT h₀
  (fun c=>by rw[RingHom.comp_apply,hd,Polynomial.derivative_C,map_zero])
  (by rw[hd,Polynomial.derivative_X,map_one]) hy₀ hv₀ R
 rw[map_sub,map_mul,sub_eq_zero] at e₀
 rw[map_sub,Derivation.leibniz,hT,hw₀,hd',hd',
  smul_eq_mul,smul_eq_mul] at e₁
 simp only[map_sub,map_mul,map_add] at e₁
 constructor
 · rw[←e₀,mul_comm];rfl
 · change AdjoinRoot.mk f (μ (Ray.chartJetFull P Q)) =
    AdjoinRoot.mk f (pc (φ (X 3)))*(AdjoinRoot.mk f (μ Q))^3
   simp only[Ray.chartJetFull,Ray.chartJet,map_sub,map_mul,map_add,map_pow,←e₀]
   linear_combination -(AdjoinRoot.mk f (μ Q))^2*e₁

end Aster71.Plane.Quad
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Quad.RayField
open MvPolynomial
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}
set_option maxHeartbeats 700000
def ratio(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ)(x:Φ):Prop:=
 ∃p q:A E,frontMap φ q≠0∧frontMap φ p=x*frontMap φ q

theorem from_image(p:A E):ratio φ (frontMap φ p):=
 ⟨p,1,by simp,by simp⟩

theorem from_axis(i:Fin 3):ratio φ (φ (X i.castSucc)):=by
 simpa[frontMap] using from_image (φ:=φ) (X i)

theorem plus{x y:Φ}(hx:ratio φ x)(hy:ratio φ y):ratio φ (x+y):=by
 obtain⟨p,q,hq,hp⟩:=hx
 obtain⟨u,v,hv,hu⟩:=hy
 refine⟨p*v+q*u,q*v,by rw[map_mul];exact mul_ne_zero hq hv, ?_⟩
 rw[map_add,map_mul,map_mul,map_mul,hp,hu]
 ring

theorem times{x y:Φ}(hx:ratio φ x)(hy:ratio φ y):ratio φ (x*y):=by
 obtain⟨p,q,hq,hp⟩:=hx
 obtain⟨u,v,hv,hu⟩:=hy
 refine⟨p*u,q*v,by rw[map_mul];exact mul_ne_zero hq hv, ?_⟩
 rw[map_mul,map_mul,hp,hu]
 ring

theorem inverse{x:Φ}(hx:ratio φ x):ratio φ x⁻¹:=by
 by_cases h:x=0
 · simpa[h] using hx
 obtain⟨p,q,hq,hp⟩:=hx
 exact⟨q,p,by rw[hp];exact mul_ne_zero h hq,by rw[hp,←mul_assoc,inv_mul_cancel₀ h,one_mul]⟩

theorem extend{s:Set Φ}(hs:∀x∈s,ratio φ x)
  (z:IntermediateField.adjoin E s):ratio φ (z:Φ):=by
 refine IntermediateField.adjoin_induction (F:=E) (motive:=fun x _=>ratio φ x)
  hs ?_ (fun _ _ _ _=>plus) (fun _ _=>inverse) (fun _ _ _ _=>times) z.property
 intro e
 simpa[frontMap] using from_image (φ:=φ) (C e)

variable{L:IntermediateField E Φ}

theorem eval_ratio(he:∀z:L,ratio φ (z:Φ))(f:Polynomial L):
  ratio φ (Polynomial.eval₂ (algebraMap L Φ) (φ (X 2)) f):=by
 change ratio φ (Polynomial.eval₂RingHom (algebraMap L Φ) (φ (X 2)) f)
 induction f using Polynomial.induction_on' with
 | add p q hp hq=>rw[map_add];exact plus hp hq
 | monomial n a=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow]
  change ratio φ (Polynomial.eval₂ _ _ (Polynomial.C _)*Polynomial.eval₂ _ _ Polynomial.X^_)
  rw[Polynomial.eval₂_C,Polynomial.eval₂_X]
  refine times (he _) ?_
  induction n with
  | zero=>simpa using from_image (φ:=φ) 1
  | succ n hn=>rw[pow_succ];exact times hn (from_axis 2)

theorem no_linear(he:∀z:L,ratio φ (z:Φ))
  (ht:Transcendental L (φ (X 2)))
  (hp:∀F,φ F=0→H∣F)(hy:H.degreeOf 3=2)
  (U T:Polynomial L)
  (hc:Polynomial.eval₂ (algebraMap L Φ) (φ (X 2)) U*φ (X 3) +
   Polynomial.eval₂ (algebraMap L Φ) (φ (X 2)) T=0):
  U=0∧T=0:=by
 obtain⟨p,q,hq,hu⟩:=eval_ratio he U
 obtain⟨a,b,hb,ha⟩:=eval_ratio he T
 obtain⟨h₁,h₂⟩:=front_linear_independent φ hp hy (p*b) (a*q) (by
  rw[map_mul,map_mul,hu,ha,finalJet]
  linear_combination frontMap φ b*frontMap φ q*hc)
 have hp₀:p=0:=(mul_eq_zero.mp h₁).resolve_right fun e=>hb (by rw[e,map_zero])
 have ha₀:a=0:=(mul_eq_zero.mp h₂).resolve_right fun e=>hq (by rw[e,map_zero])
 rw[hp₀,map_zero] at hu
 rw[ha₀,map_zero] at ha
 have hC:=transcendental_iff_injective.mp ht
 constructor
 · apply hC
   rw[map_zero,Polynomial.aeval_def]
   exact(mul_eq_zero.mp hu.symm).resolve_right hq
 · apply hC
   rw[map_zero,Polynomial.aeval_def]
   exact(mul_eq_zero.mp ha.symm).resolve_right hb

variable{k:Type} [Field k]
def swap(k:Type)[Field k]:A k →+* MvPolynomial (Fin 3) (Polynomial k):=
 MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
  ![C Polynomial.X,X 0,X 1]

theorem swap_injective(k:Type)[Field k]:Function.Injective (swap k):=by
 let r:MvPolynomial (Fin 3) (Polynomial k) →+* A k:=
  MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom MvPolynomial.C (X 0))
   ![X 1,X 2,0]
 have h:r.comp (swap k)=RingHom.id _:=by
  ext c
  · simp[swap,r]
  · fin_cases c<;>simp[swap,r]
 exact Function.LeftInverse.injective (g:=r) (fun x=>DFunLike.congr_fun h x)

variable(ν:Polynomial k →+* E)(L:IntermediateField E Φ)

def coeffs:k →+* L:=(algebraMap E L).comp (ν.comp Polynomial.C)
def time:L:=algebraMap E L (ν Polynomial.X)
def y₀(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ)(hy:φ (X 0)∈L):L:=⟨_,hy⟩
def v₀(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ)(hv:φ (X 1)∈L):L:=⟨_,hv⟩

theorem evaluation(hy:φ (X 0)∈L)(hv:φ (X 1)∈L)
  (hi:Function.Injective (frontMap φ))(hν:Function.Injective ν):
  Function.Injective (MvPolynomial.eval₂Hom (coeffs ν L)
   ![time ν L,y₀ L φ hy,v₀ L φ hv]:A k →+* L):=by
 let f:=MvPolynomial.eval₂Hom (coeffs ν L) ![time ν L,y₀ L φ hy,v₀ L φ hv]
 have hw:(algebraMap L Φ).comp f =
   (frontMap φ).comp ((MvPolynomial.map ν).comp (swap k)):=by
  ext c
  · simp[f,frontMap,swap,coeffs]
  · fin_cases c<;>simp[f,frontMap,swap,time,y₀,v₀]
 have hinj:=hi.comp ((MvPolynomial.map_injective ν hν).comp (swap_injective k))
 intro a b hab
 exact hinj (by
  change ((frontMap φ).comp ((MvPolynomial.map ν).comp (swap k))) a =
   ((frontMap φ).comp ((MvPolynomial.map ν).comp (swap k))) b
  rw[←hw]
  exact congrArg (algebraMap L Φ) hab)

theorem scalar:
  (algebraMap L Φ).comp (coeffs ν L)=((algebraMap E Φ).comp ν).comp Polynomial.C:=rfl

theorem pullback(hy:φ (X 0)∈L)(hv:φ (X 1)∈L)
  (R:MvPolynomial (Fin 4) (Polynomial k)):
  MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom ((algebraMap L Φ).comp (coeffs ν L))
   (algebraMap L Φ (time ν L)))
   ![algebraMap L Φ (y₀ L φ hy),algebraMap L Φ (v₀ L φ hv),φ (X 2),φ (X 3)] R =
  φ (MvPolynomial.map ν R):=by
 let f:=MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom ((algebraMap L Φ).comp (coeffs ν L))
   (algebraMap L Φ (time ν L)))
   ![algebraMap L Φ (y₀ L φ hy),algebraMap L Φ (v₀ L φ hv),φ (X 2),φ (X 3)]
 have hw:f=φ.toRingHom.comp (MvPolynomial.map ν):=by
  ext c
  · simp[f,coeffs]
  · simp[f,time]
  · fin_cases c<;>simp[f,y₀,v₀]
 exact DFunLike.congr_fun hw R

open Aster71.Plane.QuadTaylor

theorem collect{P Q:Form k}
  {R:MvPolynomial (Fin 4) (Polynomial k)}
  (hν:Function.Injective ν)(hy:φ (X 0)∈L)(hv:φ (X 1)∈L)
  (he:∀z:L,ratio φ (z:Φ))
  (ht:Transcendental L (φ (X 2)))
  (hp:∀F,φ F=0→H∣F)(hh:H.degreeOf 3=2)
  (hwt:weightedTotalDegree Fin.val R≤7)(hR:degreeOf 3 R=2)
  (hker:∀S,φ (MvPolynomial.map ν S)=0↔R∣S)
  (hi:Function.Injective (frontMap φ))
  (hm:Ranked (((algebraMap E Φ).comp ν).comp Polynomial.C)
   (algebraMap E Φ (ν Polynomial.X)) (φ (X 0)) (φ (X 1)) P Q)
  (hr:Rooted (((algebraMap E Φ).comp ν).comp Polynomial.C)
   (algebraMap E Φ (ν Polynomial.X)) (φ (X 0)) (φ (X 1)) (φ (X 2)) (φ (X 3)) P Q):
  Ray.Data P Q:=by
 obtain⟨e,b₂,b,d,he₀,hb,hd,h₂,h₁,h₀⟩:=Ray.coeff_extract
  (coeffs ν L) (time ν L) (y₀ L φ hy) (v₀ L φ hv) (algebraMap L Φ)
  (φ (X 2)) (φ (X 3)) R hwt hR (fun S=>by rw[pullback ν L hy hv];exact hker S)
 exact⟨Φ,L,inferInstance,inferInstance,coeffs ν L,time ν L,y₀ L φ hy,v₀ L φ hv,
  algebraMap L Φ,φ (X 2),φ (X 3),e,b₂,b,d,evaluation ν L hy hv hi hν,
  no_linear he ht hp hh,he₀,hb,hd,h₂,h₁,h₀,hm,hr⟩

open Aster71.Plane.QuadTaylor


end Aster71.Plane.Quad.RayField
end
noncomputable section
namespace Aster71.Plane.QuadTaylor
open MvPolynomial Aster71.Plane.Quad
variable{k E Φ K:Type} [Field k][Field E][Field Φ][Field K]
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
/-- The generic graph satisfies the equation, including its differentiated
coordinate. The four input coordinates are algebraically independent. -/
def FormalFlow(P Q:Form k)(H:MvPolynomial (Fin 4) (Polynomial k)):Prop:=
 ∃(K:Type) (_:Field K) (ι:k →+* K) (x y v s:K),
  let ev:=MvPolynomial.eval₂Hom ι ![x,y,v,s]
  Function.Injective ev∧ev Q≠0 ∧
  MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom ι x)
   ![y,v,ev P/ev Q,ev (Ray.chartJetFull P Q)/(ev Q)^3] H=0

private theorem focus_inj(ι:k →+* E)(x y v:E)
  (hi:Function.Injective (MvPolynomial.eval₂Hom ι ![x,y,v])):
  Function.Injective (focus ι x y v):=by
 let ev:=MvPolynomial.eval₂Hom ι ![x,y,v]
 have hf:focus ι x y v =
   (Polynomial.mapRingHom ev).comp lastEquiv.toRingEquiv.toRingHom:=by
  ext c
  · simp[focus,ev]
  · have hd (j:Fin 3):=lastEquiv_X_lower (E:=k) j
    have h0:lastEquiv (X (0:Fin 4):Form k)=Polynomial.C (X (0:Fin 3)):=hd 0
    have h1:lastEquiv (X (1:Fin 4):Form k)=Polynomial.C (X (1:Fin 3)):=hd 1
    have h2:lastEquiv (X (2:Fin 4):Form k)=Polynomial.C (X (2:Fin 3)):=hd 2
    fin_cases c<;>simp[focus,ev,h0,h1,h2]
 rw[hf]
 exact(Polynomial.map_injective ev hi).comp lastEquiv.injective

private theorem generic_param[Algebra E Φ]{P Q:Form k}
  (ι:k →+* E)(x y v:E)
  (hi:Function.Injective (MvPolynomial.eval₂Hom ι ![x,y,v]))
  (ρ:Φ →+* K)(s:K)(V:Φ)(ht:Transcendental E V)
  (h:let κ:=ρ.comp (algebraMap E Φ)
     let ev:=MvPolynomial.eval₂Hom (κ.comp ι) ![κ x,κ y,κ v,s]
     ρ V=ev P/ev Q):
  let κ:=ρ.comp (algebraMap E Φ)
  Function.Injective (MvPolynomial.eval₂Hom (κ.comp ι) ![κ x,κ y,κ v,s]):=by
 let κ:=ρ.comp (algebraMap E Φ)
 letI:Algebra E K:=κ.toAlgebra
 let ψ:Φ →ₐ[E] K:={ ρ with commutes':=fun _=>rfl }
 let ev:=MvPolynomial.eval₂Hom (κ.comp ι) ![κ x,κ y,κ v,s]
 have he:ev=(Polynomial.eval₂RingHom κ s).comp (focus ι x y v):=by
  ext c
  · simp[ev,focus]
  · fin_cases c<;>simp[ev,focus]
 have hs:Transcendental E s:=by
  intro hbad
  let B:=algebraicClosure E K
  have hv':s∈B:=mem_algebraicClosure_iff.mpr hbad
  have mem (U:Polynomial E):Polynomial.eval₂RingHom κ s U∈B:=by
   induction U using Polynomial.induction_on' with
   | add a b ha hb=>rw[map_add];exact B.add_mem ha hb
   | monomial n a=>
    rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow]
    change Polynomial.eval₂ κ s (Polynomial.C a)*Polynomial.eval₂ κ s Polynomial.X^n∈B
    rw[Polynomial.eval₂_C,Polynomial.eval₂_X]
    exact B.mul_mem (B.algebraMap_mem a) (pow_mem hv' n)
  apply ht
  apply(isAlgebraic_algHom_iff ψ ψ.injective).mp
  apply mem_algebraicClosure_iff.mp
  change ρ V∈B
  change ρ V=ev P/ev Q at h
  rw[h,he]
  exact B.div_mem (mem _) (mem _)
 change Function.Injective ev
 rw[he]
 have ht':Function.Injective (Polynomial.eval₂RingHom κ s):=by
  intro a b hab
  apply transcendental_iff_injective.mp hs
  rw[Polynomial.aeval_def,Polynomial.aeval_def]
  exact hab
 exact ht'.comp (focus_inj ι x y v hi)


variable[Algebra E Φ]{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}
open Aster71.Plane.Quad.RayField

theorem formal_of_rooted(ν:Polynomial k →+* E)(L:IntermediateField E Φ)
  {P Q:Form k}{R:MvPolynomial (Fin 4) (Polynomial k)}
  (hν:Function.Injective ν)(hy:φ (X 0)∈L)(hv:φ (X 1)∈L)
  (ht:Transcendental L (φ (X 2)))
  (hker:∀S,φ (MvPolynomial.map ν S)=0↔R∣S)
  (hi:Function.Injective (frontMap φ))
  (hr:RootedFull (((algebraMap E Φ).comp ν).comp Polynomial.C)
   (algebraMap E Φ (ν Polynomial.X)) (φ (X 0)) (φ (X 1)) (φ (X 2)) (φ (X 3)) P Q):
  FormalFlow P Q R:=by
 obtain⟨K,hK,ρ,s,hQ,hP,hW⟩:=hr
 let κ:=(algebraMap E Φ).comp ν
 let ι:=κ.comp Polynomial.C
 let x:=κ Polynomial.X
 let y:=φ (X 0)
 let v:=φ (X 1)
 let ev:=MvPolynomial.eval₂Hom (ρ.comp ι) ![ρ x,ρ y,ρ v,s]
 have hev:ev=(Polynomial.eval₂RingHom ρ s).comp (focus ι x y v):=by
  ext c
  · simp[ev,focus]
  · fin_cases c<;>simp[ev,focus]
 have hq:ev Q≠0:=by rw[hev];exact hQ
 have hV:ρ (φ (X 2))=ev P/ev Q:=by
  rw[eq_div_iff hq,hev]
  exact Eq.symm hP
 have hw:ρ (φ (X 3))=ev (Ray.chartJetFull P Q)/ev Q^3:=by
  rw[eq_div_iff (pow_ne_zero _ hq),hev]
  exact Eq.symm hW
 refine⟨K,hK,ρ.comp ι,ρ x,ρ y,ρ v,s,?_,hq,?_⟩
 · exact generic_param (P:=P) (Q:=Q) (coeffs ν L) (time ν L)
    (y₀ L φ hy) (v₀ L φ hv) (evaluation ν L hy hv hi hν) ρ s _ ht hV
 · change MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom (ρ.comp ι) (ρ x))
    ![ρ y,ρ v,ev P/ev Q,ev (Ray.chartJetFull P Q)/ev Q^3] R=0
   rw[←hV,←hw]
   have hmap:MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom (ρ.comp ι) (ρ x))
     ![ρ y,ρ v,ρ (φ (X 2)),ρ (φ (X 3))] =
     ρ.comp (φ.toRingHom.comp (MvPolynomial.map ν)):=by
    ext c
    · simp[ι,κ]
    · simp[x,κ]
    · fin_cases c<;>simp[y,v]
   rw[hmap,RingHom.comp_apply,RingHom.comp_apply]
   have hR:=(hker R).mpr dvd_rfl
   exact(congrArg ρ hR).trans (map_zero ρ)


end Aster71.Plane.QuadTaylor
end
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

noncomputable section
namespace Aster71.Plane.QuadTaylor.FormalFlow
open MvPolynomial Aster71.Plane.Quad
variable{k S:Type} [Field k][CommRing S]
variable{P Q:Form k}{H:MvPolynomial (Fin 4) (Polynomial k)}
private def seed:Polynomial k →+* Form k:=
 Polynomial.eval₂RingHom C (X 0)

def part(H:MvPolynomial (Fin 4) (Polynomial k))(i j:ℕ):Form k:=
 ∑d∈H.support,if d 2=i∧d 3=j then
  seed (H.coeff d)*X 1^d 0*X 2^d 1 else 0

def image(ω:Form k →+* S)(V W:S):
  MvPolynomial (Fin 4) (Polynomial k) →+* S:=
 eval₂Hom (Polynomial.eval₂RingHom (ω.comp C) (ω (X 0))) ![ω (X 1),ω (X 2),V,W]

private theorem term_weight(hw:weightedTotalDegree Fin.val H≤7)
  {d:Fin 4 →₀ ℕ}(hd:d∈H.support):d 1+2*d 2+3*d 3≤7:=by
 have h:Finsupp.weight Fin.val d≤7:=
  (Finset.le_sup (f:=Finsupp.weight Fin.val) hd).trans hw
 rw[Finsupp.weight_eq_sum] at h
 simp[Fin.sum_univ_succ,smul_eq_mul] at h
 omega

theorem expand(hw:weightedTotalDegree Fin.val H≤7)(ω:Form k →+* S)(V W:S):
  image ω V W H=ω (part H 0 2)*W^2 +
   (ω (part H 2 1)*V^2+ω (part H 1 1)*V+ω (part H 0 1))*W +
   (ω (part H 3 0)*V^3+ω (part H 2 0)*V^2+ω (part H 1 0)*V+ω (part H 0 0)):=by
 have he:ω.comp seed=Polynomial.eval₂RingHom (ω.comp C) (ω (X 0)):=by
  ext c<;>simp[seed]
 conv_lhs=>rw[H.as_sum,map_sum]
 simp only[part,map_sum,Finset.sum_mul,←Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun d hd=> ?_
 have ht:=term_weight hw hd
 have hc:(d 2=0∧d 3=2)∨(d 2=2∧d 3=1)∨(d 2=1∧d 3=1) ∨
   (d 2=0∧d 3=1)∨(d 2=3∧d 3=0)∨(d 2=2∧d 3=0) ∨
   (d 2=1∧d 3=0)∨(d 2=0∧d 3=0):=by omega
 rw[image,eval₂Hom_monomial,Finsupp.prod_pow,Fin.prod_univ_four,←he,RingHom.comp_apply]
 rcases hc with ⟨h,l⟩|⟨h,l⟩|⟨h,l⟩|⟨h,l⟩|⟨h,l⟩|⟨h,l⟩|⟨h,l⟩|⟨h,l⟩ <;>
  simp[h,l,mul_assoc]

def cleared(P Q:Form k)(H:MvPolynomial (Fin 4) (Polynomial k)):Form k:=
 let J:=Ray.chartJetFull P Q
 part H 0 2*J^2 +
  (part H 2 1*P^2+part H 1 1*P*Q+part H 0 1*Q^2)*Q*J +
  (part H 3 0*P^3+part H 2 0*P^2*Q+part H 1 0*P*Q^2+part H 0 0*Q^3)*Q^3

theorem image_cleared(hw:weightedTotalDegree Fin.val H≤7)(ω:Form k →+* S)
  (V W:S)(hV:ω P=ω Q*V)(hW:ω (Ray.chartJetFull P Q)=ω Q^3*W):
  ω (cleared P Q H)=(ω Q)^6*image ω V W H:=by
 rw[expand hw ω V W]
 simp only[cleared,map_add,map_mul,map_pow,hV,hW]
 ring

theorem cleared_eq_zero(h:FormalFlow P Q H)(hw:weightedTotalDegree Fin.val H≤7):
  cleared P Q H=0:=by
 obtain⟨K,_,ι,x,y,v,s,hi,hq,he⟩:=h
 let ω:=eval₂Hom ι ![x,y,v,s]
 let V:=ω P/ω Q
 let W:=ω (Ray.chartJetFull P Q)/(ω Q)^3
 have hv:ω P=ω Q*V:=(mul_div_cancel₀ (ω P) hq).symm
 have hj:ω (Ray.chartJetFull P Q)=ω Q^3*W:=
  (mul_div_cancel₀ _ (pow_ne_zero 3 hq)).symm
 have hι:ω.comp C=ι:=by ext c;simp[ω]
 have hi':image ω V W H=0:=by
  unfold image
  rw[hι]
  simp only[ω,eval₂Hom_X',Matrix.cons_val_zero,Matrix.cons_val_one,
   Matrix.cons_val_succ]
  exact he
 apply hi
 change ω (cleared P Q H)=ω 0
 rw[image_cleared hw ω V W hv hj,hi',map_zero,mul_zero]

theorem specialize[IsDomain S](h:FormalFlow P Q H)
  (hw:weightedTotalDegree Fin.val H≤7)(ω:Form k →+* S)
  (V W:S)(hQ:ω Q≠0)(hV:ω P=ω Q*V)
  (hW:ω (Ray.chartJetFull P Q)=ω Q^3*W):
  image ω V W H=0:=by
 have h':=image_cleared hw ω V W hV hW
 rw[h.cleared_eq_zero hw,map_zero] at h'
 exact(mul_eq_zero.mp h'.symm).resolve_left (pow_ne_zero _ hQ)

private theorem seed_degree(t:Fin 4)(ht:t≠0)(c:Polynomial k):
  degreeOf t (seed c)≤0:=by
 induction c using Polynomial.induction_on' with
 | add a b ha hb=>
  rw[map_add]
  exact(degreeOf_add_le _ _ _).trans (max_le ha hb)
 | monomial n a=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial]
  have hC:seed (Polynomial.C a)=C a:=by simp[seed]
  have hX:seed (Polynomial.X:Polynomial k)=X 0:=by simp[seed]
  rw[map_mul,map_pow,hC,hX]
  refine(degreeOf_mul_le t (C a) (X 0^n)).trans ((Nat.add_le_add (Nat.le_refl _)
   (degreeOf_pow_le t _ _)).trans ?_)
  simp[degreeOf_X,ht]

private theorem term_degree(t:Fin 4)(ht:t≠0)(ht':t≠1)(c:Polynomial k)
  (a b:ℕ):degreeOf t (seed c*X 1^a*X 2^b)≤ if t=2 then b else 0:=by
 refine(degreeOf_mul_le t _ _).trans ((Nat.add_le_add ((degreeOf_mul_le t _ _).trans
  (Nat.add_le_add (seed_degree t ht c) (degreeOf_pow_le t _ _)))
  (degreeOf_pow_le t _ _)).trans ?_)
 by_cases h:t=2<;>simp[degreeOf_X,ht',h]

theorem part_free(H:MvPolynomial (Fin 4) (Polynomial k))(i j:ℕ):
  degreeOf 3 (part H i j)=0:=by
 apply Nat.eq_zero_of_le_zero
 refine(degreeOf_sum_le _ _ _).trans (Finset.sup_le fun d hd=> ?_)
 split
 · exact(term_degree 3 (by decide) (by decide) _ _ _).trans (by simp)
 · simp

theorem part_degree(hw:weightedTotalDegree Fin.val H≤7){i j:ℕ}
  (hp:part H i j≠0):degreeOf 2 (part H i j)+2*i+3*j≤7:=by
 have hij:2*i+3*j≤7:=by
  by_contra hm
  apply hp
  exact Finset.sum_eq_zero fun d hd=>if_neg (by have:=term_weight hw hd;omega)
 suffices degreeOf 2 (part H i j)≤7-2*i-3*j by omega
 refine(degreeOf_sum_le _ _ _).trans (Finset.sup_le fun d hd=> ?_)
 split
 · refine(term_degree 2 (by decide) (by decide) _ _ _).trans ?_
   simp
   have:=term_weight hw hd
   omega
 · simp

theorem part_pderiv(H:MvPolynomial (Fin 4) (Polynomial k))(i j:ℕ):
  pderiv 3 (part H i j)=0:=
 pderiv_eq_zero_of_notMem_vars fun h=>mem_vars_iff_degreeOf_ne_zero.mp h (part_free H i j)

theorem degree_part_y(hd:H.totalDegree≤18)(i j:ℕ):
  degreeOf 1 (part H i j)≤18:=by
 refine(degreeOf_sum_le _ _ _).trans (Finset.sup_le fun d hm=> ?_)
 split
 · have hy:=(le_degreeOf_of_mem_support 0 hm).trans ((degreeOf_le_totalDegree ..).trans hd)
   refine(degreeOf_mul_le ..).trans ((Nat.add_le_add ((degreeOf_mul_le ..).trans
    (Nat.add_le_add (seed_degree 1 (by decide) _) (degreeOf_pow_le ..)))
    (degreeOf_pow_le ..)).trans ?_)
   simpa[degreeOf_X] using hy
 · simp


theorem scaled(h:FormalFlow P Q H)(hw:weightedTotalDegree Fin.val H≤7)
  (ω:Form k →+* S):
  let p:=ω P
  let q:=ω Q
  let J:=ω (Ray.chartJetFull P Q)
  let M:=ω (pderiv 3 P)*q-p*ω (pderiv 3 Q)
  let Z:=ω (pderiv 3 (Ray.chartJetFull P Q))*q-3*J*ω (pderiv 3 Q)
  let E:=ω (part H 0 2)
  let B₂:=ω (part H 2 1)
  let B₁:=ω (part H 1 1)
  let B₀:=ω (part H 0 1)
  let C₃:=ω (part H 3 0)
  let C₂:=ω (part H 2 0)
  let C₁:=ω (part H 1 0)
  let C₀:=ω (part H 0 0)
  let B:=B₂*p^2+B₁*p*q+B₀*q^2
  let D:=C₃*p^3+C₂*p^2*q+C₁*p*q^2+C₀*q^3
  E*J^2+B*q*J+D*q^3=0 ∧
   ((2*B₂*p+B₁*q)*J*q+(3*C₃*p^2+2*C₂*p*q+C₁*q^2)*q^3)*M +
    (2*E*J+B*q)*Z=0:=by
 have h₀:ω (cleared P Q H)=0:=by rw[h.cleared_eq_zero hw,map_zero]
 have h₁:ω (pderiv 3 (cleared P Q H))=0:=by
  rw[h.cleared_eq_zero hw,map_zero,map_zero]
 simp only[cleared,map_mul,map_pow,map_add] at h₀
 simp only[cleared,pderiv_mul,pderiv_pow,part_pderiv,map_mul,map_add,map_pow,
  map_zero,map_natCast] at h₁
 norm_num at h₁
 refine⟨h₀,?_⟩
 linear_combination ω Q*h₁-6*ω (pderiv 3 Q)*h₀

private def tangent{R:Type} [CommRing R]
  (f:MvPolynomial (Fin 4) R →+* S)(a b:S):
  MvPolynomial (Fin 4) R →+* TrivSqZeroExt S S where
 toFun t:=(f t,f (pderiv 2 t)*a+f (pderiv 3 t)*b)
 map_one':=by apply TrivSqZeroExt.ext<;>simp[pderiv_one]
 map_zero':=by apply TrivSqZeroExt.ext<;>simp
 map_add':=by
  intro x y
  apply TrivSqZeroExt.ext<;>simp<;>ring
 map_mul':=by
  intro x y
  apply TrivSqZeroExt.ext<;>simp[pderiv_mul,smul_eq_mul]<;>ring

private theorem tangent_fst{R:Type} [CommRing R]
  (f:MvPolynomial (Fin 4) R →+* S)(a b:S)(t:MvPolynomial (Fin 4) R):
  (tangent f a b t).fst=f t:=rfl

private theorem tangent_snd{R:Type} [CommRing R]
  (f:MvPolynomial (Fin 4) R →+* S)(a b:S)(t:MvPolynomial (Fin 4) R):
  (tangent f a b t).snd=f (pderiv 2 t)*a+f (pderiv 3 t)*b:=rfl

private theorem image_tangent(ω:Form k →+* S)(V W a b t:S):
  image (tangent ω 0 t) (V,a) (W,b)=tangent (image ω V W) a b:=by
 ext c
 all_goals first
  | (simp[image,tangent_fst,tangent_snd,pderiv_C,Pi.single_apply];done)
  | (fin_cases c<;>simp[image,tangent_fst,tangent_snd,pderiv_C,Pi.single_apply])

theorem slope[IsDomain S](h:FormalFlow P Q H)(hw:weightedTotalDegree Fin.val H≤7)
  (ω:Form k →+* S)(V W:S)(hQ:ω Q≠0)(hV:ω P=ω Q*V)
  (hW:ω (Ray.chartJetFull P Q)=ω Q^3*W):
  image ω V W (pderiv 2 H)*(ω Q)^2*(ω (pderiv 3 P)-V*ω (pderiv 3 Q)) +
  image ω V W (pderiv 3 H)*(ω (pderiv 3 (Ray.chartJetFull P Q)) -
   3*W*(ω Q)^2*ω (pderiv 3 Q))=0:=by
 let a:=(ω Q)^2*(ω (pderiv 3 P)-V*ω (pderiv 3 Q))
 let b:=ω (pderiv 3 (Ray.chartJetFull P Q))-3*W*(ω Q)^2*ω (pderiv 3 Q)
 let φ:=tangent ω 0 ((ω Q)^3)
 let vj:TrivSqZeroExt S S:=(V,a)
 let wj:TrivSqZeroExt S S:=(W,b)
 have hp:φ P=φ Q*vj:=by
  apply TrivSqZeroExt.ext <;>
   simp[φ,vj,wj,tangent_fst,tangent_snd,smul_eq_mul,hV,a]<;>ring
 have hj:φ (Ray.chartJetFull P Q)=φ Q^3*wj:=by
  apply TrivSqZeroExt.ext <;>
   simp[φ,vj,wj,tangent_fst,tangent_snd,smul_eq_mul,hW,b,pow_succ]<;>ring
 have he:=image_cleared hw φ (V,a) (W,b) hp hj
 rw[h.cleared_eq_zero hw,map_zero,image_tangent] at he
 have hs:=congrArg TrivSqZeroExt.snd he
 simp only[TrivSqZeroExt.snd_zero,TrivSqZeroExt.snd_mul,TrivSqZeroExt.fst_pow,
  tangent_fst,tangent_snd,h.specialize hw ω V W hQ hV hW] at hs
 have hk:(ω Q)^6*(image ω V W (pderiv 2 H)*a+image ω V W (pderiv 3 H)*b)=0:=by
  simpa[φ,tangent_fst,smul_eq_mul] using hs.symm
 simpa only[a,b,mul_assoc] using (mul_eq_zero.mp hk).resolve_left (pow_ne_zero _ hQ)


end Aster71.Plane.QuadTaylor.FormalFlow
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1420000
set_option maxRecDepth 9000
noncomputable section
namespace Aster71.Plane.QuadTaylor.FormalFlow
open MvPolynomial
variable{k:Type} [Field k]
private abbrev Frame(k:Type)[Field k]:=MvPolynomial (Fin 4) (Polynomial k)

private def lift0:Form k →+* Frame k:=
 eval₂Hom (C.comp Polynomial.C) ![C Polynomial.X,X 0,X 1,0]

private theorem lift_image:image (lift0 (k:=k)) (X 2) (X 3)=RingHom.id _:=by
 have he:Polynomial.eval₂RingHom ((lift0 (k:=k)).comp C) (lift0 (X 0))=C:=by
  ext a<;>simp[lift0]
 unfold image
 rw[he]
 ext1
 · apply RingHom.ext
   intro p
   simp
 · rename_i i
   fin_cases i<;>simp[lift0]

private theorem lift_degree(A:Form k):degreeOf 3 (lift0 A)=0:=by
 induction A using MvPolynomial.induction_on with
 | C c=>simp[lift0]
 | add p q hp hq=>
  rw[map_add]
  exact Nat.eq_zero_of_le_zero ((degreeOf_add_le ..).trans (by rw[hp,hq];simp))
 | mul_X p i hp=>
  rw[map_mul]
  apply Nat.eq_zero_of_le_zero
  refine(degreeOf_mul_le ..).trans ?_
  rw[hp]
  fin_cases i<;>simp[lift0,degreeOf_X]

private theorem lift_sum(A B:Frame k)
  (hA:degreeOf 3 A=0)(hB:degreeOf 3 B=0):degreeOf 3 (A+B)=0:=
 Nat.eq_zero_of_le_zero ((degreeOf_add_le ..).trans (by rw[hA,hB];simp))

private theorem lift_power(F:Form k)(n:ℕ):
  degreeOf 3 (lift0 F*X 2^n)=0:=by
 apply Nat.eq_zero_of_le_zero
 exact(degreeOf_mul_le ..).trans ((Nat.add_le_add le_rfl (degreeOf_pow_le ..)).trans
  (by simp[lift_degree,degreeOf_X]))

theorem part_ne{H:MvPolynomial (Fin 4) (Polynomial k)}
  (hw:weightedTotalDegree Fin.val H≤7)(hh:degreeOf 3 H=2):
  part H 0 2≠0:=by
 intro hE
 have he:=expand hw lift0 (X 2) (X 3)
 rw[lift_image,RingHom.id_apply,hE,map_zero,zero_mul,zero_add] at he
 have hs (F:Form k):degreeOf 3 (lift0 F*X 2)=0:=by
  simpa using lift_power F 1
 have hu:degreeOf 3 H≤1:=by
  rw[he]
  refine(degreeOf_add_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) ?_)
  · rw[lift_sum _ _ (lift_sum _ _ (lift_power ..) (hs _)) (lift_degree _)]
    simp[degreeOf_X]
  · rw[lift_sum _ _ (lift_sum _ _ (lift_sum _ _ (lift_power ..) (lift_power ..)) (hs _)) (lift_degree _)]
    decide
 omega

end Aster71.Plane.QuadTaylor.FormalFlow
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
noncomputable section
namespace Aster71.Plane.Quad
section
set_option Elab.async false
open MvPolynomial
open scoped Classical
variable{E:Type} [Field E][CharP E 2130706433]
private theorem small_cast_ne_zero{m:ℕ}(hm:0< m)(hn:m<2130706433):(m:E)≠0:=by
 intro h
 exact(Nat.not_le.mpr hn) (Nat.le_of_dvd hm ((CharP.cast_eq_zero_iff E 2130706433 m).mp h))

private theorem extract_power(R:A E)(hR:R≠0)(hr:0<R.degreeOf 1)
  (F:A E)(hF:F≠0):∃n:ℕ, ∃S:A E,F=R^n*S∧ ¬R∣S:=by
 by_cases he:R∣F
 · obtain⟨G,hG⟩:=he
   have hG₀:G≠0:=fun hz=>hF (by simp[hG,hz])
   obtain⟨n,S,hS,hn⟩:=extract_power R hR hr G hG₀
   exact⟨n+1,S,by rw[hG,hS,pow_succ' R n,mul_assoc],hn⟩
 · exact⟨0,F,by simp,he⟩
termination_by F.degreeOf 1
decreasing_by
 rw[hG,degreeOf_mul_eq hR hG₀]
 omega

private theorem derivative_not_dvd(R:A E)(hr:0<R.degreeOf 1)
  (hp:R.degreeOf 1<2130706433):¬R∣pderiv 1 R:=by
 have hR:R≠0:=by rintro rfl;simp at hr
 have hlt:(pderiv 1 R).degreeOf 1<R.degreeOf 1:=(degreeOf_lt_iff hr).2 <| by
  intro m hm
  have hc:=mem_support_iff.mp hm
  rw[coeff_pderiv] at hc
  have hs:m+Finsupp.single 1 1∈R.support:=mem_support_iff.mpr <| fun z=>hc (by simp[z])
  have hd:=monomial_le_degreeOf 1 hs
  simp only[Finsupp.add_apply,Finsupp.single_eq_same] at hd
  omega
 have hD:pderiv 1 R≠0:=by
  obtain⟨m,hm,he⟩:=Finset.exists_mem_eq_sup R.support (support_nonempty.mpr hR) (fun m=>m 1)
  rw[←degreeOf_eq_sup] at he
  let x:Fin 3 →₀ ℕ:=m-Finsupp.single 1 1
  have hx:x+Finsupp.single 1 1=m:=tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
  have hx₁:x 1+1=m 1:=by
   simpa only[Finsupp.add_apply,Finsupp.single_eq_same] using congrArg (fun t:Fin 3 →₀ ℕ=>t 1) hx
  have hn:(m 1:E)≠0:=small_cast_ne_zero (by omega) (by omega)
  intro hz
  have hc:(pderiv 1 R).coeff x≠0:=by
   rw[coeff_pderiv,hx,←Nat.cast_one,←Nat.cast_add,hx₁]
   exact mul_ne_zero (mem_support_iff.mp hm) hn
  exact hc (by simp[hz])
 rintro ⟨S,h⟩
 have hS:S≠0:=fun hz=>hD (by simp[h,hz])
 rw[h,degreeOf_mul_eq hR hS] at hlt
 omega

private theorem exists_vertical_factor(Q:A E)(hQ:0<Q.degreeOf 1):
  ∃R:A E,Prime R∧R∣Q∧0<R.degreeOf 1:=by
 induction Q using WfDvdMonoid.induction_on_irreducible with
 | zero=>simp at hQ
 | unit U hU=>
  obtain⟨a,_,rfl⟩:=isUnit_iff_eq_C_of_isReduced.mp hU
  simp at hQ
 | mul G R hG hR ih=>
  by_cases hd:0<R.degreeOf 1
  · exact⟨R,hR.prime,dvd_mul_right _ _,hd⟩
  rw[degreeOf_mul_eq hR.ne_zero hG] at hQ
  obtain⟨T,hT,hTG,hTd⟩:=ih (by omega)
  exact⟨T,hT,dvd_mul_of_dvd_right hTG _,hTd⟩

private theorem divisor_degree_le{F G:A E}(hG:G≠0)(h:F∣G)(i:Fin 3):
  F.degreeOf i≤G.degreeOf i:=by
 obtain⟨T,rfl⟩:=h
 have hf:F≠0:=fun h=>hG (by simp[h])
 have ht:T≠0:=fun h=>hG (by simp[h])
 rw[degreeOf_mul_eq hf ht]
 omega

theorem vertical_lead{P Q e u v:A E}(D:Derivation ℤ (A E) (A E))
  (hq:Q≠0)(hv:Q.degreeOf 1<2130706433)(hpq:IsRelPrime P Q)
  (he:let J:=Q^2*D P+P*Q*pderiv 1 P-P*Q*D Q-P^2*pderiv 1 Q
   e*J^2+Q*J*u+Q^3*v=0)
  (he0:e≠0)(he1:degreeOf 1 e≤1)(hQpos:0<degreeOf 1 Q)
  {b:A E}(hu:Q∣u-b*P^2)(hbd:degreeOf 1 b=0):
  ∃m:ℕ,0< m∧m≤degreeOf 1 Q∧b=(m:A E)*pderiv 1 e∧b≠0:=by
 obtain⟨R,hr,hd,hy⟩:=exists_vertical_factor Q hQpos
 have hRe:=vertical_factor D hq hv hpq he hr hd hy
 have hp:¬R∣P:=fun h=>hr.not_unit (hpq h hd)
 obtain⟨S₁,hS₁⟩:=hd
 have hS₁₀:S₁≠0:=fun hz=>hq (by simp[hS₁,hz])
 obtain⟨n,S,hS,hSn⟩:=extract_power R hr.ne_zero hy S₁ hS₁₀
 have hQ:Q=R^(n+1)*S:=by rw[hS₁,hS,pow_succ' R n,mul_assoc]
 have hS₀:S≠0:=fun hz=>hq (by simp[hQ,hz])
 have hdeg:Q.degreeOf 1=(n+1)*R.degreeOf 1+S.degreeOf 1:=by
  rw[hQ,degreeOf_mul_eq (pow_ne_zero _ hr.ne_zero) hS₀,degreeOf_pow_eq _ _ _ hr.ne_zero]
 have hRle:R.degreeOf 1≤(n+1)*R.degreeOf 1:=by rw[Nat.add_mul,one_mul];omega
 have hnle:n+1≤(n+1)*R.degreeOf 1:=calc
  n+1=(n+1)*1:=(Nat.mul_one _).symm
  _≤(n+1)*R.degreeOf 1:=Nat.mul_le_mul_left _ hy
 have hm:((n+1:ℕ):E)≠0:=small_cast_ne_zero (by omega) (by omega)
 have hmu:IsUnit ((n+1:ℕ):A E):=by rw[←C_eq_natCast];exact hm.isUnit.map C
 have hdR:¬R∣pderiv 1 R:=derivative_not_dvd R hy (by omega)
 let J:=Q^2*D P+P*Q*pderiv 1 P-P*Q*D Q-P^2*pderiv 1 Q
 change e*J^2+Q*J*u+Q^3*v=0 at he
 let T:=R^(n+1)*S^2*D P+P*S*pderiv 1 P-P*S*D Q-P^2*pderiv 1 S
 let B:=P^2*((n+1:ℕ):A E)*pderiv 1 R*S
 let H:=R*T-B
 have hQ':pderiv 1 Q=((n+1:ℕ):A E)*R^n*pderiv 1 R*S+R^(n+1)*pderiv 1 S:=by
  rw[hQ,pderiv_mul,pderiv_pow,Nat.add_sub_cancel]
 have hJ:J=R^n*H:=by
  dsimp only[J,H,T,B]
  rw[hQ',hQ,pow_succ R n]
  ring
 have hB:¬R∣B:=by
  intro h
  change R∣P^2*((n+1:ℕ):A E)*pderiv 1 R*S at h
  rcases hr.dvd_mul.mp h with h | h
  · rcases hr.dvd_mul.mp h with h | h
    · rcases hr.dvd_mul.mp h with h | h
      · exact hp (hr.dvd_of_dvd_pow h)
      · exact hr.not_unit (isUnit_of_dvd_unit h hmu)
    · exact hdR h
  · exact hSn h
 have hH:¬R∣H:=by
  intro h
  have hg:=dvd_sub (dvd_mul_right R T) h
  change R∣R*T-(R*T-B) at hg
  exact hB (by simpa using hg)

 obtain⟨L,hL⟩:=hRe
 have hL₀:L≠0:=fun hz=>he0 (by simp[hL,hz])
 have hEde:degreeOf 1 (pderiv 1 e)<1:=by
  exact(degreeOf_lt_iff (by decide:0<1)).2 (by
   intro m hm
   have hc:=mem_support_iff.mp hm
   rw[coeff_pderiv] at hc
   have hs:m+Finsupp.single 1 1∈e.support:=mem_support_iff.mpr <| fun z=>hc (by simp[z])
   have hh:=monomial_le_degreeOf 1 hs
   simp only[Finsupp.add_apply,Finsupp.single_eq_same] at hh
   omega)
 have hmain:H*(L*H+S*u)+R^(n+2)*S^3*v=0:=by
  apply mul_left_cancel₀ (pow_ne_zero (2*n+1) hr.ne_zero)
  rw[mul_zero, ←he,hL,hJ,hQ,pow_succ R n,pow_add R n 2,pow_succ R (2*n),
   two_mul,pow_add R n n]
  ring
 have hdiv:R∣L*H+S*u:=by
  have hit:R∣H*(L*H+S*u):=by
   rw[eq_neg_of_add_eq_zero_left hmain]
   exact(dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self R (by omega:n+2≠0)) _) _).neg_right
  exact(hr.dvd_mul.mp hit).resolve_left hH
 obtain⟨U,hU⟩:=dvd_trans (show R∣Q from ⟨S₁,hS₁⟩) hu
 have hcong:R∣S*P^2*(b-((n+1:ℕ):A E)*pderiv 1 e):=by
  obtain⟨a,ha⟩:=hdiv
  refine⟨a-L*T-S*U-S*P^2*((n+1:ℕ):A E)*pderiv 1 L,?_⟩
  rw[hL,pderiv_mul]
  dsimp only[H,B] at ha
  linear_combination ha-S*hU
 have hc:=(hr.dvd_mul.mp hcong).resolve_left
  (fun h=>hp (hr.dvd_of_dvd_pow ((hr.dvd_mul.mp h).resolve_left hSn)))
 have hdeg:degreeOf 1 (b-((n+1:ℕ):A E)*pderiv 1 e)≤0:=by
  apply(degreeOf_sub_le ..).trans
  apply max_le hbd.le
  apply(degreeOf_mul_le ..).trans
  rw[←C_eq_natCast,degreeOf_C,zero_add]
  omega
 have hb:b=((n+1:ℕ):A E)*pderiv 1 e:=by
  by_contra h
  exact(Nat.not_lt_of_ge ((divisor_degree_le (sub_ne_zero.mpr h) hc 1).trans hdeg)) hy
 refine⟨n+1,by omega,by omega,hb,?_⟩
 intro h
 apply hB
 have hh:R∣S*P^2*b:=by rw[h,mul_zero];exact dvd_zero _
 have hB':R∣R*(L*T+S*U)-L*B:=
  (show R*(L*T+S*U)-L*B=L*H+S*u-S*P^2*b by
   dsimp only[H]
   linear_combination -S*hU) ▸ dvd_sub hdiv hh
 have hLB:=dvd_sub (dvd_mul_right R (L*T+S*U)) hB'
 simp only[sub_sub_cancel] at hLB
 exact(hr.dvd_mul.mp hLB).resolve_left (by
  intro hRL
  have hx:=divisor_degree_le hL₀ hRL 1
  have ht:=he1
  rw[hL,degreeOf_mul_eq hr.ne_zero hL₀] at ht
  omega)

end
section
open MvPolynomial
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}
variable{f:Polynomial Φ}{G:B E}
local notation "ι" => algebraMap E Φ
local notation "pc" => Polynomial.C
def mixed223(H:MvPolynomial (Fin 4) E):A E:=
 let p:=(lastEquiv H).coeff 1
 ∑m∈p.support,if m 2=2 then C (p.coeff m)*(X 0)^m 0 else 0

theorem mixed_flat(H:MvPolynomial (Fin 4) E):degreeOf 1 (mixed223 H)=0:=by
 apply Nat.eq_zero_of_le_zero
 unfold mixed223
 refine(degreeOf_sum_le ..).trans (Finset.sup_le fun m hm=> ?_)
 split
 · exact(degreeOf_C_mul_le ..).trans (degreeOf_X_pow_of_ne _ (by decide:(1:Fin 3)≠0)).le
 simp

theorem weight_one{H:MvPolynomial (Fin 4) E}{b:ℕ}(hb:RawBounds b 7 7 H)
  {m:Fin 3 →₀ ℕ}(hm:m∈((lastEquiv H).coeff 1).support):
  m 1+2*m 2≤4:=by
 have hmem:exponent m 1∈H.support:=by
  simpa only[mem_support_iff,coeff_lastEquiv] using hm
 have h:=(hb _ hmem).2.1
 simp only[Finsupp.weight_eq_sum,Fin.sum_univ_succ,Fin.sum_univ_zero,smul_eq_mul] at h
 change exponent m 1 0*0+(exponent m 1 1*1+(exponent m 1 2*2 +
  (exponent m 1 3*3+0)))≤7 at h
 rw[show exponent m 1 (1:Fin 4)=m 1 from exponent_lower m 1 1,
   show exponent m 1 (2:Fin 4)=m 2 from exponent_lower m 1 2,exponent_last] at h
 omega

theorem mixed_congruence(P Q:A E){H:MvPolynomial (Fin 4) E}{b:ℕ}
  (hb:RawBounds b 7 7 H):
  let p:=(lastEquiv H).coeff 1
  Q∣(∑m∈p.support,pushed 2 P Q m (p.coeff m))-mixed223 H*P^2:=by
 dsimp only[mixed223]
 rw[Finset.sum_mul,←Finset.sum_sub_distrib]
 refine Finset.dvd_sum ?_
 intro m hm
 have h:=weight_one hb hm
 split
 next he=>
  simp[pushed,he,show m 1=0 by omega]
 next hne=>
  rw[zero_mul,sub_zero]
  exact dvd_mul_of_dvd_right (dvd_pow_self Q (by omega:2-m 2≠0)) _

private theorem raw_explicit(H:MvPolynomial (Fin 4) E){b:ℕ}(hφ:φ H=0)
  (h₂:H.degreeOf 3=2)(hb:RawBounds b 7 7 H):
  let e:=(lastEquiv H).coeff 2
  let u:=(lastEquiv H).coeff 1
  let v:=(lastEquiv H).coeff 0
  e≠0∧degreeOf 1 e≤1∧degreeOf 2 e=0 ∧
   degreeOf 2 u≤2∧degreeOf 2 v≤3 ∧
   frontMap φ e*φ (X 3)^2+frontMap φ u*φ (X 3)+frontMap φ v=0:=by
 have hd:=(lastEquiv_natDegree H).trans h₂
 have he:(lastEquiv H).coeff 2≠0:=by
  rw[←hd,Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr fun ht=>by simp[ht] at hd
 have hdeg (i:ℕ) (hi:i≤2):
   degreeOf 1 ((lastEquiv H).coeff i)+3*i≤7 ∧
   2*degreeOf 2 ((lastEquiv H).coeff i)+3*i≤7:=by
  by_cases hzero:(lastEquiv H).coeff i=0
  · simp[hzero];omega
  exact(lifted_coeff_bounds hb i hzero).2
 have he':=hdeg 2 (by decide)
 have hu:=hdeg 1 (by decide)
 have hv:=hdeg 0 (by decide)
 refine⟨he,by omega,by omega,by omega,by omega,?_⟩
 rw[←lift_read φ,Polynomial.eval₂_eq_sum_range' _ (n:=3) (by omega)] at hφ
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_one,pow_zero,mul_one,
  finalJet] at hφ
 linear_combination hφ


def VerticalSource(Q e:A E):Prop:=
 e≠0∧degreeOf 1 e≤1∧degreeOf 2 e=0 ∧
  ∀R:A E,Prime R→R∣Q→0<degreeOf 1 R→R∣e

theorem vertical_pair[CharP E 2130706433]
  {F:Subfield Φ}(hbase:∀c:E,ι c∈F)
  (hy:φ (X 0)∈F)(h₁:φ (X 1)∈F)
  (hinj:Function.Injective (frontMap φ))
  (hm:f.Monic)(ht:¬ ∀i,IsAlgebraic F (f.coeff i))
  {H:MvPolynomial (Fin 4) E}{b:ℕ}(hφ:φ H=0)
  (h₂:H.degreeOf 3=2)(hb:RawBounds b 7 7 H)
  (D:Derivation ℤ (A E) (A E))
  (T:Derivation ℤ (Polynomial Φ) (Polynomial Φ))
  (hc:∀a,T (back φ (C a))=back φ (D (C a)))
  (hv:∀i,T (back φ (X i)) =
   back φ (D (X i))+pc (φ (X 2))*back φ (pderiv 1 (X i)))
  (hw:T (pc (φ (X 2)))=pc (φ (X 3)))(hf:T f=0)
  (hd:level (some 2) G=1)(hs:f∣G.map (frontMap φ))
  (hg:Irreducible G)(hp:0<degreeOf 1 (headQ G))
  (h30:degreeOf 1 (headQ G)≤30):
  ∃m:ℕ,0< m∧m≤30 ∧
   mixed223 H=(m:A E)*pderiv 1 ((lastEquiv H).coeff 2)∧mixed223 H≠0 ∧
    VerticalSource (headQ G) ((lastEquiv H).coeff 2):=by
 obtain⟨he,ha,hc',hu,hv',heq⟩:=raw_explicit H hφ h₂ hb
 let e:=(lastEquiv H).coeff 2
 let p:=(lastEquiv H).coeff 1
 let u:= ∑m∈p.support,pushed 2 (headP G) (headQ G) m (p.coeff m)
 have hu':let α:=(AdjoinRoot.mk f).comp (back φ)
       α u=α (headQ G)^2*AdjoinRoot.mk f (pc (frontMap φ p)):=by
  dsimp only[u]
  rw[map_sum]
  conv_rhs=>rw[p.as_sum]
  rw[map_sum,map_sum,map_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun m hm=>
   back_monomial hd hs ((le_degreeOf_of_mem_support 2 hm).trans hu) _
 obtain⟨v,hv''⟩:=back_reduce hd hs hv'
 suffices h:e*tip D (headP G) (headQ G)^2 +
    headQ G*tip D (headP G) (headQ G)*u+(headQ G)^3*v=0 by
  obtain⟨m,hm,hml,hmE,hB⟩:=
   vertical_lead D (headQ_ne hd) (h30.trans_lt (by decide)) (head_coprime hg hd)
    h he ha hp (mixed_congruence (headP G) (headQ G) hb) (mixed_flat H)
  exact⟨m,hm,hml.trans h30,hmE,hB,he,ha,hc',
   fun _=>vertical_factor D (headQ_ne hd) (h30.trans_lt (by decide)) (head_coprime hg hd) h⟩
 let α:=(AdjoinRoot.mk f).comp (back φ)
 let θ:=(AdjoinRoot.mk f).comp (Polynomial.C:Φ →+* Polynomial Φ)
 have ht':=tip_formula D T hc hv hw hf hd hs
 apply back_faithful hbase hy h₁ hinj hm ht
 change α _=0
 have he':α e=θ (frontMap φ e):=by simp only[e,α,θ,RingHom.comp_apply,back_plain hc']
 have htop:=congrArg θ heq
 simp only[map_add,map_mul,map_pow,map_zero] at htop
 dsimp only at hu'
 rw[map_add,map_add,map_mul,map_pow,map_mul,map_mul,map_mul,map_pow,hu',hv'',ht',he']
 change θ _*(α _^3*θ _)^2+α _*(α _^3*θ _)*(α _^2*θ _) +
  α _^3*(α _^3*θ _)=0
 linear_combination (α (headQ G))^6*htop

end
end Aster71.Plane.Quad
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Ray

open MvPolynomial Aster71.Plane
variable{k:Type} [Field k]

def LayerData(P Q R:Form k)(n:ℕ):Prop:=
 ∃(Φ L:Type) (_:Field Φ) (_:Field L) (ι:k →+* L) (x y v:L)
  (ν:L →+* Φ)(V W:Φ)(E B₂:L)(B D:Polynomial L),
  Function.Injective (MvPolynomial.eval₂Hom ι ![x,y,v]:
   MvPolynomial (Fin 3) k →+* L) ∧
  (∀U T:Polynomial L,U.eval₂ ν V*W+T.eval₂ ν V=0→U=0∧T=0) ∧
  E≠0∧B.natDegree≤2∧D.natDegree≤3∧B.coeff 2=B₂ ∧
  ν E*W^2=B.eval₂ ν V*W-D.eval₂ ν V ∧
  (∀ξ z:L,E*ξ=B₂ →
   let ev:=MvPolynomial.eval₂Hom ι ![x,y,v,z]
   ev R*ξ= -(n:L)*ev (pderiv 2 R)) ∧
  Quad.RankedFull (ν.comp ι) (ν x) (ν y) (ν v) P Q ∧
  Quad.RootedFull (ν.comp ι) (ν x) (ν y) (ν v) V W P Q

end Aster71.Plane.QuadTaylor.Ray

namespace Aster71.Plane.Quad.RayField
open MvPolynomial Aster71.Plane.QuadTaylor
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}
variable(L:IntermediateField E Φ)
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

def top(y v:L):A E →+* Polynomial L:=
 eval₂Hom (Polynomial.C.comp (algebraMap E L)) ![pc y,pc v,px]

theorem top_eval(hy:φ (X 0)∈L)(hv:φ (X 1)∈L)(P:A E):
  (top L (y₀ L φ hy) (v₀ L φ hv) P).eval₂ (algebraMap L Φ) (φ (X 2))=frontMap φ P:=by
 have he:(Polynomial.eval₂RingHom (algebraMap L Φ) (φ (X 2))).comp
   (top L (y₀ L φ hy) (v₀ L φ hv))=frontMap φ:=by
  ext i
  · simp[frontMap,top]
  · fin_cases i<;>simp[top,frontMap,y₀,v₀]
 exact DFunLike.congr_fun he P

theorem top_monomial(y v:L)(m:Fin 3 →₀ ℕ)(a:E):
  top L y v (monomial m a) =
   pc (algebraMap E L a*y^(m 0)*v^(m 1))*px^(m 2):=by
 rw[monomial_eq,Finsupp.prod_pow,Fin.prod_univ_three]
 simp[top,map_mul,map_pow,mul_assoc]

theorem top_bound(y v:L)(P:A E):(top L y v P).natDegree≤P.degreeOf 2:=by
 conv_lhs=>rw[P.as_sum,map_sum]
 refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
 intro m hm
 rw[top_monomial]
 exact(Polynomial.natDegree_C_mul_le ..).trans ((Polynomial.natDegree_X_pow _).trans_le (monomial_le_degreeOf _ hm))

theorem top_two(hy:φ (X 0)∈L)(hv:φ (X 1)∈L)
  {b:ℕ}(hb:RawBounds b 7 7 H):
  algebraMap L Φ ((top L (y₀ L φ hy) (v₀ L φ hv) ((lastEquiv H).coeff 1)).coeff 2) =
   frontMap φ (mixed223 H):=by
 unfold mixed223
 conv_lhs=>rw[((lastEquiv H).coeff 1).as_sum,map_sum,Polynomial.finsetSum_coeff,map_sum]
 rw[map_sum]
 refine Finset.sum_congr rfl ?_
 intro m hm
 have h:=weight_one hb hm
 rw[top_monomial,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
 by_cases h₂:m 2=2
 · simp[h₂,show m 1=0 by omega,frontMap,y₀]
 simp[h₂,Ne.symm h₂]

variable{k:Type} [Field k]
variable(ν:Polynomial k →+* E)

theorem recover{R:Form k}(hy:φ (X 0)∈L)(hv:φ (X 1)∈L)
  (hR:degreeOf 3 R=0)(z:L):
  algebraMap L Φ (eval₂Hom (coeffs ν L) ![time ν L,y₀ L φ hy,v₀ L φ hv,z] R) =
  frontMap φ (map ν (restore R)):=by
 let ψ:=eval₂Hom (coeffs ν L) ![time ν L,y₀ L φ hy,v₀ L φ hv,z]
 change ((algebraMap L Φ).comp ψ) R=((frontMap φ).comp ((map ν).comp restore)) R
 apply hom_congr_vars _ _ rfl
 · ext a
   simp[ψ,coeffs,restore,frontMap]
 · intro i hi _
   have h3:(3:Fin 4)∉R.vars:=fun h=>mem_vars_iff_degreeOf_ne_zero.mp h hR
   have h':i≠3:=fun h=>h3 (h ▸ hi)
   cases i using Fin.cases with
   | zero=>simp[ψ,time,restore,frontMap]
   | succ j=>
    simp only[RingHom.comp_apply,ψ,restore,eval₂Hom_X',Fin.cons_succ,map_X,frontMap,
    AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,rename_X]
    fin_cases j<;>first | rfl | exact(h' rfl).elim

private theorem pd_restore(R:Form k):
  pderiv 1 (map ν (restore R))=map ν (restore (pderiv 2 R)):=by
 rw[pderiv_map]
 congr 1
 induction R using MvPolynomial.induction_on with
 | C a=>simp[restore]
 | add F G hF hG=>rw[map_add,map_add,map_add,map_add,hF,hG]
 | mul_X F i hF=>
  rw[map_mul,pderiv_mul,pderiv_mul,map_add,map_mul,map_mul,hF]
  congr 2
  refine Fin.cases ?_ (fun j=> ?_) i
  · simp[restore,pderiv_X]
  rw[restore,eval₂Hom_X',Fin.cons_succ]
  fin_cases j<;>simp[pderiv_X]

private theorem independent_z(R:Form k)(h:degreeOf 3 R=0):
  degreeOf 3 (pderiv 2 R)=0:=by
 apply Nat.le_zero.mp
 rw[←h]
 conv_lhs=>rw[R.as_sum,map_sum]
 refine(degreeOf_sum_le _ _ _).trans (Finset.sup_le fun d hd=> ?_)
 rw[pderiv_monomial]
 by_cases h₁:R.coeff d*(d 2:k)=0
 · simp[h₁]
 · rw[degreeOf_monomial_eq _ _ h₁,Finsupp.tsub_apply]
   exact(Nat.sub_le _ _).trans (monomial_le_degreeOf 3 hd)

private theorem pd_factor{R:Form k}(hν:Function.Injective ν)
  (hr:0<degreeOf 2 R)
  {U:A E}(hu:U≠0)(hd:degreeOf 1 U≤1)(hf:map ν (restore R)∣U):
  (map ν (restore R))*pderiv 1 U=U*map ν (restore (pderiv 2 R)):=by
 obtain⟨a,ha⟩:=hf
 have hF:0<degreeOf 1 (map ν (restore R)):=by
  rw[degreeOf_eq_sup,support_map_of_injective _ hν,←degreeOf_eq_sup]
  have h:=degree_lower (restore R) 1
  rw[lower_restore] at h
  exact hr.trans_le h
 rw[ha] at hu hd
 obtain⟨hu₀,hu₁⟩:=mul_ne_zero_iff.mp hu
 rw[degreeOf_mul_eq hu₀ hu₁] at hd
 have hd':degreeOf 1 a=0:=by omega
 have hz:pderiv 1 a=0:=
  pderiv_eq_zero_of_notMem_vars (fun he=>mem_vars_iff_degreeOf_ne_zero.mp he hd')
 rw[ha,pderiv_mul,hz,pd_restore]
 ring

private theorem raw_coeff(H:MvPolynomial (Fin 4) E){b:ℕ}(hφ:φ H=0)
  (h₂:H.degreeOf 3=2)(hb:RawBounds b 7 7 H):
  let e:=(lastEquiv H).coeff 2
  let u:=(lastEquiv H).coeff 1
  let v:=(lastEquiv H).coeff 0
  e≠0∧degreeOf 1 e≤1∧degreeOf 2 e=0 ∧
   degreeOf 2 u≤2∧degreeOf 2 v≤3 ∧
   frontMap φ e*φ (X 3)^2+frontMap φ u*φ (X 3)+frontMap φ v=0:=by
 have hd:=(lastEquiv_natDegree H).trans h₂
 have he:(lastEquiv H).coeff 2≠0:=by
  rw[←hd,Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr fun ht=>by simp[ht] at hd
 have hdeg (i:ℕ) (hi:i≤2):
   degreeOf 1 ((lastEquiv H).coeff i)+3*i≤7 ∧
   2*degreeOf 2 ((lastEquiv H).coeff i)+3*i≤7:=by
  by_cases hzero:(lastEquiv H).coeff i=0
  · simp[hzero];omega
  exact(lifted_coeff_bounds hb i hzero).2
 have he':=hdeg 2 (by decide)
 have hu:=hdeg 1 (by decide)
 have hv:=hdeg 0 (by decide)
 refine⟨he,by omega,by omega,by omega,by omega,?_⟩
 rw[←lift_read φ,Polynomial.eval₂_eq_sum_range' _ (n:=3) (by omega)] at hφ
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_one,pow_zero,mul_one,
  finalJet] at hφ
 linear_combination hφ


theorem collect_layer{P Q R:Form k}{n b:ℕ}
  (hν:Function.Injective ν)(hy:φ (X 0)∈L)(hv:φ (X 1)∈L)
  (he:∀z:L,ratio φ (z:Φ))
  (ht:Transcendental L (φ (X 2)))
  (hp:∀F,φ F=0→H∣F)(hh:H.degreeOf 3=2)
  (hi:Function.Injective (frontMap φ))
  (hm:RankedFull (((algebraMap E Φ).comp ν).comp Polynomial.C)
   (algebraMap E Φ (ν Polynomial.X)) (φ (X 0)) (φ (X 1)) P Q)
  (hr:RootedFull (((algebraMap E Φ).comp ν).comp Polynomial.C)
   (algebraMap E Φ (ν Polynomial.X)) (φ (X 0)) (φ (X 1)) (φ (X 2)) (φ (X 3)) P Q)
  (hb:RawBounds b 7 7 H)(hφ:φ H=0)
  (hi₀:mixed223 H=(n:A E)*pderiv 1 ((lastEquiv H).coeff 2))
  (hR:degreeOf 3 R=0)(hrv:0<degreeOf 2 R)
  (hdiv:map ν (restore R)∣(lastEquiv H).coeff 2):
  Ray.LayerData P Q R n:=by
 obtain⟨h₂,h₁,h₀,hr₁,hr₀,hrel⟩:=raw_coeff H hφ hh hb
 let M:=top L (y₀ L φ hy) (v₀ L φ hv)
 let U:=(lastEquiv H).coeff 2
 let B:=(lastEquiv H).coeff 1
 let D:=(lastEquiv H).coeff 0
 let e:=(M U).coeff 0
 have em:(algebraMap L Φ) e=frontMap φ U:=by
  have hx:(M U).natDegree=0:=
   Nat.le_zero.mp ((top_bound ..).trans_eq h₀)
  have h:=top_eval L hy hv U
  rw[Polynomial.eq_C_of_natDegree_eq_zero hx,Polynomial.eval₂_C] at h
  exact h
 have he₀:e≠0:=by
  intro h
  apply h₂
  exact hi (em.symm.trans (by rw[h,map_zero,map_zero]))
 refine⟨Φ,L,inferInstance,inferInstance,coeffs ν L,time ν L,y₀ L φ hy,v₀ L φ hv,
  algebraMap L Φ,φ (X 2),φ (X 3),e,-(M B).coeff 2,-M B,M D,evaluation ν L hy hv hi hν,
  no_linear he ht hp hh,he₀,?_,?_,Polynomial.coeff_neg ..,?_,?_,hm,hr⟩
 · rw[Polynomial.natDegree_neg]
   exact(top_bound ..).trans hr₁
 · exact(top_bound ..).trans hr₀
 · rw[em,Polynomial.eval₂_neg]
   change _= -((M B).eval₂ _ _)*_-(M D).eval₂ _ _
   have hB:=top_eval L hy hv B
   have hD:=top_eval L hy hv D
   rw[hB,hD]
   change frontMap φ U*φ (X 3)^2+frontMap φ B*φ (X 3)+frontMap φ D=0 at hrel
   linear_combination hrel
 intro ξ z hξ
 have hb₂:=congrArg (algebraMap L Φ) hξ
 rw[map_mul,em,map_neg,top_two L hy hv hb,hi₀,map_mul,map_natCast] at hb₂
 have hfac:=congrArg (frontMap φ) (pd_factor ν hν hrv h₂ h₁ hdiv)
 rw[map_mul,map_mul] at hfac
 dsimp only
 apply(algebraMap L Φ).injective
 rw[map_mul,map_mul,map_neg,map_natCast,recover L ν hy hv hR,
  recover L ν hy hv (independent_z R hR)]
 apply mul_left_cancel₀ (show frontMap φ U≠0 from fun h=>he₀
  ((algebraMap L Φ).injective (em.trans (h.trans (map_zero _).symm))))
 change frontMap φ (map ν (restore R))*frontMap φ (pderiv 1 U) =
  frontMap φ U*frontMap φ (map ν (restore (pderiv 2 R))) at hfac
 change frontMap φ U*(algebraMap L Φ) ξ= -((n:Φ)*frontMap φ (pderiv 1 U)) at hb₂
 linear_combination frontMap φ (map ν (restore R))*hb₂-(n:Φ)*hfac

end Aster71.Plane.Quad.RayField

namespace Aster71.Plane.QuadTaylor.Ray
open MvPolynomial

variable{k:Type} [Field k]

def LayerWitness(P Q:Form k):Prop:=
 ∃(F T:Form k) (j n:ℕ),0<n∧n≤30∧0<j∧Q=F^j*T ∧
  degreeOf 2 T=0∧degreeOf 2 F≤1∧degreeOf 3 F=0∧LayerData P Q F n

end Aster71.Plane.QuadTaylor.Ray

end
end
section
set_option autoImplicit false
set_option linter.all false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
noncomputable section
namespace Aster71.Plane.Quad
open MvPolynomial Finset Aster71.Plane.QuadTaylor
variable{k:Type} [Field k]

private theorem swap_sums{ι M:Type} [AddCommMonoid M](s:Finset ι)
  (u:ℕ→ℕ→ℕ→ι→M):
  (∑t∈s, ∑a∈range 251, ∑b∈range 2, ∑j∈range 360,u a b j t) =
  ∑a∈range 251, ∑b∈range 2, ∑j∈range 360, ∑t∈s,u a b j t:=by
 rw[sum_comm]
 refine sum_congr rfl fun a _=> ?_
 rw[sum_comm]
 refine sum_congr rfl fun b _=> ?_
 rw[sum_comm]

private def grid(P:Form k)(a b j:ℕ):Polynomial k:=
 ∑t∈P.support,if t 1=a∧t 2=b∧t 3=j then
  Polynomial.C (P.coeff t)*Polynomial.X^t 0 else 0

private theorem grid_sum(P:Form k)
  (hP:degreeOf 1 P≤250∧degreeOf 2 P≤1∧degreeOf 3 P≤359):
  P= ∑a∈range 251, ∑b∈range 2, ∑j∈range 360,
   insertTime (grid P a b j)*(MvPolynomial.X 1)^a *
   (MvPolynomial.X 2)^b*(MvPolynomial.X 3)^j:=by
 classical
 simp only[grid,map_sum,sum_mul]
 rw[←swap_sums]
 conv_lhs=>rw[P.as_sum]
 refine sum_congr rfl fun t ht=> ?_
 have h₁:=(monomial_le_degreeOf 1 ht).trans hP.1
 have h₂:=(monomial_le_degreeOf 2 ht).trans hP.2.1
 have h₃:=(monomial_le_degreeOf 3 ht).trans hP.2.2
 rw[sum_eq_single_of_mem (t 1) (mem_range.mpr (show t 1<251 by omega))]
 · rw[sum_eq_single_of_mem (t 2) (mem_range.mpr (show t 2<2 by omega))]
   · rw[sum_eq_single_of_mem (t 3) (mem_range.mpr (show t 3<360 by omega))]
     · rw[if_pos ⟨rfl,rfl,rfl⟩,map_mul,map_pow,insert_C,insert_X,
        monomial_eq,Finsupp.prod_fintype _ _ (by intro i;simp)]
       simp[Fin.prod_univ_four,mul_assoc]
     · intro j _ h
       simp[Ne.symm h]
   · intro b _ h
     simp[Ne.symm h]
 · intro a _ h
   simp[Ne.symm h]

private theorem restore_var(i:Fin 3):
  restore (MvPolynomial.X i.succ:Form k)=(MvPolynomial.X i:Aux k):=by
 rw[restore,eval₂Hom_X',Fin.cons_succ]

theorem strong_grid(P:Form k)
  (hP:degreeOf 1 P≤250∧degreeOf 2 P≤1∧degreeOf 3 P≤359):
  ∃R:ℕ→ℕ→ℕ→ Polynomial k,
   (∀z yy,sample z yy P= ∑a∈range 251, ∑b∈range 2, ∑j∈range 360,
    R a b j*yy^a*yy.derivative^b*(Polynomial.C z)^j) ∧
   ∀(D:Type) [CommRing D] (ν:Polynomial k →+* D) (x y v:D),
    eval₂Hom ν ![y,v,x] (restore P) =
     ∑b∈range 2,v^b*(∑a∈range 251,y^a * ∑j∈range 360,ν (R a b j)*x^j):=by
 refine⟨grid P,?_,?_⟩
 · intro z yy
   conv_lhs=>rw[grid_sum P hP]
   simp only[map_sum,map_mul,map_pow,sample_time,sample_X]
   rfl
 · intro D _ ν x y v
   have h1:restore (MvPolynomial.X 1:Form k)=(MvPolynomial.X 0:Aux k):=
    restore_var 0
   have h2:restore (MvPolynomial.X 2:Form k)=(MvPolynomial.X 1:Aux k):=
    restore_var 1
   have h3:restore (MvPolynomial.X 3:Form k)=(MvPolynomial.X 2:Aux k):=
    restore_var 2
   conv_lhs=>rw[grid_sum P hP]
   simp only[map_sum,map_mul,map_pow,restore_time,h1,h2,h3,eval₂Hom_C,eval₂Hom_X',mul_sum]
   rw[sum_comm]
   refine sum_congr rfl fun b _=>sum_congr rfl fun a _=>sum_congr rfl fun j _=> ?_
   change ν (grid P a b j)*y^a*v^b*x^j=v^b*(y^a*(ν (grid P a b j)*x^j))
   ring

end Aster71.Plane.Quad
end
end
section
set_option maxHeartbeats 780000
set_option maxRecDepth 7000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Quad
open Polynomial Finset
variable{Φ k:Type} [Field Φ][Field k]
variable{U V:Polynomial Φ}{F:Subfield Φ}
variable{δ:Derivation ℤ Φ Φ}

theorem Pencil.strong_levels[CharP Φ 2130706433]
  (ν:Polynomial k →+* Φ)(R:ℕ→ℕ→ℕ→ Polynomial k)
  (hU:QuietRow F δ U)(hV:QuietRow F δ V)
  (hd:∀p,δ (ν p)=ν p.derivative)(hc:∀p,ν p∈F)
  {y v:Φ}(hy:y∈F)(hv:v∈F)(hy':δ y=v)(hv':δ v∉F)
  (hp:Pencil U V (pack v (fun b=>pack y (fun a=>stripe ν (R a b)) 250) 1)):
  ∀a<251, ∀b<2,Pencil U V (stripe ν (R a b)):=by
 have hn (m:ℕ) (hm:m≤250):(m:Φ)+1≠0:=by
  rw[←Nat.cast_add_one,ne_eq,CharP.cast_eq_zero_iff Φ 2130706433]
  exact fun h=>(show m+1<2130706433 by omega).not_ge (Nat.le_of_dvd (by omega) h)
 have hy₀:y∈stable F δ:=⟨hy,by rw[hy'];exact hv⟩
 have hv₀:δ y∉stable F δ:=by
  rw[hy']
  exact fun h=>hv' h.2
 have h₀ (p:Polynomial k):ν p∈stable F δ:=⟨hc p,by rw[hd];exact hc _⟩
 have h₁ (p:Polynomial k):ν p∈stable (stable F δ) δ:=
  ⟨h₀ p,by rw[hd];exact h₀ _⟩
 have hb (b i:ℕ):
   (pack y (fun a=>stripe ν (R a b)) 250).coeff i∈stable F δ:=by
  rw[pack_coeff]
  exact(stable F δ).sum_mem fun j _=>
   mul_mem (pow_mem hy₀ _) (stripe_mem ν _ h₀ i)
 intro a ha b hbl
 have hA:=hp.unpack hU hV hv hv' (fun j hj=>hn j (by omega))
  (fun b _ i=>hb b i) b (by omega)
 exact hA.unpack (quiet_stable hU) (quiet_stable hV) hy₀ hv₀
  (fun j hj=>hn j (by omega)) (fun a _ i=>stripe_mem ν _ h₁ i) a (by omega)

end Aster71.Plane.Quad
end
namespace Aster71.Plane.Quad

open MvPolynomial Aster71.Plane.QuadTaylor
open scoped nonZeroDivisors

variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]

local notation "ν" => algebraMap (Polynomial k) E
variable{Φ:Type} [Field Φ][Algebra E Φ]
  {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{F:Subfield Φ}
  {U V:Polynomial Φ}{δ:Derivation ℤ Φ Φ}

local notation "ξ" => algebraMap E Φ

open IsLocalRing
local notation "pc" => Polynomial.C
local notation "κ" => RingHom.comp (algebraMap E Φ) (algebraMap (Polynomial k) E)

theorem strong_rows[CharP k 2130706433][CharP Φ 2130706433]
  (hU:QuietRow F δ U)(hV:QuietRow F δ V)
  (hd:∀p:Polynomial k,δ (κ p)=κ p.derivative)
  (hc:∀c:E,ξ c∈F)
  (hy:φ (MvPolynomial.X 0)∈F)(hv:φ (MvPolynomial.X 1)∈F)
  (hy':δ (φ (MvPolynomial.X 0))=φ (MvPolynomial.X 1))(hv':δ (φ (MvPolynomial.X 1))∉F)
  (β:k):
  ∃(R:ValuationSubring Φ) (ι:k →+* ResidueField R)
   (U' V':Polynomial (ResidueField R)),
   U'.natDegree≤ max U.natDegree V.natDegree ∧
   V'.natDegree≤ max U.natDegree V.natDegree ∧
   ∀P:Form k,Boxed P 250 1 359→Marked φ U V P→ PencilRowsOf 132163 360 250 1 ι β U' V' P:=by
 have hi:Function.Injective κ:=
  (algebraMap E Φ).injective.comp (IsFractionRing.injective ..)
 obtain⟨R,ι,U',V',hu,hv₁,hs⟩:=specialize_pencil β κ hi hU hV hd
 refine⟨R,ι,U',V',hu,hv₁,?_⟩
 intro P hP hp
 obtain⟨L,hL,hJ⟩:=strong_grid P hP
 refine⟨L,hL,?_⟩
 intro a ha b hb n hn
 refine hs (L a b) 360 n ?_ ?_
 · clear * - hn
   induction n with
   | zero=>simp
   | succ n ih=>
    rw[Nat.factorial_succ,Nat.cast_mul]
    apply mul_ne_zero _ (ih (by omega))
    rw[ne_eq,CharP.cast_eq_zero_iff k 2130706433]
    exact fun h=>(show n+1<2130706433 by omega).not_ge (Nat.le_of_dvd (by omega) h)
 have hcap (p:Polynomial k):κ p∈F:=hc _
 have haux:Pencil U V (pack (φ (MvPolynomial.X 1)) (fun b=>
   pack (φ (MvPolynomial.X 0)) (fun a=>stripe κ (L a b)) 250) 1):=by
  have hx:=hJ (Polynomial Φ) (Polynomial.C.comp κ) Polynomial.X (pc (φ (MvPolynomial.X 0))) (pc (φ (MvPolynomial.X 1)))
  unfold Marked at hp
  rw[clockGrid,hx] at hp
  simpa only[pack,stripe,←map_pow,RingHom.comp_apply] using hp
 exact Pencil.strong_levels κ L hU hV hd hcap hy hv hy' hv' haux a ha b hb

end Aster71.Plane.Quad
end
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Quad
open MvPolynomial Aster71.Plane.QuadTaylor Rank
variable{Φ k:Type} [Field Φ][Field k]{U V:Polynomial Φ}
variable{P Q:Form k}
variable{F:Subfield Φ}{δ:Derivation ℤ Φ Φ}
  {T:Derivation ℤ (Polynomial Φ) (Polynomial Φ)}
local notation "pc" => Polynomial.C
variable{ι:k →+* Φ}{x y v a:Φ}
theorem focus_free(ι:k →+* Φ)(x y v:Φ){R:Form k}(hr:degreeOf 3 R=0):
  ∃c:Φ,focus ι x y v R=pc c:=by
 let h:=eval₂Hom ι ![x,y,v,(0:Φ)]
 refine⟨h R,?_⟩
 have ha:Polynomial.C.comp h=eval₂Hom (Polynomial.C.comp ι) ![pc x,pc y,pc v,0]:=by
  ext i
  · simp[h]
  · fin_cases i<;>simp[h]
 change _=(Polynomial.C.comp h) R
 rw[ha]
 apply eval₂Hom_congr' rfl _ rfl
 intro i hi _
 have h':i≠3:=fun h=>mem_vars_iff_degreeOf_ne_zero.mp (h ▸ hi) hr
 fin_cases i<;>first | rfl | exact False.elim (h' rfl)


theorem span_focus
  (hU:QuietRow F δ U)(hV:QuietRow F δ V)
  (hc:∀c,ι c∈F)(hx:x∈F)(hy:y∈F)(hv:v∈F)(ha:a∉F)
  (hT:∀r,T (pc r)=pc (δ r))(h₀:T Polynomial.X=0)
  (hδ:∀R i,(T R).coeff i=δ (R.coeff i))
  (hc₀:∀c,δ (ι c)=0)(hx₀:δ x=1)(hy₀:δ y=v)(hv₀:δ v=a)
  (hp:Pencil U V (focus ι x y v P))(hq:Pencil U V (focus ι x y v Q))
  (hi:∀R:Form k,R≠0→focus ι x y v R≠0)
  {L:Form k}(hl:AlgebraSpan P Q L):Pencil U V (focus ι x y v L):=by
 have aux (R:Form k) (h:Pencil U V (focus ι x y v R)):
   Pencil U V (focus ι x y v (side R))∧Pencil U V (focus ι x y v (pderiv 2 R)):=by
  have hh:=h.differentiate hU hV (hδ _)
  rw[focus_derivative hT h₀ hc₀ hx₀ hy₀ hv₀] at hh
  exact Pencil.separate hU hV ha (focus_coeff hc hx hy hv _) (focus_coeff hc hx hy hv _) hh
 induction hl with
 | of_left=>exact hp
 | of_right=>exact hq
 | add _ _ h₁ h₂=>rw[map_add];exact h₁.add h₂
 | sub _ _ h₁ h₂=>rw[map_sub];exact h₁.sub h₂
 | deriv _ h=>exact(aux _ h).2
 | side_step _ h=>exact(aux _ h).1
 | mul_left hr _ h=>
  obtain⟨c,he⟩:=focus_free ι x y v hr
  rw[map_mul,he]
  exact h.scale c
 | cancel_left hr hn _ h=>
  obtain⟨c,he⟩:=focus_free ι x y v hr
  have hc:c≠0:=fun hz=>hi _ hn (by rw[he,hz,map_zero])
  have h':=h.scale c⁻¹
  rw[map_mul,he,←mul_assoc,←map_mul,inv_mul_cancel₀ hc,map_one,one_mul] at h'
  exact h'

variable{E:Type} [Field E][Algebra E Φ]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}
local notation "κ" => RingHom.comp (algebraMap E Φ) (algebraMap (Polynomial k) E)

theorem strong_of_marked[CharP k 2130706433][CharP Φ 2130706433]{f:Polynomial Φ}
  (hU:QuietRow F δ U)(hV:QuietRow F δ V)
  (hc:∀c:E,algebraMap E Φ c∈F)
  (hy:φ (MvPolynomial.X 0)∈F)(hv:φ (MvPolynomial.X 1)∈F)(ha:φ (MvPolynomial.X 2)∉F)
  (hT:∀r,T (pc r)=pc (δ r))(h₀:T Polynomial.X=0)
  (hδ:∀R i,(T R).coeff i=δ (R.coeff i))
  (hd:∀p:Polynomial k,δ (κ p)=κ p.derivative)
  (hy₀:δ (φ (MvPolynomial.X 0))=φ (MvPolynomial.X 1))(hv₀:δ (φ (MvPolynomial.X 1))=φ (MvPolynomial.X 2))
  (hp:Marked φ U V P)(hq:Marked φ U V Q)
  (hinj:Function.Injective (frontMap φ))(hm:f.Monic)
  (ht:¬∀i,IsAlgebraic F (f.coeff i))
  (hu:U.natDegree≤359)(hv':V.natDegree≤359):StrongRows P Q:=by
 have hp':Pencil U V (focus (RingHom.comp κ pc) (κ Polynomial.X) (φ (MvPolynomial.X 0)) (φ (MvPolynomial.X 1)) P):=by
  rw[focus_back];exact hp
 have hq':Pencil U V (focus (RingHom.comp κ pc) (κ Polynomial.X) (φ (MvPolynomial.X 0)) (φ (MvPolynomial.X 1)) Q):=by
  rw[focus_back];exact hq
 have hh:∀F:Form k,AlgebraSpan P Q F→Marked φ U V F:=by
  intro G hG
  unfold Marked
  rw[←focus_back]
  exact span_focus hU hV (ι:=RingHom.comp κ pc) (fun c=>hc _)
   (x:=κ Polynomial.X) (hc _) hy hv ha hT h₀ hδ
   (fun c=>by rw[RingHom.comp_apply,hd,Polynomial.derivative_C,map_zero])
   (by rw[hd,Polynomial.derivative_X,map_one]) hy₀ hv₀ hp' hq'
   (fun D hn e=>mk_focus_ne hc hy hv hinj hm ht hn (by rw[e,map_zero])) hG
 intro β
 obtain⟨R,ι,A,B,hA,hB,hrows⟩:=
  strong_rows hU hV hd hc hy hv hy₀ (by rw[hv₀];exact ha) β
 have hmax:=max_le hu hv'
 by_cases h:A=0
 · subst A
   refine⟨_,inferInstance,ι,1,B,one_ne_zero,by simp,hB.trans hmax,?_⟩
   intro G hG h₁ h₂ h₃
   obtain⟨L,hL,haux⟩:=hrows G ⟨h₁,h₂,h₃⟩ (hh _ hG)
   refine⟨L,hL,fun a ha b hb n hn=> ?_⟩
   obtain⟨c,d,e,h₄⟩:=haux a ha b hb n hn
   exact⟨0,0,e,by simpa using h₄⟩
 exact⟨_,inferInstance,ι,A,B,h,hA.trans hmax,hB.trans hmax,fun G hG h₁ h₂ h₃=>
  hrows G ⟨h₁,h₂,h₃⟩ (hh _ hG)⟩
end Aster71.Plane.Quad
end
end
