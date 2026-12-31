import ProximityPrize.SubmissionLower.QuadFiberCount
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FinCases
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
set_option linter.all false

set_option Elab.async false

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
