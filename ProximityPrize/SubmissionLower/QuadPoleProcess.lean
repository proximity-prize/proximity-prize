import ProximityPrize.SubmissionLower.QuadStrongFocus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Aster71.Plane.Quad.Singularity

variable{R:Type} [CommRing R][IsDomain R]
variable{x m p q r s t l D F U T Y P Q J c G:R}

private theorem clear_factor(hq:Q≠0)(hc:c≠0)
  (hU:U*Q=Y*P)(hT:T*Q^3=x*Y^2*J)
  (h:(x*c)*J^2+((m*c)*P^2+(p*c)*P*Q+(q*c)*Q^2)*Q*J +
   ((r*c)*P^3+(s*c)*P^2*Q+(t*c)*P*Q^2+(l*c)*Q^3)*Q^3=0):
  T^2+(m*U^2+p*U*Y+q*Y^2)*T+x*Y*(r*U^3+s*U^2*Y+t*U*Y^2+l*Y^3)=0:=by
 apply mul_left_cancel₀ (mul_ne_zero hc (pow_ne_zero 6 hq))
 rw[mul_zero]
 calc
  _=c*((T*Q^3)^2+(m*(U*Q)^2+p*(U*Q)*Y*Q+q*Y^2*Q^2)*Q*(T*Q^3)+
    x*Y*(r*(U*Q)^3+s*(U*Q)^2*Y*Q+t*(U*Q)*Y^2*Q^2+l*Y^3*Q^3)*Q^3):=by ring
  _=0:=by
   rw[hU,hT]
   linear_combination x*Y^4*h

private theorem quadratic_factor(hD:m*D=r)(hF:m*F=s-(p-x*D)*D)
  (h:T^2+(m*U^2+p*U*Y+q*Y^2)*T+x*Y*(r*U^3+s*U^2*Y+t*U*Y^2+l*Y^3)=0)
  (hG:G=T+m*U^2+(p-x*D)*Y*U+(q-x*F)*Y^2):
  G*(G-m*U^2-(p-2*x*D)*Y*U-(q-2*x*F)*Y^2) =
   x*Y^3*((D*(q-x*F)+(p-x*D)*F-t)*U+(F*(q-x*F)-l)*Y):=by
 rw[hG]
 linear_combination h+x*Y*U^3*hD+x*Y^2*U^2*hF

end Aster71.Plane.Quad.Singularity

namespace Aster71.Plane.QuadTaylor.FormalFlow
open MvPolynomial Aster71.Plane.Quad.Singularity

variable{k R:Type} [Field k][CommRing R][IsDomain R]
variable{P Q:Form k}{H:MvPolynomial (Fin 4) (Polynomial k)}

theorem formal_clear(h:FormalFlow P Q H)(hw:weightedTotalDegree Fin.val H≤7)
  (ω:Form k →+* R)(e:ℕ){x m p q r s t l D F U T G c:R}
  (hq:ω Q≠0)(hc:c≠0)(hU:U*ω Q=x^e*ω P)
  (hT:T*ω Q^3=x^(2*e+1)*ω (Ray.chartJetFull P Q))
  (hE:ω (part H 0 2)=x*c)
  (hb₂:ω (part H 2 1)=m*c)(hb₁:ω (part H 1 1)=p*c)
  (hb₀:ω (part H 0 1)=q*c)(hc₃:ω (part H 3 0)=r*c)
  (hc₂:ω (part H 2 0)=s*c)(hc₁:ω (part H 1 0)=t*c)
  (hc₀:ω (part H 0 0)=l*c)(hD:m*D=r)(hF:m*F=s-(p-x*D)*D)
  (hG:G=T+m*U^2+(p-x*D)*x^e*U+(q-x*F)*x^(2*e)):
  G*(G-m*U^2-(p-2*x*D)*x^e*U-(q-2*x*F)*x^(2*e)) =
   x^(3*e+1)*((D*(q-x*F)+(p-x*D)*F-t)*U+(F*(q-x*F)-l)*x^e):=by
 have he:=(h.scaled hw ω).1
 rw[hE,hb₂,hb₁,hb₀,hc₃,hc₂,hc₁,hc₀] at he
 rw[show x^(2*e+1)=x*(x^e)^2 by ring] at hT
 rw[show x^(2*e)=(x^e)^2 by ring] at hG ⊢
 rw[show x^(3*e+1)=x*(x^e)^3 by ring]
 exact quadratic_factor hD hF (clear_factor hq hc hU hT he) hG

end Aster71.Plane.QuadTaylor.FormalFlow
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Plane.QuadTaylor.FormalFlow
open Polynomial Rank
variable{k E:Type} [Field k][Field E]
variable{P Q:Form k}{ω:Form k →+* Polynomial E}{α:E}{e:ℕ}
variable{U M N f g:Polynomial E}
def poleT(α:E)(e:ℕ)(U M N:Polynomial E):=
 C α⁻¹*(X^(e+1)*M-X*U*N)+X*U*U.derivative-(e:Polynomial E)*U^2

def poleG(α:E)(e:ℕ)(U M N f g:Polynomial E):=
 C α⁻¹*(X^(e+1)*M-X*U*N)+X*U*U.derivative+f*X^e*U+g*X^(2*e)

theorem poleT_scaled(hα:α≠0)(he:1≤e)
  (hP:ω P=C α*U)(hQ:ω Q=C α*X^e)
  (hd:∀R,ω (MvPolynomial.pderiv 2 R)=(ω R).derivative):
  poleT α e U (ω (side P)) (ω (side Q))*ω Q^3 =
   X^(2*e+1)*ω (Ray.chartJetFull P Q):=by
 rw[Ray.chartJetFull,Ray.chartJet,map_sub,map_sub,map_add]
 simp only[map_mul,map_pow,hd,hP,hQ,derivative_C_mul,derivative_X_pow,map_natCast,poleT]
 have ha:C α⁻¹*C α=(1:Polynomial E):=by rw[←map_mul,inv_mul_cancel₀ hα,map_one]
 have hX:(X:Polynomial E)^(e-1)*X=X^e:=by rw[←pow_succ,Nat.sub_add_cancel he]
 linear_combination
  C α^2*X^(3*e)*(X^(e+1)*ω (side P)-X*U*ω (side Q))*ha +
   C α^3*X^(2*e)*(e:Polynomial E)*U^2*hX

theorem poleG_split(α:E)(e:ℕ)(U M N f g:Polynomial E):
  poleG α e U M N f g =
   poleT α e U M N+(e:Polynomial E)*U^2+f*X^e*U+g*X^(2*e):=by
 simp only[poleT,poleG,sub_add_cancel]

theorem poleT_zero(α:E)(e:ℕ)(U M N:Polynomial E):
  (poleT α e U M N).coeff 0= -((e:E)*U.coeff 0^2):=by
 simp[poleT,coeff_zero_eq_eval_zero]

theorem poleG_bounds(he:2≤e)(hN₀:N.coeff 0=0)
  (hM:M.natDegree≤U.natDegree+1)(hN:N.natDegree≤e+1)
  (hf:f.natDegree≤2)(hg:g.natDegree≤4):
  let G:=poleG α e U M N f g
  G.coeff 0=0∧G.coeff 1=U.coeff 0*U.coeff 1 ∧
  (G-X*U*U.derivative).natDegree≤ max (e+2+U.natDegree) (2*e+4):=by
 dsimp only[poleG]
 have h₂:1<2*e:=by omega
 have h₁:1<e:=by omega
 have h₃:1<e+1:=by omega
 refine⟨?_,?_,?_⟩
 · simp[coeff_zero_eq_eval_zero,zero_pow (by omega:e≠0),zero_pow (by omega:2*e≠0)]
 · rw[mul_comm f,mul_assoc _ f U,mul_comm g,mul_assoc X U N,mul_assoc X U U.derivative]
   have hz (A B:Polynomial E):(A*B).coeff 0=A.coeff 0*B.coeff 0:=by
    simp[coeff_zero_eq_eval_zero]
   simp only[coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow_mul',if_neg (not_le.mpr h₁),
    if_neg (not_le.mpr h₂),if_neg (not_le.mpr h₃),coeff_X_mul,hz,hN₀]
   simp[coeff_derivative]
 · have bd (a b:Polynomial E):(a*b).natDegree≤a.natDegree+b.natDegree:=natDegree_mul_le
   rw[show ∀A B C D:Polynomial E,A+B+C+D-B=A+C+D by intros;ring]
   apply natDegree_add_le_of_degree_le
   · apply natDegree_add_le_of_degree_le
     · refine(natDegree_C_mul_le ..).trans ?_
       refine(natDegree_sub_le ..).trans (max_le ?_ ?_)
       · apply(natDegree_mul_le ..).trans
         rw[natDegree_X_pow]
         omega
       · have h:=(bd (X*U) N).trans (Nat.add_le_add_right (bd X U) _)
         rw[natDegree_X] at h
         omega
     · have h:=(bd (f*X^e) U).trans (Nat.add_le_add_right (bd f _) _)
       rw[natDegree_X_pow] at h
       omega
   · apply(natDegree_mul_le ..).trans
     rw[natDegree_X_pow]
     omega

end Aster71.Plane.QuadTaylor.FormalFlow
end

set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Plane.QuadTaylor.FormalFlow
open Polynomial Rank
variable{k K E:Type} [Field k][Field K][Field E][Algebra K E]
variable{P Q:Form k}{H:MvPolynomial (Fin 4) (Polynomial k)}
variable{ω:Form k →+* Polynomial E}{α:E}{e:ℕ}
variable{U T A M f g r s t l:Polynomial E}
local notation "ι" => algebraMap K E
private theorem clear_raw{p q J Y:Polynomial E}(hq:q≠0)
  (hU:U*q=Y*p)(hT:T*q^3=X*Y^2*J)
  (h:A*J^2+(M*p^2+f*p*q+g*q^2)*q*J +
   (r*p^3+s*p^2*q+t*p*q^2+l*q^3)*q^3=0):
  A*T^2+X*(M*U^2+f*U*Y+g*Y^2)*T+X^2*Y*(r*U^3+s*U^2*Y+t*U*Y^2+l*Y^3)=0:=by
 apply mul_left_cancel₀ (pow_ne_zero 6 hq)
 rw[mul_zero]
 calc
  _=A*(T*q^3)^2+X*(M*(U*q)^2+f*(U*q)*Y*q+g*Y^2*q^2)*q*(T*q^3)+
    X^2*Y*(r*(U*q)^3+s*(U*q)^2*Y*q+t*(U*q)*Y^2*q^2+l*Y^3*q^3)*q^3:=by ring
  _=0:=by
   rw[hU,hT]
   linear_combination X^2*Y^4*h

/-- The first two coefficients force the leading part to be a scalar times X
and the normalized mixed coefficient to equal the order of the pole. -/
theorem pole_leading(h:FormalFlow P Q H)(hw:MvPolynomial.weightedTotalDegree Fin.val H≤7)
  (hα:α≠0)(he:1≤e)(he':(e:E)≠0)(hu:U.coeff 0≠0)
  (hP:ω P=C α*U)(hQ:ω Q=C α*X^e)
  (hd:∀R,ω (MvPolynomial.pderiv 2 R)=(ω R).derivative)
  (A M:Polynomial K)
  (hA:ω (part H 0 2)=A.map ι)(hA':A.natDegree≤1)(hn:A≠0)
  (hM:ω (part H 2 1)=M.map ι)(hM':M.natDegree≤0):
  ∃β:K,β≠0∧ω (part H 0 2)=X*C (ι β) ∧
   ω (part H 2 1)=(e:Polynomial E)*C (ι β):=by
 let V:=poleT α e U (ω (side P)) (ω (side Q))
 have hv:V.eval 0= -((e:E)*U.coeff 0^2):=by
  rw[←coeff_zero_eq_eval_zero]
  exact poleT_zero ..
 have hv':V.eval 0≠0:=by rw[hv];exact neg_ne_zero.mpr (mul_ne_zero he' (pow_ne_zero 2 hu))
 have hq:ω Q≠0:=by rw[hQ];exact mul_ne_zero (C_ne_zero.mpr hα) (pow_ne_zero _ X_ne_zero)
 have hU:U*ω Q=X^e*ω P:=by rw[hP,hQ];ring
 have hV:V*ω Q^3=X*(X^e)^2*ω (Ray.chartJetFull P Q):=by
  rw[show X*(X^e)^2=(X:Polynomial E)^(2*e+1) by ring]
  exact poleT_scaled hα (by omega) hP hQ hd
 have hr:=clear_raw hq hU hV (h.scaled hw ω).1
 have hz:(A.map ι).eval 0=0:=by
  rw[←hA]
  have hvel:=congrArg (eval 0) hr
  simpa[hv'] using hvel
 have hz':A.coeff 0=0:=(algebraMap K E).injective (by rw[←coeff_map,coeff_zero_eq_eval_zero,hz,map_zero])
 let β:=A.coeff 1
 have hh:A=X*C β:=by
  have:=eq_X_add_C_of_natDegree_le_one hA'
  rw[hz',map_zero,add_zero,mul_comm] at this
  exact this
 have hβ:β≠0:=by
  intro h'
  apply hn
  rw[hh,h',map_zero,mul_zero]
 have hE:ω (part H 0 2)=X*C (ι β):=by rw[hA,hh,Polynomial.map_mul,map_X,map_C]
 refine⟨β,hβ,hE,?_⟩
 rw[hE] at hr
 let B:=ω (part H 2 1)*U^2+ω (part H 1 1)*U*X^e+ω (part H 0 1)*(X^e)^2
 let D:=ω (part H 3 0)*U^3+ω (part H 2 0)*U^2*X^e +
  ω (part H 1 0)*U*(X^e)^2+ω (part H 0 0)*(X^e)^3
 have hmul:X*(C (ι β)*V^2+B*V+X*X^e*D)=0:=by
  dsimp only[B,D]
  linear_combination hr
 have hv0:=congrArg (eval 0) ((mul_eq_zero.mp hmul).resolve_left X_ne_zero)
 have hb:(C (ι β)*V^2+B*V+X*X^e*D).eval 0 =
   (ι β*V.eval 0+(ω (part H 2 1)).eval 0*U.coeff 0^2)*V.eval 0:=by
  simp[B,zero_pow (by omega:e≠0),coeff_zero_eq_eval_zero];ring
 have hnum:=(mul_eq_zero.mp (hb.symm.trans hv0)).resolve_right hv'
 rw[hv] at hnum
 have hcoeff:(ω (part H 2 1)).eval 0=(e:E)*ι β:=by
  apply mul_right_cancel₀ (pow_ne_zero 2 hu)
  linear_combination hnum
 rw[hM,eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hM'),map_C,eval_C] at hcoeff
 rw[hM,eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hM'),map_C,hcoeff,map_mul,map_natCast]

end Aster71.Plane.QuadTaylor.FormalFlow
end
