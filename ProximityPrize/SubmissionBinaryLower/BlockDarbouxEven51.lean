import ProximityPrize.SubmissionBinaryLower.BlockDarbouxDivide51
import ProximityPrize.SubmissionBinaryLower.B6401ContactKerD
import Mathlib.Algebra.Polynomial.HasseDeriv
set_option autoImplicit false
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

private theorem dy2 (P:BiPoly K):P.derivative.derivative=0:=by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro n
  rw [coeff_derivative,coeff_derivative,coeff_zero,←Nat.cast_succ,←Nat.cast_succ]
  rcases (show (n+1)%2=0∨(n+1+1)%2=0 by omega) with e|e
  · rw [CharTwo.natCast_eq_mod (n+1),e,Nat.cast_zero,mul_zero]
  · rw [CharTwo.natCast_eq_mod (n+1+1),e,Nat.cast_zero,mul_zero,zero_mul]

private theorem dx2 (P:BiPoly K):dXBi (dXBi P)=0:=by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  rw [coeff_dXBi,coeff_dXBi,coeff_zero]
  ext n
  rw [coeff_derivative,coeff_derivative,coeff_zero,←Nat.cast_succ,←Nat.cast_succ]
  rcases (show (n+1)%2=0∨(n+1+1)%2=0 by omega) with e|e
  · rw [CharTwo.natCast_eq_mod (n+1),e,Nat.cast_zero,mul_zero]
  · rw [CharTwo.natCast_eq_mod (n+1+1),e,Nat.cast_zero,mul_zero,zero_mul]

omit [CharP K 2] in
private theorem dxy (Q:BiPoly K):dXBi Q.derivative=(dXBi Q).derivative:=by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  rw [coeff_dXBi,coeff_derivative,coeff_derivative,coeff_dXBi,
    derivative_mul,←Nat.cast_succ,derivative_natCast,mul_zero,add_zero]

omit [CharP K 2] in
private theorem dxC (e:K[X]):dXBi (C e)=C e.derivative:=by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  by_cases hk:k=0
  · rw [hk,coeff_dXBi,coeff_C_zero,coeff_C_zero]
  · rw [coeff_dXBi,coeff_C_of_ne_zero hk,derivative_zero,coeff_C_of_ne_zero hk]

omit [CharP K 2] in
private theorem dxzero:dXBi (0:BiPoly K)=0:=by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  rw [coeff_dXBi,coeff_zero,derivative_zero]

/-- The factor left after cancelling the projective line in a Darboux cofactor
satisfies a second first-order equation, without division in a function field. -/
theorem cofactor {N:K[X]} {h f W L F:BiPoly K}
    (nd:N.derivative=1) (hy:h.derivative=0)
    (wn:h*dXBi W+f*W.derivative=dXBi h*W+W^2)
    (ln:h*dXBi L+f*L.derivative=dXBi h*L)
    (nz:L≠0) (fac:L*F=h+C N*(W+dXBi h)):
    h*dXBi F+f*F.derivative=(W+dXBi h)*F:=by
  have hh:(dXBi h).derivative=0:=by rw [←dxy,hy,dxzero]
  have x:=congrArg dXBi fac
  rw [dXBi_mul,dXBi_add,dXBi_mul,dxC,nd,map_one,
    dXBi_add,dx2,add_zero,one_mul] at x
  have y:=congrArg derivative fac
  rw [derivative_mul,map_add,hy,zero_add,derivative_C_mul,map_add,hh,add_zero] at y
  apply mul_left_cancel₀ nz
  linear_combination
    h*x+f*y - F*ln+C N*wn - W*fac +
    (h*dXBi h-dXBi h*L*F)*CharTwo.two_eq_zero (R:=BiPoly K)

/-- From the nonlinear Darboux identity to a derivative-square equation. -/
theorem derivative_square {N:K[X]} {h f W L F:BiPoly K}
    (nd:N.derivative=1) (hy:h.derivative=0) (fy:f.derivative=dXBi h)
    (wn:h*dXBi W+f*W.derivative=dXBi h*W+W^2)
    (ln:h*dXBi L+f*L.derivative=dXBi h*L)
    (nz:L≠0) (fac:L*F=h+C N*(W+dXBi h)):
    dXBi (C N*h*F.derivative)=L.derivative*F^2:=by
  have hh:(dXBi h).derivative=0:=by rw [←dxy,hy,dxzero]
  have t:=congrArg derivative (cofactor nd hy wn ln nz fac)
  rw [map_add,derivative_mul,hy,zero_mul,zero_add,←dxy,
    derivative_mul,fy,dy2,mul_zero,add_zero,
    derivative_mul,map_add,hh,add_zero] at t
  have y:=congrArg derivative fac
  rw [derivative_mul,map_add,hy,zero_add,derivative_C_mul,map_add,hh,add_zero] at y
  rw [dXBi_mul,dXBi_mul,dxC,nd,map_one,one_mul]
  linear_combination
    C N*t - F*y - F.derivative*fac +
    (L*F*F.derivative)*CharTwo.two_eq_zero (R:=BiPoly K)

def cubic (p q r s:K[X]):BiPoly K:=C p*X^3+C q*X^2+C r*X+C s
def quartic (a b c:K[X]):BiPoly K:=C a*X^4+C b*X^2+C c

theorem cubic_derivative (p q r s:K[X]):
    (cubic p q r s).derivative=C p*X^2+C r:=by
  have t:derivative (X^2:BiPoly K)=0:=by
    rw [derivative_sq,CharTwo.two_eq_zero (R:=K[X]),map_zero,zero_mul,zero_mul]
  rw [cubic,show (X^3:BiPoly K)= X^2*X by ring,
      map_add,map_add,map_add,derivative_C_mul,derivative_mul,t,
      derivative_C_mul,derivative_C_mul,derivative_X,derivative_C,t]
  ring

theorem extract {N a b c δ p q r s:K[X]}
    (e:dXBi (C N*quartic a b c*(cubic p q r s).derivative)=C δ*(cubic p q r s)^2):
    System N a b c δ p q r s:=by
  have h:C N*quartic a b c*(cubic p q r s).derivative=
      C (N*a*p)*X^6+C (N*(a*r+b*p))*X^4+C (N*(b*r+c*p))*X^2+C (N*c*r):=by
    rw [cubic_derivative]
    simp only [quartic,map_add,map_mul]
    ring
  have f:C δ*(cubic p q r s)^2=
      C (δ*p^2)*X^6+C (δ*q^2)*X^4+C (δ*r^2)*X^2+C (δ*s^2):=by
    rw [cubic,add_pow_char _ _ 2,add_pow_char _ _ 2,add_pow_char _ _ 2]
    simp only [map_mul,map_pow]
    ring
  rw [h,f] at e
  have ev (n:ℕ):=congrArg (fun P:BiPoly K=> P.coeff n) e
  constructor
  · have v:=ev 6
    norm_num only [coeff_dXBi,coeff_add,coeff_C_mul_X_pow,coeff_C,↓reduceIte,zero_add,add_zero] at v
    exact v
  · have v:=ev 4
    norm_num only [coeff_dXBi,coeff_add,coeff_C_mul_X_pow,coeff_C,↓reduceIte,zero_add,add_zero] at v
    exact v
  · have v:=ev 2
    norm_num only [coeff_dXBi,coeff_add,coeff_C_mul_X_pow,coeff_C,↓reduceIte,zero_add,add_zero] at v
    exact v
  · have v:=ev 0
    norm_num only [coeff_dXBi,coeff_add,coeff_C_mul_X_pow,coeff_C,↓reduceIte,zero_add,add_zero] at v
    exact v

def Wform (w4 w3 w2 w1 w0:K[X]):BiPoly K:=
  C w4*X^4+C w3*X^3+C w2*X^2+C w1*X+C w0

def line (δ R:K[X]):BiPoly K:=C δ*X+C R

theorem quartic_derivative (a b c:K[X]):
    (quartic a b c).derivative=0:=by
  have t (P:BiPoly K):derivative (P^2)=0:=by
    rw [derivative_sq,CharTwo.two_eq_zero (R:=K[X]),map_zero,zero_mul,zero_mul]
  rw [quartic,show (X^4:BiPoly K)=(X^2)^2 by ring,map_add,map_add,
      derivative_C_mul,derivative_C_mul,t,t,derivative_C,mul_zero,mul_zero,zero_add,zero_add]

omit [CharP K 2] in
theorem line_derivative (δ R:K[X]):
    (line δ R).derivative=C δ:=by
  rw [line,map_add,derivative_C_mul,derivative_X,derivative_C,mul_one,add_zero]

omit [CharP K 2] in
theorem line_ne {δ:K[X]} (δn:δ≠0) (R:K[X]):line δ R≠0:=by
  intro l
  have t:=line_derivative δ R
  rw [l,derivative_zero] at t
  exact δn (C_injective (t.symm.trans (map_zero C).symm))

omit [CharP K 2] in
theorem quartic_dx (a b c:K[X]):
    dXBi (quartic a b c)=quartic a.derivative b.derivative c.derivative:=by
  have powdx (n:ℕ):dXBi (X^n:BiPoly K)=0:=by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro k
    rw [coeff_dXBi,coeff_X_pow,coeff_zero]
    split <;> simp
  simp only [quartic,dXBi_add,dXBi_mul,dxC,powdx,mul_zero,add_zero]

omit [CharP K 2] in
theorem factor {N a b c δ R w4 w3 w2 w1 w0 p q r s:K[X]}
    (c4:a+N*(w4+a.derivative)=δ*p)
    (c3:N*w3=R*p+δ*q)
    (c2:b+N*(w2+b.derivative)=R*q+δ*r)
    (c1:N*w1=R*r+δ*s)
    (c0:c+N*(w0+c.derivative)=R*s):
    line δ R*cubic p q r s =
      quartic a b c+C N*(Wform w4 w3 w2 w1 w0+dXBi (quartic a b c)):=by
  have f4:=congrArg C c4
  have f3:=congrArg C c3
  have f2:=congrArg C c2
  have f1:=congrArg C c1
  have f0:=congrArg C c0
  simp only [map_add,map_mul] at f4 f3 f2 f1 f0
  rw [quartic_dx,line,cubic,quartic,Wform,quartic]
  linear_combination -(X^4)*f4 - (X^3)*f3 - (X^2)*f2 - X*f1 - f0

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial B6401ContactKerD
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

def Hxx51 (g:BiPoly K):BiPoly K:=
  ∑ j∈g.support,monomial j (hasseDeriv 2 (g.coeff j))

def D51 (h f A:BiPoly K):=h*dXBi A+f*A.derivative

def J51 (h f A:BiPoly K):=
  h^2*Hxx51 A+h*f*dXBi A.derivative+f^2*hasseDeriv 2 A

def μ51 (h f:BiPoly K):=f*J51 h f h+h*J51 h f f

structure Plane51 (h f:BiPoly K):Prop where
  hy:h.derivative=0
  fx:dXBi f=0
  fy:f.derivative=dXBi h

structure Jet51 (h f B g:BiPoly K):Prop extends Plane51 h f where
  hn:h≠0
  gn:g≠0
  aligned:h*g^2 ∣ B.derivative+g^2*J51 h f h+h*(D51 h f g)^2
  db:D51 h f B=g^2*μ51 h f
  fit:B*(B.derivative+g^2*J51 h f h+h*(D51 h f g)^2) +
    h*g^2*(J51 h f B+dXBi h*g^2*μ51 h f)=0

namespace Jet51
theorem dy2 (P:BiPoly K):P.derivative.derivative=0:=by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro n
  rw [coeff_derivative,coeff_derivative,coeff_zero,←Nat.cast_succ,←Nat.cast_succ]
  rcases (show (n+1)%2=0∨(n+1+1)%2=0 by omega) with e|e
  · rw [CharTwo.natCast_eq_mod (n+1),e,Nat.cast_zero,mul_zero]
  · rw [CharTwo.natCast_eq_mod (n+1+1),e,Nat.cast_zero,mul_zero,zero_mul]

theorem dx2 (P:BiPoly K):dXBi (dXBi P)=0:=by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  rw [coeff_dXBi,coeff_dXBi,coeff_zero]
  ext n
  rw [coeff_derivative,coeff_derivative,coeff_zero,←Nat.cast_succ,←Nat.cast_succ]
  rcases (show (n+1)%2=0∨(n+1+1)%2=0 by omega) with e|e
  · rw [CharTwo.natCast_eq_mod (n+1),e,Nat.cast_zero,mul_zero]
  · rw [CharTwo.natCast_eq_mod (n+1+1),e,Nat.cast_zero,mul_zero,zero_mul]

omit [CharP K 2] in
theorem dxy (Q:BiPoly K):dXBi Q.derivative=(dXBi Q).derivative:=by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  rw [coeff_dXBi,coeff_derivative,coeff_derivative,coeff_dXBi,
    derivative_mul,←Nat.cast_succ,derivative_natCast,mul_zero,add_zero]

omit [CharP K 2] in
theorem dxzero:dXBi (0:BiPoly K)=0:=by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  rw [coeff_dXBi,coeff_zero,derivative_zero]
omit [CharP K 2] in
lemma coeff_Hxx51 (g:BiPoly K) (j:ℕ):
    (Hxx51 g).coeff j=hasseDeriv 2 (g.coeff j):=by
  unfold Hxx51
  rw [coeff_finset_sum]
  by_cases hj:j∈g.support
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hne;simp [hne]
    · intro hnot;exact absurd hj hnot
  · have h0:g.coeff j=0:=by simpa [mem_support_iff] using hj
    rw [h0,map_zero]
    apply Finset.sum_eq_zero
    intro k hk
    have hne:k≠j:=fun h=> hj (h ▸ hk)
    simp [hne]

omit [CharP K 2] in
theorem hmul {R:Type} [CommRing R] (P Q:R[X]):
    hasseDeriv 2 (P*Q)=hasseDeriv 2 P*Q+P.derivative*Q.derivative+P*hasseDeriv 2 Q:=by
  rw [hasseDeriv_mul]
  have e:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
  rw [e]
  simp [hasseDeriv_zero,hasseDeriv_one] <;> ring

omit [CharP K 2] in
theorem xxmul (P Q:BiPoly K):
    Hxx51 (P*Q)=Hxx51 P*Q+dXBi P*dXBi Q+P*Hxx51 Q:=by
  apply Polynomial.ext;intro j
  simp only [coeff_Hxx51,coeff_add,coeff_mul,coeff_dXBi,map_sum,hmul,Finset.sum_add_distrib]

omit [CharP K 2] in
theorem xxadd (P Q:BiPoly K):
    Hxx51 (P+Q)=Hxx51 P+Hxx51 Q:=by
  apply Polynomial.ext;intro j
  rw [coeff_Hxx51,coeff_add,map_add,coeff_add,coeff_Hxx51,coeff_Hxx51]

omit [CharP K 2] in
theorem hcomm {R:Type} [CommRing R] (P:R[X]):
    (hasseDeriv 2 P).derivative=hasseDeriv 2 P.derivative:=by
  change (derivative.comp (hasseDeriv 2)) P=((hasseDeriv 2).comp derivative) P
  rw [←hasseDeriv_one,hasseDeriv_comp,hasseDeriv_comp]
  rfl

omit [CharP K 2] in
theorem xx_dx (P:BiPoly K):dXBi (Hxx51 P)=Hxx51 (dXBi P):=by
  apply Polynomial.ext;intro j
  rw [coeff_dXBi,coeff_Hxx51,coeff_Hxx51,coeff_dXBi,hcomm]

omit [CharP K 2] in
theorem xx_dy (P:BiPoly K):(Hxx51 P).derivative=Hxx51 P.derivative:=by
  apply Polynomial.ext;intro j
  rw [coeff_derivative,coeff_Hxx51,coeff_Hxx51,coeff_derivative,←Nat.cast_succ,mul_comm _ (↑j.succ:K[X]),mul_comm (P.coeff _) (↑j.succ:K[X]),←nsmul_eq_mul,←nsmul_eq_mul,map_nsmul]

omit [CharP K 2] in
theorem yy_dx (P:BiPoly K):dXBi (hasseDeriv 2 P)=hasseDeriv 2 (dXBi P):=by
  apply Polynomial.ext;intro j
  rw [coeff_dXBi,hasseDeriv_coeff,hasseDeriv_coeff,coeff_dXBi,
    derivative_mul,derivative_natCast,zero_mul,zero_add]

omit [CharP K 2] in
theorem xx_yy (P:BiPoly K):Hxx51 (hasseDeriv 2 P)=hasseDeriv 2 (Hxx51 P):=by
  apply Polynomial.ext;intro j
  rw [coeff_Hxx51,hasseDeriv_coeff,hasseDeriv_coeff,coeff_Hxx51,←nsmul_eq_mul,←nsmul_eq_mul,map_nsmul]

omit [CharP K 2] in
theorem xx_zero:Hxx51 (0:BiPoly K)=0:=by
  apply Polynomial.ext;intro j
  rw [coeff_Hxx51,coeff_zero,map_zero]

theorem yy2 {R:Type} [CommRing R] [CharP R 2] (P:R[X]):
    hasseDeriv 2 (hasseDeriv 2 P)=0:=by
  change ((hasseDeriv 2).comp (hasseDeriv 2)) P=0
  rw [hasseDeriv_comp,LinearMap.smul_apply,nsmul_eq_mul,CharTwo.natCast_eq_mod,
    show Nat.choose (2+2) 2 % 2=0 by decide,Nat.cast_zero,zero_mul]

theorem xx2 (P:BiPoly K):Hxx51 (Hxx51 P)=0:=by
  apply Polynomial.ext;intro j
  rw [coeff_Hxx51,coeff_Hxx51,coeff_zero,yy2]

theorem sqdx (A:BiPoly K):dXBi (A^2)=0:=by
  rw [pow_two,dXBi_mul,mul_comm _ A]
  exact CharTwo.add_self_eq_zero _

theorem sqdy (A:BiPoly K):(A^2).derivative=0:=by
  rw [pow_two,derivative_mul,mul_comm _ A]
  exact CharTwo.add_self_eq_zero _

theorem sqxx (A:BiPoly K):Hxx51 (A^2)=(dXBi A)^2:=by
  rw [pow_two,xxmul]
  linear_combination A*Hxx51 A*CharTwo.two_eq_zero (R:=BiPoly K)

theorem sqyy (A:BiPoly K):hasseDeriv 2 (A^2)=A.derivative^2:=by
  rw [pow_two,hmul]
  linear_combination A*hasseDeriv 2 A*CharTwo.two_eq_zero (R:=BiPoly K)

omit [CharP K 2] in
theorem jadd (h f A B:BiPoly K):J51 h f (A+B)=J51 h f A+J51 h f B:=by
  unfold J51
  rw [xxadd,map_add,dXBi_add,map_add]
  ring

theorem jsq (h f A B:BiPoly K):J51 h f (A^2*B)=A^2*J51 h f B+(D51 h f A)^2*B:=by
  unfold J51 D51
  rw [xxmul,sqdx,sqxx,derivative_mul,sqdy,zero_mul,zero_mul,zero_add,dXBi_mul,sqdx,
    hmul,sqyy,sqdy,CharTwo.add_sq]
  ring

theorem Dadd (h f A B:BiPoly K):D51 h f (A+B)=D51 h f A+D51 h f B:=by
  unfold D51
  rw [dXBi_add,map_add]
  ring

theorem Dmul (h f A B:BiPoly K):D51 h f (A*B)=D51 h f A*B+A*D51 h f B:=by
  unfold D51
  rw [dXBi_mul,derivative_mul]
  ring

end Jet51
namespace Plane51
open Jet51
variable {h f:BiPoly K} (u:Plane51 h f)
include u
theorem D2 (A:BiPoly K):D51 h f (D51 h f A)=dXBi h*D51 h f A:=by
  unfold D51
  rw [dXBi_add,dXBi_mul,dXBi_mul,dx2,u.fx,map_add,derivative_mul,derivative_mul,
    u.hy,u.fy,dy2,dxy]
  linear_combination h*f*(dXBi A).derivative*CharTwo.two_eq_zero (R:=BiPoly K)

theorem py:(J51 h f h).derivative=0:=by
  unfold J51
  rw [u.hy,dxzero,mul_zero,add_zero,map_add,derivative_mul,derivative_mul,
    sqdy,sqdy,xx_dy,hcomm,u.hy,xx_zero,map_zero]
  ring

theorem qy:(J51 h f f).derivative=dXBi (J51 h f h):=by
  unfold J51
  rw [u.hy,dxzero,u.fy,dx2,mul_zero,add_zero,add_zero,
    map_add,derivative_mul,derivative_mul,sqdy,sqdy,xx_dy,hcomm,u.fy,
    dXBi_add,dXBi_mul,dXBi_mul,sqdx,sqdx,xx_dx,yy_dx]
  ring

theorem muy:(μ51 h f).derivative=dXBi h*J51 h f h+h*dXBi (J51 h f h):=by
  unfold μ51
  rw [map_add,derivative_mul,derivative_mul,u.fy,u.hy,u.py,u.qy]
  ring

theorem jjp:J51 h f (J51 h f h)=(dXBi h)^2*J51 h f h:=by
  have hh:J51 h f h=h^2*Hxx51 h+f^2*hasseDeriv 2 h:=by
    unfold J51
    rw [u.hy,dxzero,mul_zero,add_zero]
  have x:J51 h f (Hxx51 h)= f^2*hasseDeriv 2 (Hxx51 h):=by
    unfold J51
    rw [xx2,xx_dy,u.hy,xx_zero,dxzero]
    ring
  have y:J51 h f (hasseDeriv 2 h)= h^2*hasseDeriv 2 (Hxx51 h):=by
    unfold J51
    rw [yy2,hcomm,u.hy,map_zero,dxzero,xx_yy]
    ring
  rw [hh,jadd,jsq,jsq,x,y]
  unfold D51
  rw [u.hy,u.fy,u.fx]
  linear_combination h^2*f^2*hasseDeriv 2 (Hxx51 h)*CharTwo.two_eq_zero (R:=BiPoly K)

theorem jy (A:BiPoly K):
    (J51 h f A).derivative=J51 h f A.derivative+h*dXBi h*dXBi A.derivative:=by
  unfold J51
  rw [map_add,map_add,derivative_mul,derivative_mul,derivative_mul,derivative_mul,
    sqdy,sqdy,xx_dy,hcomm,u.hy,u.fy,←dxy,dy2,dxzero]
  ring

end Plane51
namespace Jet51
variable {h f B g:BiPoly K}
theorem old (hn:h≠0) (gn:g≠0) (hy:h.derivative=0) (fx:dXBi f=0) (fy:f.derivative=dXBi h)
    (rel:IsRelPrime B (h*g^2)) (db:D51 h f B=g^2*μ51 h f)
    (fit:B*(B.derivative+g^2*J51 h f h+h*(D51 h f g)^2) +
      h*g^2*(J51 h f B+dXBi h*g^2*μ51 h f)=0):Jet51 h f B g:=by
  refine ⟨⟨hy,fx,fy⟩,hn,gn,rel.symm.dvd_of_dvd_mul_left ?_,db,fit⟩
  rw [CharTwo.add_eq_zero.mp fit]
  exact dvd_mul_right _ _

variable (u:Jet51 h f B g)
include u
theorem extract:
    ∃ U:BiPoly K,
      (B.derivative+g^2*J51 h f h+h*(D51 h f g)^2=h*g^2*U) ∧
        U.derivative=0∧dXBi U=0∧J51 h f B=U*B+dXBi h*g^2*μ51 h f:=by
  have eq:B*(B.derivative+g^2*J51 h f h+h*(D51 h f g)^2) =
      h*g^2*(J51 h f B+dXBi h*g^2*μ51 h f):=by
    linear_combination u.fit - h*g^2*(J51 h f B+dXBi h*g^2*μ51 h f)*CharTwo.two_eq_zero (R:=BiPoly K)
  obtain ⟨U,hu⟩:=u.aligned
  have nz:=mul_ne_zero u.hn (pow_ne_zero 2 u.gn)
  refine ⟨U,hu,?_,?_,?_⟩
  · have t:=congrArg derivative hu
    simp only [map_add,dy2,derivative_mul,sqdy,u.hy,u.toPlane51.py,mul_zero,zero_mul,add_zero,zero_add] at t
    exact (mul_eq_zero.mp t.symm).resolve_left nz
  · have t:=congrArg dXBi hu
    simp only [dXBi_add,dXBi_mul,sqdx,mul_zero,zero_mul,add_zero,zero_add] at t
    have x:=congrArg derivative u.db
    unfold D51 at x
    rw [map_add,derivative_mul,derivative_mul,u.hy,u.fy,dy2,←dxy,
      derivative_mul,sqdy,u.toPlane51.muy] at x
    apply mul_left_cancel₀ (mul_ne_zero u.hn nz)
    linear_combination -h*t+x-dXBi h*hu+
      (-h*dXBi h*g^2*U+h*dXBi h*(D51 h f g)^2+g^2*dXBi h*J51 h f h+
       h*g^2*dXBi (J51 h f h))*CharTwo.two_eq_zero (R:=BiPoly K)
  · rw [hu,mul_left_comm _ (h*g^2)] at eq
    have ef:=mul_left_cancel₀ nz eq
    linear_combination -ef - (dXBi h*g^2*μ51 h f)*CharTwo.two_eq_zero (R:=BiPoly K)

omit u in
theorem square_of_flat (root: ∀ a:K[X],a.derivative=0 → ∃ z,a=z^2)
    (A:BiPoly K) (ay:A.derivative=0) (ax:dXBi A=0): ∃ U,A=U^2:=by
  have term: ∀ n:ℕ, ∃ U:BiPoly K,monomial n (A.coeff n)=U^2:=by
    intro n
    by_cases pn:n%2=0
    · have h:=congrArg (·.coeff n) ax
      rw [coeff_dXBi,coeff_zero] at h
      obtain ⟨z,e⟩:=root _ h
      exact ⟨monomial (n/2) z,by rw [pow_two,monomial_mul_monomial,show n/2+n/2=n by omega,e,pow_two]⟩
    · have h:=congrArg (·.coeff (n-1)) ay
      rw [coeff_derivative,←Nat.cast_succ,show Nat.succ (n-1)=n by omega,CharTwo.natCast_eq_mod,
        show n%2=1 by omega,Nat.cast_one,mul_one,coeff_zero,show n-1+1=n by omega] at h
      exact ⟨0,by rw [h,map_zero,zero_pow (by decide:(2:ℕ)≠0)]⟩
  have sum: ∀ s:Finset ℕ, ∃ U:BiPoly K,(∑ n∈s,monomial n (A.coeff n))=U^2:=by
    intro s
    induction s using Finset.induction_on with
    | empty=> exact ⟨0,by simp⟩
    | @insert n s hn ih=>
      obtain ⟨u,eu⟩:=term n
      obtain ⟨v,ev⟩:=ih
      exact ⟨u+v,by rw [Finset.sum_insert hn,eu,ev,CharTwo.add_sq]⟩
  simpa only [←as_sum_support] using sum A.support

omit u in
theorem r_inj {A B:BiPoly K} (eq:A^2=B^2):A=B:=by
  have t:A+B=0:=by
    apply (pow_eq_zero_iff (by decide:(2:ℕ)≠0)).mp
    rw [CharTwo.add_sq,eq,CharTwo.add_self_eq_zero]
  linear_combination t - B*CharTwo.two_eq_zero (R:=BiPoly K)

theorem flip {W:BiPoly K} (e:D51 h f W=dXBi h*W+W^2):
    D51 h f (W+dXBi h)=dXBi h*(W+dXBi h)+(W+dXBi h)^2:=by
  have hh:D51 h f (dXBi h)=0:=by
    unfold D51
    rw [←dxy,u.hy,dxzero,dx2,mul_zero,mul_zero,add_zero]
  rw [Dadd,hh,e,CharTwo.add_sq]
  linear_combination -(dXBi h)^2*CharTwo.two_eq_zero (R:=BiPoly K)
end Jet51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

section
def heval (a b c δ R:K[X]):=a*R^4+b*R^2*δ^2+c*δ^4

structure Witness (N a b c δ R w4 w3 w2 w1 w0 p q r s:K[X]):Prop where
  system:System N a b c δ p q r s
  c4:a+N*(w4+a.derivative)=δ*p
  c3:N*w3=R*p+δ*q
  c2:b+N*(w2+b.derivative)=R*q+δ*r
  c1:N*w1=R*r+δ*s
  c0:c+N*(w0+c.derivative)=R*s

end
section
omit [CharP K 2] in
theorem System.scale {N a b c δ p q r s:K[X]}
    (e:System N a b c δ p q r s) (μ:K):
    System (C μ*N) a b c δ (C μ*p) (C μ*q) (C μ*r) (C μ*s):=by
  constructor
  · rw [show C μ*N*a*(C μ*p)=C (μ^2)*(N*a*p) by rw [map_pow];ring,derivative_C_mul,e.e3,map_pow]
    ring
  · rw [show C μ*N*(a*(C μ*r)+b*(C μ*p))=C (μ^2)*(N*(a*r+b*p))
          by rw [map_pow];ring,derivative_C_mul,e.e2,map_pow]
    ring
  · rw [show C μ*N*(b*(C μ*r)+c*(C μ*p))=C (μ^2)*(N*(b*r+c*p))
          by rw [map_pow];ring,derivative_C_mul,e.e1,map_pow]
    ring
  · rw [show C μ*N*c*(C μ*r)=C (μ^2)*(N*c*r) by rw [map_pow];ring,derivative_C_mul,e.e0,map_pow]
    ring

structure Raw (N a b c δ R w4 w3 w2 w1 w0 p q r s:K[X]) (μ:K):Prop where
  system:System N a b c δ p q r s
  c4:C μ*a+N*(w4+a.derivative)=δ*p
  c3:N*w3=R*p+δ*q
  c2:C μ*b+N*(w2+b.derivative)=R*q+δ*r
  c1:N*w1=R*r+δ*s
  c0:C μ*c+N*(w0+c.derivative)=R*s
  nz:p≠0
  flat:(p*r).derivative=0
  pair:p*s+q*r=0

omit [CharP K 2] in
theorem Witness.raw {N N₀ a b c δ R w4 w3 w2 w1 w0 p q r s:K[X]} {μ:K}
    (u:Witness N a b c δ R w4 w3 w2 w1 w0 p q r s)
    (n:N₀=C μ*N) (mn:μ≠0)
    (h:p≠0∧(p*r).derivative=0∧p*s+q*r=0):
    Raw N₀ a b c δ R w4 w3 w2 w1 w0 (C μ*p) (C μ*q) (C μ*r) (C μ*s) μ:=by
  rw [n]
  refine ⟨u.system.scale μ,?_,?_,?_,?_,?_,mul_ne_zero (C_ne_zero.mpr mn) h.1,?_,?_⟩
  · linear_combination C μ*u.c4
  · linear_combination C μ*u.c3
  · linear_combination C μ*u.c2
  · linear_combination C μ*u.c1
  · linear_combination C μ*u.c0
  · rw [show C μ*p*(C μ*r)=C (μ^2)*(p*r) by rw [map_pow];ring,derivative_C_mul,
      h.2.1,mul_zero]
  · linear_combination (C μ)^2*h.2.2

omit [CharP K 2] in
private theorem dmul {A B:K[X]} {i j:ℕ} (a:A.natDegree≤ i) (b:B.natDegree≤ j):
    (A*B).natDegree≤ i+j:=natDegree_mul_le.trans (Nat.add_le_add a b)

omit [CharP K 2] in
private theorem proj {N A B:K[X]} {μ:K} {t:ℕ}
    (a:A.natDegree≤ t) (b:B.natDegree≤ t):
    (C μ*A+N*(B+A.derivative)).natDegree≤N.natDegree+t:=by
  apply natDegree_add_le_of_degree_le
  · have d:=dmul (le_refl (C μ).natDegree) a
    rw [natDegree_C] at d
    omega
  apply dmul le_rfl
  exact natDegree_add_le_of_degree_le b ((natDegree_derivative_le A).trans (by omega))

omit [CharP K 2] in
private theorem down {R p A:K[X]} {t w:ℕ}
    (rn:R≠0) (dr:w≤ R.natDegree) (dw:R.natDegree≤ w+t)
    (a:A.natDegree≤ w+t) (e:A=R*p):
    R.natDegree+p.natDegree≤ w+t∧p.natDegree≤ t:=by
  have sm:R.natDegree+p.natDegree≤ w+t:=by
    by_cases pn:p=0
    · simpa [pn] using dw
    rwa [←natDegree_mul rn pn,←e]
  exact ⟨sm,by omega⟩

omit [CharP K 2] in
private theorem down_step {R δ p q A:K[X]} {t w:ℕ}
    (rn:R≠0) (dr:w+δ.natDegree≤ R.natDegree) (dw:R.natDegree≤ w+t)
    (dq:δ.natDegree+q.natDegree≤ w+t)
    (a:A.natDegree≤ w+t) (e:A=R*p+δ*q):
    R.natDegree+p.natDegree≤ w+t:=by
  have d:=(natDegree_sub_le A (δ*q)).trans
    (max_le a ((natDegree_mul_le (p:=δ) (q:=q)).trans dq))
  exact (down rn (show w≤ R.natDegree by omega) dw d (by rw [e,add_sub_cancel_right])).1

omit [CharP K 2] in
theorem Raw.pheight {N a b c δ R w4 w3 w2 w1 w0 p q r s:K[X]} {μ:K}
    (u:Raw N a b c δ R w4 w3 w2 w1 w0 p q r s μ)
    (dn:δ≠0) {w t:ℕ} (a4:a.natDegree≤ t) (a2:b.natDegree≤2*w+t) (a0:c.natDegree≤4*w+t)
    (d4:w4.natDegree≤ t) (d3:w3.natDegree≤ w+t) (d2:w2.natDegree≤2*w+t)
    (d1:w1.natDegree≤3*w+t) (d0:w0.natDegree≤4*w+t)
    (dr:R.natDegree≤ N.natDegree+t+w):
    δ.natDegree+p.natDegree+(R.natDegree-δ.natDegree-w)≤ N.natDegree+t:=by
  by_cases sm:R.natDegree≤ w+δ.natDegree
  · have h:=proj (N:=N) (μ:=μ) a4 d4
    rw [u.c4,natDegree_mul dn u.nz] at h
    omega
  have rn:R≠0:=by intro z;rw [z,natDegree_zero] at sm;omega
  have hi:w+δ.natDegree≤ R.natDegree:=by omega
  have c0:=proj (N:=N) (μ:=μ) a0 d0
  have ds:=(down (w:=w) (t:=3*w+N.natDegree+t) rn (by omega) (by omega)
    (c0.trans (by omega)) u.c0).1
  have c1:=dmul (le_refl N.natDegree) d1
  have dR:=down_step (t:=2*w+N.natDegree+t) rn hi (by omega) (by omega) (c1.trans (by omega)) u.c1
  have c2:=proj (N:=N) (μ:=μ) a2 d2
  have dQ:=down_step (t:=w+N.natDegree+t) rn hi (by omega) (by omega) (c2.trans (by omega)) u.c2
  have c3:=dmul (le_refl N.natDegree) d3
  have dP:=down_step (t:=N.natDegree+t) rn hi (by omega) (by omega) (c3.trans (by omega)) u.c3
  omega

end
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

structure Draft (N a b c δ R w4 w3 w2 w1 w0 p q r s:K[X]) (μ:K):Prop where
  system:System N a b c δ p q r s
  c4:C μ*a+N*(w4+a.derivative)=δ*p
  c3:N*w3=R*p+δ*q
  c2:C μ*b+N*(w2+b.derivative)=R*q+δ*r
  c1:N*w1=R*r+δ*s
  c0:C μ*c+N*(w0+c.derivative)=R*s

namespace Draft
variable {N a b c δ R w4 w3 w2 w1 w0 p q r s:K[X]} {μ:K}

def U (a w4 r:K[X]):=w4*r+a*r.derivative

private theorem sqd (p:K[X]):(p^2).derivative=0:=by
  rw [derivative_sq,CharTwo.two_eq_zero (R:=K),map_zero,zero_mul,zero_mul]

private theorem dd (P:K[X]):P.derivative.derivative=0:=by
  ext n
  rw [coeff_derivative,coeff_derivative,coeff_zero,←Nat.cast_succ,←Nat.cast_succ]
  rcases (show (n+1)%2=0∨(n+1+1)%2=0 by omega) with e|e
  · rw [CharTwo.natCast_eq_mod (n+1),e,Nat.cast_zero,mul_zero]
  · rw [CharTwo.natCast_eq_mod (n+1+1),e,Nat.cast_zero,mul_zero,zero_mul]

variable (d:Draft N a b c δ R w4 w3 w2 w1 w0 p q r s μ)

include d in
omit [CharP K 2] in
theorem nz (an:a≠0) (sm:a.natDegree< N.natDegree) (mz:μ≠0):p≠0:=by
  intro h
  have e:=d.c4
  rw [h,mul_zero] at e
  have dv:N∣C μ*a:=⟨-(w4+a.derivative),by linear_combination e⟩
  have le:=natDegree_le_of_dvd dv (mul_ne_zero (C_ne_zero.mpr mz) an)
  rw [natDegree_mul (C_ne_zero.mpr mz) an,natDegree_C,zero_add] at le
  exact (not_le_of_gt sm) le

include d in
omit [CharP K 2] in
theorem logp (nd:N.derivative=C μ) (nn:N≠0):a*p.derivative=p*w4:=by
  have e3:=d.system.e3
  rw [derivative_mul,derivative_mul,nd] at e3
  apply mul_left_cancel₀ nn
  linear_combination e3-p*d.c4

include d in
omit [CharP K 2] in
theorem clear (nd:N.derivative=C μ) (nn:N≠0):
    p*U a w4 r=a*(p*r).derivative:=by
  unfold U
  rw [derivative_mul]
  linear_combination -r*d.logp nd nn

include d in
theorem derivative_U (nd:N.derivative=C μ) (δf:δ.derivative=0):
    (N*U a w4 r).derivative=δ*(p*r).derivative:=by
  have e:N*U a w4 r=δ*(p*r)+(N*a*r).derivative:=by
    unfold U
    rw [derivative_mul,derivative_mul,nd]
    linear_combination r*d.c4-(C μ*a*r+N*a.derivative*r)*CharTwo.two_eq_zero (R:=K[X])
  rw [e,map_add,dd,add_zero,derivative_mul,δf,zero_mul,zero_add]

include d in
theorem regular_U {M:K[X]} (nd:N.derivative=C μ) (nn:N≠0)
    (mn:M∣N) (mb:M∣b) (md:IsCoprime M δ) (ordinary:M∣δ*w2+R*w3):
    M^2∣U a w4 r:=by
  have contact:M^2∣p*R^2+δ^2*r:=by
    have pb:M^2∣C μ*b+N*b.derivative:=by
      obtain ⟨A,hA⟩:M^2∣N*b:=by rw [sq];exact mul_dvd_mul mn mb
      have e:=congrArg derivative hA
      rw [derivative_mul,nd,derivative_mul (f:=M^2),sqd,zero_mul,zero_add] at e
      exact ⟨_,e⟩
    have ex:p*R^2+δ^2*r=δ*(C μ*b+N*b.derivative)+N*(δ*w2+R*w3):=by
      linear_combination -δ*d.c2 - R*d.c3 - (δ*R*q)*CharTwo.two_eq_zero (R:=K[X])
    rw [ex]
    exact dvd_add (dvd_mul_of_dvd_right pb _) (by rw [sq];exact mul_dvd_mul mn ordinary)
  have ex:δ^2*U a w4 r=w4*(p*R^2+δ^2*r)+a*(p*R^2+δ^2*r).derivative:=by
    rw [U,map_add,derivative_mul,sqd,mul_zero,add_zero,derivative_mul (f:=δ^2),sqd,
      zero_mul,zero_add]
    linear_combination -(R^2)*d.logp nd nn - (R^2*p*w4)*CharTwo.two_eq_zero (R:=K[X])
  apply (show IsCoprime (M^2) (δ^2) from md.pow).dvd_of_dvd_mul_left
  rw [ex]
  apply dvd_add (dvd_mul_of_dvd_right contact _)
  obtain ⟨B,hB⟩:=contact
  rw [hB,derivative_mul,sqd,zero_mul,zero_add]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

include d in
theorem divide_U {n E l:K[X]} (nd:N.derivative=C μ) (nn:N≠0) (mz:μ≠0)
    (δf:δ.derivative=0) (ab:δ∣(a*b).derivative) (ac:δ∣(a*c).derivative)
    (pn:p≠0) (tn:(p*r).derivative≠0) (bn:b*l^2*E=N*n^2):
    δ∣N*(n^2*U a w4 r):=by
  obtain ⟨A,hA⟩:=d.system.divisibility δf ab ac pn tn
  have bU:N*b*U a w4 r=δ*A:=by
    apply mul_left_cancel₀ pn
    linear_combination hA+N*b*d.clear nd nn
  have ee:N*(N*U a w4 r)*n^2=δ*(A*l^2*E):=by
    linear_combination l^2*E*bU-N*U a w4 r*bn
  have de:=congrArg derivative ee
  rw [derivative_mul,sqd,mul_zero,add_zero,derivative_mul,nd,d.derivative_U nd δf,
    derivative_mul (f:=δ),δf,zero_mul,zero_add] at de
  have d2:δ∣C μ*(N*(n^2*U a w4 r)):=by
    refine ⟨(A*l^2*E).derivative-N*(p*r).derivative*n^2,?_⟩
    linear_combination de
  have cp:IsCoprime δ (C μ):=⟨0,C μ⁻¹,by rw [zero_mul,zero_add,←map_mul,
    inv_mul_cancel₀ mz,map_one]⟩
  exact cp.dvd_of_dvd_mul_left d2

include d in
theorem raw {n E l M A:K[X]} (nd:N.derivative=C μ) (nn:N≠0) (mz:μ≠0)
    (δf:δ.derivative=0) (ab:δ∣(a*b).derivative) (ac:δ∣(a*c).derivative)
    (dn:δ≠0) (an:a≠0) (sm:a.natDegree< N.natDegree)
    (mn:M∣N) (mb:M∣b) (md:IsCoprime M δ) (ordinary:M∣δ*w2+R*w3)
    (nz:n≠0) (bn:b*l^2*E=N*n^2)
    (az:A≠0) (cut: ∀B,δ∣N*B→δ∣A*B)
    (gap:U a w4 r≠0→A.natDegree+2*n.natDegree+(U a w4 r).natDegree < δ.natDegree+2*M.natDegree):
    Raw N a b c δ R w4 w3 w2 w1 w0 p q r s μ:=by
  have pn:=d.nz an sm mz
  have flat:(p*r).derivative=0:=by
    by_contra tn
    have d1:=cut _ (d.divide_U nd nn mz δf ab ac pn tn bn)
    have d2:=d.regular_U nd nn mn mb md ordinary
    have un:U a w4 r≠0:=by
      intro t
      have g:=d.clear nd nn
      rw [t,mul_zero] at g
      exact mul_ne_zero an tn g.symm
    have dv:δ*M^2∣A*(n^2*U a w4 r):=(show IsCoprime δ (M^2) from md.symm.pow_right).mul_dvd
      d1 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right d2 _) _)
    have deg:=natDegree_le_of_dvd dv (mul_ne_zero az (mul_ne_zero (pow_ne_zero _ nz) un))
    have mg:=ne_zero_of_dvd_ne_zero nn mn
    rw [natDegree_mul dn (pow_ne_zero _ mg),natDegree_pow,
      natDegree_mul az (mul_ne_zero (pow_ne_zero _ nz) un),natDegree_mul (pow_ne_zero _ nz) un,
      natDegree_pow] at deg
    have:=gap un
    omega
  have det:=d.system.determinant
  rw [flat,mul_zero] at det
  exact ⟨d.system,d.c4,d.c3,d.c2,d.c1,d.c0,pn,flat,
    eq_zero_of_pow_eq_zero ((mul_eq_zero.mp det.symm).resolve_left (mul_ne_zero dn pn))⟩

end Draft

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

namespace Draft

omit [CharP K 2] in
private theorem dmul {A B:K[X]} {i j:ℕ} (a:A.natDegree≤ i) (b:B.natDegree≤ j):
    (A*B).natDegree≤ i+j:=natDegree_mul_le.trans (Nat.add_le_add a b)

omit [CharP K 2] in
private theorem proj {N A B:K[X]} {μ:K} {t:ℕ}
    (a:A.natDegree≤ t) (b:B.natDegree≤ t):
    (C μ*A+N*(B+A.derivative)).natDegree≤N.natDegree+t:=by
  apply natDegree_add_le_of_degree_le
  · have d:=dmul (le_refl (C μ).natDegree) a
    rw [natDegree_C] at d
    omega
  apply dmul le_rfl
  exact natDegree_add_le_of_degree_le b ((natDegree_derivative_le A).trans (by omega))

omit [CharP K 2] in
private theorem down {R p A:K[X]} {t w:ℕ}
    (rn:R≠0) (dr:w≤ R.natDegree) (dw:R.natDegree≤ w+t)
    (a:A.natDegree≤ w+t) (e:A=R*p):
    R.natDegree+p.natDegree≤ w+t∧p.natDegree≤ t:=by
  have sm:R.natDegree+p.natDegree≤ w+t:=by
    by_cases pn:p=0
    · simpa [pn] using dw
    rwa [←natDegree_mul rn pn,←e]
  exact ⟨sm,by omega⟩

omit [CharP K 2] in
private theorem down_step {R δ p q A:K[X]} {t w:ℕ}
    (rn:R≠0) (dr:w+δ.natDegree≤ R.natDegree) (dw:R.natDegree≤ w+t)
    (dq:δ.natDegree+q.natDegree≤ w+t)
    (a:A.natDegree≤ w+t) (e:A=R*p+δ*q):
    R.natDegree+p.natDegree≤ w+t:=by
  have d:=(natDegree_sub_le A (δ*q)).trans
    (max_le a ((natDegree_mul_le (p:=δ) (q:=q)).trans dq))
  exact (down rn (show w≤ R.natDegree by omega) dw d (by rw [e,add_sub_cancel_right])).1
omit [CharP K 2] in
private theorem degree_top {δ p A:K[X]} {t:ℕ}
    (dn:δ≠0) (dt:δ.natDegree≤ t)
    (a:A.natDegree≤ t) (e:A=δ*p):
    δ.natDegree+p.natDegree≤ t:=by
  by_cases pn:p=0
  · rw [pn,natDegree_zero,add_zero]
    exact dt
  rwa [←natDegree_mul dn pn,←e]

omit [CharP K 2] in
private theorem degree_step {δ R p q A:K[X]} {t w:ℕ}
    (dn:δ≠0) (dr:R.natDegree≤ w+δ.natDegree)
    (dp:δ.natDegree+p.natDegree≤ t)
    (a:A.natDegree≤ w+t) (e:A=R*p+δ*q):
    δ.natDegree+q.natDegree≤ w+t:=by
  apply degree_top (A:=A-R*p) dn (by omega) _ (by rw [e,add_sub_cancel_left])
  have d:=dmul dr (le_refl p.natDegree)
  exact (natDegree_sub_le _ _).trans (max_le a (by omega))

end Draft

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

theorem Raw.even_of_zero {N a b c δ R w4 w2 w1 w0 p q r s:K[X]} {μ:K}
    (u:Raw N a b c δ R w4 0 w2 w1 w0 p q r s μ)
    (nn:N≠0):w1=0:=by
  apply mul_left_cancel₀ nn
  apply mul_left_cancel₀ u.nz
  have e:=u.c3
  rw [mul_zero] at e
  linear_combination p*u.c1 - r*e+δ*u.pair - (r*δ*q)*CharTwo.two_eq_zero (R:=K[X])

theorem even_equations {a b c w4 w2 w0:K[X]} {f:BiPoly K}
    (wn:quartic a b c*dXBi (Wform w4 0 w2 0 w0)+f*(Wform w4 0 w2 0 w0).derivative=
      dXBi (quartic a b c)*Wform w4 0 w2 0 w0+(Wform w4 0 w2 0 w0)^2):
    (a*w4).derivative=w4^2∧(a*w2+b*w4).derivative=0 ∧
    (a*w0+b*w2+c*w4).derivative=w2^2∧(b*w0+c*w2).derivative=0:=by
  have we:Wform w4 0 w2 0 w0=quartic w4 w2 w0:=by
    simp only [Wform,quartic,map_zero,zero_mul,add_zero]
  rw [we,quartic_derivative,mul_zero,add_zero] at wn
  have d:dXBi (quartic a b c*quartic w4 w2 w0)=(quartic w4 w2 w0)^2:=by
    rw [dXBi_mul]
    linear_combination wn +
      (dXBi (quartic a b c)*quartic w4 w2 w0)*CharTwo.two_eq_zero (R:=BiPoly K)
  have ex:quartic a b c*quartic w4 w2 w0 =
       C (a*w4)*X^8+C (a*w2+b*w4)*X^6+C (a*w0+b*w2+c*w4)*X^4+
       C (b*w0+c*w2)*X^2+C (c*w0):=by
    simp only [quartic,map_add,map_mul]
    ring
  have sq:(quartic w4 w2 w0)^2=C (w4^2)*X^8+C (w2^2)*X^4+C (w0^2):=by
    rw [quartic,add_pow_char _ _ 2,add_pow_char _ _ 2]
    simp only [map_pow]
    ring
  rw [ex,sq] at d
  have ev (n:ℕ):=congrArg (fun P:BiPoly K=> P.coeff n) d
  refine ⟨?_,?_,?_,?_⟩
  · have v:=ev 8
    norm_num only [coeff_dXBi,coeff_add,coeff_C_mul_X_pow,coeff_C,↓reduceIte,zero_add,add_zero] at v
    exact v
  · have v:=ev 6
    norm_num only [coeff_dXBi,coeff_add,coeff_C_mul_X_pow,coeff_C,↓reduceIte,zero_add,add_zero] at v
    exact v
  · have v:=ev 4
    norm_num only [coeff_dXBi,coeff_add,coeff_C_mul_X_pow,coeff_C,↓reduceIte,zero_add,add_zero] at v
    exact v
  · have v:=ev 2
    norm_num only [coeff_dXBi,coeff_add,coeff_C_mul_X_pow,coeff_C,↓reduceIte,zero_add,add_zero] at v
    exact v

private theorem sqd (p:K[X]):(p^2).derivative=0:=by
  rw [derivative_sq,CharTwo.two_eq_zero (R:=K),map_zero,zero_mul,zero_mul]

private theorem vanish {M N U:K[X]} {μ:K} (mn:M∣N) (mu:M∣U)
    (nd:N.derivative=C μ) (mz:μ≠0) (du:U.derivative=0)
    (small:U.natDegree<2*M.natDegree):U=0:=by
  have dv:M^2∣N*U:=by rw [sq];exact mul_dvd_mul mn mu
  obtain ⟨V,hV⟩:=dv
  have d:=congrArg derivative hV
  rw [derivative_mul,nd,du,mul_zero,add_zero,derivative_mul,sqd,zero_mul,zero_add] at d
  by_contra un
  have h:=natDegree_le_of_dvd (show M^2∣C μ*U from ⟨_,d⟩)
    (mul_ne_zero (C_ne_zero.mpr mz) un)
  rw [natDegree_pow,natDegree_mul (C_ne_zero.mpr mz) un,natDegree_C,zero_add] at h
  exact (not_le_of_gt small) h

theorem proportional {N M a b c w4 w2 w0:K[X]} {f:BiPoly K} {μ:K}
    (nd:N.derivative=C μ) (mz:μ≠0) (an:a≠0) (ab:(a*b).derivative≠0)
    (wn:quartic a b c*dXBi (Wform w4 0 w2 0 w0)+f*(Wform w4 0 w2 0 w0).derivative=
      dXBi (quartic a b c)*Wform w4 0 w2 0 w0+(Wform w4 0 w2 0 w0)^2)
    (mn:M∣N) (mb:M∣b) (mw:M∣w2)
    (s1:a.natDegree+w2.natDegree<2*M.natDegree)
    (s2:b.natDegree+w4.natDegree<2*M.natDegree):
    a*w2=b*w4∧a*w0=c*w4:=by
  obtain ⟨top,du,mid,lo⟩:=even_equations wn
  have un:=vanish mn (dvd_add (dvd_mul_of_dvd_right mw a) (dvd_mul_of_dvd_left mb w4))
    nd mz du ((natDegree_add_le _ _).trans_lt (max_lt (natDegree_mul_le.trans_lt s1)
      (natDegree_mul_le.trans_lt s2)))
  have aw:=(eq_neg_of_add_eq_zero_left un).trans (CharTwo.neg_eq _)
  have f1:(a*w0+c*w4).derivative=0:=by
    have d:a^2*(a*w0+b*w2+c*w4)=a^2*(a*w0+c*w4)+b^2*(a*w4):=by
      linear_combination a*b*aw
    have z:=congrArg derivative d
    rw [derivative_mul,sqd,zero_mul,zero_add,mid,map_add,
        derivative_mul,sqd,zero_mul,zero_add,
        derivative_mul (f:=b^2),sqd,zero_mul,zero_add,top] at z
    apply mul_left_cancel₀ (pow_ne_zero 2 an)
    linear_combination -z+(a*w2+b*w4)*aw
  have d:a*b*(a*w0+c*w4)=a^2*(b*w0+c*w2):=by
    linear_combination -(a*c)*aw
  have z:=congrArg derivative d
  rw [derivative_mul,f1,mul_zero,add_zero,derivative_mul (f:=a^2),sqd,zero_mul,lo,
    mul_zero,zero_add] at z
  exact ⟨aw,(eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp z).resolve_left ab)).trans
    (CharTwo.neg_eq _)⟩

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
