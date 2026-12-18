import ProximityPrize.SubmissionBinaryLower.BlockDarbouxDivide51
import ProximityPrize.SubmissionBinaryLower.B6401ContactKerD
import Mathlib.Algebra.Polynomial.HasseDeriv
set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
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
 ·rw [CharTwo.natCast_eq_mod (n+1),e,Nat.cast_zero,mul_zero]
 ·rw [CharTwo.natCast_eq_mod (n+1+1),e,Nat.cast_zero,mul_zero,zero_mul]
private theorem dx2 (P:BiPoly K):dXBi (dXBi P)=0:=by
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro k
 rw [coeff_dXBi,coeff_dXBi,coeff_zero]
 ext n
 rw [coeff_derivative,coeff_derivative,coeff_zero,←Nat.cast_succ,←Nat.cast_succ]
 rcases (show (n+1)%2=0∨(n+1+1)%2=0 by omega) with e|e
 ·rw [CharTwo.natCast_eq_mod (n+1),e,Nat.cast_zero,mul_zero]
 ·rw [CharTwo.natCast_eq_mod (n+1+1),e,Nat.cast_zero,mul_zero,zero_mul]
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
 ·rw [hk,coeff_dXBi,coeff_C_zero,coeff_C_zero]
 ·rw [coeff_dXBi,coeff_C_of_ne_zero hk,derivative_zero,coeff_C_of_ne_zero hk]
omit [CharP K 2] in
private theorem dxzero:dXBi (0:BiPoly K)=0:=by
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro k
 rw [coeff_dXBi,coeff_zero,derivative_zero]
def quartic (a b c:K[X]):BiPoly K:=C a*X^4+C b*X^2+C c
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
theorem quartic_dx (a b c:K[X]):
  dXBi (quartic a b c)=quartic a.derivative b.derivative c.derivative:=by
 have powdx (n:ℕ):dXBi (X^n:BiPoly K)=0:=by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  rw [coeff_dXBi,coeff_X_pow,coeff_zero]
  split <;> simp
 simp only [quartic,dXBi_add,dXBi_mul,dxC,powdx,mul_zero,add_zero]
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial B6401ContactKerD
open scoped Classical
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
 ·rw [CharTwo.natCast_eq_mod (n+1),e,Nat.cast_zero,mul_zero]
 ·rw [CharTwo.natCast_eq_mod (n+1+1),e,Nat.cast_zero,mul_zero,zero_mul]
theorem dx2 (P:BiPoly K):dXBi (dXBi P)=0:=by
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro k
 rw [coeff_dXBi,coeff_dXBi,coeff_zero]
 ext n
 rw [coeff_derivative,coeff_derivative,coeff_zero,←Nat.cast_succ,←Nat.cast_succ]
 rcases (show (n+1)%2=0∨(n+1+1)%2=0 by omega) with e|e
 ·rw [CharTwo.natCast_eq_mod (n+1),e,Nat.cast_zero,mul_zero]
 ·rw [CharTwo.natCast_eq_mod (n+1+1),e,Nat.cast_zero,mul_zero,zero_mul]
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
 ·rw [Finset.sum_eq_single j]
  ·simp
  ·intro k _ hne;simp [hne]
  ·intro hnot;exact absurd hj hnot
 ·have h0:g.coeff j=0:=by simpa [mem_support_iff] using hj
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
variable (u:Jet51 h f B g)
include u
omit u in
theorem square_of_flat (root: ∀ a:K[X],a.derivative=0 → ∃ z,a=z^2)
  (A:BiPoly K) (ay:A.derivative=0) (ax:dXBi A=0): ∃ U,A=U^2:=by
 have term: ∀ n:ℕ, ∃ U:BiPoly K,monomial n (A.coeff n)=U^2:=by
  intro n
  by_cases pn:n%2=0
  ·have h:=congrArg (·.coeff n) ax
   rw [coeff_dXBi,coeff_zero] at h
   obtain ⟨z,e⟩:=root _ h
   exact ⟨monomial (n/2) z,by rw [pow_two,monomial_mul_monomial,show n/2+n/2=n by omega,e,pow_two]⟩
  ·have h:=congrArg (·.coeff (n-1)) ay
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
end Jet51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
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
end
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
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
variable (d:Draft N a b c δ R w4 w3 w2 w1 w0 p q r s μ)
end Draft
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6401ContactKerD
namespace Draft
end Draft
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6401ContactKerD
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
