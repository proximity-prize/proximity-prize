import ProximityPrize.SubmissionBinaryLower.B6401QuotInterp
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.FieldTheory.Separable
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by omega)
set_option Elab.async false
set_option linter.all false
section
section
namespace ProximityPrize.SubmissionBinaryLower.fl6
open Polynomial ubi
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
local notation (priority:=high) "X" => Polynomial.X
lemma hSJ{R:Type*} [CommRing R](f g:R[X])(a:R)(d s:ℕ)
  (b:f.natDegree=d)(dg:g.natDegree<=s):
  (taylor a f).resultant (taylor a g) d s=f.resultant g d s:=by
 obtain⟨k,e⟩:=Nat.exists_eq_add_of_le dg
 have j:(taylor a f).natDegree=d:=(natDegree_taylor _ _).trans b
 have c:(taylor a g).natDegree=g.natDegree:=natDegree_taylor _ _
 conv_lhs=>arg 4;rw[e,<-c]
 conv_rhs=>arg 4;rw[e]
 rw[resultant_add_right_deg _ _ _ _ k le_rfl,resultant_add_right_deg _ _ _ _ k le_rfl]
 have h:(taylor a f).coeff d=f.coeff d:=by
  calc
   _=(taylor a f).leadingCoeff:=by rw[<-j,coeff_natDegree]
   _=f.leadingCoeff:=leadingCoeff_taylor _ _
   _=_:=by rw[<-coeff_natDegree,b]
 have e:=resultant_taylor f g a
 rw[natDegree_taylor,natDegree_taylor,b] at e
 rw[h,c,e]
variable {K:Type*} [Field K] [CharP K 2]
end ProximityPrize.SubmissionBinaryLower.fl6
end
section
namespace ProximityPrize.SubmissionBinaryLower.sY
open Polynomial ubi ubw
open scoped Classical
set_option maxHeartbeats 1200000
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type*} [Field K]
end ProximityPrize.SubmissionBinaryLower.sY
end
section
namespace ProximityPrize.SubmissionBinaryLower.sY
open Polynomial ubi ubw
open scoped BigOperators Classical
set_option maxHeartbeats 900000
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type*} [Field K]
end ProximityPrize.SubmissionBinaryLower.sY
end
section
namespace ProximityPrize.SubmissionBinaryLower.sY
open Polynomial ubi ubw
set_option maxHeartbeats 900000
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
end ProximityPrize.SubmissionBinaryLower.sY
end
section
namespace ProximityPrize.SubmissionBinaryLower.BE
open Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 1200000
local notation (priority:=high) "X" => Polynomial.X
local notation "PP" R=>Polynomial (Polynomial R)
section Ring
variable {R:Type*} [CommRing R]
def avb(d:ℕ)(P:PP R):Prop:=
 ∀ k j,k+j≠d->(P.coeff k).coeff j=0
noncomputable def aTl:(PP R)→+*R[X]:=mapRingHom (evalRingHom 1)
noncomputable def homogenize (d:ℕ)(p:R[X]):PP R:=
 ∑ k∈Finset.range (d+1),monomial k (monomial (d-k) (p.coeff k))
lemma fte(d k j:ℕ)(p:R[X]):
  ((homogenize d p).coeff k).coeff j=if k+j=d then p.coeff k else 0:=by
 classical
 unfold homogenize
 simp only[finsetSum_coeff,coeff_monomial]
 by_cases a:k∈Finset.range (d+1)
 ·rw[Finset.sum_eq_single k]
  ·have h:k<=d:=Nat.lt_succ_iff.mp (Finset.mem_range.mp a)
   by_cases e:k+j=d
   ·have:d-k=j:=by omega
    simp[e,this]
   ·have:d-k≠j:=by omega
    simp[e,this]
  ·intro i _ b
   simp[b]
  ·exact fun e=>False.elim (e a)
 ·have h: ¬k+j=d:=by
   simp only[Finset.mem_range,not_lt] at a
   omega
  rw[if_neg h]
  apply Finset.sum_eq_zero
  intro i c
  have b:i≠k:=fun e=>a (e ▸ c)
  simp[b]
lemma efB(d:ℕ)(p:R[X]):avb d (homogenize d p):=by
 intro k j a
 rw[fte,if_neg a]
lemma cLl{d:ℕ}{P:PP R}
  (a:avb d P)(k:ℕ):
  (aTl P).coeff k=if k<=d then (P.coeff k).coeff (d-k) else 0:=by
 change (P.map (evalRingHom 1)).coeff k=_
 rw[coeff_map]
 change (P.coeff k).eval 1=_
 by_cases h:k<=d
 ·rw[if_pos h]
  have e:P.coeff k=monomial (d-k) ((P.coeff k).coeff (d-k)):=by
   ext j
   by_cases e:j=d-k
   ·subst j
    simp
   ·have b:d-k≠j:=Ne.symm e
    rw[coeff_monomial,Finsupp.single_apply,if_neg b]
    exact a k j oQ
  conv_lhs=>rw[e]
  simp
 ·rw[if_neg h]
  have e:P.coeff k=0:=by
   ext j
   exact a k j oQ
  rw[e,eval_zero]
lemma hHq{P:PP R}{d:ℕ}(a:avb d P):(aTl P).natDegree<=d:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro k b
 rw[cLl a,if_neg oQ]
lemma hHr(d:ℕ)(p:R[X])(a:p.natDegree<=d):
  aTl (homogenize d p)=p:=by
 ext k
 rw[cLl (efB d p)]
 split_ifs with h
 ·rw[fte,if_pos oQ]
 ·exact(coeff_eq_zero_of_natDegree_lt oQ).symm
lemma hHs{P Q:PP R}{d:ℕ}
  (b:avb d P)(c:avb d Q)(e:aTl P=aTl Q):P=Q:=by
 ext k j
 by_cases h:k+j=d
 ·have a:=congrArg (fun p:R[X]=>p.coeff k) e
  rw[cLl b,cLl c,
   if_pos oQ,if_pos oQ,show d-k=j by omega] at a
  exact a
 ·rw[b k j h,c k j h]
lemma u7S{P Q:PP R}{d e:ℕ}
  (l:avb d P)(m:avb e Q):avb (d+e) (P*Q):=by
 intro k j h
 rw[coeff_mul,finsetSum_coeff]
 apply Finset.sum_eq_zero
 intro f n
 have c:=Finset.mem_antidiagonal.mp n
 rw[coeff_mul]
 apply Finset.sum_eq_zero
 intro g o
 have b:=Finset.mem_antidiagonal.mp o
 by_cases a:f.1+g.1=d
 ·rw[m f.2 g.2 oQ,mul_zero]
 ·rw[l f.1 g.1 a,zero_mul]
end Ring
end ProximityPrize.SubmissionBinaryLower.BE
end
section
namespace ProximityPrize.SubmissionBinaryLower.sY
open Polynomial
open scoped Classical
set_option maxHeartbeats 1100000
variable {K:Type*} [Field K] [CharP K 2]
lemma ukK(a:K[X]):a.derivative.derivative=0:=by
 ext n
 rw[coeff_derivative,coeff_derivative,coeff_zero]
 rcases Nat.mod_two_eq_zero_or_one n with b | c
 ·have h:((n+1+1:ℕ):K)=0:=(CharP.cast_eq_zero_iff K 2 _).mpr oQ
  simp only[Nat.cast_add,Nat.cast_one] at h
  simp[h]
 ·have h:((n+1:ℕ):K)=0:=(CharP.cast_eq_zero_iff K 2 _).mpr oQ
  simp only[Nat.cast_add,Nat.cast_one] at h
  simp[h]
noncomputable def denominator (a:K[X]):K[X]:=
 a/EuclideanDomain.gcd a a.derivative
lemma uta(a:K[X])(e:a≠0):
  denominator a≠0/\denominator a*a.derivative=(denominator a).derivative*a:=by
 let g:=EuclideanDomain.gcd a a.derivative
 have d:g∣a:=EuclideanDomain.gcd_dvd_left _ _
 have j:g∣a.derivative:=EuclideanDomain.gcd_dvd_right _ _
 have l:g≠0:=fun z=>e (by simpa [z] using d)
 have b:g*denominator a=a:=EuclideanDomain.mul_div_cancel' l d
 have f:=congrArg derivative (EuclideanDomain.gcd_eq_gcd_ab a a.derivative)
 simp only[derivative_add,derivative_mul,ukK,zero_mul,zero_add] at f
 have k:g∣g.derivative:=by
  rw[f]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left j _) (dvd_mul_of_dvd_left d _))
   (dvd_mul_of_dvd_left j _)
 have n:g.derivative=0:=by
  by_cases h:g.natDegree=0
  ·exact derivative_of_natDegree_zero h
  by_contra m
  exact((Nat.not_le_of_lt (natDegree_derivative_lt h))
   (natDegree_le_of_dvd k m))
 have c:=congrArg derivative b
 rw[derivative_mul,n,zero_mul,zero_add] at c
 constructor
 ·intro z
  apply e
  rw[<-b,z,mul_zero]
 ·calc
   denominator a*a.derivative=denominator a*(g*(denominator a).derivative):=
    congrArg (denominator a * ·) c.symm
   _=(denominator a).derivative*(g*denominator a):=by ring
   _=(denominator a).derivative*a:=congrArg ((denominator a).derivative * ·) b
end ProximityPrize.SubmissionBinaryLower.sY
end
section
namespace ProximityPrize.SubmissionBinaryLower.BE
open Polynomial sY
open scoped Classical
set_option maxHeartbeats 800000
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
lemma ueT(a:K[X])(c:a≠0):
  IsCoprime (denominator a) (denominator a).derivative:=by
 let g:=EuclideanDomain.gcd a a.derivative
 have d:g∣a:=EuclideanDomain.gcd_dvd_left _ _
 have e:g≠0:=fun z=>c (by simpa [z] using d)
 have b:g*denominator a=a:=EuclideanDomain.mul_div_cancel' e d
 obtain⟨dn,rel⟩:=uta a c
 have f:g*(denominator a).derivative=a.derivative:=by
  apply mul_left_cancel₀ dn
  calc
   _=(denominator a).derivative*(g*denominator a):=by ring
   _=(denominator a).derivative*a:=by rw[b]
   _=_:=rel.symm
 refine⟨EuclideanDomain.gcdA a a.derivative,EuclideanDomain.gcdB a a.derivative,?_⟩
 apply mul_left_cancel₀ e
 calc
  _=a*EuclideanDomain.gcdA a a.derivative +
   a.derivative*EuclideanDomain.gcdB a a.derivative:=by
    rw[mul_add]
    nth_rewrite 1 [mul_comm (EuclideanDomain.gcdA a a.derivative)]
    nth_rewrite 1 [mul_comm (EuclideanDomain.gcdB a a.derivative)]
    rw[<-mul_assoc,<-mul_assoc,b,f]
  _=g:=(EuclideanDomain.gcd_eq_gcd_ab _ _).symm
  _=_:=(mul_one _).symm
end ProximityPrize.SubmissionBinaryLower.BE
end
section
namespace ProximityPrize.SubmissionBinaryLower.VE
open Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
lemma unR(P Q:K[X]):
  hasseDeriv 2 (P*Q)=hasseDeriv 2 P*Q+P.derivative*Q.derivative+P*hasseDeriv 2 Q:=by
 rw[hasseDeriv_mul]
 have e:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[e]
 simp[hasseDeriv_zero,hasseDeriv_one]<;>ring
lemma RA(P:K[X]):(P^2).derivative=0:=by
 rw[pow_two,derivative_mul,mul_comm (derivative P) P]
 exact CharTwo.add_self_eq_zero _
lemma ulk(P:K[X]):hasseDeriv 2 (P^2)=(P.derivative)^2:=by
 rw[pow_two,unR]
 have a:(2:K[X])=0:=CharP.cast_eq_zero _ 2
 linear_combination a*P*hasseDeriv 2 P
lemma ufG(P:K[X]):(P^4).derivative=0:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul,RA]
lemma uku(P:K[X]):hasseDeriv 2 (P^4)=0:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul,ulk,RA]
 simp
noncomputable def op (a κ J:K[X]):K[X]:=
 a^2*hasseDeriv 2 J+(a*a.derivative+κ*a^2)*J.derivative+
  (a*hasseDeriv 2 a+a.derivative^2+κ*a*a.derivative)*J
lemma op_add(a κ U V:K[X]):op a κ (U+V)=op a κ U+op a κ V:=by
 unfold op
 rw[map_add,derivative_add]
 ring
lemma ukk(a κ U V:K[X])(d:U.derivative=0)(h:hasseDeriv 2 U=0):
  op a κ (U*V)=U*op a κ V:=by
 unfold op
 simp only[unR,derivative_mul,d,h,zero_mul,zero_add]
 ring
lemma eg9(a κ U V:K[X])(h:U^4∣V):U^4∣op a κ V:=by
 obtain⟨Q,e⟩:=h
 rw[e,ukk a κ _ _ (ufG U) (uku U)]
 exact dvd_mul_right _ _
lemma a6w(a κ M:K[X])(h:hasseDeriv 2 M=κ*M.derivative):
  op a κ (a*M)=0:=by
 unfold op
 rw[unR,derivative_mul,h]
 have b:(2:K[X])=0:=CharP.cast_eq_zero _ 2
 linear_combination b*(a^2*hasseDeriv 2 a*M+a^2*a.derivative*M.derivative+
  κ*a^2*a.derivative*M+a*a.derivative^2*M+κ*a^3*M.derivative)
lemma ccd(a κ J:K[X])(T D:ℕ)
  (d:a.natDegree<=T)(r:κ.natDegree<=0)(e:J.natDegree<=D):
  (op a κ J).natDegree<=2*T+D:=by
 have f:=(natDegree_derivative_le a).trans (Nat.sub_le _ _) |>.trans d
 have q:=(natDegree_hasseDeriv_le a 2).trans (Nat.sub_le _ _) |>.trans d
 have s:=(natDegree_derivative_le J).trans (Nat.sub_le _ _) |>.trans e
 have t:=(natDegree_hasseDeriv_le J 2).trans (Nat.sub_le _ _) |>.trans e
 have o:=natDegree_pow_le_of_le 2 d
 have j:(κ*a^2).natDegree<=2*T:=natDegree_mul_le.trans oQ
 have k:(κ*a*a.derivative).natDegree<=2*T:=by
  have p:(κ*a).natDegree<=T:=natDegree_mul_le.trans oQ
  exact natDegree_mul_le.trans oQ
 have b:(a*a.derivative).natDegree<=2*T:=natDegree_mul_le.trans oQ
 have c:(a*hasseDeriv 2 a).natDegree<=2*T:=natDegree_mul_le.trans oQ
 have g:(a*a.derivative+κ*a^2).natDegree<=2*T:=(natDegree_add_le _ _).trans (max_le b j)
 have h:(a*hasseDeriv 2 a+a.derivative^2+κ*a*a.derivative).natDegree<=2*T:=by
  apply(natDegree_add_le _ _).trans
  exact max_le ((natDegree_add_le _ _).trans (max_le c (natDegree_pow_le_of_le 2 f))) k
 have l:(a^2*hasseDeriv 2 J).natDegree<=2*T+D:=natDegree_mul_le.trans oQ
 have m:((a*a.derivative+κ*a^2)*J.derivative).natDegree<=2*T+D:=natDegree_mul_le.trans oQ
 have n:((a*hasseDeriv 2 a+a.derivative^2+κ*a*a.derivative)*J).natDegree<=2*T+D:=
  natDegree_mul_le.trans oQ
 unfold op
 exact(natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le l m)) n)
end ProximityPrize.SubmissionBinaryLower.VE
end
section
namespace ProximityPrize.SubmissionBinaryLower.VE
open Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 2100000
set_option maxRecDepth 5000
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
lemma hS0(δ:K[X])(x:K)
  (b:δ.eval x=0)(a:δ.derivative=0):
  (X-C x)^2∣δ:=by
 obtain⟨p,h⟩:=dvd_iff_isRoot.mpr (show IsRoot δ x from b)
 have c:=congrArg (fun q:K[X]=>q.eval x) a
 rw[h,derivative_mul] at c
 have d:p.eval x=0:=by simpa using c
 obtain⟨q,hq⟩:=dvd_iff_isRoot.mpr (show IsRoot p x from d)
 refine⟨q,?_⟩
 rw[h,hq,pow_two,mul_assoc]
lemma l7x(a b c δ B:K[X])(x y:K)
  (e:B.eval x=δ.eval x*y)(m:b.eval x=0)
  (g:(X-C x)^3∣a*(C y)^4+b*(C y)^2+c):
  (X-C x)^3∣a*B^4+δ^2*(b*B^2+c*δ^2):=by
 let ℓ:=X-C x
 let q:=B-δ*C y
 have l:q.eval x=0:=by simp[q,e]
 have h:ℓ∣q:=dvd_iff_isRoot.mpr (show IsRoot q x from l)
 have j:ℓ∣b:=dvd_iff_isRoot.mpr (show IsRoot b x from m)
 have f:B=δ*C y+q:=by unfold q;ring
 have δtwo:(δ*C y+q)^2=(δ*C y)^2+q^2:=add_pow_char _ _ 2
 have δfour:(δ*C y+q)^4=(δ*C y)^4+q^4:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,δtwo,add_pow_char _ _ 2,<-pow_mul,<-pow_mul]
 have k:a*B^4+δ^2*(b*B^2+c*δ^2)=
   δ^4*(a*(C y)^4+b*(C y)^2+c)+a*q^4+δ^2*(b*q^2):=by
  rw[f,δtwo,δfour]
  ring
 have d:ℓ^3∣b*q^2:=by
  rw[show ℓ^3=ℓ*ℓ^2 by ring]
  exact mul_dvd_mul j (pow_dvd_pow_of_dvd h _)
 rw[k]
 exact dvd_add (dvd_add (dvd_mul_of_dvd_right g _)
  (dvd_mul_of_dvd_right ((pow_dvd_pow ℓ (by decide:3<=4)).trans (pow_dvd_pow_of_dvd h 4)) _))
  (dvd_mul_of_dvd_right d _)
lemma iNM(a b c δ B M κ:K[X])(e:hasseDeriv 2 M=κ*M.derivative)
  (δflat:δ.derivative=0):
  op a κ (M*(a*B^4+δ^2*(b*B^2+c*δ^2)))=
   δ^2*op a κ (M*(b*B^2+c*δ^2)):=by
 have f:M*(a*B^4+δ^2*(b*B^2+c*δ^2))=
   B^4*(a*M)+δ^2*(M*(b*B^2+c*δ^2)):=by ring
 have d:hasseDeriv 2 (δ^2)=0:=by rw[ulk,δflat];simp
 rw[f,op_add,ukk _ _ (B^4) _ (ufG B) (uku B),a6w a κ M e,
  mul_zero,zero_add,ukk _ _ (δ^2) _ (RA δ) d]
lemma u42(a b c δ B M κ:K[X])(m:hasseDeriv 2 M=κ*M.derivative)
  (δflat:δ.derivative=0)(x y:K)(j:M.eval x=0)
  (d:B.eval x=δ.eval x*y)(p:b.eval x=0)
  (f:(X-C x)^3∣a*(C y)^4+b*(C y)^2+c):
  (X-C x)^4∣op a κ (M*(b*B^2+c*δ^2)):=by
 let ℓ:=X-C x
 have n:ℓ∣M:=dvd_iff_isRoot.mpr (show IsRoot M x from j)
 by_cases e:δ.eval x=0
 ·have r:B.eval x=0:=by simp[d,e]
  have q:ℓ∣B:=dvd_iff_isRoot.mpr (show IsRoot B x from r)
  have s:ℓ∣b:=dvd_iff_isRoot.mpr (show IsRoot b x from p)
  have k:ℓ^3∣b*B^2:=by
   rw[show ℓ^3=ℓ*ℓ^2 by ring]
   exact mul_dvd_mul s (pow_dvd_pow_of_dvd q 2)
  have l:ℓ^3∣c*δ^2:=by
   apply dvd_mul_of_dvd_right
   apply(pow_dvd_pow ℓ (by decide:3<=4)).trans
   rw[show ℓ^4=(ℓ^2)^2 by ring]
   exact pow_dvd_pow_of_dvd (hS0 δ x e δflat) 2
  apply eg9
  rw[show ℓ^4=ℓ*ℓ^3 by ring]
  exact mul_dvd_mul n (dvd_add k l)
 ·have g:IsCoprime ℓ δ:=(irreducible_X_sub_C x).coprime_iff_not_dvd.mpr
   (fun h=>e (dvd_iff_isRoot.mp h))
  have t:ℓ^4∣M*(a*B^4+δ^2*(b*B^2+c*δ^2)):=by
   rw[show ℓ^4=ℓ*ℓ^3 by ring]
   exact mul_dvd_mul n (l7x a b c δ B x y d p f)
  have o:=eg9 a κ ℓ _ t
  rw[iNM a b c δ B M κ m δflat] at o
  exact(show IsCoprime (ℓ^4) (δ^2) from g.pow).dvd_of_dvd_mul_left o
end ProximityPrize.SubmissionBinaryLower.VE
end
section
namespace ProximityPrize.SubmissionBinaryLower.VE
open Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
lemma uif(P:K[X]):(P.comp (X^2)).derivative=0:=by
 rw[derivative_comp,RA,zero_mul]
lemma eib(b c:K[X]):
  (b.comp (X^2)+X*c.comp (X^2)).derivative=c.comp (X^2):=by
 rw[derivative_add,derivative_mul,uif,uif,
  derivative_X,one_mul,mul_zero,add_zero,zero_add]
end ProximityPrize.SubmissionBinaryLower.VE
end
namespace ProximityPrize.SubmissionBinaryLower.VE
open Polynomial sY BE
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
lemma u6m(a:K[X])(f:a≠0):
  ∃ g:K[X],g≠0/\g.derivative=0/\g*denominator a=a:=by
 let d:=denominator a
 let g:=EuclideanDomain.gcd a a.derivative
 have j:g∣a:=EuclideanDomain.gcd_dvd_left _ _
 have k:g≠0:=fun z=>f (by simpa [z] using j)
 have b:g*d=a:=EuclideanDomain.mul_div_cancel' k j
 obtain⟨dn,rel⟩:=uta a f
 have l:d*a.derivative=d.derivative*a:=rel
 have h:=congrArg derivative b
 rw[derivative_mul] at h
 have c:g.derivative=0:=by
  have zero:g.derivative*d*d=0:=by
   have e:d.derivative*(g*d)=d.derivative*a:=congrArg (d.derivative * ·) b
   linear_combination d*h+l-e
  exact((mul_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right dn)).resolve_right dn)
 exact⟨g,k,c,b⟩
end VE
namespace ujV
open Polynomial VE
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
lemma l7O{I:Type*} [Fintype I](x:I↪K)(y:I->K)
  (a c M κ:K[X])(p:hasseDeriv 2 M=κ*M.derivative)
  (k:κ.natDegree<=0)
  (b: ∀ i,(X-C (x i))^3∣a*(C (y i))^4+c)
  (o: ∀ i,M.eval (x i)=0)
  (n:2*a.natDegree+M.natDegree+c.natDegree<4*Fintype.card I):
  op a κ (M*c)=0:=by
 classical
 let u (i:I):=X-C (x i)
 have f (i:I):(u i)^4∣op a κ (M*c):=by
  have r:u i∣M:=dvd_iff_isRoot.mpr (o i)
  have l:(u i)^4∣M*(a*(C (y i))^4+c):=by
   rw[show (u i)^4=u i*(u i)^3 by ring]
   exact mul_dvd_mul r (b i)
  have g:=eg9 a κ (u i) _ l
  rw[show M*(a*(C (y i))^4+c)=(C (y i))^4*(a*M)+M*c by ring,
   op_add,ukk _ _ _ _ (ufG _) (uku _),a6w _ _ _ p,
   mul_zero,zero_add] at g
  exact g
 have m:(∏ i:I,(u i)^4)∣op a κ (M*c):=by
  apply Finset.prod_dvd_of_coprime
  ·intro i _ j _ h
   exact(Polynomial.isCoprime_X_sub_C_of_isUnit_sub
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun e=>h (x.injective e))))).pow
  ·intro i _
   exact f i
 by_contra d
 have q:=natDegree_le_of_dvd m d
 rw[natDegree_prod _ _ (fun _ _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at q
 simp only[u,natDegree_pow,natDegree_X_sub_C,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at q
 have s:=ccd a κ (M*c) _ (M.natDegree+c.natDegree) le_rfl k natDegree_mul_le
 omega
end ujV
namespace uzq
open Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
local notation (priority:=high) "X" => Polynomial.X
variable {R:Type*} [CommRing R] [IsDomain R] [CharP R 2]
