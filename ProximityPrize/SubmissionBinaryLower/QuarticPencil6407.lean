import ProximityPrize.SubmissionBinaryLower.B6401QuotInterp
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.FieldTheory.Separable
set_option linter.all false




set_option Elab.async false
section
section
namespace ProximityPrize.SubmissionBinaryLower.B6407ShearOrdinate
open Polynomial B6401ContactKerD
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
local notation (priority := high) "X" => Polynomial.X
theorem slope_resultant_translation {R:Type*} [CommRing R] (f g:R[X]) (a:R) (d s:ℕ)
  (df:f.natDegree=d) (dg:g.natDegree≤ s):
  (taylor a f).resultant (taylor a g) d s=f.resultant g d s:=by
 obtain ⟨k,e⟩:=Nat.exists_eq_add_of_le dg
 have tf:(taylor a f).natDegree=d:=(natDegree_taylor _ _).trans df
 have tg:(taylor a g).natDegree=g.natDegree:=natDegree_taylor _ _
 conv_lhs=> arg 4;rw[e,←tg]
 conv_rhs=> arg 4;rw[e]
 rw[resultant_add_right_deg _ _ _ _ k le_rfl,resultant_add_right_deg _ _ _ _ k le_rfl]
 have lc:(taylor a f).coeff d=f.coeff d:=by
  calc
   _=(taylor a f).leadingCoeff:=by rw[←tf,coeff_natDegree]
   _=f.leadingCoeff:=leadingCoeff_taylor _ _
   _=_:=by rw[←coeff_natDegree,df]
 have e:=resultant_taylor f g a
 rw[natDegree_taylor,natDegree_taylor,df] at e
 rw[lc,tg,e]
variable {K:Type*} [Field K] [CharP K 2]
end ProximityPrize.SubmissionBinaryLower.B6407ShearOrdinate
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback
open Polynomial B6401ContactKerD B6401QuotInterp
open scoped Classical
set_option maxHeartbeats 1200000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K]
end ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback
open Polynomial B6401ContactKerD B6401QuotInterp
open scoped BigOperators Classical
set_option maxHeartbeats 900000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K]
end ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback
open Polynomial B6401ContactKerD B6401QuotInterp
set_option maxHeartbeats 900000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
end ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear
open Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 1200000
local notation (priority := high) "X" => Polynomial.X
local notation "PP" R => Polynomial (Polynomial R)
section Ring
variable {R:Type*} [CommRing R]
def Homogeneous (d:ℕ) (P:PP R):Prop:=
 ∀ k j,k+j≠d→(P.coeff k).coeff j=0
noncomputable def dehom:(PP R)→+*R[X]:=mapRingHom (evalRingHom 1)
noncomputable def homogenize (d:ℕ) (p:R[X]):PP R:=
 ∑ k∈Finset.range (d+1),monomial k (monomial (d-k) (p.coeff k))
theorem homogenize_coeff (d k j:ℕ) (p:R[X]):
  ((homogenize d p).coeff k).coeff j=if k+j=d then p.coeff k else 0:=by
 classical
 unfold homogenize
 simp only[finsetSum_coeff,coeff_monomial]
 by_cases hk:k∈Finset.range (d+1)
 ·rw[Finset.sum_eq_single k]
  ·have h:k≤ d:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
   by_cases e:k+j=d
   ·have:d-k=j:=by omega
    simp[e,this]
   ·have:d-k≠j:=by omega
    simp[e,this]
  ·intro i _ ne
   simp[ne]
  ·exact fun e=> False.elim (e hk)
 ·have h: ¬k+j=d:=by
   simp only[Finset.mem_range,not_lt] at hk
   omega
  rw[if_neg h]
  apply Finset.sum_eq_zero
  intro i hi
  have ne:i≠k:=fun e=> hk (e ▸ hi)
  simp[ne]
theorem homogeneous_homogenize (d:ℕ) (p:R[X]):Homogeneous d (homogenize d p):=by
 intro k j ne
 rw[homogenize_coeff,if_neg ne]
theorem eval_coeff_of_homogeneous {d:ℕ} {P:PP R}
  (hP:Homogeneous d P) (k:ℕ):
  (dehom P).coeff k=if k≤ d then (P.coeff k).coeff (d-k) else 0:=by
 change (P.map (evalRingHom 1)).coeff k=_
 rw[coeff_map]
 change (P.coeff k).eval 1=_
 by_cases h:k≤ d
 ·rw[if_pos h]
  have e:P.coeff k=monomial (d-k) ((P.coeff k).coeff (d-k)):=by
   ext j
   by_cases e:j=d-k
   ·subst j
    simp
   ·have ne:d-k≠j:=Ne.symm e
    rw[coeff_monomial,Finsupp.single_apply,if_neg ne]
    exact hP k j (by omega)
  conv_lhs=> rw[e]
  simp
 ·rw[if_neg h]
  have e:P.coeff k=0:=by
   ext j
   exact hP k j (by omega)
  rw[e,eval_zero]
theorem dehom_degree {P:PP R} {d:ℕ} (hP:Homogeneous d P):(dehom P).natDegree≤ d:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro k hk
 rw[eval_coeff_of_homogeneous hP,if_neg (by omega)]
theorem dehom_homogenize (d:ℕ) (p:R[X]) (hp:p.natDegree≤ d):
  dehom (homogenize d p)=p:=by
 ext k
 rw[eval_coeff_of_homogeneous (homogeneous_homogenize d p)]
 split_ifs with h
 ·rw[homogenize_coeff,if_pos (by omega)]
 ·exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
theorem dehom_inj_on {P Q:PP R} {d:ℕ}
  (hP:Homogeneous d P) (hQ:Homogeneous d Q) (e:dehom P=dehom Q):P=Q:=by
 ext k j
 by_cases h:k+j=d
 ·have eq:=congrArg (fun p:R[X]=> p.coeff k) e
  rw[eval_coeff_of_homogeneous hP,eval_coeff_of_homogeneous hQ,
   if_pos (by omega),if_pos (by omega),show d-k=j by omega] at eq
  exact eq
 ·rw[hP k j h,hQ k j h]
theorem homogeneous_mul {P Q:PP R} {d e:ℕ}
  (hp:Homogeneous d P) (hq:Homogeneous e Q):Homogeneous (d+e) (P*Q):=by
 intro k j bad
 rw[coeff_mul,finsetSum_coeff]
 apply Finset.sum_eq_zero
 intro uv hu
 have outer:=Finset.mem_antidiagonal.mp hu
 rw[coeff_mul]
 apply Finset.sum_eq_zero
 intro xy hx
 have inner:=Finset.mem_antidiagonal.mp hx
 by_cases a:uv.1+xy.1=d
 ·rw[hq uv.2 xy.2 (by omega),mul_zero]
 ·rw[hp uv.1 xy.1 a,zero_mul]
end Ring
end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback
open Polynomial
open scoped Classical
set_option maxHeartbeats 1100000
variable {K:Type*} [Field K] [CharP K 2]
theorem derivative_twice_zero (a:K[X]):a.derivative.derivative=0:=by
 ext n
 rw[coeff_derivative,coeff_derivative,coeff_zero]
 rcases Nat.mod_two_eq_zero_or_one n with even | odd
 ·have h:((n+1+1:ℕ):K)=0:=(CharP.cast_eq_zero_iff K 2 _).mpr (by omega)
  simp only[Nat.cast_add,Nat.cast_one] at h
  simp[h]
 ·have h:((n+1:ℕ):K)=0:=(CharP.cast_eq_zero_iff K 2 _).mpr (by omega)
  simp only[Nat.cast_add,Nat.cast_one] at h
  simp[h]
noncomputable def denominator (a:K[X]):K[X]:=
 a/EuclideanDomain.gcd a a.derivative
theorem denominator_nonzero_and_relation (a:K[X]) (an:a≠0):
  denominator a≠0∧denominator a*a.derivative=(denominator a).derivative*a:=by
 let g:=EuclideanDomain.gcd a a.derivative
 have ga:g∣a:=EuclideanDomain.gcd_dvd_left _ _
 have gd:g∣a.derivative:=EuclideanDomain.gcd_dvd_right _ _
 have gn:g≠0:=fun z=> an (by simpa [z] using ga)
 have fact:g*denominator a=a:=EuclideanDomain.mul_div_cancel' gn ga
 have eg:=congrArg derivative (EuclideanDomain.gcd_eq_gcd_ab a a.derivative)
 simp only[derivative_add,derivative_mul,derivative_twice_zero,zero_mul,zero_add] at eg
 have dg:g∣g.derivative:=by
  rw[eg]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left gd _) (dvd_mul_of_dvd_left ga _))
   (dvd_mul_of_dvd_left gd _)
 have zg:g.derivative=0:=by
  by_cases h:g.natDegree=0
  ·exact derivative_of_natDegree_zero h
  by_contra nz
  exact ((Nat.not_le_of_lt (natDegree_derivative_lt h))
   (natDegree_le_of_dvd dg nz))
 have rel:=congrArg derivative fact
 rw[derivative_mul,zg,zero_mul,zero_add] at rel
 constructor
 ·intro z
  apply an
  rw[←fact,z,mul_zero]
 ·calc
   denominator a*a.derivative=denominator a*(g*(denominator a).derivative):=
    congrArg (denominator a * ·) rel.symm
   _=(denominator a).derivative*(g*denominator a):=by ring
   _=(denominator a).derivative*a:=congrArg ((denominator a).derivative * ·) fact
end ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear
open Polynomial B6407ScaledShearPullback
open scoped Classical
set_option maxHeartbeats 800000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
theorem reduced_coprime (a:K[X]) (an:a≠0):
  IsCoprime (denominator a) (denominator a).derivative:=by
 let g:=EuclideanDomain.gcd a a.derivative
 have ga:g∣a:=EuclideanDomain.gcd_dvd_left _ _
 have gn:g≠0:=fun z=> an (by simpa [z] using ga)
 have fact:g*denominator a=a:=EuclideanDomain.mul_div_cancel' gn ga
 obtain ⟨dn,rel⟩:=denominator_nonzero_and_relation a an
 have gd:g*(denominator a).derivative=a.derivative:=by
  apply mul_left_cancel₀ dn
  calc
   _=(denominator a).derivative*(g*denominator a):=by ring
   _=(denominator a).derivative*a:=by rw[fact]
   _=_:=rel.symm
 refine ⟨EuclideanDomain.gcdA a a.derivative,EuclideanDomain.gcdB a a.derivative,?_⟩
 apply mul_left_cancel₀ gn
 calc
  _=a*EuclideanDomain.gcdA a a.derivative +
   a.derivative*EuclideanDomain.gcdB a a.derivative:=by
    rw[mul_add]
    nth_rewrite 1 [mul_comm (EuclideanDomain.gcdA a a.derivative)]
    nth_rewrite 1 [mul_comm (EuclideanDomain.gcdB a a.derivative)]
    rw[←mul_assoc,←mul_assoc,fact,gd]
  _=g:=(EuclideanDomain.gcd_eq_gcd_ab _ _).symm
  _=_:=(mul_one _).symm
end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407ExteriorHasse
open Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
theorem hasse2_mul (P Q:K[X]):
  hasseDeriv 2 (P*Q)=hasseDeriv 2 P*Q+P.derivative*Q.derivative+P*hasseDeriv 2 Q:=by
 rw[hasseDeriv_mul]
 have e:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
 rw[e]
 simp[hasseDeriv_zero,hasseDeriv_one]<;>ring
theorem derivative_square (P:K[X]):(P^2).derivative=0:=by
 rw[pow_two,derivative_mul,mul_comm (derivative P) P]
 exact CharTwo.add_self_eq_zero _
theorem hasse2_square (P:K[X]):hasseDeriv 2 (P^2)=(P.derivative)^2:=by
 rw[pow_two,hasse2_mul]
 have htwo:(2:K[X])=0:=CharP.cast_eq_zero _ 2
 linear_combination htwo*P*hasseDeriv 2 P
theorem derivative_fourth (P:K[X]):(P^4).derivative=0:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul,derivative_square]
theorem hasse2_fourth (P:K[X]):hasseDeriv 2 (P^4)=0:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul,hasse2_square,derivative_square]
 simp
noncomputable def op (a κ J:K[X]):K[X]:=
 a^2*hasseDeriv 2 J+(a*a.derivative+κ*a^2)*J.derivative+
  (a*hasseDeriv 2 a+a.derivative^2+κ*a*a.derivative)*J
theorem op_add (a κ U V:K[X]):op a κ (U+V)=op a κ U+op a κ V:=by
 unfold op
 rw[map_add,derivative_add]
 ring
theorem op_mul_flat (a κ U V:K[X]) (d:U.derivative=0) (h:hasseDeriv 2 U=0):
  op a κ (U*V)=U*op a κ V:=by
 unfold op
 simp only[hasse2_mul,derivative_mul,d,h,zero_mul,zero_add]
 ring
theorem op_fourth_dvd (a κ U V:K[X]) (h:U^4∣V):U^4∣op a κ V:=by
 obtain ⟨Q,e⟩:=h
 rw[e,op_mul_flat a κ _ _ (derivative_fourth U) (hasse2_fourth U)]
 exact dvd_mul_right _ _
theorem op_aM (a κ M:K[X]) (h:hasseDeriv 2 M=κ*M.derivative):
  op a κ (a*M)=0:=by
 unfold op
 rw[hasse2_mul,derivative_mul,h]
 have htwo:(2:K[X])=0:=CharP.cast_eq_zero _ 2
 linear_combination htwo*(a^2*hasseDeriv 2 a*M+a^2*a.derivative*M.derivative+
  κ*a^2*a.derivative*M+a*a.derivative^2*M+κ*a^3*M.derivative)
theorem op_degree (a κ J:K[X]) (T D:ℕ)
  (ha:a.natDegree≤ T) (hk:κ.natDegree≤0) (hJ:J.natDegree≤ D):
  (op a κ J).natDegree≤2*T+D:=by
 have ad:=(natDegree_derivative_le a).trans (Nat.sub_le _ _) |>.trans ha
 have hd:=(natDegree_hasseDeriv_le a 2).trans (Nat.sub_le _ _) |>.trans ha
 have jd:=(natDegree_derivative_le J).trans (Nat.sub_le _ _) |>.trans hJ
 have jh:=(natDegree_hasseDeriv_le J 2).trans (Nat.sub_le _ _) |>.trans hJ
 have a2:=natDegree_pow_le_of_le 2 ha
 have k2:(κ*a^2).natDegree≤2*T:=natDegree_mul_le.trans (by omega)
 have ka:(κ*a*a.derivative).natDegree≤2*T:=by
  have aa:(κ*a).natDegree≤ T:=natDegree_mul_le.trans (by omega)
  exact natDegree_mul_le.trans (by omega)
 have mul1:(a*a.derivative).natDegree≤2*T:=natDegree_mul_le.trans (by omega)
 have mul2:(a*hasseDeriv 2 a).natDegree≤2*T:=natDegree_mul_le.trans (by omega)
 have dg1:(a*a.derivative+κ*a^2).natDegree≤2*T:=(natDegree_add_le _ _).trans (max_le mul1 k2)
 have dg2:(a*hasseDeriv 2 a+a.derivative^2+κ*a*a.derivative).natDegree≤2*T:=by
  apply (natDegree_add_le _ _).trans
  exact max_le ((natDegree_add_le _ _).trans (max_le mul2 (natDegree_pow_le_of_le 2 ad))) ka
 have q1:(a^2*hasseDeriv 2 J).natDegree≤2*T+D:=natDegree_mul_le.trans (by omega)
 have q2:((a*a.derivative+κ*a^2)*J.derivative).natDegree≤2*T+D:=natDegree_mul_le.trans (by omega)
 have q3:((a*hasseDeriv 2 a+a.derivative^2+κ*a*a.derivative)*J).natDegree≤2*T+D:=
  natDegree_mul_le.trans (by omega)
 unfold op
 exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le q1 q2)) q3)
end ProximityPrize.SubmissionBinaryLower.B6407ExteriorHasse
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407ExteriorHasse
open Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 2100000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
theorem square_dvd_of_root_derivative_zero (δ:K[X]) (x:K)
  (root:δ.eval x=0) (flat:δ.derivative=0):
  (X-C x)^2∣δ:=by
 obtain ⟨p,h⟩:=dvd_iff_isRoot.mpr (show IsRoot δ x from root)
 have dd:=congrArg (fun q:K[X]=> q.eval x) flat
 rw[h,derivative_mul] at dd
 have pz:p.eval x=0:=by simpa using dd
 obtain ⟨q,hq⟩:=dvd_iff_isRoot.mpr (show IsRoot p x from pz)
 refine ⟨q,?_⟩
 rw[h,hq,pow_two,mul_assoc]
theorem on_plane_cube (a b c δ B:K[X]) (x y:K)
  (plane:B.eval x=δ.eval x*y) (xb:b.eval x=0)
  (root:(X-C x)^3∣a*(C y)^4+b*(C y)^2+c):
  (X-C x)^3∣a*B^4+δ^2*(b*B^2+c*δ^2):=by
 let ℓ:=X-C x
 let q:=B-δ*C y
 have q0:q.eval x=0:=by simp[q,plane]
 have dq:ℓ∣q:=dvd_iff_isRoot.mpr (show IsRoot q x from q0)
 have db:ℓ∣b:=dvd_iff_isRoot.mpr (show IsRoot b x from xb)
 have B_eq:B=δ*C y+q:=by unfold q;ring
 have δtwo:(δ*C y+q)^2=(δ*C y)^2+q^2:=add_pow_char _ _ 2
 have δfour:(δ*C y+q)^4=(δ*C y)^4+q^4:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,δtwo,add_pow_char _ _ 2,←pow_mul,←pow_mul]
 have eq:a*B^4+δ^2*(b*B^2+c*δ^2)=
   δ^4*(a*(C y)^4+b*(C y)^2+c)+a*q^4+δ^2*(b*q^2):=by
  rw[B_eq,δtwo,δfour]
  ring
 have cubeB:ℓ^3∣b*q^2:=by
  rw[show ℓ^3=ℓ*ℓ^2 by ring]
  exact mul_dvd_mul db (pow_dvd_pow_of_dvd dq _)
 rw[eq]
 exact dvd_add (dvd_add (dvd_mul_of_dvd_right root _)
  (dvd_mul_of_dvd_right ((pow_dvd_pow ℓ (by decide:3≤4)).trans (pow_dvd_pow_of_dvd dq 4)) _))
  (dvd_mul_of_dvd_right cubeB _)
theorem op_plane (a b c δ B M κ:K[X]) (hκ:hasseDeriv 2 M=κ*M.derivative)
  (δflat:δ.derivative=0):
  op a κ (M*(a*B^4+δ^2*(b*B^2+c*δ^2)))=
   δ^2*op a κ (M*(b*B^2+c*δ^2)):=by
 have eq:M*(a*B^4+δ^2*(b*B^2+c*δ^2))=
   B^4*(a*M)+δ^2*(M*(b*B^2+c*δ^2)):=by ring
 have flat:hasseDeriv 2 (δ^2)=0:=by rw[hasse2_square,δflat];simp
 rw[eq,op_add,op_mul_flat _ _ (B^4) _ (derivative_fourth B) (hasse2_fourth B),op_aM a κ M hκ,
  mul_zero,zero_add,op_mul_flat _ _ (δ^2) _ (derivative_square δ) flat]
theorem op_local_dvd (a b c δ B M κ:K[X]) (hκ:hasseDeriv 2 M=κ*M.derivative)
  (δflat:δ.derivative=0) (x y:K) (dom:M.eval x=0)
  (plane:B.eval x=δ.eval x*y) (xb:b.eval x=0)
  (root:(X-C x)^3∣a*(C y)^4+b*(C y)^2+c):
  (X-C x)^4∣op a κ (M*(b*B^2+c*δ^2)):=by
 let ℓ:=X-C x
 have Md:ℓ∣M:=dvd_iff_isRoot.mpr (show IsRoot M x from dom)
 by_cases ndz:δ.eval x=0
 ·have Bz:B.eval x=0:=by simp[plane,ndz]
  have Bd:ℓ∣B:=dvd_iff_isRoot.mpr (show IsRoot B x from Bz)
  have bd:ℓ∣b:=dvd_iff_isRoot.mpr (show IsRoot b x from xb)
  have hd1:ℓ^3∣b*B^2:=by
   rw[show ℓ^3=ℓ*ℓ^2 by ring]
   exact mul_dvd_mul bd (pow_dvd_pow_of_dvd Bd 2)
  have hd2:ℓ^3∣c*δ^2:=by
   apply dvd_mul_of_dvd_right
   apply (pow_dvd_pow ℓ (by decide:3≤4)).trans
   rw[show ℓ^4=(ℓ^2)^2 by ring]
   exact pow_dvd_pow_of_dvd (square_dvd_of_root_derivative_zero δ x ndz δflat) 2
  apply op_fourth_dvd
  rw[show ℓ^4=ℓ*ℓ^3 by ring]
  exact mul_dvd_mul Md (dvd_add hd1 hd2)
 ·have cop:IsCoprime ℓ δ:=(irreducible_X_sub_C x).coprime_iff_not_dvd.mpr
   (fun h=> ndz (dvd_iff_isRoot.mp h))
  have ml:ℓ^4∣M*(a*B^4+δ^2*(b*B^2+c*δ^2)):=by
   rw[show ℓ^4=ℓ*ℓ^3 by ring]
   exact mul_dvd_mul Md (on_plane_cube a b c δ B x y plane xb root)
  have dd:=op_fourth_dvd a κ ℓ _ ml
  rw[op_plane a b c δ B M κ hκ δflat] at dd
  exact (show IsCoprime (ℓ^4) (δ^2) from cop.pow).dvd_of_dvd_mul_left dd
end ProximityPrize.SubmissionBinaryLower.B6407ExteriorHasse
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407ExteriorHasse
open Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
theorem derivative_comp_square (P:K[X]):(P.comp (X^2)).derivative=0:=by
 rw[derivative_comp,derivative_square,zero_mul]
theorem syzygy_numerator_derivative (b c:K[X]):
  (b.comp (X^2)+X*c.comp (X^2)).derivative=c.comp (X^2):=by
 rw[derivative_add,derivative_mul,derivative_comp_square,derivative_comp_square,
  derivative_X,one_mul,mul_zero,add_zero,zero_add]
end ProximityPrize.SubmissionBinaryLower.B6407ExteriorHasse
end
namespace ProximityPrize.SubmissionBinaryLower.B6407ExteriorHasse
open Polynomial B6407ScaledShearPullback B6407HomogeneousShear
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
theorem denominator_factor (a:K[X]) (an:a≠0):
  ∃ g:K[X],g≠0∧g.derivative=0∧g*denominator a=a:=by
 let d:=denominator a
 let g:=EuclideanDomain.gcd a a.derivative
 have ga:g∣a:=EuclideanDomain.gcd_dvd_left _ _
 have gn:g≠0:=fun z=> an (by simpa [z] using ga)
 have fact:g*d=a:=EuclideanDomain.mul_div_cancel' gn ga
 obtain ⟨dn,rel⟩:=denominator_nonzero_and_relation a an
 have df:d*a.derivative=d.derivative*a:=rel
 have dg:=congrArg derivative fact
 rw[derivative_mul] at dg
 have flat:g.derivative=0:=by
  have zero:g.derivative*d*d=0:=by
   have e:d.derivative*(g*d)=d.derivative*a:=congrArg (d.derivative * ·) fact
   linear_combination d*dg+df-e
  exact ((mul_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right dn)).resolve_right dn)
 exact ⟨g,gn,flat,fact⟩
end ProximityPrize.SubmissionBinaryLower.B6407ExteriorHasse
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddle
open Polynomial B6407ExteriorHasse
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
theorem operator_zero {I:Type*} [Fintype I] (x:I↪K) (y:I→ K)
  (a c M κ:K[X]) (hκ:hasseDeriv 2 M=κ*M.derivative)
  (kDeg:κ.natDegree≤0)
  (localCube: ∀ i,(X-C (x i))^3∣a*(C (y i))^4+c)
  (dom: ∀ i,M.eval (x i)=0)
  (degree:2*a.natDegree+M.natDegree+c.natDegree<4*Fintype.card I):
  op a κ (M*c)=0:=by
 classical
 let u (i:I):=X-C (x i)
 have atNode (i:I):(u i)^4∣op a κ (M*c):=by
  have Md:u i∣M:=dvd_iff_isRoot.mpr (dom i)
  have mult:(u i)^4∣M*(a*(C (y i))^4+c):=by
   rw[show (u i)^4=u i*(u i)^3 by ring]
   exact mul_dvd_mul Md (localCube i)
  have kill:=op_fourth_dvd a κ (u i) _ mult
  rw[show M*(a*(C (y i))^4+c)=(C (y i))^4*(a*M)+M*c by ring,
   op_add,op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _),op_aM _ _ _ hκ,
   mul_zero,zero_add] at kill
  exact kill
 have prod:(∏ i:I,(u i)^4)∣op a κ (M*c):=by
  apply Finset.prod_dvd_of_coprime
  ·intro i _ j _ diff
   exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun e=> diff (x.injective e))))).pow
  ·intro i _
   exact atNode i
 by_contra nonzero
 have dg:=natDegree_le_of_dvd prod nonzero
 rw[natDegree_prod _ _ (fun _ _=> pow_ne_zero _ (X_sub_C_ne_zero _))] at dg
 simp only[u,natDegree_pow,natDegree_X_sub_C,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at dg
 have bd:=op_degree a κ (M*c) _ (M.natDegree+c.natDegree) le_rfl kDeg natDegree_mul_le
 omega
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddle
namespace ProximityPrize.SubmissionBinaryLower.B6407QuarticPencil
open Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
local notation (priority := high) "X" => Polynomial.X
variable {R:Type*} [CommRing R] [IsDomain R] [CharP R 2]
