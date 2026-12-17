import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMotionYield51
import ProximityPrize.SubmissionBinaryLower.GroupOfPrefixResultantScale6407
set_option autoImplicit false
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Mirror51
open B6407Prefix Grove
local notation (priority := high) "X" => Polynomial.X
local notation "ξ" => (φ (X:K[X]))

section

omit [CharP K 2] in
theorem xin:(φ (X:K[X]))≠0:=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr X_ne_zero

def recP (K:Type) [Field K]:K[X]→+*FractionRing K[X]:=
  eval₂RingHom ((algebraMap K[X] _).comp C) ((algebraMap K[X] _) X)⁻¹

omit [CharP K 2] in
theorem invRefl (p:K[X]) {n:ℕ} (pc:p.natDegree≤ n):
    φ (reflect n p)=ξ^n*recP K p:=by
  let _:Invertible ξ:=invertibleOfNonzero xin
  have cap:(reflect n p).natDegree≤ n:=natDegree_reflect_le.trans (max_le le_rfl pc)
  have e:=eval₂_reflect_mul_pow ((φ).comp (C:K→+*K[X])) ξ n (reflect n p) cap
  have eq:eval₂RingHom ((φ).comp (C:K→+*K[X])) ξ=φ:=by
    apply ringHom_ext <;> simp
  rw [reflect_reflect,invOf_eq_inv] at e
  change _*ξ^n=eval₂RingHom ((φ).comp C) ξ (reflect n p) at e
  rw [eq,mul_comm] at e
  exact e.symm
omit [CharP K 2] in
theorem recInj:Function.Injective (recP K):=by
  intro a b eq
  have f:=invRefl (a-b) le_rfl
  rw [map_sub,eq,sub_self,mul_zero] at f
  exact sub_eq_zero.mp (reflect_eq_zero_iff.mp
    (IsFractionRing.injective K[X] E (f.trans (map_zero φ).symm)))

def rev (K:Type) [Field K]:FractionRing K[X]→+*FractionRing K[X]:=
  IsFractionRing.lift (g:=recP K) recInj

omit [CharP K 2] in
theorem revMap (p:K[X]):rev K (φ p)=recP K p:=
  IsFractionRing.lift_algebraMap (K:=FractionRing K[X]) (g:=recP K) recInj p

omit [CharP K 2] in
theorem revC (x:K):rev K (φ (C x))=φ (C x):=by
  rw [revMap,recP,coe_eval₂RingHom,eval₂_C];rfl

omit [CharP K 2] in
theorem revX:rev K ξ=ξ⁻¹:=by
  rw [revMap,recP,coe_eval₂RingHom,eval₂_X]

end
section
local notation "ρ" => rev K

include N in
theorem dx:d.d1 ξ=1∧d.d2 ξ=0:=by
  rw [N.map1,N.map2,hasseDeriv_one,derivative_X,hasseDeriv_X 2 (by decide),map_zero,map_one]
  trivial

include N in
theorem invdx:d.d1 (ξ⁻¹)=(ξ⁻¹)^2∧d.d2 (ξ⁻¹)=(ξ⁻¹)^3:=by
  obtain ⟨a,b⟩:=dx N
  have n:ξ≠0:=xin
  have z:d.d1 1=0∧d.d2 1=0:=by
    simpa only [map_one,one_pow,mul_zero] using And.intro (d.sq1 1) ((d.pow4 1).2.1)
  have f:=congrArg d.d1 (mul_inv_cancel₀ n)
  have g:=congrArg d.d2 (mul_inv_cancel₀ n)
  rw [d.m1,a,one_mul,z.1] at f
  have e:d.d1 (ξ⁻¹)=(ξ⁻¹)^2:=by
    have e:=(add_eq_zero_iff_eq_neg.mp f).trans (CharTwo.neg_eq _)
    apply mul_left_cancel₀ n
    rw [sq,←mul_assoc,mul_inv_cancel₀ n,one_mul,e]
  rw [d.m2,a,b,zero_mul,add_zero,one_mul,e,z.2] at g
  refine ⟨e,mul_left_cancel₀ n ?_⟩
  rw [pow_succ',←mul_assoc,mul_inv_cancel₀ n,one_mul]
  exact (add_eq_zero_iff_eq_neg.mp g).trans (CharTwo.neg_eq _)

include N in
theorem revPoly (p:K[X]):
    d.d1 (ρ (φ p))=(ξ⁻¹)^2*ρ (d.d1 (φ p)) ∧
    d.d2 (ρ (φ p))=(ξ⁻¹)^4*ρ (d.d2 (φ p))+(ξ⁻¹)^3*ρ (d.d1 (φ p)):=by
  induction p using Polynomial.induction_on with
  | C a=>
      simp only [revC,N.map1,N.map2,hasseDeriv_C 1 _ (by decide),hasseDeriv_C 2 _ (by decide),
        map_zero,mul_zero,add_zero,and_self]
  | add p q hp hq=>
      simp only [map_add,hp.1,hp.2,hq.1,hq.2]
      constructor <;> ring
  | monomial n a h=>
      rw [pow_succ,←mul_assoc]
      generalize hb:C a*X^n=P at h ⊢
      obtain ⟨u,v⟩:=dx N
      obtain ⟨l,r⟩:=invdx N
      simp only [map_mul,map_add,revX,d.m1,d.m2,l,r,h.1,h.2,u,v,map_one,map_zero]
      constructor <;> ring

end
section
local notation "ρ" => rev K
include N in
theorem revRat (y:E):
    d.d1 (ρ y)=(ξ⁻¹)^2*ρ (d.d1 y) ∧
    d.d2 (ρ y)=(ξ⁻¹)^4*ρ (d.d2 y)+(ξ⁻¹)^3*ρ (d.d1 y):=by
   obtain ⟨p,q,hq,ey⟩:=IsFractionRing.div_surjective K[X] y
   have qn:φ q≠0:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective K[X] E)).mpr
     (nonZeroDivisors.ne_zero hq)
   have n:ρ (φ q)≠0:=(_root_.map_ne_zero _).mpr qn
   have e:φ (q^3*p)=(φ q)^4*y:=by
     rw [←ey,map_mul,map_pow]
     field_simp
   have b:=revPoly N (q^3*p)
   have f (a x:E):d.d1 (a^4*x)=a^4*d.d1 x:=by rw [d.m1,(d.pow4 _).1,zero_mul,add_zero]
   have g (a x:E):d.d2 (a^4*x)=a^4*d.d2 x:=by
     rw [d.m2,(d.pow4 _).1,(d.pow4 _).2.1,zero_mul,zero_mul,add_zero,add_zero]
   simp only [e,f,g,map_mul,map_pow] at b
   constructor <;> apply mul_left_cancel₀ (pow_ne_zero 4 n)
   · exact b.1.trans (by ring)
   · exact b.2.trans (by ring)
include N in
theorem euler (n:ℕ) (y:E):
    ξ*d.d1 (ξ^n*ρ y)=ξ^n*((n:E)*ρ y+ξ⁻¹*ρ (d.d1 y)):=by
   have x:ξ≠0:=xin
   have b:ξ*d.d1 (ξ^n)=(n:E)*ξ^n:=by
     induction n with
     | zero=>simpa using d.sq1 (1:E)
     | succ n ih=>
       rw [pow_succ,d.m1,(dx N).1,Nat.cast_succ];linear_combination ξ*ih
   rw [d.m1,(revRat N y).1,mul_add,←mul_assoc ξ (d.d1 (ξ^n)),b]
   field_simp
   <;> ring

include N in
theorem euler2 (n:ℕ) (y:E) (dy:d.d1 y=0):
    ξ^2*d.d2 (ξ^(2*n)*ρ y)=
      ξ^(2*n)*((n:E)^2*ρ y+(ξ⁻¹)^2*ρ (d.d2 y)):=by
   have x:ξ≠0:=xin
   have b:ξ*d.d1 (ξ^n)=(n:E)*ξ^n:=by
     have k:d.d1 1=0:=by simpa using d.sq1 (1:E)
     simpa only [k,map_one,map_zero,mul_zero,add_zero,mul_one,one_mul,mul_comm (ξ^n)] using euler N n 1
   rw [mul_comm (2:ℕ) n,pow_mul,d.m2,d.sq1,d.sq2,(revRat N y).2,dy,map_zero,zero_mul,add_zero,
     mul_zero,add_zero]
   field_simp
   <;> linear_combination ξ^2*ρ y*congrArg (fun z=>z^2) b

end
end Mirror51
end Sections51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Mirror51
open B6407Prefix Grove
local notation (priority := high) "X" => Polynomial.X
local notation "ξ" => (φ (X:K[X]))

local notation "ρ" => rev K
def revTag (w:ℕ) (y:E):=ξ^w*ρ y

omit [CharP K 2] in
theorem revChart {w t:ℕ} (p:BiPoly K) (y:E) (cap:WeightedCap w t p):
    V(revTag w y) (infinityChart w t p)=ξ^t*ρ (V(y) p):=by
   change eval₂ φ _ _ =_ *ρ (eval₂ φ _ _)
   rw [(infinityChart w t p).eval₂_eq_sum_range' φ (by have a:=infinity_ordinate w t p;omega:
      (infinityChart w t p).natDegree< p.natDegree+1),p.eval₂_eq_sum_range,
      map_sum,Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro i _
   rw [infinity_coeff]
   by_cases e:p.coeff i=0
   · simp [e,reflect_zero]
   have b:=cap i e
   rw [invRefl _ (by omega),map_mul,map_pow,revMap,revTag,mul_pow,←pow_mul,
       show ξ^t=ξ^(t-i*w)*ξ^(w*i) by rw [←pow_add,mul_comm w,Nat.sub_add_cancel (by omega)]]
   ring

structure View (w t:ℕ) (h f h' f':BiPoly K):Prop where
  pos:2≤ t
  even:Even (t+w)
  hc:WeightedCap w t h
  fc:WeightedCap w (t+w-1) f
  he:h'=infinityChart w t h
  fe:C X*f'=infinityChart w (t+w-1) f+C (C (w:K))*X*h'
  pl:Plane51 h f
  pl':Plane51 h' f'
namespace View
variable {w t:ℕ} {h' f':BiPoly K} (v:View w t h f h' f')

include v in
theorem hEq (y:E):V(revTag w y) h'=ξ^t*ρ (V(y) h):=by
   rw [v.he,revChart h y v.hc]
include v in
theorem fEq (y:E):ξ*V(revTag w y) f'=
    ξ^t*ξ^w*ξ⁻¹*ρ (V(y) f)+(w:E)*revTag w y*V(revTag w y) h':=by
   conv_lhs=> rw [←evC (revTag w y),←map_mul,v.fe,map_add,map_mul,map_mul,evC,evX,revChart f y v.fc]
   have n:ξ≠0:=xin
   rw [map_natCast,map_natCast]
   rw [show ξ^t*ξ^w*ξ⁻¹=ξ^(t+w-1) by
     rw [←pow_add,show ξ^(t+w)=ξ^(t+w-1)*ξ by rw [←pow_succ,Nat.sub_add_cancel (by have:=v.pos;omega)],
       mul_assoc,mul_inv_cancel₀ n,mul_one]]
end View

end Mirror51

end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Mirror51
open B6407Prefix Grove
local notation (priority := high) "X" => Polynomial.X
local notation "ξ" => (φ (X:K[X]))

local notation "ρ" => rev K
namespace View
variable {w t:ℕ} {h' f':BiPoly K} (v:View w t h f h' f')

include N v in
theorem dir (y:E) (dy:V(y) f=V(y) h*d.d1 y):
    V(revTag w y) f'=V(revTag w y) h'*d.d1 (revTag w y):=by
   apply mul_left_cancel₀ (xin (K:=K))
   rw [v.fEq,dy,map_mul,mul_left_comm ξ (V(revTag w y) h'),v.hEq]
   unfold revTag
   rw [euler N];ring

include N v in
theorem dh (y:E):
    ξ*V(revTag w y) (dXBi h')=
    ξ^t*((w:E)*ρ (V(y) h)+ξ⁻¹*ρ (V(y) (dXBi h))):=by
   have b:=(chain N y h).1
   have a:=(chain N (revTag w y) h').1
   simp only [v.pl.hy,v.pl'.hy,map_zero,mul_zero,add_zero] at a b
   have c:(t:E)=(w:E):=by
     obtain ⟨i,eq⟩:=v.even
     have k:(t:E)+(w:E)=0:=by rw [←Nat.cast_add,eq,Nat.cast_add,CharTwo.add_self_eq_zero]
     exact (add_eq_zero_iff_eq_neg.mp k).trans (CharTwo.neg_eq _)
   rw [←a,v.hEq,euler N,b,c]
include N v in
theorem rVal (y:E):
    V(revTag w y) (R51 h' f')=ξ^(t+w)*ρ (V(y) (R51 h f)):=by
   simp only [R51,map_add,map_mul,evC,evX,revX]
   rw [mul_add,mul_left_comm ξ (revTag w y),v.fEq,v.dh N,v.hEq]
   unfold revTag
   rw [pow_add]
   linear_combination ξ^t*ξ^w*(w:E)*ρ y*ρ (V(y) h)*CharTwo.two_eq_zero (R:=E)

include N in
theorem hess (p:Plane51 h f) (y:E) (dy:V(y) f=V(y) h*d.d1 y):
    value51 h f d y=d.d2 ((V(y) h)^2*V(y) (R51 h f)):=by
   have b:=(chain N y h).1
   rw [p.hy,map_zero,mul_zero,add_zero] at b
   rw [evSecond N p y dy,d.m2,d.sq1,d.sq2,b,zero_mul,add_zero]

end View

end Mirror51

end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Mirror51
open B6407Prefix Grove
local notation (priority := high) "X" => Polynomial.X
local notation "ξ" => (φ (X:K[X]))

local notation "ρ" => rev K
def shaft (w t:ℕ) (h:BiPoly K):=
  (C (C (((3*t+w)/2:ℕ):K))*h)^2

namespace View
variable {w t:ℕ} {h' f':BiPoly K} (v:View w t h f h' f')

include N v in
theorem vVal (y:E) (dy:V(y) f=V(y) h*d.d1 y):
    ξ^2*value51 h' f' d (revTag w y)+
    V(revTag w y) (shaft w t h')*V(revTag w y) (R51 h' f')=
      ξ^(3*t+w-2)*ρ (value51 h f d y):=by
   let a:=V(y) h^2*V(y) (R51 h f)
   let k:=(3*t+w)/2
   have e:3*t+w=2*k:=by
     obtain ⟨i,eq⟩:=v.even
     unfold k;omega
   have da:d.d1 a=0:=by
     unfold a;rw [d.m1,d.sq1,evFirst N v.pl y dy,mul_zero,zero_mul,add_zero]
   have b:=euler2 N k a da
   rw [←e] at b
   have u:V(revTag w y) h'^2*V(revTag w y) (R51 h' f')= ξ^(3*t+w)*ρ a:=by
     rw [v.hEq,v.rVal N]
     unfold a
     rw [map_mul,map_pow,pow_add,pow_add,show 3*t=t*3 by ring,pow_mul];ring
   have s:V(revTag w y) (shaft w t h')*V(revTag w y) (R51 h' f')=
      ξ^(3*t+w)*(k:E)^2*ρ a:=by
     rw [shaft,map_pow,map_mul,evC,map_natCast,map_natCast,mul_pow,mul_assoc,u]
     unfold k;ring
   have x:ξ≠0:=xin
   have c:ξ^(3*t+w)*(ξ⁻¹)^2=ξ^(3*t+w-2):=by
     rw [show ξ^(3*t+w)=ξ^(3*t+w-2)*ξ^2 by
         rw [←pow_add,Nat.sub_add_cancel (by have:=v.pos;omega)],
       mul_assoc,←mul_pow,mul_inv_cancel₀ x,one_pow,mul_one]
   rw [hess N v.pl' _ (v.dir N y dy),hess N v.pl _ dy,u,b,s,←c]
   change _=ξ^(3*t+w)*(ξ⁻¹)^2*ρ (d.d2 a)
   linear_combination ξ^(3*t+w)*(k:E)^2*ρ a*CharTwo.two_eq_zero (R:=E)
end View

end Mirror51

end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Mirror51
open B6407Prefix Grove
local notation (priority := high) "X" => Polynomial.X
local notation "ξ" => (φ (X:K[X]))

local notation "ρ" => rev K
open Move51
structure Span (q:Layout) (w H b z δ:ℕ):Prop where
  wt:2≤ H
  me:q.M=65
  de:q.D=b+z
  ws:q.ws=w+b+2*z
  wr:q.R=q.ws+(H+4*z)
  wv:q.W=q.ws+3*(H+4*z)-2
  bw:b≤ w
  even:Even (H+δ+w)

def jWt (w H δ:ℕ):=3*(H+δ)+w-2
def kWt (w H δ:ℕ):=H+δ+w
def full (q:Layout) (z δ:ℕ):=2*q.L+12*q.D+10*δ-2*q.M*z
def bill (q:Layout) (w H z δ:ℕ) (j:Fin 4) (k:Fin 2):=
   full q z δ-j.val*jWt w H δ-k.val*kWt w H δ

namespace Span
variable {q:Layout} {w H b z δ:ℕ} (a:Span q w H b z δ)
include a in
theorem allowance (j:Fin 4) (k:Fin 2):
    2*q.P j k+2*(q.M-6*j.val-2*k.val)*b+
      j.val*jWt w H δ+k.val*kWt w H δ+2*q.M*z≤2*q.L+12*q.D+10*δ:=by
   have p:=q.pay j k
   have n:=q.den j k
   have m₀:6*j.val≤ q.M:=by omega
   have m₁:2*k.val≤ q.M-6*j.val:=by omega
   obtain ⟨wt,me,de,ws,wr,wv,bw,ev⟩:=a
   rw [de,wr,wv,ws] at p
   rw [de,jWt,kWt]
   have d:2≤ w+b+2*z+3*(H+4*z):=by omega
   have e:2≤3*(H+δ)+w:=by omega
   have extra:=Nat.mul_le_mul_right δ (show 3*j.val+k.val≤10 by omega)
   zify [d,e,m₀,m₁] at p extra ⊢
   nlinarith only [p,extra,Int.natCast_nonneg (j.val*z),Int.natCast_nonneg (k.val*z)]

include a in
theorem caps (j:Fin 4) (k:Fin 2):
   bill q w H z δ j k+j.val*jWt w H δ+k.val*kWt w H δ=full q z δ ∧
   2*q.P j k+2*(q.M-6*j.val-2*k.val)*b≤ bill q w H z δ j k ∧
   full q z δ+2*q.M*z=2*q.L+12*q.D+10*δ ∧
   Even (bill q w H z δ j k):=by
   have e:=a.allowance j k
   have ei:Even (j.val*jWt w H δ):=by
     apply Even.mul_left
     have t:=Nat.even_iff.mp a.even
     rw [Nat.even_iff,jWt];have:=a.wt;omega
   have ek:Even (k.val*kWt w H δ):=Even.mul_left a.even _
   have ez:Even (2*q.M*z):=by rw [mul_assoc];exact even_two_mul _
   unfold bill full
   rw [Nat.even_iff] at ei ek ez ⊢
   omega
end Span

end Mirror51

end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Mirror51
open B6407Prefix Grove
local notation (priority := high) "X" => Polynomial.X
local notation "ξ" => (φ (X:K[X]))

local notation "ρ" => rev K
open Move51
omit [CharP K 2] in
theorem turnLinear (w t:ℕ): ∃F:BiPoly K→ₗ[K] BiPoly K,∀a,F a=infinityChart w t a:=by
   refine ⟨{ toFun:=infinityChart w t,map_add':=?_,map_smul':=?_},fun a=>rfl⟩
   · intro a b;apply Polynomial.ext;intro i
     rw [infinity_coeff,coeff_add,coeff_add,infinity_coeff,infinity_coeff,reflect_add]
   · intro c a;rw [RingHom.id_apply,Move51.mulScalar,Move51.mulScalar]
     apply Polynomial.ext;intro i
     rw [infinity_coeff,coeff_C_mul,coeff_C_mul,infinity_coeff,reflect_C_mul]

theorem oddCoeff {R:Type} [CommRing R] [CharP R 2] (a:R[X]) (da:a.derivative=0) (i:ℕ)
    (e:i%2=1):a.coeff i=0:=by
   have h:=congrArg (·.coeff (i-1)) da
   rw [coeff_derivative,←Nat.cast_succ,show Nat.succ (i-1)=i by omega,CharTwo.natCast_eq_mod,
       e,Nat.cast_one,mul_one,coeff_zero,show i-1+1=i by omega] at h
   exact h
theorem evenFlat {R:Type} [CommRing R] [CharP R 2] (a:R[X])
    (odd:∀i:ℕ,i%2=1→ a.coeff i=0):a.derivative=0:=by
   apply Polynomial.ext;intro i
   rw [coeff_derivative,←Nat.cast_succ,CharTwo.natCast_eq_mod,coeff_zero]
   rcases (show i.succ%2=0∨i.succ%2=1 by omega) with u|u
   · rw [u,Nat.cast_zero,mul_zero]
   rw [odd _ u,zero_mul]

theorem revFlat {w t:ℕ} (a:BiPoly K) (da:dXBi a=0) (ad:a.derivative=0)
    (te:Even t):
    dXBi (infinityChart w t a)=0∧(infinityChart w t a).derivative=0:=by
   have y (i:ℕ) (e:i%2=1):(infinityChart w t a).coeff i=0:=by
     rw [infinity_coeff,oddCoeff a ad _ e,reflect_zero]
   refine ⟨?_,evenFlat _ y⟩
   apply Polynomial.ext;intro i
   rw [coeff_dXBi,coeff_zero]
   by_cases ei:i%2=1
   · rw [y i ei,map_zero]
   rw [infinity_coeff]
   have d:=(congrArg (·.coeff i) da)
   rw [coeff_dXBi,coeff_zero] at d
   apply evenFlat
   intro j hj
   rw [coeff_reflect]
   apply oddCoeff _ d
   rw [Nat.even_iff] at te
   have p:(i*w)%2=0:=by rw [Nat.mul_mod,show i%2=0 by omega,zero_mul,Nat.zero_mod]
   rcases le_or_gt j (t-i*w) with u|u
   · rw [revAt_le u];omega
   rw [revAt_eq_self_of_lt u];omega

end Mirror51

end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Mirror51
open B6407Prefix Grove
local notation (priority := high) "X" => Polynomial.X
local notation "ξ" => (φ (X:K[X]))

local notation "ρ" => rev K
open Move51
omit [CharP K 2] in
theorem capAdd {w t:ℕ} (a:WeightedCap w t A) (b:WeightedCap w t B):
   WeightedCap w t (A+B):=by
   intro i h
   rw [coeff_add] at h ⊢
   by_cases e:A.coeff i=0
   · rw [e,zero_add] at h ⊢;exact b i h
   by_cases f:B.coeff i=0
   · rw [f,add_zero];exact a i e
   have:=a i e;have:=b i f;have:=natDegree_add_le (A.coeff i) (B.coeff i);omega

omit [CharP K 2] in
theorem capSum {w t:ℕ} {I:Type} (s:Finset I) (P:I→ BiPoly K) (h:∀i∈s,WeightedCap w t (P i)):
    WeightedCap w t (∑i∈s,P i):=by
  induction s using Finset.induction_on with
  | empty=>intro j hj;simp at hj
  | @insert i s hi ih=>
    rw [Finset.sum_insert hi]
    exact capAdd (h i (Finset.mem_insert_self _ _))
      (ih fun l hl=>h l (Finset.mem_insert_of_mem hl))

omit [CharP K 2] in
theorem capTurn {w t b P n m:ℕ} {r μ:K[X]} (md:μ.natDegree≤ w) (rd:r.natDegree≤ b)
    (bw:b≤ w) (nm:n≤ m)
    (ad:∀l≤ n,(A.coeff (2*l)).natDegree+2*l*(w-b)≤2*P)
    (limit:2*P+2*m*b≤ t):
    WeightedCap w t (turn r μ n m A):=by
   apply capSum
   intro l hl i ci
   have le:l≤ n:=Nat.le_of_lt_succ (Finset.mem_range.mp hl)
   have lm:=le.trans nm
   rw [←map_mul,coeff_C_mul,coeff_X_add_C_pow] at ci ⊢
   have li:i≤2*l:=by
     by_contra! h
     rw [Nat.choose_eq_zero_of_lt h,Nat.cast_zero,mul_zero,mul_zero] at ci
     contradiction
   apply (Nat.add_le_add_right natDegree_mul_le _).trans
   have a:=natDegree_mul_le (p:=A.coeff (2*l)) (q:=r^(2*(m-l)))
   have c:=natDegree_mul_le (p:=μ^(2*l-i)) (q:=((2*l).choose i:K[X]))
   rw [natDegree_pow] at a c
   have dz:(((2*l).choose i:K[X])).natDegree=0:=by
     rw [←map_natCast (C:K→+*K[X]),natDegree_C]
   rw [dz,add_zero] at c
   have h:=ad l le
   have wr:=Nat.mul_le_mul_left (2*(m-l)) rd
   have wm:=Nat.mul_le_mul_left (2*l-i) md
   zify [li,lm,bw] at a c h wr wm limit ⊢
   linear_combination a+c+h+wr+wm+limit

namespace Span
variable {q:Layout} {w H b z δ:ℕ} (a:Span q w H b z δ)
include a in
theorem cap (j:Fin 4) (k:Fin 2) (u:q.space K) {r μ:K[X]}
    (md:μ.natDegree≤ w) (rd:r.natDegree≤ b):
    WeightedCap w (bill q w H z δ j k) (q.pol r μ j k u):=by
   refine capTurn (A:=q.base j k u) (n:=q.n j k) md rd a.bw (by have:=q.den j k;omega) ?_ (a.caps j k).2.1
   intro l hl
   let f:Fin (q.n j k+1):=⟨l,Nat.lt_succ_of_le hl⟩
   have e:(q.base j k u).coeff (2*l)=stream (u j k f):=stream_coeff _ f
   rw [e]
   have d:=stream_deg (u j k f)
   have b1:=q.fit j k
   have b2:=Nat.mul_le_mul_right (q.ws-2*q.D) hl
   have u:q.ws-2*q.D=w-b:=by rw [a.ws,a.de];omega
   change _≤2*(q.P j k+1-l*(q.ws-2*q.D)-1) at d
   rw [u] at b1 b2
   conv_rhs at d=>rw [u]
   rw [mul_assoc 2]
   omega
end Span

end Mirror51

end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Mirror51
open B6407Prefix Grove
local notation (priority := high) "X" => Polynomial.X
local notation "ξ" => (φ (X:K[X]))

local notation "ρ" => rev K
open Move51
def core (q:Layout) (w H z δ:ℕ) (r m:K[X]):Box K (q.space K):=
   fun j k=>(turnLinear w (bill q w H z δ j k)).choose.comp (q.pol r m j k)

def amplify (F:Box K M):Box K M:=
   fun j k=>scale ((C (X^j.val))^2) (F j k)

def upper (q:Layout) (w H z δ:ℕ) (r m:K[X]) (h f:BiPoly K):Box K (q.space K):=
   amplify (tilt (core q w H z δ r m) (shaft w (H+δ) h) (R51 h f))

variable {q:Layout} {w H b z δ:ℕ}
theorem Span.pure [IsAlgClosed K] (a:Span q w H b z δ) (r m:K[X]) (h f:BiPoly K):
    smooth (upper q w H z δ r m h f):=by
   have p:smooth (core q w H z δ r m):=by
     intro j k u
     have c:=q.clean r m j k u
     have cl:=revFlat (w:=w) _ c.1 c.2 (a.caps j k).2.2.2
     rw [core,LinearMap.comp_apply,(turnLinear w (bill q w H z δ j k)).choose_spec]
     exact square_of_flat root51 _ cl.2 cl.1
   have e:=p.tilt (R51 h f) (A:=shaft w (H+δ) h) ⟨_,rfl⟩
   intro j k;exact (e j k).scale ⟨_,rfl⟩
omit [CharP K 2] [FiniteDimensional K M] in
theorem amplify_val (F:Box K M) (u:M) (y R z:E) (i:Fin 3):
    vals (amplify F) u y R z i=ξ^(2*i.val)*vals F u y R (ξ^2*z) i:=by
   have e (j:Fin 4):row (amplify F) u y R j=(ξ^j.val)^2*row F u y R j:=by
      simp only [row,amplify,scale_apply,map_mul,map_pow,evC];ring
   rw [vals,vals]
   simp only [e]
   fin_cases i <;> simp<;> ring

theorem Span.read (a:Span q w H b z δ) {r m:K[X]} (md:m.natDegree≤ w) (rd:r.natDegree≤ b)
    (u:q.space K) (j:Fin 4) (k:Fin 2) (y:E):
    V(revTag w y) (core q w H z δ r m j k u)=
      ξ^(bill q w H z δ j k)*ρ (V(y) (q.pol r m j k u)):=by
   rw [core,LinearMap.comp_apply,(turnLinear w (bill q w H z δ j k)).choose_spec]
   exact revChart _ _ (a.cap j k u md rd)

end Mirror51

end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
