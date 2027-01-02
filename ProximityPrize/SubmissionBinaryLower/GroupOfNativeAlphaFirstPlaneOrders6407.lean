import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaFirstPayerNative6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaFirstThree6407
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubl lY Fl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 3100000
set_option maxRecDepth 6900
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority:=high) "X" => Polynomial.X
private lemma nz(p:K[X])(a:p≠0):ji p≠0:=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
lemma CQ.cqS{D:kA}{s:pX D}
  {p q:K[X]}{R T:E}(A:CQ s p q R T)(m:q≠0)(y:K):
  let a:=ji (D.gj 2)
  let b:=ji (D.gj 1)
  let v:=Ec s+ji (C y)
  let Q:=ji q
  let d:=ji (p+q*C y)
  let e:=d/Q
  let g:=ji (C A.gamma)
  Q*v+d=ji jF*a*(g*R)^2 /\
   Hj (b*v)=Hj (b*e)+g*ji jF*R/ji A.G*A.P /\
   Hj (a*v)=Hj (a*e)+g*a*R/(A.lU.next*ji A.G)*A.Q:=by
 dsimp only
 let a:=ji (D.gj 2)
 let b:=ji (D.gj 1)
 let Q:=ji q
 let c:=ji p
 let j:=ji (C y)
 let v:=Ec s
 let g:=ji (C A.gamma)
 let d:=ji (p+q*C y)
 have l:Q≠0:=nz _ m
 have k:d=c+Q*j:=by simp only[d,c,Q,j,map_add,map_mul]
 have n:d/Q=c/Q+j:=by
  rw[k,add_div,mul_comm Q,mul_div_cancel_right₀ _ l]
 have line:Q*v+c=ji jF*a*(g*R)^2:=by
  have f:v=c/Q+g^2*ji jF*a*R^2/Q:=A.line
  rw[<-add_div,eq_div_iff l] at f
  linear_combination f+(c)*CharTwo.two_eq_zero (R:=E)
 have h:Q*(v+j)+d=ji jF*a*(g*R)^2:=by
  rw[k,(uuy Q c 0 v j).1]
  exact line
 obtain⟨e₁,e₂⟩:=A.cMT m
 change Hj (b*v)=Hj (b*(c/Q))+g*ji jF*R/ji A.G*A.P at e₁
 change Hj (a*v)=Hj (a*(c/Q))+g*a*R/(A.lU.next*ji A.G)*A.Q at e₂
 refine⟨h,?_,?_⟩
 ·change Hj (b*(v+j))=Hj (b*(d/Q))+_
  rw[n,mul_add,mul_add,odd_add,odd_add,e₁]
  ring
 ·change Hj (a*(v+j))=Hj (a*(d/Q))+_
  rw[n,mul_add,mul_add,odd_add,odd_add,e₂]
  ring
lemma dhs{D:kA}(s:pX D)
  (i:I)(H:2<=D.k i)(cap:D.k i<=3)
  (g:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (G:D.gj 1≠0)(p q r:K[X])(o:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (m:q^2=(D.gj 2*D.gj 1).derivative)(t:r^2=(D.gj 1*D.gj 0).derivative)
  (x:L)(ix:x=jK (BinaryIRSProfile.domain i)):
  let y:=C (D.y i)
  let V:=ext (Ec s+ji y)
  let P:=ext (ji (p+q*y))
  let Q:=ext (ji q)
  let R:=ext (ji (r+q*y^2))
  let c:ℤ:=if D.k i=3 then 1 else 0
  (P=0\/1+2*c<=ord x P)/\2*c<=ord x Q/\(R=0\/2+2*c<=ord x R) /\
   (V≠0->ord x V<=0->(P=0\/3+4*c<=2*ord x P+ord x V) /\
    1+4*c<=2*ord x Q+ord x V/\(R=0\/5+4*c<=2*ord x R+ord x V)):=by
 let a:=BinaryIRSProfile.domain i
 let y:=C (D.y i)
 let V:=Ec s+ji y
 let P:=ji (p+q*y)
 let Q:=ji q
 let R:=ji (r+q*y^2)
 let c:ℤ:=if D.k i=3 then 1 else 0
 have b (u:E)(un:u≠0):ord x (ext u)=ord a u:=by rw[ix,aWQ jK a u un]
 have j:
   (P=0\/1+2*c<=ord a P)/\2*c<=ord a Q/\(R=0\/2+2*c<=ord a R) /\
   (V≠0->(P=0\/3+4*c<=2*ord a P+ord a V) /\
    1+4*c<=2*ord a Q+ord a V/\(R=0\/5+4*c<=2*ord a R+ord a V)):=by
  by_cases h:D.k i=3
  ·simpa only[c,h,ite_true,mul_one,show (1:ℤ)+2=3 by decide,show (2:ℤ)+2=4 by decide,
    show (3:ℤ)+4=7 by decide,show (1:ℤ)+4=5 by decide,show (5:ℤ)+4=9 by decide] using
    l6o s i h g G p q r o p2 m t
  have O:P=0\/1<=ord a P:=by
   have d:=(dja i H p q r p2 m t).1
   exact d.imp (by intro z;change ji (p+q*y)=0;rw[z,map_zero])
    (by intro z;change (1:ℤ)<=ord a (ji (p+q*y));rw[ord_algebraMap];exact_mod_cast z)
  have S:R=0\/2<=ord a R:=by
   have d:=uA9k i H G p q r p2 m t
   exact d.imp (by intro z;change ji (r+q*y^2)=0;rw[z,map_zero])
    (by intro z;change (2:ℤ)<=ord a (ji (r+q*y^2));rw[ord_algebraMap];exact_mod_cast z)
  have w:0<=ord a Q:=by change 0<=ord a (ji q);rw[ord_algebraMap];positivity
  have l (n:V≠0):
    (P=0\/3<=2*ord a P+ord a V)/\1<=2*ord a Q+ord a V /\
     (R=0\/5<=2*ord a R+ord a V):=
   uA9l s i H cap G p q r o p2 m t n
  simpa only[c,h,ite_false,mul_zero,add_zero] using And.intro O (And.intro w (And.intro S l))
 obtain⟨P0,w,R0,mx⟩:=j
 have v:ext P=0\/1+2*c<=ord x (ext P):=by
  rw[ix]
  exact uqD _ _ _ P0
 have A:2*c<=ord x (ext Q):=by rw[b Q (nz _ o)];exact w
 have B:ext R=0\/2+2*c<=ord x (ext R):=by
  rw[ix]
  exact uqD _ _ _ R0
 refine⟨v,A,B,?_⟩
 intro N _
 change ext V≠0 at N
 have f:V≠0:=fun e=>N (by rw[e,map_zero])
 change (ext P=0\/3+4*c<=2*ord x (ext P)+ord x (ext V)) /\
  1+4*c<=2*ord x (ext Q)+ord x (ext V) /\
  (ext R=0\/5+4*c<=2*ord x (ext R)+ord x (ext V))
 obtain⟨mp,mq,mr⟩:=mx f
 refine⟨?_,?_,?_⟩
 ·by_cases J:P=0
  ·exact Or.inl (by rw[J,map_zero])
  exact Or.inr (by rw[b P J,b V f];exact mp.resolve_left J)
 ·rw[b Q (nz _ o),b V f]
  exact mq
 ·by_cases M:R=0
  ·exact Or.inl (by rw[M,map_zero])
  exact Or.inr (by rw[b R M,b V f];exact mr.resolve_left M)
noncomputable def uil (D:kA):Finset L:=
 ((Finset.univ:Finset I).filter fun i=>D.k i=3).map
  ⟨fun i=>jK (BinaryIRSProfile.domain i),fun _ _ h=>BinaryIRSProfile.domain.injective ((jK).injective h)⟩
noncomputable def PA (D:kA)(x:L):ℤ:=
 if x∈uil D then 1 else 0
lemma upg(D:kA)(i:I)(x:L)(ix:x=jK (BinaryIRSProfile.domain i)):
  PA D x=(if D.k i=3 then 1 else 0):=by
 unfold PA
 have h:x∈uil D↔D.k i=3:=by
  constructor
  ·intro h
   obtain⟨k,hk,e⟩:=Finset.mem_map.mp h
   change jK (BinaryIRSProfile.domain k)=x at e
   have a:=BinaryIRSProfile.domain.injective ((jK).injective (e.trans ix))
   exact a ▸ (Finset.mem_filter.mp hk).2
  ·intro h
   exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,ix.symm⟩
 by_cases z:x∈uil D
 ·rw[if_pos z,if_pos (h.mp z)]
 ·rw[if_neg z,if_neg (fun e=>z (h.mpr e))]
lemma u6F(D:kA)(x:L)
  (a:¬∃ i:I,x=jK (BinaryIRSProfile.domain i)):PA D x=0:=by
 unfold PA
 apply if_neg
 intro h
 obtain⟨i,_,e⟩:=Finset.mem_map.mp h
 exact a ⟨i,e.symm⟩
lemma lho(D:kA)(cap:∀ i,D.k i<=3):
  (uil D).card=D.n3:=by
 unfold uil kA.n3
 rw[Finset.card_map]
 apply congrArg Finset.card
 ext i
 simp only[Finset.mem_filter,Finset.mem_univ,true_and]
 have h:=cap i
 omega
end
section
open Polynomial
set_option maxHeartbeats 3200000
set_option maxRecDepth 6650
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
private lemma fuh(x:F){p V:E}
  (p0:0<=ord x p)(a:0<=ord x (p^2*V)):
  p=0\/(max 0 (-ord x V)+1)/2<=ord x p:=by
 by_cases z:p=0
 ·exact Or.inl z
 by_cases v:ord x V<0
 ·have b:V≠0:=fun z=>by rw[z,uli] at v;omega
  rw[sC x (pow_ne_zero _ z) b,tI x z] at a
  rw[max_eq_right (by omega)]
  exact Or.inr (by omega)
 ·rw[max_eq_left (by omega)]
  exact Or.inr (by omega)
private lemma fo2(x:F){p q r M k:E}
  (g:q≠0)(b:M≠0)(c:k≠0)
  (a:M^2*k=p^2+q*r)(s:ℤ)
  (d:p=0\/s<=2*ord x p)(rB:r=0\/s<=ord x q+ord x r):
  s-2*ord x M<=ord x k:=by
 have e:p^2=0\/s<=ord x (p^2):=by
  by_cases z:p=0
  ·exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0)])
  rw[tI x z]
  exact Or.inr (by simpa only[Nat.cast_ofNat] using d.resolve_left z)
 have f:q*r=0\/s<=ord x (q*r):=by
  by_cases z:r=0
  ·exact Or.inl (by rw[z,mul_zero])
  rw[sC x g z]
  exact Or.inr (rB.resolve_left z)
 have m:=uhn x (a ▸ mul_ne_zero (pow_ne_zero _ b) c) e f
 rw[min_self,<-a,sC x (pow_ne_zero _ b) c,tI x b] at m
 omega
lemma fm1(x:F){p q r V M k U:E}
  (f:q≠0)(g:M≠0)(v:k≠0)(u:U≠0)
  (d:M^2*k=p^2+q*r)(b:M^2*U=r+q*V^2)
  (e:ℤ)(l:ord x M=e)
  (p0:0<=ord x p)(A:0<=ord x q)(o:0<=ord x r)
  (y:0<=ord x (p^2*V))(B:0<=ord x (q^2*V))(D:0<=ord x (r^2*V)):
  ∃ m:ℤ,0<=m/\m<=2*ord x q/\2*((m+1)/2)-2*e<=ord x k /\
   -ord x U<=max 0 (2*m-ord x q)+2*e /\
   -m<=ord x V/\(p=0\/(m+1)/2<=ord x p) /\
   (0 < m->V≠0/\ord x V= -m):=by
 let m:=max 0 (-ord x V)
 have n:p=0\/(m+1)/2<=ord x p:=fuh x p0 y
 have G:(m+1)/2<=ord x q:=(fuh x A B).resolve_left f
 have C:r=0\/(m+1)/2<=ord x r:=fuh x o D
 have j:=fo2 x f g v d (2*((m+1)/2))
  (n.imp_right (by omega)) (C.imp_right (by omega))
 rw[l] at j
 have c:=eeW x f g u b (le_max_right _ _) (Or.inr o)
 rw[l] at c
 change min 0 (ord x q-2*m)-2*e<=ord x U at c
 have w:0<=m:=le_max_left _ _
 have a:-m<=ord x V:=by
  have h:=le_max_right (0:ℤ) (-ord x V)
  omega
 refine⟨m,w,by omega,j,?_,a,n,?_⟩
 ·obtain z|z:=le_total 0 (ord x q-2*m)
  ·rw[min_eq_left z] at c
   rw[max_eq_left (by omega)]
   omega
  ·rw[min_eq_right z] at c
   rw[max_eq_right (by omega)]
   omega
 ·intro mp
  have t:ord x V= -m:=by
   unfold m at mp ⊢
   have s:ord x V<0:=by
    by_contra! h
    rw[max_eq_left (by omega)] at mp
    omega
   rw[max_eq_right (by omega),neg_neg]
  have s:V≠0:=fun z=>by rw[z,uli] at t;omega
  exact⟨s,t⟩
lemma lhC(x:F){p q r V M k U:E}
  (o:q≠0)(f:M≠0)(h:k≠0)(g:U≠0)
  (c:M^2*k=p^2+q*r)(b:M^2*U=r+q*V^2)
  (e:ℤ)(j:ord x M=e)
  (p0:0<=ord x p)(d:0<=ord x q)(s:0<=ord x r)
  (l:0<=ord x (p^2*V))(n:0<=ord x (q^2*V))(t:0<=ord x (r^2*V)):
  ∃ m:ℤ,0<=m/\m<=2*ord x q/\2*((m+1)/2)-2*e<=ord x k /\
   -ord x U<=max 0 (2*m-ord x q)+2*e /\
   (ord x q< m->V≠0/\ord x V= -m/\(p=0\/(m+1)/2<=ord x p)):=by
 obtain⟨m,m0,mt,kC,uC,_,pC,vC⟩ :=
  fm1 x o f h g c b e j p0 d s l n t
 refine⟨m,m0,by omega,kC,uC,?_⟩
 intro a
 obtain⟨vn,vo⟩:=vC (lt_of_le_of_lt d a)
 exact⟨vn,vo,pC⟩
lemma dhw(x:F){p q r V M k U:E}
  (l:q≠0)(g:M≠0)(w:k≠0)(v:U≠0)
  (f:M^2*k=p^2+q*r)(b:M^2*U=r+q*V^2)(j:ord x M=1)
  (c:ℤ)(G:0<=c)
  (p0:p=0\/1+2*c<=ord x p)(H:2*c<=ord x q)(A:r=0\/2+2*c<=ord x r)
  (e:V≠0->ord x V<=0 ->
   (p=0\/3+4*c<=2*ord x p+ord x V) /\
   (1+4*c<=2*ord x q+ord x V)/\(r=0\/5+4*c<=2*ord x r+ord x V)):
  ∃ m:ℤ,0<=m/\m+4*c<=2*ord x q/\2*((m+1)/2)+4*c<=ord x k /\
   -ord x U<=max 0 (2*m-ord x q) /\
   (V=0\/1-m<=ord x V)/\(p=0\/(m+1)/2+1<=ord x p) /\
   (0 < m->V≠0/\ord x V=1-m):=by
 have θ0:0<=ord x q:=by omega
 have d:r=0\/2<=ord x r:=A.imp_right (by omega)
 by_cases a:V=0\/1<=ord x V
 ·have s:=hK9 x l g v j θ0 d a b
  have o:=fo2 x l g w f (2+4*c) (p0.imp_right (by omega))
   (A.imp_right (by omega))
  rw[j] at o
  exact⟨0,by omega,by omega,by omega,by
   have z:=le_max_left (0:ℤ) (2*0-ord x q)
   omega,by simpa only[sub_zero] using a,p0.imp_right (by omega),fun h=>(lt_irrefl _ h).elim⟩
 have t:V≠0:=fun z=>a (Or.inl z)
 have D:ord x V<=0:=by by_contra! h;exact a (Or.inr (by omega))
 obtain⟨pb,qb,rb⟩:=e t D
 let m:=1-ord x V
 have n:ord x V=1-m:=by unfold m;omega
 rw[n] at pb qb rb
 have B:0<=m:=by unfold m;omega
 have J:(m+1)/2+2*c<=ord x q:=by omega
 have y:p=0\/(m+1)/2+1+2*c<=ord x p:=pb.imp_right (by omega)
 have C:r=0\/(m+1)/2+2+2*c<=ord x r:=rb.imp_right (by omega)
 have o:=fo2 x l g w f (2*((m+1)/2)+2+4*c)
  (y.imp_right (by omega)) (C.imp_right (by omega))
 rw[j] at o
 have s:=hLa x l t g v j d b
 rw[n] at s
 have u:min 0 (ord x q-2*m)<=ord x U:=by
  simpa only[show ord x q+2*(1-m)-2=ord x q-2*m by ring] using s
 refine⟨m,B,by omega,by omega,?_,Or.inr n.ge,y.imp_right (by omega),fun _=>⟨t,n⟩⟩
 obtain z|z:=le_total 0 (ord x q-2*m)
 ·rw[min_eq_left z] at u
  rw[max_eq_left (by omega)]
  omega
 ·rw[min_eq_right z] at u
  rw[max_eq_right (by omega)]
  omega
