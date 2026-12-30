import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaFirstPayerNative6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaFirstThree6407
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubl ubY ucB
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
local notation (priority := high) "X" => Polynomial.X
private lemma nz (p:K[X])(a:p≠0):planeMap p≠0 :=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
lemma NativeAlphaData.shifted_odd_plane_equations {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T)(j:q≠0)(y:K) :
  let a:=planeMap (D.gj 2);let b:=planeMap (D.gj 1);let v:=planeValue s+planeMap (C y);let Q:=planeMap q;let d:=planeMap (p+q*C y);let e:=d/Q;let g:=planeMap (C A.gamma)
  Q*v+d=planeMap Ndom*a*(g*R)^2 /\
   rationalOdd (b*v)=rationalOdd (b*e)+g*planeMap Ndom*R/planeMap A.G*A.P /\
   rationalOdd (a*v)=rationalOdd (a*e)+g*a*R/(A.layer.next*planeMap A.G)*A.Q:=by
 dsimp only;let a:=planeMap (D.gj 2);let b:=planeMap (D.gj 1);let Q:=planeMap q;let c:=planeMap p;let yy:=planeMap (C y);let v:=planeValue s;let g:=planeMap (C A.gamma);let d:=planeMap (p+q*C y);have i:Q≠0:=nz _ j;have h:d=c+Q*yy:=by simp only[d,c,Q,yy,map_add,map_mul]
 have k:d/Q=c/Q+yy:=by
  rw[h,add_div,mul_comm Q,mul_div_cancel_right₀ _ i]
 have line:Q*v+c=planeMap Ndom*a*(g*R)^2:=by
  have f:v=c/Q+g^2*planeMap Ndom*a*R^2/Q:=A.line;rw[<-add_div,eq_div_iff i] at f;linear_combination f+(c)*CharTwo.two_eq_zero (R:=E)
 have l:Q*(v+yy)+d=planeMap Ndom*a*(g*R)^2:=by
  rw[h,(uuy Q c 0 v yy).1];exact line
 obtain ⟨e₁,e₂⟩:=A.uAHD j;change rationalOdd (b*v)=rationalOdd (b*(c/Q))+g*planeMap Ndom*R/planeMap A.G*A.P at e₁;change rationalOdd (a*v)=rationalOdd (a*(c/Q))+g*a*R/(A.layer.next*planeMap A.G)*A.Q at e₂;refine ⟨l,?_,?_⟩
 .change rationalOdd (b*(v+yy))=rationalOdd (b*(d/Q))+_
  rw[k,mul_add,mul_add,odd_add,odd_add,e₁];ring
 .change rationalOdd (a*(v+yy))=rationalOdd (a*(d/Q))+_
  rw[k,mul_add,mul_add,odd_add,odd_add,e₂];ring
lemma uADj {D:ubN}(s:ubh D)(i:I)(t:2<= D.k i)(cap:D.k i<=3)(aa:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)(o:D.gj 1≠0)(p q r:K[X])(h:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(g:q^2=(D.gj 2*D.gj 1).derivative)(j:r^2=(D.gj 1*D.gj 0).derivative)(x:L)(ix:x=jK (BinaryIRSProfile.domain i)) :
  let y:=C (D.y i);let V:=ext (planeValue s+planeMap y);let P:=ext (planeMap (p+q*y));let Q:=ext (planeMap q);let R:=ext (planeMap (r+q*y^2));let c:ℤ:=if D.k i=3 then 1 else 0
  (P=0\/1+2*c<= ord x P)/\2*c<= ord x Q/\(R=0\/2+2*c<= ord x R) /\
   (V≠0 -> ord x V<=0 -> (P=0\/3+4*c<=2*ord x P+ord x V) /\
    1+4*c<=2*ord x Q+ord x V/\(R=0\/5+4*c<=2*ord x R+ord x V)):=by
 let a:=BinaryIRSProfile.domain i;let y:=C (D.y i);let V:=planeValue s+planeMap y;let P:=planeMap (p+q*y);let Q:=planeMap q;let R:=planeMap (r+q*y^2);let c:ℤ:=if D.k i=3 then 1 else 0;have b (u:E) (un:u≠0):ord x (ext u)=ord a u:=by rw[ix,ord_extend jK a u un]
 have ab :
   (P=0\/1+2*c<= ord a P)/\2*c<= ord a Q/\(R=0\/2+2*c<= ord a R) /\
   (V≠0 -> (P=0\/3+4*c<=2*ord a P+ord a V) /\
    1+4*c<=2*ord a Q+ord a V/\(R=0\/5+4*c<=2*ord a R+ord a V)):=by
  by_cases l:D.k i=3
  .simpa only [c,l,ite_true,mul_one,show (1:ℤ)+2=3 by decide,show (2:ℤ)+2=4 by decide,
    show (3:ℤ)+4=7 by decide,show (1:ℤ)+4=5 by decide,show (5:ℤ)+4=9 by decide] using
    uCax s i l aa o p q r h p2 g j
  have P1:P=0\/1<= ord a P:=by
   have d:=(uAGg i t p q r p2 g j).1
   exact d.imp (by intro z;change planeMap (p+q*y)=0;rw[z,map_zero])
    (by intro z;change (1:ℤ)<= ord a (planeMap (p+q*y));rw[ord_algebraMap];exact_mod_cast z)
  have R2:R=0\/2<= ord a R:=by
   have d:=uA9k i t o p q r p2 g j
   exact d.imp (by intro z;change planeMap (r+q*y^2)=0;rw[z,map_zero])
    (by intro z;change (2:ℤ)<= ord a (planeMap (r+q*y^2));rw[ord_algebraMap];exact_mod_cast z)
  have m:0<= ord a Q:=by change 0<= ord a (planeMap q);rw[ord_algebraMap];positivity
  have ac (n:V≠0) :
    (P=0\/3<=2*ord a P+ord a V)/\1<=2*ord a Q+ord a V /\
     (R=0\/5<=2*ord a R+ord a V) :=
   uA9l s i t cap o p q r h p2 g j n
  simpa only [c,l,ite_false,mul_zero,add_zero] using And.intro P1 (And.intro m (And.intro R2 ac))
 obtain ⟨P0,m,R0,mx⟩:=ab
 have ad:ext P=0\/1+2*c<= ord x (ext P):=by
  rw[ix];exact uqD _ _ _ P0
 have ae:2*c<= ord x (ext Q):=by rw[b Q (nz _ h)];exact m
 have af:ext R=0\/2+2*c<= ord x (ext R):=by
  rw[ix];exact uqD _ _ _ R0
 refine ⟨ad,ae,af,?_⟩;intro vn _;change ext V≠0 at vn;have f:V≠0:=fun e=>vn (by rw[e,map_zero])
 change (ext P=0\/3+4*c<=2*ord x (ext P)+ord x (ext V)) /\
  1+4*c<=2*ord x (ext Q)+ord x (ext V) /\
  (ext R=0\/5+4*c<=2*ord x (ext R)+ord x (ext V))
 obtain ⟨mp,mq,mr⟩:=mx f;refine ⟨?_,?_,?_⟩
 .by_cases v:P=0
  .exact Or.inl (by rw[v,map_zero])
  exact Or.inr (by rw[b P v,b V f];exact mp.resolve_left v)
 .rw[b Q (nz _ h),b V f]
  exact mq
 .by_cases w:R=0
  .exact Or.inl (by rw[w,map_zero])
  exact Or.inr (by rw[b R w,b V f];exact mr.resolve_left w)
noncomputable def uil (D:ubN):Finset L :=
 ((Finset.univ:Finset I).filter fun i=>D.k i=3).map
  ⟨fun i=>jK (BinaryIRSProfile.domain i),fun _ _ h=>BinaryIRSProfile.domain.injective ((jK).injective h)⟩
noncomputable def udQ (D:ubN)(x:L):ℤ :=
 if x∈uil D then 1 else 0
lemma upg (D:ubN)(i:I)(x:L)(ix:x=jK (BinaryIRSProfile.domain i)) :
  udQ D x=(if D.k i=3 then 1 else 0):=by
 unfold udQ
 have h:x∈uil D↔D.k i=3:=by
  constructor
  .intro h
   obtain ⟨k,hk,e⟩:=Finset.mem_map.mp h;change jK (BinaryIRSProfile.domain k)=x at e;have a:=BinaryIRSProfile.domain.injective ((jK).injective (e.trans ix));exact a ▸ (Finset.mem_filter.mp hk).2
  .intro h
   exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,ix.symm⟩
 by_cases z:x∈uil D
 .rw[if_pos z,if_pos (h.mp z)]
 .rw[if_neg z,if_neg (fun e=>z (h.mpr e))]
lemma u6F (D:ubN)(x:L)(a:¬∃ i:I,x=jK (BinaryIRSProfile.domain i)):udQ D x=0:=by
 unfold udQ;apply if_neg;intro h;obtain ⟨i,_,e⟩:=Finset.mem_map.mp h;exact a ⟨i,e.symm⟩
lemma uBTV (D:ubN)(cap:∀ i,D.k i<=3) :
  (uil D).card=D.n3:=by
 unfold uil ubN.n3;rw[Finset.card_map];apply congrArg Finset.card;ext i;simp only[Finset.mem_filter,Finset.mem_univ,true_and];have h:=cap i;omega
end
section
open Polynomial
set_option maxHeartbeats 3200000
set_option maxRecDepth 6650
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
private lemma uAjC (x:F) {p V:E}(p0:0<= ord x p)(a:0<= ord x (p^2*V)) :
  p=0\/(max 0 (-ord x V)+1)/2<= ord x p:=by
 by_cases z:p=0
 .exact Or.inl z
 by_cases v:ord x V<0
 .have b:V≠0:=fun z=>by rw[z,uli] at v;omega
  rw[ord_mul x (pow_ne_zero _ z) b,ord_pow x z] at a;rw[max_eq_right (by omega)]
  exact Or.inr (by omega)
 .rw[max_eq_left (by omega)]
  exact Or.inr (by omega)
private lemma uAc6 (x:F) {p q r M k:E}(g:q≠0)(a:M≠0)(c:k≠0)(b:M^2*k=p^2+q*r)(s:ℤ)(d:p=0\/s<=2*ord x p)(rB:r=0\/s<= ord x q+ord x r) :
  s-2*ord x M<= ord x k:=by
 have e:p^2=0\/s<= ord x (p^2):=by
  by_cases z:p=0
  .exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0)])
  rw[ord_pow x z];exact Or.inr (by simpa only [Nat.cast_ofNat] using d.resolve_left z)
 have f:q*r=0\/s<= ord x (q*r):=by
  by_cases z:r=0
  .exact Or.inl (by rw[z,mul_zero])
  rw[ord_mul x g z];exact Or.inr (rB.resolve_left z)
 have m:=uhn x (b ▸ mul_ne_zero (pow_ne_zero _ a) c) e f;rw[min_self,<-b,ord_mul x (pow_ne_zero _ a) c,ord_pow x a] at m;omega
lemma uAZb (x:F) {p q r V M k U:E}(a:q≠0)(b:M≠0)(t:k≠0)(s:U≠0)(o:M^2*k=p^2+q*r)(n:M^2*U=r+q*V^2)(e:ℤ)(d:ord x M=e)(p0:0<= ord x p)(w:0<= ord x q)(g:0<= ord x r)(v:0<= ord x (p^2*V))(y:0<= ord x (q^2*V))(rV:0<= ord x (r^2*V)) :
  ∃ m:ℤ,0<= m/\m<=2*ord x q/\2*((m+1)/2)-2*e<= ord x k /\
   -ord x U<= max 0 (2*m-ord x q)+2*e /\
   -m<= ord x V/\(p=0\/(m+1)/2<= ord x p) /\
   (0 < m -> V≠0/\ord x V= -m):=by
 let m:=max 0 (-ord x V);have f:p=0\/(m+1)/2<= ord x p:=uAjC x p0 v;have qC:(m+1)/2<= ord x q:=(uAjC x w y).resolve_left a;have rC:r=0\/(m+1)/2<= ord x r:=uAjC x g rV
 have c:=uAc6 x a b t o (2*((m+1)/2))
  (f.imp_right (by omega)) (rC.imp_right (by omega))
 rw[d] at c;have uC:=uATm x a b s n (le_max_right _ _) (Or.inr g);rw[d] at uC;change min 0 (ord x q-2*m)-2*e<= ord x U at uC;have m0:0<= m:=le_max_left _ _
 have l : -m<= ord x V:=by
  have h:=le_max_right (0:ℤ) (-ord x V);omega
 refine ⟨m,m0,by omega,c,?_,l,f,?_⟩
 .obtain z|z:=le_total 0 (ord x q-2*m)
  .rw[min_eq_left z] at uC
   rw[max_eq_left (by omega)]
   omega
  .rw[min_eq_right z] at uC
   rw[max_eq_right (by omega)]
   omega
 .intro mp
  have j:ord x V= -m:=by
   unfold m at mp ⊢
   have i:ord x V<0:=by
    by_contra! h
    rw[max_eq_left (by omega)] at mp
    omega
   rw[max_eq_right (by omega),neg_neg]
  have i:V≠0:=fun z=>by rw[z,uli] at j;omega
  exact ⟨i,j⟩
lemma uBTi (x:F) {p q r V M k U:E}(n:q≠0)(f:M≠0)(h:k≠0)(g:U≠0)(d:M^2*k=p^2+q*r)(c:M^2*U=r+q*V^2)(e:ℤ)(i:ord x M=e)(p0:0<= ord x p)(a:0<= ord x q)(o:0<= ord x r)(j:0<= ord x (p^2*V))(l:0<= ord x (q^2*V))(s:0<= ord x (r^2*V)) :
  ∃ m:ℤ,0<= m/\m<=2*ord x q/\2*((m+1)/2)-2*e<= ord x k /\
   -ord x U<= max 0 (2*m-ord x q)+2*e /\
   (ord x q< m -> V≠0/\ord x V= -m/\(p=0\/(m+1)/2<= ord x p)):=by
 obtain ⟨m,m0,mt,kC,uC,_,pC,vC⟩ :=
  uAZb x n f h g d c e i p0 a o j l s
 refine ⟨m,m0,by omega,kC,uC,?_⟩
 intro b;obtain ⟨vn,vo⟩:=vC (lt_of_le_of_lt a b);exact ⟨vn,vo,pC⟩
lemma uADn (x:F) {p q r V M k U:E}(e:q≠0)(b:M≠0)(s:k≠0)(o:U≠0)(n:M^2*k=p^2+q*r)(j:M^2*U=r+q*V^2)(d:ord x M=1)(c:ℤ)(c0:0<= c)(p0:p=0\/1+2*c<= ord x p)(q0:2*c<= ord x q)(v:r=0\/2+2*c<= ord x r)(w:V≠0 -> ord x V<=0 ->
   (p=0\/3+4*c<=2*ord x p+ord x V) /\
   (1+4*c<=2*ord x q+ord x V)/\(r=0\/5+4*c<=2*ord x r+ord x V)) :
  ∃ m:ℤ,0<= m/\m+4*c<=2*ord x q/\2*((m+1)/2)+4*c<= ord x k /\
   -ord x U<= max 0 (2*m-ord x q) /\
   (V=0\/1-m<= ord x V)/\(p=0\/(m+1)/2+1<= ord x p) /\
   (0 < m -> V≠0/\ord x V=1-m):=by
 have θ0:0<= ord x q:=by omega
 have l:r=0\/2<= ord x r:=v.imp_right (by omega)
 by_cases a:V=0\/1<= ord x V
 .have uC:=uAwJ x e b o d θ0 l a j
  have g:=uAc6 x e b s n (2+4*c) (p0.imp_right (by omega))
   (v.imp_right (by omega))
  rw[d] at g
  exact ⟨0,by omega,by omega,by omega,by
   have z:=le_max_left (0:ℤ) (2*0-ord x q);omega,by simpa only [sub_zero] using a,p0.imp_right (by omega),fun h=>(lt_irrefl _ h).elim⟩
 have i:V≠0:=fun z=>a (Or.inl z)
 have y:ord x V<=0:=by by_contra! h;exact a (Or.inr (by omega))
 obtain ⟨pb,qb,rb⟩:=w i y;let m:=1-ord x V;have f:ord x V=1-m:=by unfold m;omega
 rw[f] at pb qb rb;have m0:0<= m:=by unfold m;omega
 have qc:(m+1)/2+2*c<= ord x q:=by omega
 have t:p=0\/(m+1)/2+1+2*c<= ord x p:=pb.imp_right (by omega)
 have rC:r=0\/(m+1)/2+2+2*c<= ord x r:=rb.imp_right (by omega)
 have g:=uAc6 x e b s n (2*((m+1)/2)+2+4*c)
  (t.imp_right (by omega)) (rC.imp_right (by omega))
 rw[d] at g;have uC:=uAwK x e i b o d l j;rw[f] at uC
 have u:min 0 (ord x q-2*m)<= ord x U:=by
  simpa only [show ord x q+2*(1-m)-2=ord x q-2*m by ring] using uC
 refine ⟨m,m0,by omega,by omega,?_,Or.inr f.ge,t.imp_right (by omega),fun _=>⟨i,f⟩⟩
 obtain z|z:=le_total 0 (ord x q-2*m)
 .rw[min_eq_left z] at u
  rw[max_eq_left (by omega)]
  omega
 .rw[min_eq_right z] at u
  rw[max_eq_right (by omega)]
  omega
