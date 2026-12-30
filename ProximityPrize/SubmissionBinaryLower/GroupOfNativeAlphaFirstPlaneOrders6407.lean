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
private theorem nz (p:K[X]) (pn:p≠0):KT p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
theorem Ym.shifted_odd_plane_equations {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} (A:Ym s p q R T) (qn:q≠0) (y:K):
  let a:=KT (D.gj 2)
  let b:=KT (D.gj 1)
  let v:=iV s+KT (C y)
  let Q:=KT q
  let py:=KT (p+q*C y)
  let AUl:=py/Q
  let g:=KT (C A.gamma)
  Q*v+py=KT LY*a*(g*R)^2/\
   ABB (b*v)=ABB (b*AUl)+g*KT LY*R/KT A.G*A.P/\
   ABB (a*v)=ABB (a*AUl)+g*a*R/(A.Ow.next*KT A.G)*A.Q:=by
 dsimp only
 let a:=KT (D.gj 2)
 let b:=KT (D.gj 1)
 let Q:=KT q
 let p₀:=KT p
 let yy:=KT (C y)
 let v:=iV s
 let g:=KT (C A.gamma)
 let py:=KT (p+q*C y)
 have Qn:Q≠0:=nz _ qn
 have pye:py=p₀+Q*yy:=by simp only[py,p₀,Q,yy,map_add,map_mul]
 have vo:py/Q=p₀/Q+yy:=by
  rw[pye,add_div,mul_comm Q,mul_div_cancel_right₀ _ Qn]
 have line:Q*v+p₀=KT LY*a*(g*R)^2:=by
  have f:v=p₀/Q+g^2*KT LY*a*R^2/Q:=A.line
  rw[<-add_div,eq_div_iff Qn] at f
  linear_combination f+(p₀)*CharTwo.two_eq_zero (R:=E)
 have DQZ:Q*(v+yy)+py=KT LY*a*(g*R)^2:=by
  rw[pye,(uuy Q p₀ 0 v yy).1]
  exact line
 obtain ⟨AdM,Af5⟩:=A.G3e qn
 change ABB (b*v)=ABB (b*(p₀/Q))+g*KT LY*R/KT A.G*A.P at AdM
 change ABB (a*v)=ABB (a*(p₀/Q))+g*a*R/(A.Ow.next*KT A.G)*A.Q at Af5
 refine ⟨DQZ,?_,?_⟩
 .change ABB (b*(v+yy))=ABB (b*(py/Q))+_
  rw[vo,mul_add,mul_add,odd_add,odd_add,AdM]
  ring
 .change ABB (a*(v+yy))=ABB (a*(py/Q))+_
  rw[vo,mul_add,mul_add,odd_add,odd_add,Af5]
  ring
theorem G1U {D:Mt} (s:Ra D)
  (i:I) (hi:2<=D.k i) (Kw:D.k i<=3)
  (ADn:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (bn:D.gj 1≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (x:L) (ix:x=jK (BinaryIRSProfile.domain i)):
  let y:=C (D.y i)
  let V:=ext (iV s+KT y)
  let P:=ext (KT (p+q*y))
  let Q:=ext (KT q)
  let R:=ext (KT (r+q*y^2))
  let c:ℤ:=if D.k i=3 then 1 else 0
  (P=0\/1+2*c<=ord x P)/\2*c<=ord x Q/\(R=0\/2+2*c<=ord x R)/\
   (V≠0 ->ord x V<=0 ->(P=0\/3+4*c<=2*ord x P+ord x V)/\
    1+4*c<=2*ord x Q+ord x V/\(R=0\/5+4*c<=2*ord x R+ord x V)):=by
 let AFb:=BinaryIRSProfile.domain i
 let y:=C (D.y i)
 let V:=iV s+KT y
 let P:=KT (p+q*y)
 let Q:=KT q
 let R:=KT (r+q*y^2)
 let c:ℤ:=if D.k i=3 then 1 else 0
 have bOrd (u:E) (un:u≠0):ord x (ext u)=ord AFb u:=by rw[ix,Ccf jK AFb u un]
 have shift:
   (P=0\/1+2*c<=ord AFb P)/\2*c<=ord AFb Q/\(R=0\/2+2*c<=ord AFb R)/\
   (V≠0 ->(P=0\/3+4*c<=2*ord AFb P+ord AFb V)/\
    1+4*c<=2*ord AFb Q+ord AFb V/\(R=0\/5+4*c<=2*ord AFb R+ord AFb V)):=by
  by_cases three:D.k i=3
  .simpa only [c,three,ite_true,mul_one,show (1:ℤ)+2=3 by decide,show (2:ℤ)+2=4 by decide,
    show (3:ℤ)+4=7 by decide,show (1:ℤ)+4=5 by decide,show (5:ℤ)+4=9 by decide] using
    STJ s i three ADn bn p q r qn p2 q2 r2
  have P1:P=0\/1<=ord AFb P:=by
   have d:=(G3L i hi p q r p2 q2 r2).1
   exact d.imp (by intro z;change KT (p+q*y)=0;rw[z,map_zero])
    (by intro z;change (1:ℤ)<=ord AFb (KT (p+q*y));rw[AKm];exact_mod_cast z)
  have R2:R=0\/2<=ord AFb R:=by
   have d:=Mr7 i hi bn p q r p2 q2 r2
   exact d.imp (by intro z;change KT (r+q*y^2)=0;rw[z,map_zero])
    (by intro z;change (2:ℤ)<=ord AFb (KT (r+q*y^2));rw[AKm];exact_mod_cast z)
  have Q0:0<=ord AFb Q:=by change 0<=ord AFb (KT q);rw[AKm];positivity
  have ADd (n:V≠0):
    (P=0\/3<=2*ord AFb P+ord AFb V)/\1<=2*ord AFb Q+ord AFb V/\
     (R=0\/5<=2*ord AFb R+ord AFb V):=
   Mr8 s i hi Kw bn p q r qn p2 q2 r2 n
  simpa only [c,three,ite_false,mul_zero,add_zero] using And.intro P1 (And.intro Q0 (And.intro R2 ADd))
 obtain ⟨P0,Q0,R0,mx⟩:=shift
 have K6:ext P=0\/1+2*c<=ord x (ext P):=by
  rw[ix]
  exact uqD _ _ _ P0
 have K7:2*c<=ord x (ext Q):=by rw[bOrd Q (nz _ qn)];exact Q0
 have K8:ext R=0\/2+2*c<=ord x (ext R):=by
  rw[ix]
  exact uqD _ _ _ R0
 refine ⟨K6,K7,K8,?_⟩
 intro vn _
 change ext V≠0 at vn
 have K2:V≠0:=fun e=>vn (by rw[e,map_zero])
 change (ext P=0\/3+4*c<=2*ord x (ext P)+ord x (ext V))/\
  1+4*c<=2*ord x (ext Q)+ord x (ext V)/\
  (ext R=0\/5+4*c<=2*ord x (ext R)+ord x (ext V))
 obtain ⟨mp,mq,mr⟩:=mx K2
 refine ⟨?_,?_,?_⟩
 .by_cases pn:P=0
  .exact Or.inl (by rw[pn,map_zero])
  exact Or.inr (by rw[bOrd P pn,bOrd V K2];exact mp.resolve_left pn)
 .rw[bOrd Q (nz _ qn),bOrd V K2]
  exact mq
 .by_cases rn:R=0
  .exact Or.inl (by rw[rn,map_zero])
  exact Or.inr (by rw[bOrd R rn,bOrd V K2];exact mr.resolve_left rn)
noncomputable def uil (D:Mt):Finset L:=
 ((Finset.univ:Finset I).filter fun i=>D.k i=3).map
  ⟨fun i=>jK (BinaryIRSProfile.domain i),fun _ _ h=>BinaryIRSProfile.domain.injective ((jK).injective h)⟩
noncomputable def udQ (D:Mt) (x:L):ℤ:=
 if x∈uil D then 1 else 0
theorem upg (D:Mt) (i:I) (x:L) (ix:x=jK (BinaryIRSProfile.domain i)):
  udQ D x=(if D.k i=3 then 1 else 0):=by
 unfold udQ
 have h:x∈uil D↔D.k i=3:=by
  constructor
  .intro h
   obtain ⟨k,hk,e⟩:=Finset.mem_map.mp h
   change jK (BinaryIRSProfile.domain k)=x at e
   have ki:=BinaryIRSProfile.domain.injective ((jK).injective (e.trans ix))
   exact ki ▸ (Finset.mem_filter.mp hk).2
  .intro h
   exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,ix.symm⟩
 by_cases z:x∈uil D
 .rw[if_pos z,if_pos (h.mp z)]
 .rw[if_neg z,if_neg (fun e=>z (h.mpr e))]
theorem u6F (D:Mt) (x:L)
  (away:¬∃ i:I,x=jK (BinaryIRSProfile.domain i)):udQ D x=0:=by
 unfold udQ
 apply if_neg
 intro h
 obtain ⟨i,_,e⟩:=Finset.mem_map.mp h
 exact away ⟨i,e.symm⟩
theorem RiA (D:Mt) (Kw:∀ i,D.k i<=3):
  (uil D).card=D.n3:=by
 unfold uil Mt.n3
 rw[Finset.card_map]
 apply congrArg Finset.card
 ext i
 simp only[Finset.mem_filter,Finset.mem_univ,true_and]
 have h:=Kw i
 omega
end
section
open Polynomial
set_option maxHeartbeats 3200000
set_option maxRecDepth 6650
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
private theorem K4 (x:F) {p V:E}
  (p0:0<=ord x p) (pV:0<=ord x (p^2*V)):
  p=0\/(max 0 (-ord x V)+1)/2<=ord x p:=by
 by_cases z:p=0
 .exact Or.inl z
 by_cases v:ord x V<0
 .have vn:V≠0:=fun z=>by rw[z,uli] at v;omega
  rw[Tp x (pow_ne_zero _ z) vn,Vj x z] at pV
  rw[max_eq_right (by omega)]
  exact Or.inr (by omega)
 .rw[max_eq_left (by omega)]
  exact Or.inr (by omega)
private theorem K3 (x:F) {p q r M k:E}
  (qn:q≠0) (Mn:M≠0) (kn:k≠0)
  (det:M^2*k=p^2+q*r) (s:ℤ)
  (pB:p=0\/s<=2*ord x p) (rB:r=0\/s<=ord x q+ord x r):
  s-2*ord x M<=ord x k:=by
 have pb:p^2=0\/s<=ord x (p^2):=by
  by_cases z:p=0
  .exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0)])
  rw[Vj x z]
  exact Or.inr (by simpa only [Nat.cast_ofNat] using pB.resolve_left z)
 have qb:q*r=0\/s<=ord x (q*r):=by
  by_cases z:r=0
  .exact Or.inl (by rw[z,mul_zero])
  rw[Tp x qn z]
  exact Or.inr (rB.resolve_left z)
 have m:=uhn x (det ▸ mul_ne_zero (pow_ne_zero _ Mn) kn) pb qb
 rw[min_self,<-det,Tp x (pow_ne_zero _ Mn) kn,Vj x Mn] at m
 omega
theorem Jiu (x:F) {p q r V M k U:E}
  (qn:q≠0) (Mn:M≠0) (kn:k≠0) (Un:U≠0)
  (det:M^2*k=p^2+q*r) (quot:M^2*U=r+q*V^2)
  (e:ℤ) (me:ord x M=e)
  (p0:0<=ord x p) (q0:0<=ord x q) (r0:0<=ord x r)
  (pV:0<=ord x (p^2*V)) (qV:0<=ord x (q^2*V)) (rV:0<=ord x (r^2*V)):
  ∃ m:ℤ,0<=m/\m<=2*ord x q/\2*((m+1)/2)-2*e<=ord x k/\
   -ord x U<=max 0 (2*m-ord x q)+2*e/\
   -m<=ord x V/\(p=0\/(m+1)/2<=ord x p)/\
   (0<m ->V≠0/\ord x V= -m):=by
 let m:=max 0 (-ord x V)
 have pC:p=0\/(m+1)/2<=ord x p:=K4 x p0 pV
 have qC:(m+1)/2<=ord x q:=(K4 x q0 qV).resolve_left qn
 have rC:r=0\/(m+1)/2<=ord x r:=K4 x r0 rV
 have kC:=K3 x qn Mn kn det (2*((m+1)/2))
  (pC.imp_right (by omega)) (rC.imp_right (by omega))
 rw[me] at kC
 have uC:=IBe x qn Mn Un quot (le_max_right _ _) (Or.inr r0)
 rw[me] at uC
 change min 0 (ord x q-2*m)-2*e<=ord x U at uC
 have m0:0<=m:=le_max_left _ _
 have K5: -m<=ord x V:=by
  have h:=le_max_right (0:ℤ) (-ord x V)
  omega
 refine ⟨m,m0,by omega,kC,?_,K5,pC,?_⟩
 .obtain z|z:=le_total 0 (ord x q-2*m)
  .rw[min_eq_left z] at uC
   rw[max_eq_left (by omega)]
   omega
  .rw[min_eq_right z] at uC
   rw[max_eq_right (by omega)]
   omega
 .intro mp
  have vo:ord x V= -m:=by
   unfold m at mp ⊢
   have vn:ord x V<0:=by
    by_contra! h
    rw[max_eq_left (by omega)] at mp
    omega
   rw[max_eq_right (by omega),neg_neg]
  have vn:V≠0:=fun z=>by rw[z,uli] at vo;omega
  exact ⟨vn,vo⟩
theorem RiN (x:F) {p q r V M k U:E}
  (qn:q≠0) (Mn:M≠0) (kn:k≠0) (Un:U≠0)
  (det:M^2*k=p^2+q*r) (quot:M^2*U=r+q*V^2)
  (e:ℤ) (me:ord x M=e)
  (p0:0<=ord x p) (q0:0<=ord x q) (r0:0<=ord x r)
  (pV:0<=ord x (p^2*V)) (qV:0<=ord x (q^2*V)) (rV:0<=ord x (r^2*V)):
  ∃ m:ℤ,0<=m/\m<=2*ord x q/\2*((m+1)/2)-2*e<=ord x k/\
   -ord x U<=max 0 (2*m-ord x q)+2*e/\
   (ord x q<m ->V≠0/\ord x V= -m/\(p=0\/(m+1)/2<=ord x p)):=by
 obtain ⟨m,m0,mt,kC,uC,_,pC,vC⟩:=
  Jiu x qn Mn kn Un det quot e me p0 q0 r0 pV qV rV
 refine ⟨m,m0,by omega,kC,uC,?_⟩
 intro deep
 obtain ⟨vn,vo⟩:=vC (lt_of_le_of_lt q0 deep)
 exact ⟨vn,vo,pC⟩
theorem G1Y (x:F) {p q r V M k U:E}
  (qn:q≠0) (Mn:M≠0) (kn:k≠0) (Un:U≠0)
  (det:M^2*k=p^2+q*r) (quot:M^2*U=r+q*V^2) (me:ord x M=1)
  (c:ℤ) (c0:0<=c)
  (p0:p=0\/1+2*c<=ord x p) (q0:2*c<=ord x q) (r0:r=0\/2+2*c<=ord x r)
  (UT:V≠0 ->ord x V<=0 ->
   (p=0\/3+4*c<=2*ord x p+ord x V)/\
   (1+4*c<=2*ord x q+ord x V)/\(r=0\/5+4*c<=2*ord x r+ord x V)):
  ∃ m:ℤ,0<=m/\m+4*c<=2*ord x q/\2*((m+1)/2)+4*c<=ord x k/\
   -ord x U<=max 0 (2*m-ord x q)/\
   (V=0\/1-m<=ord x V)/\(p=0\/(m+1)/2+1<=ord x p)/\
   (0<m ->V≠0/\ord x V=1-m):=by
 have K9:0<=ord x q:=by omega
 have CUJ:r=0\/2<=ord x r:=r0.imp_right (by omega)
 by_cases SP:V=0\/1<=ord x V
 .have uC:=My3 x qn Mn Un me K9 CUJ SP quot
  have kC:=K3 x qn Mn kn det (2+4*c) (p0.imp_right (by omega))
   (r0.imp_right (by omega))
  rw[me] at kC
  exact ⟨0,by omega,by omega,by omega,by
   have z:=le_max_left (0:ℤ) (2*0-ord x q)
   omega,by simpa only [sub_zero] using SP,p0.imp_right (by omega),fun h=>(lt_irrefl _ h).elim⟩
 have vn:V≠0:=fun z=>SP (Or.inl z)
 have v0:ord x V<=0:=by by_contra! h;exact SP (Or.inr (by omega))
 obtain ⟨pb,qb,rb⟩:=UT vn v0
 let m:=1-ord x V
 have vo:ord x V=1-m:=by unfold m;omega
 rw[vo] at pb qb rb
 have m0:0<=m:=by unfold m;omega
 have qc:(m+1)/2+2*c<=ord x q:=by omega
 have pC:p=0\/(m+1)/2+1+2*c<=ord x p:=pb.imp_right (by omega)
 have rC:r=0\/(m+1)/2+2+2*c<=ord x r:=rb.imp_right (by omega)
 have kC:=K3 x qn Mn kn det (2*((m+1)/2)+2+4*c)
  (pC.imp_right (by omega)) (rC.imp_right (by omega))
 rw[me] at kC
 have uC:=My4 x qn vn Mn Un me CUJ quot
 rw[vo] at uC
 have u:min 0 (ord x q-2*m)<=ord x U:=by
  simpa only [show ord x q+2*(1-m)-2=ord x q-2*m by ring] using uC
 refine ⟨m,m0,by omega,by omega,?_,Or.inr vo.ge,pC.imp_right (by omega),fun _=>⟨vn,vo⟩⟩
 obtain z|z:=le_total 0 (ord x q-2*m)
 .rw[min_eq_left z] at u
  rw[max_eq_left (by omega)]
  omega
 .rw[min_eq_right z] at u
  rw[max_eq_right (by omega)]
  omega
