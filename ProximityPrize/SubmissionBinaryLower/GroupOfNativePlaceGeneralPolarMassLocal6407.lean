import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralPoleContacts6407
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubY ucP ucB
open ueD ubl ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 800000
set_option maxRecDepth 3500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] LY
private theorem nz (p:K[X]) (pn:p≠0):KT p≠0:=
 fun e=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using e))
private theorem Mn:KT LY≠0:=nz _ (fun z=>by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega)
theorem ukT {D:Mt} (S:Ra D)
  (p0:S.P0≠0) (q r:K[X])
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative):
  ud5 S q r≠0:=by
 have z:=ICY S (KT q) (KT r) (KT LY)
  (ud5 S q r) Mn (by rw[<-map_pow,q2]) (by rw[<-map_pow,r2]) rfl
 intro zz
 simp only[zz,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at z
 exact nz _ (mt (uhb _).mp p0) z.symm
theorem G3X {D:Mt} (S:Ra D)
  (p q r:K[X]) (qn:q≠0) (bn:D.gj 1≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (i:I) (hi:2<=D.k i) (Kw:D.k i<=3) (x:L) (ix:x=jK (BinaryIRSProfile.domain i)):
  let V:=ext (iV S+KT (C (D.y i)))
  let P:=ext (KT (p+q*C (D.y i)))
  let Q:=ext (KT q)
  let R:=ext (KT (r+q*(C (D.y i))^2))
  (R=0\/2<=ord x R)/\
  (V≠0 ->ord x V<=0 ->(P=0\/3<=2*ord x P+ord x V)/\
   (1<=2*ord x Q+ord x V)/\(R=0\/5<=2*ord x R+ord x V)):=by
 let AFb:=BinaryIRSProfile.domain i
 let y:=C (D.y i)
 let V:=iV S+KT y
 let P:=KT (p+q*y)
 let Q:=KT q
 let R:=KT (r+q*y^2)
 have localOrd (u:E) (un:u≠0):ord x (ext u)=ord AFb u:=by
  rw[ix,Ccf jK AFb u un]
 have regular:ext R=0\/2<=ord x (ext R):=by
  rw[ix]
  apply uqD AFb R 2
  have gr:=Mr7 i hi bn p q r p2 q2 r2
  exact gr.imp (by intro z;change KT (r+q*y^2)=0;rw[z,map_zero])
   (by intro h;change (2:ℤ)<=ord AFb (KT (r+q*y^2));rw[AKm];exact_mod_cast h)
 refine ⟨regular,?_⟩
 intro vn _
 change ext V≠0 at vn
 have Vn:V≠0:=fun z=>vn (by rw[z,map_zero])
 obtain ⟨ap,mq,br⟩:=Mr8 S i hi Kw bn p q r qn p2 q2 r2 Vn
 change (ext P=0\/3<=2*ord x (ext P)+ord x (ext V))/\
  (1<=2*ord x (ext Q)+ord x (ext V))/\
  (ext R=0\/5<=2*ord x (ext R)+ord x (ext V))
 refine ⟨?_,?_,?_⟩
 .change P=0\/3<=2*ord AFb P+ord AFb V at ap
  rcases ap with z|l
  .exact Or.inl (by rw[z,map_zero])
  by_cases z:P=0
  .exact Or.inl (by rw[z,map_zero])
  exact Or.inr (by rw[localOrd P z,localOrd V Vn];exact l)
 .rw[localOrd Q (nz _ qn),localOrd V Vn]
  exact mq
 .change R=0\/5<=2*ord AFb R+ord AFb V at br
  rcases br with z|l
  .exact Or.inl (by rw[z,map_zero])
  by_cases z:R=0
  .exact Or.inl (by rw[z,map_zero])
  exact Or.inr (by rw[localOrd R z,localOrd V Vn];exact l)
theorem M5D {D:Mt} (S:Ra D)
  (p q r:K[X]) (qn:q≠0) (bn:D.gj 1≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (i:I) (hi:2<=D.k i) (Kw:D.k i=3) (x:L) (ix:x=jK (BinaryIRSProfile.domain i)):
  let V:=ext (iV S+KT (C (D.y i)))
  let P:=ext (KT (p+q*C (D.y i)))
  let Q:=ext (KT q)
  let R:=ext (KT (r+q*(C (D.y i))^2))
  (R=0\/4<=ord x R)/\
  (V≠0 ->ord x V<=0 ->(P=0\/7<=2*ord x P+ord x V)/\
   (5<=2*ord x Q+ord x V)/\(R=0\/9<=2*ord x R+ord x V)):=by
 let AFb:=BinaryIRSProfile.domain i
 let y:=C (D.y i)
 let V:=iV S+KT y
 let P:=KT (p+q*y)
 let Q:=KT q
 let R:=KT (r+q*y^2)
 have localOrd (u:E) (un:u≠0):ord x (ext u)=ord AFb u:=by
  rw[ix,Ccf jK AFb u un]
 have regular:ext R=0\/4<=ord x (ext R):=by
  rw[ix]
  apply uqD AFb R 4
  have gr:=Jpm i Kw bn p q r p2 q2 r2
  exact gr.imp (by intro z;change KT (r+q*y^2)=0;rw[z,map_zero])
   (by intro h;change (4:ℤ)<=ord AFb (KT (r+q*y^2));rw[AKm];exact_mod_cast h)
 refine ⟨regular,?_⟩
 intro vn _
 change ext V≠0 at vn
 have Vn:V≠0:=fun z=>vn (by rw[z,map_zero])
 obtain ⟨ap,mq,br⟩:=Mr9 S i Kw bn p q r qn p2 q2 r2 Vn
 change (ext P=0\/7<=2*ord x (ext P)+ord x (ext V))/\
  (5<=2*ord x (ext Q)+ord x (ext V))/\
  (ext R=0\/9<=2*ord x (ext R)+ord x (ext V))
 refine ⟨?_,?_,?_⟩
 .change P=0\/7<=2*ord AFb P+ord AFb V at ap
  rcases ap with z|l
  .exact Or.inl (by rw[z,map_zero])
  by_cases z:P=0
  .exact Or.inl (by rw[z,map_zero])
  exact Or.inr (by rw[localOrd P z,localOrd V Vn];exact l)
 .rw[localOrd Q (nz _ qn),localOrd V Vn]
  exact mq
 .change R=0\/9<=2*ord AFb R+ord AFb V at br
  rcases br with z|l
  .exact Or.inl (by rw[z,map_zero])
  by_cases z:R=0
  .exact Or.inl (by rw[z,map_zero])
  exact Or.inr (by rw[localOrd R z,localOrd V Vn];exact l)
theorem uuy {F:Type*} [Field F] [CharP F 2] (q p r v y:F):
  q*(v+y)+(p+q*y)=q*v+p/\
  (p+q*y)^2+q*(r+q*y^2)=p^2+q*r/\
  (r+q*y^2)+q*(v+y)^2=r+q*v^2:=by
 constructor
 .linear_combination (q*y)*CharTwo.two_eq_zero (R:=F)
 constructor
 .rw[add_pow_char _ _ 2,mul_pow]
  linear_combination (q^2*y^2)*CharTwo.two_eq_zero (R:=F)
 .rw[add_pow_char _ _ 2]
  linear_combination (q*y^2)*CharTwo.two_eq_zero (R:=F)
private theorem LC (x:L) (f O:G) (fn:f≠0) (On:O≠0)
  (fd:Ou f=O^2) (e:ℤ) (e01:e=0\/e=1)
  (lower: -e<=ord x f): -e<=ord x O:=by
 have fdn:Ou f≠0:=fd.symm ▸ pow_ne_zero _ On
 have d:=usS x fn fdn (-e) lower
 rw[fd,Vj x On] at d
 change -e-(-e)%2<=2*ord x O at d
 rcases e01 with z|z<;>omega
theorem SSc {D:Mt} (S:Ra D)
  (p0:S.P0≠0) (bn:D.gj 1≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E) (norm:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (Ds:umN D q≠0) (i:I) (hk3:D.k i=3) (x:L) (ix:x=jK (BinaryIRSProfile.domain i)):
  4<=ord x (ext (umN D q*ud5 S q r)):=by
 let a:=ext (KT (D.gj 2))
 let b:=ext (KT (D.gj 1))
 let v:=ext (iV S)
 let P:=ext (KT p)
 let Q:=ext (KT q)
 let B:=ext (KT r)
 let M:=ext (KT LY)
 let f:=ext (udN D)
 let O:=ext (ABB (udN D))
 let AIv:=ext R
 let lam:=ext (KT (C (LY.coeff 1)))
 let Bs8:=((KT p)^2+KT q*KT r)/(KT LY)^2
 let k:=ext Bs8
 let U:=ext (ud5 S q r)
 have an:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc)
 have bn':b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have qn':Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have Mn':M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have ln:lam≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have ku:(KT LY)^2*Bs8=(KT p)^2+KT q*KT r:=by
  unfold Bs8
  rw[mul_comm ((KT LY)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
 have K9:Bs8≠0:=by
  have form:=u4q S (KT p) (KT q) (KT r) (KT LY) Bs8
   (by rw[<-map_pow,p2]) (by rw[<-map_pow,q2]) (by rw[<-map_pow,r2]) ku
  intro z
  simp only[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at form
  exact mul_ne_zero (pow_ne_zero 2 (nz _ (mt (uhb _).mp S.hp)))
   (nz _ (mt (uhb _).mp S.ut9)) form.symm
 have kn:k≠0:=(_root_.map_ne_zero ext).mpr K9
 have Un:U≠0:=(_root_.map_ne_zero ext).mpr (ukT S p0 q r q2 r2)
 have K2:Ou (Q*O)=ext (umN D q):=by
  dsimp only[Q,O,umN]
  rw[<-map_mul,uh8]
 have ds:Ou (Q*O)≠0:=K2.symm ▸ (_root_.map_ne_zero ext).mpr Ds
 have On:O≠0:=fun z=>ds (by rw[z,mul_zero,umm])
 have K7:M^2*k=P^2+Q*B:=by
  simpa only [M,k,P,Q,B,map_mul,map_add,map_pow] using congrArg ext ku
 have K8:M^2*U=B+Q*v^2:=by
  have b:((KT LY)^2)*ud5 S q r=KT r+KT q*(iV S)^2:=by
   unfold ud5
   rw[mul_comm ((KT LY)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,U,B,Q,v,map_mul,map_pow,map_add] using congrArg ext b
 have fEq:f=a*b/M:=by
  dsimp only[f,a,b,M,udN]
  rw[map_div₀,map_mul,map_mul]
 have fd:Ou f=O^2:=by
  dsimp only[f,O]
  rw[uh8]
  exact map_pow ext _ _
 have fn:f≠0:=fEq.symm ▸ div_ne_zero (mul_ne_zero an bn') Mn'
 have fdn:Ou f≠0:=fd.symm ▸ pow_ne_zero _ On
 have md:Ou M=lam:=by
  dsimp only[M,lam]
  rw[uh8,ufU,ue4.1]
 have l0:ord x lam=0:=uiZ x _
 have qr:Q^2=lam*f+M*O^2:=by
  have Kj:a*b=M*f:=by rw[fEq,mul_comm M,div_mul_cancel₀ _ Mn']
  have u:Ou (a*b)=Q^2:=by
   dsimp only[a,b,Q]
   rw[<-map_mul,uh8,<-map_mul,ufU,<-q2,map_pow,map_pow]
  rw[<-u,Kj,ugO,md,fd]
 have L6:Ou Bs8=umN D q*R^2:=
  (u4w S p q r p2 q2 r2 R T norm).2.2
 have kd:Ou k=Ou (Q*O)*AIv^2:=by
  dsimp only[k]
  rw[uh8]
  change ext (Ou Bs8)=_
  rw[L6,map_mul,map_pow,<-K2]
 obtain ⟨gamma,Civ,line⟩:=u0r S p q p2 q2 R T norm
 let g:=ext (KT (C gamma))
 have gn:g≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr
  (fun z=>ue4.2.1 (by rw[<-Civ,z,zero_pow (by decide)]))))
 have g0:ord x g=0:=uiZ x _
 have lin:Q*v+P=M*a*(g*AIv)^2:=by
  simpa only [Q,v,P,M,a,g,AIv,map_add,map_mul,map_pow] using congrArg ext line
 have a0:0<=ord x a:=by dsimp only[a];rw[ucj];positivity
 have b0:0<=ord x b:=by dsimp only[b];rw[ucj];positivity
 have L7:0<=ord x P:=by dsimp only[P];rw[ucj];positivity
 have q0:0<=ord x Q:=by dsimp only[Q];rw[ucj];positivity
 have bW:0<=ord x B:=by dsimp only[B];rw[ucj];positivity
 have K3:ord x f=ord x a+ord x b-ord x M:=by
  rw[fEq,AOi x (mul_ne_zero an bn') Mn',Tp x an bn']
 rw[map_mul,<-K2]
 have hi:2<=D.k i:=by omega
 have mo:ord x M=1:=ulo x ⟨i,ix⟩
 have b3:3<=ord x b:=by
  dsimp only[b]
  rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
  have h:=(le_rootMultiplicity_iff bn).mpr (ujA.ul2 i)
  change 2*D.k i-3<=(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i) at h
  omega
 have f2:2<=ord x f:=by rw[K3,mo];omega
 have o1:1<=ord x O:=by
  have hd:=usS x fn fdn 2 f2
  rw[fd,Vj x On] at hd
  change 2<=2*ord x O at hd
  omega
 have a1:1<=ord x a:=by
  dsimp only[a]
  rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
  have h:=(le_rootMultiplicity_iff D.ucc).mpr (D.utB i)
  omega
 have q1:2<=ord x Q:=by
  have f3:3<=ord x f:=by rw[K3,mo];omega
  have fa:3<=ord x (lam*f):=by rw[Tp x ln fn,l0];omega
  have fb:3<=ord x (M*O^2):=by
   rw[Tp x Mn' (pow_ne_zero _ On),Vj x On,mo]
   omega
  have bound:=uhn x (qr ▸ pow_ne_zero 2 qn') (Or.inr fa) (Or.inr fb)
  rw[<-qr,Vj x qn'] at bound
  omega
 let yy:=C (D.y i)
 let V:=ext (iV S+KT yy)
 let lN:=ext (KT (p+q*yy))
 let APc:=ext (KT (r+q*yy^2))
 have b1:1<=ord x b:=by
  dsimp only[b]
  rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
  have e:=(rootMultiplicity_pos bn).mpr (upT i hi)
  omega
 have O0:0<=ord x O:=by
  have raw:0<=ord x f:=by rw[K3,mo];linarith only[a0,b1]
  have hd:=usS x fn fdn 0 raw
  rw[fd,Vj x On] at hd
  change 0<=2*ord x O at hd
  linarith only[hd]
 have K6:V=v+ext (KT yy):=by
  simp only[V,v,map_add]
 have K5:lN=P+Q*ext (KT yy):=by
  simp only[lN,P,Q,map_add,map_mul]
 have K4:APc=B+Q*(ext (KT yy))^2:=by
  simp only[APc,B,Q,map_add,map_mul,map_pow]
 obtain ⟨c₁,c₂,AtV⟩:=uuy Q P B v (ext (KT yy))
 have lp:Q*V+lN=M*a*(g*AIv)^2:=by
  rw[K6,K5,c₁]
  exact lin
 have kp:M^2*k=lN^2+Q*APc:=by
  rw[K5,K4,c₂]
  exact K7
 have up:M^2*U=APc+Q*V^2:=by
  rw[K4,K6,AtV]
  exact K8
 obtain ⟨rg,three⟩:=M5D S p q r qn bn p2 q2 r2 i hi hk3 x ix
 exact SHP x an bn' qn' Mn' gn ln kn Un g0 l0 ds lp kp kd up
  fEq qr mo a1 b1 q1 o1 rg three
theorem SSb {D:Mt} (S:Ra D)
  (p0:S.P0≠0) (bn:D.gj 1≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E) (norm:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (Ds:umN D q≠0) (Kw:∀ i,D.k i<=3) (x:L):
  -4*oM D x<=ord x (ext (umN D q*ud5 S q r)):=by
 let a:=ext (KT (D.gj 2))
 let b:=ext (KT (D.gj 1))
 let v:=ext (iV S)
 let P:=ext (KT p)
 let Q:=ext (KT q)
 let B:=ext (KT r)
 let M:=ext (KT LY)
 let f:=ext (udN D)
 let O:=ext (ABB (udN D))
 let AIv:=ext R
 let lam:=ext (KT (C (LY.coeff 1)))
 let Bs8:=((KT p)^2+KT q*KT r)/(KT LY)^2
 let k:=ext Bs8
 let U:=ext (ud5 S q r)
 have an:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc)
 have bn':b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have qn':Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have Mn':M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have ln:lam≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have ku:(KT LY)^2*Bs8=(KT p)^2+KT q*KT r:=by
  unfold Bs8
  rw[mul_comm ((KT LY)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
 have K9:Bs8≠0:=by
  have form:=u4q S (KT p) (KT q) (KT r) (KT LY) Bs8
   (by rw[<-map_pow,p2]) (by rw[<-map_pow,q2]) (by rw[<-map_pow,r2]) ku
  intro z
  simp only[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at form
  exact mul_ne_zero (pow_ne_zero 2 (nz _ (mt (uhb _).mp S.hp)))
   (nz _ (mt (uhb _).mp S.ut9)) form.symm
 have kn:k≠0:=(_root_.map_ne_zero ext).mpr K9
 have Un:U≠0:=(_root_.map_ne_zero ext).mpr (ukT S p0 q r q2 r2)
 have K2:Ou (Q*O)=ext (umN D q):=by
  dsimp only[Q,O,umN]
  rw[<-map_mul,uh8]
 have ds:Ou (Q*O)≠0:=K2.symm ▸ (_root_.map_ne_zero ext).mpr Ds
 have On:O≠0:=fun z=>ds (by rw[z,mul_zero,umm])
 have K7:M^2*k=P^2+Q*B:=by
  simpa only [M,k,P,Q,B,map_mul,map_add,map_pow] using congrArg ext ku
 have K8:M^2*U=B+Q*v^2:=by
  have b:((KT LY)^2)*ud5 S q r=KT r+KT q*(iV S)^2:=by
   unfold ud5
   rw[mul_comm ((KT LY)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,U,B,Q,v,map_mul,map_pow,map_add] using congrArg ext b
 have fEq:f=a*b/M:=by
  dsimp only[f,a,b,M,udN]
  rw[map_div₀,map_mul,map_mul]
 have fd:Ou f=O^2:=by
  dsimp only[f,O]
  rw[uh8]
  exact map_pow ext _ _
 have fn:f≠0:=fEq.symm ▸ div_ne_zero (mul_ne_zero an bn') Mn'
 have fdn:Ou f≠0:=fd.symm ▸ pow_ne_zero _ On
 have md:Ou M=lam:=by
  dsimp only[M,lam]
  rw[uh8,ufU,ue4.1]
 have l0:ord x lam=0:=uiZ x _
 have qr:Q^2=lam*f+M*O^2:=by
  have Kj:a*b=M*f:=by rw[fEq,mul_comm M,div_mul_cancel₀ _ Mn']
  have u:Ou (a*b)=Q^2:=by
   dsimp only[a,b,Q]
   rw[<-map_mul,uh8,<-map_mul,ufU,<-q2,map_pow,map_pow]
  rw[<-u,Kj,ugO,md,fd]
 have L6:Ou Bs8=umN D q*R^2:=
  (u4w S p q r p2 q2 r2 R T norm).2.2
 have kd:Ou k=Ou (Q*O)*AIv^2:=by
  dsimp only[k]
  rw[uh8]
  change ext (Ou Bs8)=_
  rw[L6,map_mul,map_pow,<-K2]
 obtain ⟨gamma,Civ,line⟩:=u0r S p q p2 q2 R T norm
 let g:=ext (KT (C gamma))
 have gn:g≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr
  (fun z=>ue4.2.1 (by rw[<-Civ,z,zero_pow (by decide)]))))
 have g0:ord x g=0:=uiZ x _
 have lin:Q*v+P=M*a*(g*AIv)^2:=by
  simpa only [Q,v,P,M,a,g,AIv,map_add,map_mul,map_pow] using congrArg ext line
 have a0:0<=ord x a:=by dsimp only[a];rw[ucj];positivity
 have b0:0<=ord x b:=by dsimp only[b];rw[ucj];positivity
 have L7:0<=ord x P:=by dsimp only[P];rw[ucj];positivity
 have q0:0<=ord x Q:=by dsimp only[Q];rw[ucj];positivity
 have bW:0<=ord x B:=by dsimp only[B];rw[ucj];positivity
 have K3:ord x f=ord x a+ord x b-ord x M:=by
  rw[fEq,AOi x (mul_ne_zero an bn') Mn',Tp x an bn']
 rw[map_mul,<-K2]
 have pP:0<=ord x (P^2*v):=umt S 2 0 p p2 x
 have qP:0<=ord x (Q^2*v):=umt S 2 1 q q2 x
 have bP:0<=ord x (B^2*v):=umt S 1 0 r r2 x
 have L8:Ou (a*v)=0\/0<=ord x (Ou (a*v)):=
  Or.inr (u1m S 2 x)
 have L9:Ou (b*v)=0\/0<=ord x (Ou (b*v)):=
  Or.inr (u1m S 1 x)
 have off (e:ℤ) (e01:e=0\/e=1) (mo:ord x M=e) (allow:oM D x=e):
   -4*oM D x<=ord x (Ou (Q*O)*U):=by
  rw[allow]
  have lower: -e<=ord x f:=by
   rw[K3,mo]
   linarith only[a0,b0]
  exact SHR (a:=a) (b:=b) (p:=P) (q:=Q) (r:=B) (v:=v) (M:=M)
   (f:=f) (O:=O) (g:=g) (R:=AIv) (k:=k) (U:=U)
   x an bn' qn' Mn' gn kn Un g0 ds lin K7 kd K8 fEq fd e mo e01 a0 b0 L7 q0 bW
   (LC x f O fn On fd e e01 lower) pP qP bP L8 L9
 by_cases site:∃ i:I,x=jK (BinaryIRSProfile.domain i)
 .obtain ⟨i,ix⟩:=site
  have mo:ord x M=1:=ulo x ⟨i,ix⟩
  by_cases hi:2<=D.k i
  .have allow:oM D x=0:=by
    unfold oM
    apply if_neg
    intro hx
    obtain ⟨z,mz,eq⟩:=Finset.mem_map.mp hx
    change jK (BinaryIRSProfile.domain z)=x at eq
    have zi:=BinaryIRSProfile.domain.injective ((jK).injective (eq.trans ix))
    have KG:=(Finset.mem_filter.mp mz).2
    rw[zi] at KG
    omega
   rw[allow]
   let yy:=C (D.y i)
   let V:=ext (iV S+KT yy)
   let lN:=ext (KT (p+q*yy))
   let APc:=ext (KT (r+q*yy^2))
   have b1:1<=ord x b:=by
    dsimp only[b]
    rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
    have e:=(rootMultiplicity_pos bn).mpr (upT i hi)
    omega
   have O0:0<=ord x O:=by
    have raw:0<=ord x f:=by rw[K3,mo];linarith only[a0,b1]
    have hd:=usS x fn fdn 0 raw
    rw[fd,Vj x On] at hd
    change 0<=2*ord x O at hd
    linarith only[hd]
   have K6:V=v+ext (KT yy):=by
    simp only[V,v,map_add]
   have K5:lN=P+Q*ext (KT yy):=by
    simp only[lN,P,Q,map_add,map_mul]
   have K4:APc=B+Q*(ext (KT yy))^2:=by
    simp only[APc,B,Q,map_add,map_mul,map_pow]
   obtain ⟨c₁,c₂,AtV⟩:=uuy Q P B v (ext (KT yy))
   have lp:Q*V+lN=M*a*(g*AIv)^2:=by
    rw[K6,K5,c₁]
    exact lin
   have kp:M^2*k=lN^2+Q*APc:=by
    rw[K5,K4,c₂]
    exact K7
   have up:M^2*U=APc+Q*V^2:=by
    rw[K4,K6,AtV]
    exact K8
   obtain ⟨rg,three⟩:=G3X S p q r qn bn p2 q2 r2 i hi (Kw i) x ix
   simpa only [mul_zero] using SHN x an bn' qn' Mn' gn ln kn Un g0 l0 ds lp kp kd up
    fEq qr mo a0 b1 q0 O0 rg three
  .have allow:oM D x=1:=by
    unfold oM
    apply if_pos
    exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
   exact off 1 (Or.inr rfl) mo allow
 .have mo:=usX x site
  have allow:oM D x=0:=by
   unfold oM
   apply if_neg
   intro hx
   obtain ⟨i,_,eq⟩:=Finset.mem_map.mp hx
   exact site ⟨i,eq.symm⟩
  exact off 0 (Or.inl rfl) mo allow
end
section
open Polynomial
set_option maxHeartbeats 2800000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
theorem GBE (x:F) {p q r v M k:E}
  (qn:q≠0) (Mn:M≠0) (kn:k≠0) (det:M^2*k=p^2+q*r)
  (p0:0<=ord x p) (q0:0<=ord x q) (r0:0<=ord x r)
  (p2v:0<=ord x (p^2*v)) (q2v:0<=ord x (q^2*v)) (r2v:0<=ord x (r^2*v)):
  max 0 (-ord x v)-2*ord x M<=ord x k:=by
 let m:=max 0 (-ord x v)
 have p2:p^2=0\/m<=ord x (p^2):=by
  by_cases z:p=0
  .exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0)])
  by_cases Qw:0>ord x v
  .have vn:v≠0:=fun e=>by rw[e,uli] at Qw;omega
   rw[Tp x (pow_ne_zero _ z) vn] at p2v
   refine Or.inr ?_
   unfold m
   rw[max_eq_right (by omega)]
   omega
  .right
   unfold m
   rw[max_eq_left (by omega),Vj x z]
   simp only[Nat.cast_ofNat]
   omega
 have qr:q*r=0\/m<=ord x (q*r):=by
  by_cases z:r=0
  .exact Or.inl (by rw[z,mul_zero])
  by_cases Qw:0>ord x v
  .have vn:v≠0:=fun e=>by rw[e,uli] at Qw;omega
   rw[Tp x (pow_ne_zero _ qn) vn,Vj x qn] at q2v
   rw[Tp x (pow_ne_zero _ z) vn,Vj x z] at r2v
   right
   unfold m
   rw[max_eq_right (by omega),Tp x qn z]
   omega
  .right
   unfold m
   rw[max_eq_left (by omega),Tp x qn z]
   omega
 have C2X:=uhn x (det ▸ mul_ne_zero (pow_ne_zero _ Mn) kn) p2 qr
 rw[min_self,<-det,Tp x (pow_ne_zero _ Mn) kn,Vj x Mn] at C2X
 change m-2*ord x M<=ord x k
 omega
theorem My2 (x:F) {p q r V M k:E}
  (qn:q≠0) (Mn:M≠0) (kn:k≠0) (det:M^2*k=p^2+q*r) (me:ord x M=1)
  (q0:0<=ord x q) (p1:p=0\/1<=ord x p) (r2:r=0\/2<=ord x r)
  (UT:V≠0 ->ord x V<=0 ->
   (p=0\/3<=2*ord x p+ord x V)/\(1<=2*ord x q+ord x V)/\
   (r=0\/5<=2*ord x r+ord x V)):
  0<=ord x k/\(V≠0 ->ord x V<=0 ->1-ord x V<=ord x k):=by
 have cost (m:ℤ) (pB:p=0\/m+2<=2*ord x p)
   (rB:r=0\/m+2<=ord x q+ord x r):m<=ord x k:=by
  have p2:p^2=0\/m+2<=ord x (p^2):=by
   by_cases z:p=0
   .exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0)])
   rw[Vj x z]
   exact Or.inr (by simpa only [Nat.cast_ofNat] using pB.resolve_left z)
  have rb:q*r=0\/m+2<=ord x (q*r):=by
   by_cases z:r=0
   .exact Or.inl (by rw[z,mul_zero])
   rw[Tp x qn z]
   exact Or.inr (rB.resolve_left z)
  have h:=uhn x (det ▸ mul_ne_zero (pow_ne_zero _ Mn) kn) p2 rb
  rw[min_self,<-det,Tp x (pow_ne_zero _ Mn) kn,Vj x Mn,me] at h
  omega
 refine ⟨cost 0 (p1.imp_right (by omega)) (r2.imp_right (by omega)),?_⟩
 intro vn vo
 obtain ⟨pB,qB,rB⟩:=UT vn vo
 exact cost (1-ord x V) (pB.imp_right (by omega)) (rB.imp_right (by omega))
theorem SHL (x:F) {p q r v M J k:E}
  (qn:q≠0) (Mn:M≠0) (kn:k≠0)
  (line:M*J=q*v+p) (det:M^2*k=p^2+q*r)
  (e:ℤ) (e0:0<=e) (me:ord x M=e)
  (p0:0<=ord x p) (q0:0<=ord x q) (r0:0<=ord x r)
  (p2v:0<=ord x (p^2*v)) (q2v:0<=ord x (q^2*v)) (r2v:0<=ord x (r^2*v)):
  2*max 0 (-ord x J)<=ord x k+4*e:=by
 let m:=max 0 (-ord x v)
 let θ:=ord x q
 have m0:0<=m:=le_max_left _ _
 have GZn: -m<=ord x v:=by have h:=le_max_right (0:ℤ) (-ord x v);omega
 have qV:q*v=0\/θ-m<=ord x (q*v):=by
  by_cases z:v=0
  .exact Or.inl (by rw[z,mul_zero])
  rw[Tp x qn z]
  exact Or.inr (by unfold θ;omega)
 have C2X:=GBE x qn Mn kn det p0 q0 r0 p2v q2v r2v
 change m-2*ord x M<=ord x k at C2X
 rw[me] at C2X
 by_cases jz:J=0
 .rw[jz,uli,neg_zero,max_self,mul_zero]
  omega
 have L5:=uhn x (line ▸ mul_ne_zero Mn jz) qV (Or.inr p0)
 rw[<-line,Tp x Mn jz,me] at L5
 have q2:m<=2*θ:=by
  by_cases Qw:0>ord x v
  .have vn:v≠0:=fun e=>by rw[e,uli] at Qw;omega
   rw[Tp x (pow_ne_zero _ qn) vn,Vj x qn] at q2v
   unfold m θ
   rw[max_eq_right (by omega)]
   omega
  .unfold m θ
   rw[max_eq_left (by omega)]
   omega
 by_cases Qw:0>ord x J
 .rw[max_eq_right (by omega)]
  obtain z|z:=le_total (θ-m) 0
  .rw[min_eq_left z] at L5
   omega
  .rw[min_eq_right z] at L5
   omega
 .rw[max_eq_left (by omega),mul_zero]
  omega
theorem SHK (x:F) {p q r V M J k:E}
  (qn:q≠0) (Mn:M≠0) (kn:k≠0)
  (line:M*J=q*V+p) (det:M^2*k=p^2+q*r) (me:ord x M=1)
  (q0:0<=ord x q) (p1:p=0\/1<=ord x p) (r2:r=0\/2<=ord x r)
  (UT:V≠0 ->ord x V<=0 ->
   (p=0\/3<=2*ord x p+ord x V)/\(1<=2*ord x q+ord x V)/\
   (r=0\/5<=2*ord x r+ord x V)):
  2*max 0 (-ord x J)<=ord x k:=by
 let m:= -ord x V
 have IyK:p^2=0\/2<=ord x (p^2):=by
  by_cases z:p=0
  .exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0)])
  rw[Vj x z]
  exact Or.inr (by have p:=p1.resolve_left z;omega)
 have ImW:q*r=0\/2<=ord x (q*r):=by
  by_cases z:r=0
  .exact Or.inl (by rw[z,mul_zero])
  rw[Tp x qn z]
  exact Or.inr (by have r:=r2.resolve_left z;omega)
 have knn:=uhn x (det ▸ mul_ne_zero (pow_ne_zero _ Mn) kn) IyK ImW
 rw[min_self,<-det,Tp x (pow_ne_zero _ Mn) kn,Vj x Mn,me] at knn
 by_cases jz:J=0
 .rw[jz,uli,neg_zero,max_self,mul_zero]
  omega
 have close (h:V=0\/1<=ord x V):0<=ord x J:=by
  have qV:q*V=0\/1<=ord x (q*V):=by
   by_cases z:V=0
   .exact Or.inl (by rw[z,mul_zero])
   rw[Tp x qn z]
   exact Or.inr (by have h:=h.resolve_left z;omega)
  have o:=uhn x (line ▸ mul_ne_zero Mn jz) qV p1
  rw[min_self,<-line,Tp x Mn jz,me] at o
  omega
 by_cases e:V=0\/1<=ord x V
 .rw[max_eq_left (by have h:=close e;omega),mul_zero]
  omega
 have Vn:V≠0:=fun z=>e (Or.inl z)
 have v0:ord x V<=0:=by by_contra! h;exact e (Or.inr (by omega))
 obtain ⟨pp,qq,rr⟩:=UT Vn v0
 have vm:ord x V= -m:=by simp only[m,neg_neg]
 rw[vm] at pp qq rr
 have Jfl:p^2=0\/m+3<=ord x (p^2):=by
  by_cases z:p=0
  .exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0)])
  rw[Vj x z]
  exact Or.inr (by have p:=pp.resolve_left z;omega)
 have IyQ:q*r=0\/m+3<=ord x (q*r):=by
  by_cases z:r=0
  .exact Or.inl (by rw[z,mul_zero])
  rw[Tp x qn z]
  exact Or.inr (by have r:=rr.resolve_left z;omega)
 have kk:=uhn x (det ▸ mul_ne_zero (pow_ne_zero _ Mn) kn) Jfl IyQ
 rw[min_self,<-det,Tp x (pow_ne_zero _ Mn) kn,Vj x Mn,me] at kk
 have qV:q*V=0\/ord x q-m<=ord x (q*V):=by
  rw[Tp x qn Vn,vm]
  exact Or.inr (by omega)
 have jj:=uhn x (line ▸ mul_ne_zero Mn jz) qV p1
 rw[<-line,Tp x Mn jz,me] at jj
 by_cases Qw:ord x J<0
 .rw[max_eq_right (by omega)]
  have g:ord x q-m<=1:=by
   by_contra! Itd
   rw[min_eq_right Itd.le] at jj
   omega
  rw[min_eq_left g] at jj
  omega
 .rw[max_eq_left (by omega),mul_zero]
  omega
