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
attribute [local irreducible] Ndom
private lemma nz (p:K[X])(a:p≠0):planeMap p≠0 :=
 fun e=>a ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using e))
private lemma Mn:planeMap Ndom≠0:=nz _ (fun z=>by
 have h:=udu;rw[z,natDegree_zero] at h;omega)
lemma ukT {D:ubN}(S:ubh D)(p0:S.P0≠0)(q r:K[X])(a:q^2=(D.gj 2*D.gj 1).derivative)(b:r^2=(D.gj 1*D.gj 0).derivative) :
  ud5 S q r≠0:=by
 have z:=uAVL S (planeMap q) (planeMap r) (planeMap Ndom)
  (ud5 S q r) Mn (by rw[<-map_pow,a]) (by rw[<-map_pow,b]) rfl
 intro zz;simp only[zz,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at z
 exact nz _ (mt (uhb _).mp p0) z.symm
lemma uAH0 {D:ubN}(S:ubh D)(p q r:K[X])(g:q≠0)(d:D.gj 1≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(f:q^2=(D.gj 2*D.gj 1).derivative)(j:r^2=(D.gj 1*D.gj 0).derivative)(i:I)(e:2<= D.k i)(cap:D.k i<=3)(x:L)(ix:x=jK (BinaryIRSProfile.domain i)) :
  let V:=ext (planeValue S+planeMap (C (D.y i)));let P:=ext (planeMap (p+q*C (D.y i)));let Q:=ext (planeMap q);let R:=ext (planeMap (r+q*(C (D.y i))^2))
  (R=0\/2<= ord x R) /\
  (V≠0 -> ord x V<=0 -> (P=0\/3<=2*ord x P+ord x V) /\
   (1<=2*ord x Q+ord x V)/\(R=0\/5<=2*ord x R+ord x V)):=by
 let a:=BinaryIRSProfile.domain i;let y:=C (D.y i);let V:=planeValue S+planeMap y;let P:=planeMap (p+q*y);let Q:=planeMap q;let R:=planeMap (r+q*y^2)
 have b (u:E) (un:u≠0):ord x (ext u)=ord a u:=by
  rw[ix,ord_extend jK a u un]
 have n:ext R=0\/2<= ord x (ext R):=by
  rw[ix];apply uqD a R 2;have o:=uA9k i e d p q r p2 f j
  exact o.imp (by intro z;change planeMap (r+q*y^2)=0;rw[z,map_zero])
   (by intro h;change (2:ℤ)<= ord a (planeMap (r+q*y^2));rw[ord_algebraMap];exact_mod_cast h)
 refine ⟨n,?_⟩;intro m _;change ext V≠0 at m;have c:V≠0:=fun z=>m (by rw[z,map_zero])
 obtain ⟨ap,mq,br⟩:=uA9l S i e cap d p q r g p2 f j c
 change (ext P=0\/3<=2*ord x (ext P)+ord x (ext V)) /\
  (1<=2*ord x (ext Q)+ord x (ext V)) /\
  (ext R=0\/5<=2*ord x (ext R)+ord x (ext V))
 refine ⟨?_,?_,?_⟩
 .change P=0\/3<=2*ord a P+ord a V at ap
  rcases ap with z|l
  .exact Or.inl (by rw[z,map_zero])
  by_cases z:P=0
  .exact Or.inl (by rw[z,map_zero])
  exact Or.inr (by rw[b P z,b V c];exact l)
 .rw[b Q (nz _ g),b V c]
  exact mq
 .change R=0\/5<=2*ord a R+ord a V at br
  rcases br with z|l
  .exact Or.inl (by rw[z,map_zero])
  by_cases z:R=0
  .exact Or.inl (by rw[z,map_zero])
  exact Or.inr (by rw[b R z,b V c];exact l)
lemma uBGD {D:ubN}(S:ubh D)(p q r:K[X])(f:q≠0)(d:D.gj 1≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(e:q^2=(D.gj 2*D.gj 1).derivative)(g:r^2=(D.gj 1*D.gj 0).derivative)(i:I)(o:2<= D.k i)(cap:D.k i=3)(x:L)(ix:x=jK (BinaryIRSProfile.domain i)) :
  let V:=ext (planeValue S+planeMap (C (D.y i)));let P:=ext (planeMap (p+q*C (D.y i)));let Q:=ext (planeMap q);let R:=ext (planeMap (r+q*(C (D.y i))^2))
  (R=0\/4<= ord x R) /\
  (V≠0 -> ord x V<=0 -> (P=0\/7<=2*ord x P+ord x V) /\
   (5<=2*ord x Q+ord x V)/\(R=0\/9<=2*ord x R+ord x V)):=by
 let a:=BinaryIRSProfile.domain i;let y:=C (D.y i);let V:=planeValue S+planeMap y;let P:=planeMap (p+q*y);let Q:=planeMap q;let R:=planeMap (r+q*y^2)
 have b (u:E) (un:u≠0):ord x (ext u)=ord a u:=by
  rw[ix,ord_extend jK a u un]
 have m:ext R=0\/4<= ord x (ext R):=by
  rw[ix];apply uqD a R 4;have n:=uAiu i cap d p q r p2 e g
  exact n.imp (by intro z;change planeMap (r+q*y^2)=0;rw[z,map_zero])
   (by intro h;change (4:ℤ)<= ord a (planeMap (r+q*y^2));rw[ord_algebraMap];exact_mod_cast h)
 refine ⟨m,?_⟩;intro j _;change ext V≠0 at j;have c:V≠0:=fun z=>j (by rw[z,map_zero])
 obtain ⟨ap,mq,br⟩:=uA9m S i cap d p q r f p2 e g c
 change (ext P=0\/7<=2*ord x (ext P)+ord x (ext V)) /\
  (5<=2*ord x (ext Q)+ord x (ext V)) /\
  (ext R=0\/9<=2*ord x (ext R)+ord x (ext V))
 refine ⟨?_,?_,?_⟩
 .change P=0\/7<=2*ord a P+ord a V at ap
  rcases ap with z|l
  .exact Or.inl (by rw[z,map_zero])
  by_cases z:P=0
  .exact Or.inl (by rw[z,map_zero])
  exact Or.inr (by rw[b P z,b V c];exact l)
 .rw[b Q (nz _ f),b V c]
  exact mq
 .change R=0\/9<=2*ord a R+ord a V at br
  rcases br with z|l
  .exact Or.inl (by rw[z,map_zero])
  by_cases z:R=0
  .exact Or.inl (by rw[z,map_zero])
  exact Or.inr (by rw[b R z,b V c];exact l)
lemma uuy {F:Type*} [Field F] [CharP F 2](q p r v y:F) :
  q*(v+y)+(p+q*y)=q*v+p /\
  (p+q*y)^2+q*(r+q*y^2)=p^2+q*r /\
  (r+q*y^2)+q*(v+y)^2=r+q*v^2:=by
 constructor
 .linear_combination (q*y)*CharTwo.two_eq_zero (R:=F)
 constructor
 .rw[add_pow_char _ _ 2,mul_pow]
  linear_combination (q^2*y^2)*CharTwo.two_eq_zero (R:=F)
 .rw[add_pow_char _ _ 2]
  linear_combination (q*y^2)*CharTwo.two_eq_zero (R:=F)
private lemma uCWJ (x:L)(f O:G)(i:f≠0)(a:O≠0)(b:rationalDerivative f=O^2)(e:ℤ)(g:e=0\/e=1)(c : -e<= ord x f) : -e<= ord x O:=by
 have h:rationalDerivative f≠0:=b.symm ▸ pow_ne_zero _ a;have d:=usS x i h (-e) c;rw[b,ord_pow x a] at d;change -e-(-e)%2<=2*ord x O at d;rcases g with z|z<;>omega
lemma uCaB {D:ubN}(S:ubh D)(p0:S.P0≠0)(bn:D.gj 1≠0)(p q r:K[X])(qn:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(j:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)(R T:E)(norm:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(Ds:umN D q≠0)(i:I)(ak:D.k i=3)(x:L)(ix:x=jK (BinaryIRSProfile.domain i)) :
  4<= ord x (ext (umN D q*ud5 S q r)):=by
 let a:=ext (planeMap (D.gj 2));let b:=ext (planeMap (D.gj 1));let v:=ext (planeValue S);let P:=ext (planeMap p);let Q:=ext (planeMap q);let B:=ext (planeMap r);let M:=ext (planeMap Ndom);let f:=ext (udN D);let O:=ext (rationalOdd (udN D));let R₀:=ext R;let lam:=ext (planeMap (C (Ndom.coeff 1)));let c:=((planeMap p)^2+planeMap q*planeMap r)/(planeMap Ndom)^2;let k:=ext c;let U:=ext (ud5 S q r);have an:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc);have t:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn);have ac:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn);have l:M≠0:=(_root_.map_ne_zero ext).mpr Mn;have ln:lam≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have ku:(planeMap Ndom)^2*c=(planeMap p)^2+planeMap q*planeMap r:=by
  unfold c;rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
 have ai:c≠0:=by
  have ag:=u4q S (planeMap p) (planeMap q) (planeMap r) (planeMap Ndom) c
   (by rw[<-map_pow,p2]) (by rw[<-map_pow,j]) (by rw[<-map_pow,r2]) ku
  intro z;simp only[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at ag
  exact mul_ne_zero (pow_ne_zero 2 (nz _ (mt (uhb _).mp S.hp)))
   (nz _ (mt (uhb _).mp S.ut9)) ag.symm
 have kn:k≠0:=(_root_.map_ne_zero ext).mpr ai;have Un:U≠0:=(_root_.map_ne_zero ext).mpr (ukT S p0 q r j r2)
 have ab:rationalDerivative (Q*O)=ext (umN D q):=by
  dsimp only[Q,O,umN];rw[<-map_mul,uh8]
 have ds:rationalDerivative (Q*O)≠0:=ab.symm ▸ (_root_.map_ne_zero ext).mpr Ds;have m:O≠0:=fun z=>ds (by rw[z,mul_zero,umm])
 have al:M^2*k=P^2+Q*B:=by
  simpa only [M,k,P,Q,B,map_mul,map_add,map_pow] using congrArg ext ku
 have usq:M^2*U=B+Q*v^2:=by
  have b:((planeMap Ndom)^2)*ud5 S q r=planeMap r+planeMap q*(planeValue S)^2:=by
   unfold ud5;rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,U,B,Q,v,map_mul,map_pow,map_add] using congrArg ext b
 have w:f=a*b/M:=by
  dsimp only[f,a,b,M,udN];rw[map_div₀,map_mul,map_mul]
 have fd:rationalDerivative f=O^2:=by
  dsimp only[f,O];rw[uh8];exact map_pow ext _ _
 have fn:f≠0:=w.symm ▸ div_ne_zero (mul_ne_zero an t) l;have ah:rationalDerivative f≠0:=fd.symm ▸ pow_ne_zero _ m
 have md:rationalDerivative M=lam:=by
  dsimp only[M,lam];rw[uh8,ufU,ue4.1]
 have l0:ord x lam=0:=uiZ x _
 have qr:Q^2=lam*f+M*O^2:=by
  have aj:a*b=M*f:=by rw[w,mul_comm M,div_mul_cancel₀ _ l]
  have u:rationalDerivative (a*b)=Q^2:=by
   dsimp only[a,b,Q];rw[<-map_mul,uh8,<-map_mul,ufU,<-j,map_pow,map_pow]
  rw[<-u,aj,ugO,md,fd]
 have com:rationalDerivative c=umN D q*R^2 :=
  (u4w S p q r p2 j r2 R T norm).2.2
 have kd:rationalDerivative k=rationalDerivative (Q*O)*R₀^2:=by
  dsimp only[k];rw[uh8];change ext (rationalDerivative c)=_;rw[com,map_mul,map_pow,<-ab]
 obtain ⟨gamma,gamma4,line⟩:=u0r S p q p2 j R T norm;let g:=ext (planeMap (C gamma))
 have gn:g≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr
  (fun z=>ue4.2.1 (by rw[<-gamma4,z,zero_pow (by decide)]))))
 have g0:ord x g=0:=uiZ x _
 have lin:Q*v+P=M*a*(g*R₀)^2:=by
  simpa only [Q,v,P,M,a,g,R₀,map_add,map_mul,map_pow] using congrArg ext line
 have a0:0<= ord x a:=by dsimp only[a];rw[ucj];positivity
 have b0:0<= ord x b:=by dsimp only[b];rw[ucj];positivity
 have am:0<= ord x P:=by dsimp only[P];rw[ucj];positivity
 have q0:0<= ord x Q:=by dsimp only[Q];rw[ucj];positivity
 have bW:0<= ord x B:=by dsimp only[B];rw[ucj];positivity
 have aa:ord x f=ord x a+ord x b-ord x M:=by
  rw[w,ord_div x (mul_ne_zero an t) l,ord_mul x an t]
 rw[map_mul,<-ab];have hi:2<= D.k i:=by omega
 have n:ord x M=1:=ulo x ⟨i,ix⟩
 have b3:3<= ord x b:=by
  dsimp only[b];rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective];have h:=(le_rootMultiplicity_iff bn).mpr (ujA.ul2 i);change 2*D.k i-3<=(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i) at h;omega
 have f2:2<= ord x f:=by rw[aa,n];omega
 have o1:1<= ord x O:=by
  have d:=usS x fn ah 2 f2;rw[fd,ord_pow x m] at d;change 2<=2*ord x O at d;omega
 have a1:1<= ord x a:=by
  dsimp only[a];rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective];have h:=(le_rootMultiplicity_iff D.ucc).mpr (D.utB i);omega
 have q1:2<= ord x Q:=by
  have f3:3<=ord x f:=by rw[aa,n];omega
  have fa:3<= ord x (lam*f):=by rw[ord_mul x ln fn,l0];omega
  have fb:3<= ord x (M*O^2):=by
   rw[ord_mul x l (pow_ne_zero _ m),ord_pow x m,n];omega
  have bound:=uhn x (qr ▸ pow_ne_zero 2 ac) (Or.inr fa) (Or.inr fb);rw[<-qr,ord_pow x ac] at bound;omega
 let yy:=C (D.y i);let V:=ext (planeValue S+planeMap yy);let s:=ext (planeMap (p+q*yy));let o:=ext (planeMap (r+q*yy^2))
 have b1:1<= ord x b:=by
  dsimp only[b];rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective];have e:=(rootMultiplicity_pos bn).mpr (upT i hi);omega
 have O0:0<= ord x O:=by
  have raw:0<= ord x f:=by rw[aa,n];linarith only[a0,b1]
  have d:=usS x fn ah 0 raw;rw[fd,ord_pow x m] at d;change 0<=2*ord x O at d;linarith only[d]
 have af:V=v+ext (planeMap yy):=by
  simp only[V,v,map_add]
 have ae:s=P+Q*ext (planeMap yy):=by
  simp only[s,P,Q,map_add,map_mul]
 have ad:o=B+Q*(ext (planeMap yy))^2:=by
  simp only[o,B,Q,map_add,map_mul,map_pow]
 obtain ⟨c₁,c₂,c₃⟩:=uuy Q P B v (ext (planeMap yy))
 have lp:Q*V+s=M*a*(g*R₀)^2:=by
  rw[af,ae,c₁];exact lin
 have kp:M^2*k=s^2+Q*o:=by
  rw[ae,ad,c₂];exact al
 have up:M^2*U=o+Q*V^2:=by
  rw[ad,af,c₃];exact usq
 obtain ⟨rg,three⟩:=uBGD S p q r qn bn p2 j r2 i hi ak x ix
 exact uCIT x an t ac l gn ln kn Un g0 l0 ds lp kp kd up
  w qr n a1 b1 q1 o1 rg three
lemma uCaA {D:ubN}(S:ubh D)(p0:S.P0≠0)(bn:D.gj 1≠0)(p q r:K[X])(qn:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(d:q^2=(D.gj 2*D.gj 1).derivative)(n:r^2=(D.gj 1*D.gj 0).derivative)(R T:E)(norm:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(Ds:umN D q≠0)(cap:∀ i,D.k i<=3)(x:L) :
  -4*ucY D x<= ord x (ext (umN D q*ud5 S q r)):=by
 let a:=ext (planeMap (D.gj 2));let b:=ext (planeMap (D.gj 1));let v:=ext (planeValue S);let P:=ext (planeMap p);let Q:=ext (planeMap q);let B:=ext (planeMap r);let M:=ext (planeMap Ndom);let f:=ext (udN D);let O:=ext (rationalOdd (udN D));let R₀:=ext R;let lam:=ext (planeMap (C (Ndom.coeff 1)));let c:=((planeMap p)^2+planeMap q*planeMap r)/(planeMap Ndom)^2;let k:=ext c;let U:=ext (ud5 S q r);have an:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc);have j:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn);have ai:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn);have h:M≠0:=(_root_.map_ne_zero ext).mpr Mn;have ln:lam≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have ku:(planeMap Ndom)^2*c=(planeMap p)^2+planeMap q*planeMap r:=by
  unfold c;rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
 have aj:c≠0:=by
  have af:=u4q S (planeMap p) (planeMap q) (planeMap r) (planeMap Ndom) c
   (by rw[<-map_pow,p2]) (by rw[<-map_pow,d]) (by rw[<-map_pow,n]) ku
  intro z;simp only[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at af
  exact mul_ne_zero (pow_ne_zero 2 (nz _ (mt (uhb _).mp S.hp)))
   (nz _ (mt (uhb _).mp S.ut9)) af.symm
 have kn:k≠0:=(_root_.map_ne_zero ext).mpr aj;have Un:U≠0:=(_root_.map_ne_zero ext).mpr (ukT S p0 q r d n)
 have w:rationalDerivative (Q*O)=ext (umN D q):=by
  dsimp only[Q,O,umN];rw[<-map_mul,uh8]
 have ds:rationalDerivative (Q*O)≠0:=w.symm ▸ (_root_.map_ne_zero ext).mpr Ds;have On:O≠0:=fun z=>ds (by rw[z,mul_zero,umm])
 have ag:M^2*k=P^2+Q*B:=by
  simpa only [M,k,P,Q,B,map_mul,map_add,map_pow] using congrArg ext ku
 have usq:M^2*U=B+Q*v^2:=by
  have b:((planeMap Ndom)^2)*ud5 S q r=planeMap r+planeMap q*(planeValue S)^2:=by
   unfold ud5;rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,U,B,Q,v,map_mul,map_pow,map_add] using congrArg ext b
 have l:f=a*b/M:=by
  dsimp only[f,a,b,M,udN];rw[map_div₀,map_mul,map_mul]
 have m:rationalDerivative f=O^2:=by
  dsimp only[f,O];rw[uh8];exact map_pow ext _ _
 have fn:f≠0:=l.symm ▸ div_ne_zero (mul_ne_zero an j) h;have aq:rationalDerivative f≠0:=m.symm ▸ pow_ne_zero _ On
 have md:rationalDerivative M=lam:=by
  dsimp only[M,lam];rw[uh8,ufU,ue4.1]
 have l0:ord x lam=0:=uiZ x _
 have qr:Q^2=lam*f+M*O^2:=by
  have al:a*b=M*f:=by rw[l,mul_comm M,div_mul_cancel₀ _ h]
  have u:rationalDerivative (a*b)=Q^2:=by
   dsimp only[a,b,Q];rw[<-map_mul,uh8,<-map_mul,ufU,<-d,map_pow,map_pow]
  rw[<-u,al,ugO,md,m]
 have com:rationalDerivative c=umN D q*R^2 :=
  (u4w S p q r p2 d n R T norm).2.2
 have kd:rationalDerivative k=rationalDerivative (Q*O)*R₀^2:=by
  dsimp only[k];rw[uh8];change ext (rationalDerivative c)=_;rw[com,map_mul,map_pow,<-w]
 obtain ⟨gamma,gamma4,line⟩:=u0r S p q p2 d R T norm;let g:=ext (planeMap (C gamma))
 have gn:g≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr
  (fun z=>ue4.2.1 (by rw[<-gamma4,z,zero_pow (by decide)]))))
 have g0:ord x g=0:=uiZ x _
 have lin:Q*v+P=M*a*(g*R₀)^2:=by
  simpa only [Q,v,P,M,a,g,R₀,map_add,map_mul,map_pow] using congrArg ext line
 have t:0<= ord x a:=by dsimp only[a];rw[ucj];positivity
 have b0:0<= ord x b:=by dsimp only[b];rw[ucj];positivity
 have ar:0<= ord x P:=by dsimp only[P];rw[ucj];positivity
 have q0:0<= ord x Q:=by dsimp only[Q];rw[ucj];positivity
 have bW:0<= ord x B:=by dsimp only[B];rw[ucj];positivity
 have ab:ord x f=ord x a+ord x b-ord x M:=by
  rw[l,ord_div x (mul_ne_zero an j) h,ord_mul x an j]
 rw[map_mul,<-w];have pP:0<= ord x (P^2*v):=umt S 2 0 p p2 x;have qP:0<= ord x (Q^2*v):=umt S 2 1 q d x;have bP:0<= ord x (B^2*v):=umt S 1 0 r n x
 have am:rationalDerivative (a*v)=0\/0<= ord x (rationalDerivative (a*v)) :=
  Or.inr (u1m S 2 x)
 have ao:rationalDerivative (b*v)=0\/0<= ord x (rationalDerivative (b*v)) :=
  Or.inr (u1m S 1 x)
 have ah (e:ℤ) (e01:e=0\/e=1) (mo:ord x M=e) (allow:ucY D x=e) :
   -4*ucY D x<= ord x (rationalDerivative (Q*O)*U):=by
  rw[allow]
  have ak : -e<= ord x f:=by
   rw[ab,mo];linarith only[t,b0]
  exact uCIV (a:=a) (b:=b) (p:=P) (q:=Q) (r:=B) (v:=v) (M:=M)
   (f:=f) (O:=O) (g:=g) (R:=R₀) (k:=k) (U:=U)
   x an j ai h gn kn Un g0 ds lin ag kd usq l m e mo e01 t b0 ar q0 bW
   (uCWJ x f O fn On m e e01 ak) pP qP bP am ao
 by_cases aa:∃ i:I,x=jK (BinaryIRSProfile.domain i)
 .obtain ⟨i,ix⟩:=aa
  have mo:ord x M=1:=ulo x ⟨i,ix⟩
  by_cases hi:2<= D.k i
  .have allow:ucY D x=0:=by
    unfold ucY;apply if_neg;intro hx;obtain ⟨z,mz,eq⟩:=Finset.mem_map.mp hx;change jK (BinaryIRSProfile.domain z)=x at eq;have zi:=BinaryIRSProfile.domain.injective ((jK).injective (eq.trans ix));have ap:=(Finset.mem_filter.mp mz).2;rw[zi] at ap;omega
   rw[allow];let yy:=C (D.y i);let V:=ext (planeValue S+planeMap yy);let s:=ext (planeMap (p+q*yy));let o:=ext (planeMap (r+q*yy^2))
   have b1:1<= ord x b:=by
    dsimp only[b];rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective];have e:=(rootMultiplicity_pos bn).mpr (upT i hi);omega
   have O0:0<= ord x O:=by
    have raw:0<= ord x f:=by rw[ab,mo];linarith only[t,b1]
    have hd:=usS x fn aq 0 raw;rw[m,ord_pow x On] at hd;change 0<=2*ord x O at hd;linarith only[hd]
   have ae:V=v+ext (planeMap yy):=by
    simp only[V,v,map_add]
   have ad:s=P+Q*ext (planeMap yy):=by
    simp only[s,P,Q,map_add,map_mul]
   have ac:o=B+Q*(ext (planeMap yy))^2:=by
    simp only[o,B,Q,map_add,map_mul,map_pow]
   obtain ⟨c₁,c₂,c₃⟩:=uuy Q P B v (ext (planeMap yy))
   have lp:Q*V+s=M*a*(g*R₀)^2:=by
    rw[ae,ad,c₁];exact lin
   have kp:M^2*k=s^2+Q*o:=by
    rw[ad,ac,c₂];exact ag
   have up:M^2*U=o+Q*V^2:=by
    rw[ac,ae,c₃];exact usq
   obtain ⟨rg,three⟩:=uAH0 S p q r qn bn p2 d n i hi (cap i) x ix
   simpa only [mul_zero] using uCIR x an j ai h gn ln kn Un g0 l0 ds lp kp kd up
    l qr mo t b1 q0 O0 rg three
  .have allow:ucY D x=1:=by
    unfold ucY;apply if_pos;exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
   exact ah 1 (Or.inr rfl) mo allow
 .have mo:=usX x aa
  have allow:ucY D x=0:=by
   unfold ucY;apply if_neg;intro hx;obtain ⟨i,_,eq⟩:=Finset.mem_map.mp hx;exact aa ⟨i,eq.symm⟩
  exact ah 0 (Or.inl rfl) mo allow
end
section
open Polynomial
set_option maxHeartbeats 2800000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
lemma uAFf (x:F) {p q r v M k:E}(a:q≠0)(d:M≠0)(g:k≠0)(f:M^2*k=p^2+q*r)(p0:0<= ord x p)(o:0<= ord x q)(s:0<= ord x r)(i:0<= ord x (p^2*v))(j:0<= ord x (q^2*v))(l:0<= ord x (r^2*v)) :
  max 0 (-ord x v)-2*ord x M<= ord x k:=by
 let m:=max 0 (-ord x v)
 have p2:p^2=0\/m<= ord x (p^2):=by
  by_cases z:p=0
  .exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0)])
  by_cases c:0> ord x v
  .have b:v≠0:=fun e=>by rw[e,uli] at c;omega
   rw[ord_mul x (pow_ne_zero _ z) b] at i;refine Or.inr ?_;unfold m;rw[max_eq_right (by omega)]
   omega
  .right
   unfold m;rw[max_eq_left (by omega),ord_pow x z]
   simp only[Nat.cast_ofNat];omega
 have n:q*r=0\/m<= ord x (q*r):=by
  by_cases z:r=0
  .exact Or.inl (by rw[z,mul_zero])
  by_cases c:0> ord x v
  .have b:v≠0:=fun e=>by rw[e,uli] at c;omega
   rw[ord_mul x (pow_ne_zero _ a) b,ord_pow x a] at j;rw[ord_mul x (pow_ne_zero _ z) b,ord_pow x z] at l
   right
   unfold m;rw[max_eq_right (by omega),ord_mul x a z]
   omega
  .right
   unfold m;rw[max_eq_left (by omega),ord_mul x a z]
   omega
 have h:=uhn x (f ▸ mul_ne_zero (pow_ne_zero _ d) g) p2 n;rw[min_self,<-f,ord_mul x (pow_ne_zero _ d) g,ord_pow x d] at h;change m-2*ord x M<= ord x k;omega
lemma uAwI (x:F) {p q r V M k:E}(g:q≠0)(a:M≠0)(d:k≠0)(c:M^2*k=p^2+q*r)(f:ord x M=1)(n:0<= ord x q)(p1:p=0\/1<= ord x p)(i:r=0\/2<= ord x r)(e:V≠0 -> ord x V<=0 ->
   (p=0\/3<=2*ord x p+ord x V)/\(1<=2*ord x q+ord x V) /\
   (r=0\/5<=2*ord x r+ord x V)) :
  0<= ord x k/\(V≠0 -> ord x V<=0 -> 1-ord x V<= ord x k):=by
 have b (m:ℤ) (pB:p=0\/m+2<=2*ord x p)
   (rB:r=0\/m+2<= ord x q+ord x r):m<= ord x k:=by
  have p2:p^2=0\/m+2<= ord x (p^2):=by
   by_cases z:p=0
   .exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0)])
   rw[ord_pow x z];exact Or.inr (by simpa only [Nat.cast_ofNat] using pB.resolve_left z)
  have j:q*r=0\/m+2<= ord x (q*r):=by
   by_cases z:r=0
   .exact Or.inl (by rw[z,mul_zero])
   rw[ord_mul x g z];exact Or.inr (rB.resolve_left z)
  have h:=uhn x (c ▸ mul_ne_zero (pow_ne_zero _ a) d) p2 j;rw[min_self,<-c,ord_mul x (pow_ne_zero _ a) d,ord_pow x a,f] at h;omega
 refine ⟨b 0 (p1.imp_right (by omega)) (i.imp_right (by omega)),?_⟩
 intro l vo;obtain ⟨pB,qB,rB⟩:=e l vo;exact b (1-ord x V) (pB.imp_right (by omega)) (rB.imp_right (by omega))
lemma uCIP (x:F) {p q r v M J k:E}(a:q≠0)(c:M≠0)(t:k≠0)(g:M*J=q*v+p)(n:M^2*k=p^2+q*r)(e:ℤ)(e0:0<= e)(l:ord x M=e)(p0:0<= ord x p)(w:0<= ord x q)(r0:0<= ord x r)(o:0<= ord x (p^2*v))(j:0<= ord x (q^2*v))(s:0<= ord x (r^2*v)) :
  2*max 0 (-ord x J)<= ord x k+4*e:=by
 let m:=max 0 (-ord x v);let θ:=ord x q;have m0:0<= m:=le_max_left _ _;have aa : -m<= ord x v:=by have h:=le_max_right (0:ℤ) (-ord x v);omega
 have y:q*v=0\/θ-m<= ord x (q*v):=by
  by_cases z:v=0
  .exact Or.inl (by rw[z,mul_zero])
  rw[ord_mul x a z];exact Or.inr (by unfold θ;omega)
 have f:=uAFf x a c t n p0 w r0 o j s;change m-2*ord x M<= ord x k at f;rw[l] at f
 by_cases d:J=0
 .rw[d,uli,neg_zero,max_self,mul_zero]
  omega
 have b:=uhn x (g ▸ mul_ne_zero c d) y (Or.inr p0);rw[<-g,ord_mul x c d,l] at b
 have q2:m<=2*θ:=by
  by_cases i:0> ord x v
  .have vn:v≠0:=fun e=>by rw[e,uli] at i;omega
   rw[ord_mul x (pow_ne_zero _ a) vn,ord_pow x a] at j;unfold m θ;rw[max_eq_right (by omega)]
   omega
  .unfold m θ
   rw[max_eq_left (by omega)]
   omega
 by_cases i:0> ord x J
 .rw[max_eq_right (by omega)]
  obtain z|z:=le_total (θ-m) 0
  .rw[min_eq_left z] at b
   omega
  .rw[min_eq_right z] at b
   omega
 .rw[max_eq_left (by omega),mul_zero]
  omega
lemma uCIO (x:F) {p q r V M J k:E}(j:q≠0)(a:M≠0)(f:k≠0)(c:M*J=q*V+p)(d:M^2*k=p^2+q*r)(i:ord x M=1)(q0:0<= ord x q)(p1:p=0\/1<= ord x p)(r2:r=0\/2<= ord x r)(y:V≠0 -> ord x V<=0 ->
   (p=0\/3<=2*ord x p+ord x V)/\(1<=2*ord x q+ord x V) /\
   (r=0\/5<=2*ord x r+ord x V)) :
  2*max 0 (-ord x J)<= ord x k:=by
 let m:=-ord x V
 have aa:p^2=0\/2<= ord x (p^2):=by
  by_cases z:p=0
  .exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0)])
  rw[ord_pow x z];exact Or.inr (by have p:=p1.resolve_left z;omega)
 have v:q*r=0\/2<= ord x (q*r):=by
  by_cases z:r=0
  .exact Or.inl (by rw[z,mul_zero])
  rw[ord_mul x j z];exact Or.inr (by have r:=r2.resolve_left z;omega)
 have ad:=uhn x (d ▸ mul_ne_zero (pow_ne_zero _ a) f) aa v;rw[min_self,<-d,ord_mul x (pow_ne_zero _ a) f,ord_pow x a,i] at ad
 by_cases b:J=0
 .rw[b,uli,neg_zero,max_self,mul_zero]
  omega
 have w (h:V=0\/1<= ord x V):0<= ord x J:=by
  have n:q*V=0\/1<= ord x (q*V):=by
   by_cases z:V=0
   .exact Or.inl (by rw[z,mul_zero])
   rw[ord_mul x j z];exact Or.inr (by have h:=h.resolve_left z;omega)
  have o:=uhn x (c ▸ mul_ne_zero a b) n p1;rw[min_self,<-c,ord_mul x a b,i] at o;omega
 by_cases e:V=0\/1<= ord x V
 .rw[max_eq_left (by have h:=w e;omega),mul_zero]
  omega
 have s:V≠0:=fun z=>e (Or.inl z)
 have v0:ord x V<=0:=by by_contra! h;exact e (Or.inr (by omega))
 obtain ⟨pp,qq,rr⟩:=y s v0;have t:ord x V= -m:=by simp only[m,neg_neg]
 rw[t] at pp qq rr
 have ac:p^2=0\/m+3<= ord x (p^2):=by
  by_cases z:p=0
  .exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0)])
  rw[ord_pow x z];exact Or.inr (by have p:=pp.resolve_left z;omega)
 have ab:q*r=0\/m+3<= ord x (q*r):=by
  by_cases z:r=0
  .exact Or.inl (by rw[z,mul_zero])
  rw[ord_mul x j z];exact Or.inr (by have r:=rr.resolve_left z;omega)
 have kk:=uhn x (d ▸ mul_ne_zero (pow_ne_zero _ a) f) ac ab;rw[min_self,<-d,ord_mul x (pow_ne_zero _ a) f,ord_pow x a,i] at kk
 have n:q*V=0\/ord x q-m<= ord x (q*V):=by
  rw[ord_mul x j s,t];exact Or.inr (by omega)
 have l:=uhn x (c ▸ mul_ne_zero a b) n p1;rw[<-c,ord_mul x a b,i] at l
 by_cases ae:ord x J<0
 .rw[max_eq_right (by omega)]
  have g:ord x q-m<=1:=by
   by_contra! contr
   rw[min_eq_right contr.le] at l;omega
  rw[min_eq_left g] at l;omega
 .rw[max_eq_left (by omega),mul_zero]
  omega
