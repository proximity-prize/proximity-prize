import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralPoleContacts6407
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial lY Hv Fl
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
local notation (priority:=high) "X" => Polynomial.X
attribute [local irreducible] jF
private lemma nz(p:K[X])(a:p≠0):ji p≠0:=
 fun e=>a ((IsFractionRing.injective K[X] E) (by simpa [ji] using e))
private lemma Mn:ji jF≠0:=nz _ (fun z=>by
 have h:=UZ
 rw[z,natDegree_zero] at h
 omega)
lemma ukT{D:kA}(S:pX D)
  (p0:S.P0≠0)(q r:K[X])
  (a:q^2=(D.gj 2*D.gj 1).derivative)(b:r^2=(D.gj 1*D.gj 0).derivative):
  Uy S q r≠0:=by
 have z:=egI S (ji q) (ji r) (ji jF)
  (Uy S q r) Mn (by rw[<-map_pow,a]) (by rw[<-map_pow,b]) rfl
 intro c
 simp only[c,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at z
 exact nz _ (mt (uhb _).mp p0) z.symm
lemma djp{D:kA}(S:pX D)
  (p q r:K[X])(j:q≠0)(e:D.gj 1≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (g:q^2=(D.gj 2*D.gj 1).derivative)(m:r^2=(D.gj 1*D.gj 0).derivative)
  (i:I)(f:2<=D.k i)(cap:D.k i<=3)(x:L)(ix:x=jK (BinaryIRSProfile.domain i)):
  let V:=ext (Ec S+ji (C (D.y i)))
  let P:=ext (ji (p+q*C (D.y i)))
  let Q:=ext (ji q)
  let R:=ext (ji (r+q*(C (D.y i))^2))
  (R=0\/2<=ord x R) /\
  (V≠0->ord x V<=0->(P=0\/3<=2*ord x P+ord x V) /\
   (1<=2*ord x Q+ord x V)/\(R=0\/5<=2*ord x R+ord x V)):=by
 let b:=BinaryIRSProfile.domain i
 let y:=C (D.y i)
 let V:=Ec S+ji y
 let P:=ji (p+q*y)
 let Q:=ji q
 let R:=ji (r+q*y^2)
 have a (u:E)(un:u≠0):ord x (ext u)=ord b u:=by
  rw[ix,aWQ jK b u un]
 have c:ext R=0\/2<=ord x (ext R):=by
  rw[ix]
  apply uqD b R 2
  have o:=uA9k i f e p q r p2 g m
  exact o.imp (by intro z;change ji (r+q*y^2)=0;rw[z,map_zero])
   (by intro h;change (2:ℤ)<=ord b (ji (r+q*y^2));rw[ord_algebraMap];exact_mod_cast h)
 refine⟨c,?_⟩
 intro n _
 change ext V≠0 at n
 have d:V≠0:=fun z=>n (by rw[z,map_zero])
 obtain⟨ap,mq,br⟩:=uA9l S i f cap e p q r j p2 g m d
 change (ext P=0\/3<=2*ord x (ext P)+ord x (ext V)) /\
  (1<=2*ord x (ext Q)+ord x (ext V)) /\
  (ext R=0\/5<=2*ord x (ext R)+ord x (ext V))
 refine⟨?_,?_,?_⟩
 ·change P=0\/3<=2*ord b P+ord b V at ap
  rcases ap with z|l
  ·exact Or.inl (by rw[z,map_zero])
  by_cases z:P=0
  ·exact Or.inl (by rw[z,map_zero])
  exact Or.inr (by rw[a P z,a V d];exact l)
 ·rw[a Q (nz _ j),a V d]
  exact mq
 ·change R=0\/5<=2*ord b R+ord b V at br
  rcases br with z|l
  ·exact Or.inl (by rw[z,map_zero])
  by_cases z:R=0
  ·exact Or.inl (by rw[z,map_zero])
  exact Or.inr (by rw[a R z,a V d];exact l)
lemma hSl{D:kA}(S:pX D)
  (p q r:K[X])(g:q≠0)(e:D.gj 1≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (f:q^2=(D.gj 2*D.gj 1).derivative)(j:r^2=(D.gj 1*D.gj 0).derivative)
  (i:I)(o:2<=D.k i)(cap:D.k i=3)(x:L)(ix:x=jK (BinaryIRSProfile.domain i)):
  let V:=ext (Ec S+ji (C (D.y i)))
  let P:=ext (ji (p+q*C (D.y i)))
  let Q:=ext (ji q)
  let R:=ext (ji (r+q*(C (D.y i))^2))
  (R=0\/4<=ord x R) /\
  (V≠0->ord x V<=0->(P=0\/7<=2*ord x P+ord x V) /\
   (5<=2*ord x Q+ord x V)/\(R=0\/9<=2*ord x R+ord x V)):=by
 let b:=BinaryIRSProfile.domain i
 let y:=C (D.y i)
 let V:=Ec S+ji y
 let P:=ji (p+q*y)
 let Q:=ji q
 let R:=ji (r+q*y^2)
 have a (u:E)(un:u≠0):ord x (ext u)=ord b u:=by
  rw[ix,aWQ jK b u un]
 have c:ext R=0\/4<=ord x (ext R):=by
  rw[ix]
  apply uqD b R 4
  have n:=fua i cap e p q r p2 f j
  exact n.imp (by intro z;change ji (r+q*y^2)=0;rw[z,map_zero])
   (by intro h;change (4:ℤ)<=ord b (ji (r+q*y^2));rw[ord_algebraMap];exact_mod_cast h)
 refine⟨c,?_⟩
 intro m _
 change ext V≠0 at m
 have d:V≠0:=fun z=>m (by rw[z,map_zero])
 obtain⟨ap,mq,br⟩:=hB5 S i cap e p q r g p2 f j d
 change (ext P=0\/7<=2*ord x (ext P)+ord x (ext V)) /\
  (5<=2*ord x (ext Q)+ord x (ext V)) /\
  (ext R=0\/9<=2*ord x (ext R)+ord x (ext V))
 refine⟨?_,?_,?_⟩
 ·change P=0\/7<=2*ord b P+ord b V at ap
  rcases ap with z|l
  ·exact Or.inl (by rw[z,map_zero])
  by_cases z:P=0
  ·exact Or.inl (by rw[z,map_zero])
  exact Or.inr (by rw[a P z,a V d];exact l)
 ·rw[a Q (nz _ g),a V d]
  exact mq
 ·change R=0\/9<=2*ord b R+ord b V at br
  rcases br with z|l
  ·exact Or.inl (by rw[z,map_zero])
  by_cases z:R=0
  ·exact Or.inl (by rw[z,map_zero])
  exact Or.inr (by rw[a R z,a V d];exact l)
lemma uuy{F:Type*} [Field F] [CharP F 2](q p r v y:F):
  q*(v+y)+(p+q*y)=q*v+p /\
  (p+q*y)^2+q*(r+q*y^2)=p^2+q*r /\
  (r+q*y^2)+q*(v+y)^2=r+q*v^2:=by
 constructor
 ·linear_combination (q*y)*CharTwo.two_eq_zero (R:=F)
 constructor
 ·rw[add_pow_char _ _ 2,mul_pow]
  linear_combination (q^2*y^2)*CharTwo.two_eq_zero (R:=F)
 ·rw[add_pow_char _ _ 2]
  linear_combination (q*y^2)*CharTwo.two_eq_zero (R:=F)
private lemma l18(x:L)(f O:G)(j:f≠0)(g:O≠0)
  (h:rationalDerivative f=O^2)(e:ℤ)(b:e=0\/e=1)
  (a:-e<=ord x f):-e<=ord x O:=by
 have c:rationalDerivative f≠0:=h.symm ▸ pow_ne_zero _ g
 have d:=usS x j c (-e) a
 rw[h,tI x g] at d
 change -e-(-e)%2<=2*ord x O at d
 rcases b with z|z<;>omega
lemma l5E{D:kA}(S:pX D)
  (p0:S.P0≠0)(bn:D.gj 1≠0)(p q r:K[X])(qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E)(norm:(D.f1.map ji).eval (Ec S)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (Ds:umN D q≠0)(i:I)(we:D.k i=3)(x:L)(ix:x=jK (BinaryIRSProfile.domain i)):
  4<=ord x (ext (umN D q*Uy S q r)):=by
 let a:=ext (ji (D.gj 2))
 let b:=ext (ji (D.gj 1))
 let v:=ext (Ec S)
 let P:=ext (ji p)
 let Q:=ext (ji q)
 let B:=ext (ji r)
 let M:=ext (ji jF)
 let f:=ext (St D)
 let O:=ext (Hj (St D))
 let m:=ext R
 let n:=ext (ji (C (jF.coeff 1)))
 let d:=((ji p)^2+ji q*ji r)/(ji jF)^2
 let k:=ext d
 let U:=ext (Uy S q r)
 have an:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.GV)
 have t:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have wa:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have s:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have ln:n≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have ku:(ji jF)^2*d=(ji p)^2+ji q*ji r:=by
  unfold d
  rw[mul_comm ((ji jF)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
 have F:d≠0:=by
  have N:=u4q S (ji p) (ji q) (ji r) (ji jF) d
   (by rw[<-map_pow,p2]) (by rw[<-map_pow,q2]) (by rw[<-map_pow,r2]) ku
  intro z
  simp only[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at N
  exact mul_ne_zero (pow_ne_zero 2 (nz _ (mt (uhb _).mp S.hp)))
   (nz _ (mt (uhb _).mp S.ut9)) N.symm
 have kn:k≠0:=(_root_.map_ne_zero ext).mpr F
 have Un:U≠0:=(_root_.map_ne_zero ext).mpr (ukT S p0 q r q2 r2)
 have o:rationalDerivative (Q*O)=ext (umN D q):=by
  dsimp only[Q,O,umN]
  rw[<-map_mul,uh8]
 have ds:rationalDerivative (Q*O)≠0:=o.symm ▸ (_root_.map_ne_zero ext).mpr Ds
 have On:O≠0:=fun z=>ds (by rw[z,mul_zero,umm])
 have wf:M^2*k=P^2+Q*B:=by
  simpa only[M,k,P,Q,B,map_mul,map_add,map_pow] using congrArg ext ku
 have wi:M^2*U=B+Q*v^2:=by
  have b:((ji jF)^2)*Uy S q r=ji r+ji q*(Ec S)^2:=by
   unfold Uy
   rw[mul_comm ((ji jF)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only[M,U,B,Q,v,map_mul,map_pow,map_add] using congrArg ext b
 have w:f=a*b/M:=by
  dsimp only[f,a,b,M,St]
  rw[map_div₀,map_mul,map_mul]
 have fd:rationalDerivative f=O^2:=by
  dsimp only[f,O]
  rw[uh8]
  exact map_pow ext _ _
 have fn:f≠0:=w.symm ▸ div_ne_zero (mul_ne_zero an t) s
 have wc:rationalDerivative f≠0:=fd.symm ▸ pow_ne_zero _ On
 have md:rationalDerivative M=n:=by
  dsimp only[M,n]
  rw[uh8,ufU,ue4.1]
 have l0:ord x n=0:=uiZ x _
 have qr:Q^2=n*f+M*O^2:=by
  have wb:a*b=M*f:=by rw[w,mul_comm M,div_mul_cancel₀ _ s]
  have u:rationalDerivative (a*b)=Q^2:=by
   dsimp only[a,b,Q]
   rw[<-map_mul,uh8,<-map_mul,ufU,<-q2,map_pow,map_pow]
  rw[<-u,wb,TA,md,fd]
 have wd:rationalDerivative d=umN D q*R^2:=
  (u4w S p q r p2 q2 r2 R T norm).2.2
 have kd:rationalDerivative k=rationalDerivative (Q*O)*m^2:=by
  dsimp only[k]
  rw[uh8]
  change ext (rationalDerivative d)=_
  rw[wd,map_mul,map_pow,<-o]
 obtain⟨gamma,gamma4,line⟩:=u0r S p q p2 q2 R T norm
 let g:=ext (ji (C gamma))
 have gn:g≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr
  (fun z=>ue4.2.1 (by rw[<-gamma4,z,zero_pow (by decide)]))))
 have g0:ord x g=0:=uiZ x _
 have wg:Q*v+P=M*a*(g*m)^2:=by
  simpa only[Q,v,P,M,a,g,m,map_add,map_mul,map_pow] using congrArg ext line
 have a0:0<=ord x a:=by dsimp only[a];rw[LD];positivity
 have b0:0<=ord x b:=by dsimp only[b];rw[LD];positivity
 have wj:0<=ord x P:=by dsimp only[P];rw[LD];positivity
 have q0:0<=ord x Q:=by dsimp only[Q];rw[LD];positivity
 have bW:0<=ord x B:=by dsimp only[B];rw[LD];positivity
 have c:ord x f=ord x a+ord x b-ord x M:=by
  rw[w,Xq x (mul_ne_zero an t) s,sC x an t]
 rw[map_mul,<-o]
 have hi:2<=D.k i:=by omega
 have mo:ord x M=1:=ulo x ⟨i,ix⟩
 have b3:3<=ord x b:=by
  dsimp only[b]
  rw[ix,LD,<-eq_rootMultiplicity_map (jK).injective]
  have h:=(le_rootMultiplicity_iff bn).mpr (ujA.ul2 i)
  change 2*D.k i-3<=(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i) at h
  omega
 have f2:2<=ord x f:=by rw[c,mo];omega
 have o1:1<=ord x O:=by
  have hd:=usS x fn wc 2 f2
  rw[fd,tI x On] at hd
  change 2<=2*ord x O at hd
  omega
 have a1:1<=ord x a:=by
  dsimp only[a]
  rw[ix,LD,<-eq_rootMultiplicity_map (jK).injective]
  have h:=(le_rootMultiplicity_iff D.GV).mpr (D.utB i)
  omega
 have q1:2<=ord x Q:=by
  have f3:3<=ord x f:=by rw[c,mo];omega
  have fa:3<=ord x (n*f):=by rw[sC x ln fn,l0];omega
  have fb:3<=ord x (M*O^2):=by
   rw[sC x s (pow_ne_zero _ On),tI x On,mo]
   omega
  have W:=uhn x (qr ▸ pow_ne_zero 2 wa) (Or.inr fa) (Or.inr fb)
  rw[<-qr,tI x wa] at W
  omega
 let yy:=C (D.y i)
 let V:=ext (Ec S+ji yy)
 let l:=ext (ji (p+q*yy))
 let j:=ext (ji (r+q*yy^2))
 have b1:1<=ord x b:=by
  dsimp only[b]
  rw[ix,LD,<-eq_rootMultiplicity_map (jK).injective]
  have e:=(rootMultiplicity_pos bn).mpr (upT i hi)
  omega
 have O0:0<=ord x O:=by
  have wh:0<=ord x f:=by rw[c,mo];linarith only[a0,b1]
  have hd:=usS x fn wc 0 wh
  rw[fd,tI x On] at hd
  change 0<=2*ord x O at hd
  linarith only[hd]
 have J:V=v+ext (ji yy):=by
  simp only[V,v,map_add]
 have H:l=P+Q*ext (ji yy):=by
  simp only[l,P,Q,map_add,map_mul]
 have A:j=B+Q*(ext (ji yy))^2:=by
  simp only[j,B,Q,map_add,map_mul,map_pow]
 obtain⟨c₁,c₂,c₃⟩:=uuy Q P B v (ext (ji yy))
 have lp:Q*V+l=M*a*(g*m)^2:=by
  rw[J,H,c₁]
  exact wg
 have kp:M^2*k=l^2+Q*j:=by
  rw[H,A,c₂]
  exact wf
 have up:M^2*U=j+Q*V^2:=by
  rw[A,J,c₃]
  exact wi
 obtain⟨rg,three⟩:=hSl S p q r qn bn p2 q2 r2 i hi we x ix
 exact lSW x an t wa s gn ln kn Un g0 l0 ds lp kp kd up
  w qr mo a1 b1 q1 o1 rg three
lemma l5D{D:kA}(S:pX D)
  (p0:S.P0≠0)(bn:D.gj 1≠0)(p q r:K[X])(qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E)(norm:(D.f1.map ji).eval (Ec S)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (Ds:umN D q≠0)(cap:∀ i,D.k i<=3)(x:L):
  -4*Fb D x<=ord x (ext (umN D q*Uy S q r)):=by
 let a:=ext (ji (D.gj 2))
 let b:=ext (ji (D.gj 1))
 let v:=ext (Ec S)
 let P:=ext (ji p)
 let Q:=ext (ji q)
 let B:=ext (ji r)
 let M:=ext (ji jF)
 let f:=ext (St D)
 let O:=ext (Hj (St D))
 let j:=ext R
 let w:=ext (ji (C (jF.coeff 1)))
 let h:=((ji p)^2+ji q*ji r)/(ji jF)^2
 let k:=ext h
 let U:=ext (Uy S q r)
 have an:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.GV)
 have s:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have wi:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have o:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have ln:w≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have ku:(ji jF)^2*h=(ji p)^2+ji q*ji r:=by
  unfold h
  rw[mul_comm ((ji jF)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
 have wa:h≠0:=by
  have W:=u4q S (ji p) (ji q) (ji r) (ji jF) h
   (by rw[<-map_pow,p2]) (by rw[<-map_pow,q2]) (by rw[<-map_pow,r2]) ku
  intro z
  simp only[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at W
  exact mul_ne_zero (pow_ne_zero 2 (nz _ (mt (uhb _).mp S.hp)))
   (nz _ (mt (uhb _).mp S.ut9)) W.symm
 have kn:k≠0:=(_root_.map_ne_zero ext).mpr wa
 have Un:U≠0:=(_root_.map_ne_zero ext).mpr (ukT S p0 q r q2 r2)
 have n:rationalDerivative (Q*O)=ext (umN D q):=by
  dsimp only[Q,O,umN]
  rw[<-map_mul,uh8]
 have ds:rationalDerivative (Q*O)≠0:=n.symm ▸ (_root_.map_ne_zero ext).mpr Ds
 have On:O≠0:=fun z=>ds (by rw[z,mul_zero,umm])
 have wf:M^2*k=P^2+Q*B:=by
  simpa only[M,k,P,Q,B,map_mul,map_add,map_pow] using congrArg ext ku
 have wj:M^2*U=B+Q*v^2:=by
  have b:((ji jF)^2)*Uy S q r=ji r+ji q*(Ec S)^2:=by
   unfold Uy
   rw[mul_comm ((ji jF)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only[M,U,B,Q,v,map_mul,map_pow,map_add] using congrArg ext b
 have t:f=a*b/M:=by
  dsimp only[f,a,b,M,St]
  rw[map_div₀,map_mul,map_mul]
 have fd:rationalDerivative f=O^2:=by
  dsimp only[f,O]
  rw[uh8]
  exact map_pow ext _ _
 have fn:f≠0:=t.symm ▸ div_ne_zero (mul_ne_zero an s) o
 have wm:rationalDerivative f≠0:=fd.symm ▸ pow_ne_zero _ On
 have md:rationalDerivative M=w:=by
  dsimp only[M,w]
  rw[uh8,ufU,ue4.1]
 have l0:ord x w=0:=uiZ x _
 have qr:Q^2=w*f+M*O^2:=by
  have wc:a*b=M*f:=by rw[t,mul_comm M,div_mul_cancel₀ _ o]
  have u:rationalDerivative (a*b)=Q^2:=by
   dsimp only[a,b,Q]
   rw[<-map_mul,uh8,<-map_mul,ufU,<-q2,map_pow,map_pow]
  rw[<-u,wc,TA,md,fd]
 have wl:rationalDerivative h=umN D q*R^2:=
  (u4w S p q r p2 q2 r2 R T norm).2.2
 have kd:rationalDerivative k=rationalDerivative (Q*O)*j^2:=by
  dsimp only[k]
  rw[uh8]
  change ext (rationalDerivative h)=_
  rw[wl,map_mul,map_pow,<-n]
 obtain⟨gamma,gamma4,line⟩:=u0r S p q p2 q2 R T norm
 let g:=ext (ji (C gamma))
 have gn:g≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr
  (fun z=>ue4.2.1 (by rw[<-gamma4,z,zero_pow (by decide)]))))
 have g0:ord x g=0:=uiZ x _
 have wg:Q*v+P=M*a*(g*j)^2:=by
  simpa only[Q,v,P,M,a,g,j,map_add,map_mul,map_pow] using congrArg ext line
 have a0:0<=ord x a:=by dsimp only[a];rw[LD];positivity
 have b0:0<=ord x b:=by dsimp only[b];rw[LD];positivity
 have wn:0<=ord x P:=by dsimp only[P];rw[LD];positivity
 have q0:0<=ord x Q:=by dsimp only[Q];rw[LD];positivity
 have bW:0<=ord x B:=by dsimp only[B];rw[LD];positivity
 have c:ord x f=ord x a+ord x b-ord x M:=by
  rw[t,Xq x (mul_ne_zero an s) o,sC x an s]
 rw[map_mul,<-n]
 have pP:0<=ord x (P^2*v):=umt S 2 0 p p2 x
 have qP:0<=ord x (Q^2*v):=umt S 2 1 q q2 x
 have bP:0<=ord x (B^2*v):=umt S 1 0 r r2 x
 have wd:rationalDerivative (a*v)=0\/0<=ord x (rationalDerivative (a*v)):=
  Or.inr (u1m S 2 x)
 have we:rationalDerivative (b*v)=0\/0<=ord x (rationalDerivative (b*v)):=
  Or.inr (u1m S 1 x)
 have wh (e:ℤ)(e01:e=0\/e=1)(F:ord x M=e)(d:Fb D x=e):
   -4*Fb D x<=ord x (rationalDerivative (Q*O)*U):=by
  rw[d]
  have wb:-e<=ord x f:=by
   rw[c,F]
   linarith only[a0,b0]
  exact lSY (a:=a) (b:=b) (p:=P) (q:=Q) (r:=B) (v:=v) (M:=M)
   (f:=f) (O:=O) (g:=g) (R:=j) (k:=k) (U:=U)
   x an s wi o gn kn Un g0 ds wg wf kd wj t fd e F e01 a0 b0 wn q0 bW
   (l18 x f O fn On fd e e01 wb) pP qP bP wd we
 by_cases A:∃ i:I,x=jK (BinaryIRSProfile.domain i)
 ·obtain⟨i,ix⟩:=A
  have F:ord x M=1:=ulo x ⟨i,ix⟩
  by_cases hi:2<=D.k i
  ·have d:Fb D x=0:=by
    unfold Fb
    apply if_neg
    intro hx
    obtain⟨z,mz,eq⟩:=Finset.mem_map.mp hx
    change jK (BinaryIRSProfile.domain z)=x at eq
    have zi:=BinaryIRSProfile.domain.injective ((jK).injective (eq.trans ix))
    have wk:=(Finset.mem_filter.mp mz).2
    rw[zi] at wk
    omega
   rw[d]
   let yy:=C (D.y i)
   let V:=ext (Ec S+ji yy)
   let m:=ext (ji (p+q*yy))
   let l:=ext (ji (r+q*yy^2))
   have b1:1<=ord x b:=by
    dsimp only[b]
    rw[ix,LD,<-eq_rootMultiplicity_map (jK).injective]
    have e:=(rootMultiplicity_pos bn).mpr (upT i hi)
    omega
   have O0:0<=ord x O:=by
    have wo:0<=ord x f:=by rw[c,F];linarith only[a0,b1]
    have hd:=usS x fn wm 0 wo
    rw[fd,tI x On] at hd
    change 0<=2*ord x O at hd
    linarith only[hd]
   have N:V=v+ext (ji yy):=by
    simp only[V,v,map_add]
   have J:m=P+Q*ext (ji yy):=by
    simp only[m,P,Q,map_add,map_mul]
   have H:l=B+Q*(ext (ji yy))^2:=by
    simp only[l,B,Q,map_add,map_mul,map_pow]
   obtain⟨c₁,c₂,c₃⟩:=uuy Q P B v (ext (ji yy))
   have lp:Q*V+m=M*a*(g*j)^2:=by
    rw[N,J,c₁]
    exact wg
   have kp:M^2*k=m^2+Q*l:=by
    rw[J,H,c₂]
    exact wf
   have up:M^2*U=l+Q*V^2:=by
    rw[H,N,c₃]
    exact wj
   obtain⟨rg,three⟩:=djp S p q r qn bn p2 q2 r2 i hi (cap i) x ix
   simpa only[mul_zero] using lSU x an s wi o gn ln kn Un g0 l0 ds lp kp kd up
    t qr F a0 b1 q0 O0 rg three
  ·have d:Fb D x=1:=by
    unfold Fb
    apply if_pos
    exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
   exact wh 1 (Or.inr rfl) F d
 ·have F:=usX x A
  have d:Fb D x=0:=by
   unfold Fb
   apply if_neg
   intro hx
   obtain⟨i,_,eq⟩:=Finset.mem_map.mp hx
   exact A ⟨i,eq.symm⟩
  exact wh 0 (Or.inl rfl) F d
end
section
open Polynomial
set_option maxHeartbeats 2800000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
lemma cMP(x:F){p q r v M k:E}
  (d:q≠0)(g:M≠0)(n:k≠0)(b:M^2*k=p^2+q*r)
  (p0:0<=ord x p)(t:0<=ord x q)(u:0<=ord x r)
  (h:0<=ord x (p^2*v))(j:0<=ord x (q^2*v))(l:0<=ord x (r^2*v)):
  max 0 (-ord x v)-2*ord x M<=ord x k:=by
 let m:=max 0 (-ord x v)
 have o:p^2=0\/m<=ord x (p^2):=by
  by_cases z:p=0
  ·exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0)])
  by_cases a:0> ord x v
  ·have f:v≠0:=fun e=>by rw[e,uli] at a;omega
   rw[sC x (pow_ne_zero _ z) f] at h
   refine Or.inr ?_
   unfold m
   rw[max_eq_right (by omega)]
   omega
  ·right
   unfold m
   rw[max_eq_left (by omega),tI x z]
   simp only[Nat.cast_ofNat]
   omega
 have s:q*r=0\/m<=ord x (q*r):=by
  by_cases z:r=0
  ·exact Or.inl (by rw[z,mul_zero])
  by_cases a:0> ord x v
  ·have f:v≠0:=fun e=>by rw[e,uli] at a;omega
   rw[sC x (pow_ne_zero _ d) f,tI x d] at j
   rw[sC x (pow_ne_zero _ z) f,tI x z] at l
   right
   unfold m
   rw[max_eq_right (by omega),sC x d z]
   omega
  ·right
   unfold m
   rw[max_eq_left (by omega),sC x d z]
   omega
 have c:=uhn x (b ▸ mul_ne_zero (pow_ne_zero _ g) n) o s
 rw[min_self,<-b,sC x (pow_ne_zero _ g) n,tI x g] at c
 change m-2*ord x M<=ord x k
 omega
lemma hK8(x:F){p q r V M k:E}
  (j:q≠0)(d:M≠0)(e:k≠0)(c:M^2*k=p^2+q*r)(f:ord x M=1)
  (t:0<=ord x q)(p1:p=0\/1<=ord x p)(l:r=0\/2<=ord x r)
  (b:V≠0->ord x V<=0 ->
   (p=0\/3<=2*ord x p+ord x V)/\(1<=2*ord x q+ord x V) /\
   (r=0\/5<=2*ord x r+ord x V)):
  0<=ord x k/\(V≠0->ord x V<=0->1-ord x V<=ord x k):=by
 have a (m:ℤ)(pB:p=0\/m+2<=2*ord x p)
   (rB:r=0\/m+2<=ord x q+ord x r):m<=ord x k:=by
  have g:p^2=0\/m+2<=ord x (p^2):=by
   by_cases z:p=0
   ·exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0)])
   rw[tI x z]
   exact Or.inr (by simpa only[Nat.cast_ofNat] using pB.resolve_left z)
  have n:q*r=0\/m+2<=ord x (q*r):=by
   by_cases z:r=0
   ·exact Or.inl (by rw[z,mul_zero])
   rw[sC x j z]
   exact Or.inr (rB.resolve_left z)
  have h:=uhn x (c ▸ mul_ne_zero (pow_ne_zero _ d) e) g n
  rw[min_self,<-c,sC x (pow_ne_zero _ d) e,tI x d,f] at h
  omega
 refine⟨a 0 (p1.imp_right (by omega)) (l.imp_right (by omega)),?_⟩
 intro o s
 obtain⟨pB,qB,rB⟩:=b o s
 exact a (1-ord x V) (pB.imp_right (by omega)) (rB.imp_right (by omega))
lemma lSS(x:F){p q r v M J k:E}
  (g:q≠0)(l:M≠0)(w:k≠0)
  (c:M*J=q*v+p)(n:M^2*k=p^2+q*r)
  (e:ℤ)(D:0<=e)(u:ord x M=e)
  (p0:0<=ord x p)(y:0<=ord x q)(B:0<=ord x r)
  (s:0<=ord x (p^2*v))(f:0<=ord x (q^2*v))(t:0<=ord x (r^2*v)):
  2*max 0 (-ord x J)<=ord x k+4*e:=by
 let m:=max 0 (-ord x v)
 let θ:=ord x q
 have H:0<=m:=le_max_left _ _
 have j:-m<=ord x v:=by have h:=le_max_right (0:ℤ) (-ord x v);omega
 have A:q*v=0\/θ-m<=ord x (q*v):=by
  by_cases z:v=0
  ·exact Or.inl (by rw[z,mul_zero])
  rw[sC x g z]
  exact Or.inr (by unfold θ;omega)
 have b:=cMP x g l w n p0 y B s f t
 change m-2*ord x M<=ord x k at b
 rw[u] at b
 by_cases o:J=0
 ·rw[o,uli,neg_zero,max_self,mul_zero]
  omega
 have a:=uhn x (c ▸ mul_ne_zero l o) A (Or.inr p0)
 rw[<-c,sC x l o,u] at a
 have N:m<=2*θ:=by
  by_cases d:0> ord x v
  ·have C:v≠0:=fun e=>by rw[e,uli] at d;omega
   rw[sC x (pow_ne_zero _ g) C,tI x g] at f
   unfold m θ
   rw[max_eq_right (by omega)]
   omega
  ·unfold m θ
   rw[max_eq_left (by omega)]
   omega
 by_cases d:0> ord x J
 ·rw[max_eq_right (by omega)]
  obtain z|z:=le_total (θ-m) 0
  ·rw[min_eq_left z] at a
   omega
  ·rw[min_eq_right z] at a
   omega
 ·rw[max_eq_left (by omega),mul_zero]
  omega
lemma lSR(x:F){p q r V M J k:E}
  (y:q≠0)(b:M≠0)(v:k≠0)
  (a:M*J=q*V+p)(c:M^2*k=p^2+q*r)(w:ord x M=1)
  (R:0<=ord x q)(p1:p=0\/1<=ord x p)(P:r=0\/2<=ord x r)
  (l:V≠0->ord x V<=0 ->
   (p=0\/3<=2*ord x p+ord x V)/\(1<=2*ord x q+ord x V) /\
   (r=0\/5<=2*ord x r+ord x V)):
  2*max 0 (-ord x J)<=ord x k:=by
 let m:= -ord x V
 have n:p^2=0\/2<=ord x (p^2):=by
  by_cases z:p=0
  ·exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0)])
  rw[tI x z]
  exact Or.inr (by have p:=p1.resolve_left z;omega)
 have d:q*r=0\/2<=ord x (q*r):=by
  by_cases z:r=0
  ·exact Or.inl (by rw[z,mul_zero])
  rw[sC x y z]
  exact Or.inr (by have r:=P.resolve_left z;omega)
 have B:=uhn x (c ▸ mul_ne_zero (pow_ne_zero _ b) v) n d
 rw[min_self,<-c,sC x (pow_ne_zero _ b) v,tI x b,w] at B
 by_cases t:J=0
 ·rw[t,uli,neg_zero,max_self,mul_zero]
  omega
 have f (h:V=0\/1<=ord x V):0<=ord x J:=by
  have C:q*V=0\/1<=ord x (q*V):=by
   by_cases z:V=0
   ·exact Or.inl (by rw[z,mul_zero])
   rw[sC x y z]
   exact Or.inr (by have h:=h.resolve_left z;omega)
  have o:=uhn x (a ▸ mul_ne_zero b t) C p1
  rw[min_self,<-a,sC x b t,w] at o
  omega
 by_cases e:V=0\/1<=ord x V
 ·rw[max_eq_left (by have h:=f e;omega),mul_zero]
  omega
 have D:V≠0:=fun z=>e (Or.inl z)
 have Q:ord x V<=0:=by by_contra! h;exact e (Or.inr (by omega))
 obtain⟨pp,qq,rr⟩:=l D Q
 have N:ord x V= -m:=by simp only[m,neg_neg]
 rw[N] at pp qq rr
 have u:p^2=0\/m+3<=ord x (p^2):=by
  by_cases z:p=0
  ·exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0)])
  rw[tI x z]
  exact Or.inr (by have p:=pp.resolve_left z;omega)
 have s:q*r=0\/m+3<=ord x (q*r):=by
  by_cases z:r=0
  ·exact Or.inl (by rw[z,mul_zero])
  rw[sC x y z]
  exact Or.inr (by have r:=rr.resolve_left z;omega)
 have O:=uhn x (c ▸ mul_ne_zero (pow_ne_zero _ b) v) u s
 rw[min_self,<-c,sC x (pow_ne_zero _ b) v,tI x b,w] at O
 have C:q*V=0\/ord x q-m<=ord x (q*V):=by
  rw[sC x y D,N]
  exact Or.inr (by omega)
 have A:=uhn x (a ▸ mul_ne_zero b t) C p1
 rw[<-a,sC x b t,w] at A
 by_cases H:ord x J<0
 ·rw[max_eq_right (by omega)]
  have g:ord x q-m<=1:=by
   by_contra! j
   rw[min_eq_right j.le] at A
   omega
  rw[min_eq_left g] at A
  omega
 ·rw[max_eq_left (by omega),mul_zero]
  omega
