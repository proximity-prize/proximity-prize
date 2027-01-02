import ProximityPrize.SubmissionBinaryLower.FlatPivot70
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uxW
open Hv
open Polynomial ubl lY Fl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
attribute [local irreducible] jF
set_option maxRecDepth 4900
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
set_option maxHeartbeats 650000
open b9Q
private lemma uyd(z:K[X])(h:z≠0):ext (ji z)≠0:=abo (nz _ h)
lemma lPF{D:kA}(S:pX D)
  (p0:S.P0≠0)(V:D.gj 1≠0)(p q r:K[X])(F:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (y:q^2=(D.gj 2*D.gj 1).derivative)(B:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E)(m:T≠0)(norm:(D.f1.map ji).eval (Ec S)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (cap: ∀ i,D.k i<=3)
  (g:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<337685001+1053*(D.n3:ℤ)):
  R≠0/\4*jO R=2097152+4*jO T /\
  524288+4*(D.n3:ℤ)<=jO R+jO (PE p q r)+
   3*((D.n0+D.n1:ℕ):ℤ):=by
 let a:=ji (D.gj 2)
 let M:=ji jF
 let H:=(D.f1.map ji).eval (Ec S)
 let k:=PE p q r
 let U:=M*T^4
 let w:=R^4+U
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let ε:=max 0 (jO (Ec S)-wY)
 have N:=nz _ D.GV
 have u:M≠0:=Mn
 have Md:=ue4.2.1
 have W:rationalDerivative M=ji (C (jF.coeff 1)):=by
  dsimp only[M]
  rw[ufU,ue4.1]
 have P:rationalDerivative M≠0:=W.symm ▸ nz _ (C_ne_zero.mpr Md)
 have mU:ord (0:K) (rationalDerivative M)=0:=by rw[W,ord_algebraMap,rootMultiplicity_C,Nat.cast_zero]
 have J:H≠0:=(u4a (0:K) N u m P mU norm).1
 have Q:U≠0:=mul_ne_zero u (pow_ne_zero _ m)
 have f:H/a=M^3*w:=by
  unfold w U
  rw[norm]
  ring
 have wn:w≠0:=fun z=>div_ne_zero J N (by rw[f,z,mul_zero])
 have h:=eb9 S J
 change jO H<=t+4194300+4*ε at h
 have hT:=hBS S p0 V p q r F p2 y B R T m norm cap
 have o:=hBT S p0 V p q r F p2 y B R T m norm cap
 change -jO T+4*(D.n3:ℤ)<=jO k+3*l at o
 have kN:k≠0:=ukF S p q r p2 y B
 have j:=u4z S kN p2 y B
 change jO k+ε+5<=2*((D.W_F:ℤ)+1-5242875) at j
 have s:jO k+ε+5<=2*t:=by unfold t;omega
 have A:=D.uh3 2
 have wf:=D.hWF_lo
 change (D.gj 2).natDegree<=D.W_F+1-5242875 at A
 change 5242875<=D.W_F+1 at wf
 have n:((D.gj 2).natDegree:ℤ)<=t:=by unfold t;omega
 have O:=congrArg jO f
 rw[ufz J N,EU (pow_ne_zero _ u) wn,El u] at O
 dsimp only[a,M] at O
 rw[spatialDegree_algebraMap,spatialDegree_algebraMap,UZ] at O
 have dU:jO U=2097152+4*jO T:=by
  unfold U
  rw[EU u (pow_ne_zero _ m),El m]
  dsimp only[M]
  rw[spatialDegree_algebraMap,UZ]
  rfl
 have c (b:jO U<=jO w):False:=by
  have e:((D.gj 2).natDegree:ℤ)+8388608+4*jO T<=jO H:=by omega
  change 1000*t+1360*l<337685001+1053*(D.n3:ℤ) at g
  have v0:0<=(D.n3:ℤ):=by positivity
  have l0:0<=l:=by unfold l;positivity
  clear*-o s h e n g v0 l0
  omega
 have x:R≠0:=by
  intro z
  apply c
  unfold w
  rw[z,zero_pow (by decide:(4:ℕ)≠0),zero_add]
 have v:4*jO R=2097152+4*jO T:=by
  by_contra h
  have p:jO (R^4)≠jO U:=by
   rw[El x,dU]
   exact h
  rcases lt_or_gt_of_ne p with left|right
  ·have d:=(usV (pow_ne_zero _ x) Q left).2
   apply c
   change jO U<=jO (R^4+U)
   rw[d]
  ·have d:=(usV Q (pow_ne_zero _ x) right).2
   apply c
   change jO U<=jO (R^4+U)
   rw[add_comm,d]
   exact right.le
 refine⟨x,v,?_⟩
 change 524288+4*(D.n3:ℤ)<=jO R+jO k+3*l
 omega
private lemma edT(x:L){p q r M k:FractionRing L[X]}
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
lemma mjo{D:kA}{s:pX D}{p q:K[X]}{R:E}
  (γ0:K)(v:γ0≠0)
  (A:ji q*Ec s+ji p=ji jF*ji (D.gj 2)*(ji (C γ0)*R)^2)(qn:q≠0)(r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (H:q^2=(D.gj 2*D.gj 1).derivative)(J:r^2=(D.gj 1*D.gj 0).derivative)
  (O:R≠0)(x:L)(b:TN D x=1)
  (a:ord x (ext (ji (D.gj 2)))=1)
  (k:ord x (ext (PE p q r))= -2):
  0<=ord x (ext R):=by
 have B:x∈ui8 D:=by
  by_contra h
  rw[TN,if_neg h] at b;omega
 obtain⟨j,hj,hx⟩:=Finset.mem_map.mp B
 have d:x=jK (BinaryIRSProfile.domain j):=hx.symm
 have g:D.k j=1:=(Finset.mem_filter.mp hj).2
 have S:PA D x=0:=(upg D j x d).trans (if_neg (by omega))
 have f:ord x (ext (ji jF))=1:=ulo x ⟨j,d⟩
 have n:ext (ji jF)≠0:=uyd _ (fun h=>by
  have U:=UZ
  rw[h,natDegree_zero] at U;omega)
 have W:=(_root_.map_ne_zero ext).mpr (ukF s p q r p2 H J)
 let z:=C (D.y j)
 let P:=ext (ji (p+q*z))
 let V:=ext (Ec s+ji z)
 let Q:=ext (ji q)
 have q0:0<=ord x Q:=by unfold Q;rw[LD];positivity
 have l:=uyd _ qn
 have u:Q*V=0\/1<=ord x (Q*V):=by
  by_cases zero:V=0
  ·left;rw[zero,mul_zero]
  right
  rw[sC x l zero]
  change 1<=ord x Q+ord x V
  by_contra! i
  obtain⟨hp,hr⟩:=eg0 s j g p q r p2 H J x d zero
  change P=0\/1<=2*ord x P+ord x V at hp
  change _=0\/1<=2*ord x (ext (ji (r+q*z^2)))+ord x V at hr
  have h:=edT x l n W (uAGq p q r z)
   1 (hp.imp_right (by intro w;change 1<=2*ord x P;omega))
   (hr.imp_right (by intro w;change 1<=ord x Q+ord x (ext (ji (r+q*z^2)));omega))
  clear*-h k S f
  omega
 have F:P=0\/1<=ord x P:=by
  by_cases zero:p+q*z=0
  ·left;unfold P;rw[zero,map_zero,map_zero]
  right
  have va:(D.gj 2).eval (BinaryIRSProfile.domain j)=0:=by
   rw[d,LD,<-eq_rootMultiplicity_map (jK).injective] at a
   exact(rootMultiplicity_pos D.GV).mp (by omega)
  have vc:(D.f1.eval z).eval (BinaryIRSProfile.domain j)=0:=by
   have M:(Polynomial.X-C (BinaryIRSProfile.domain j))^(2*D.k j-1)∣D.f1.eval z:=uqS j
   rw[g,show 2*(1:ℕ)-1=1 by decide,pow_one] at M
   exact dvd_iff_isRoot.mp M
  have c:(p+q*z).eval (BinaryIRSProfile.domain j)=0:=by
   have h:=congrArg (Polynomial.eval (BinaryIRSProfile.domain j))
    (urZ p q r z p2 H J).1
   rw[eval_pow,derivative_mul] at h
   simpa [eval_add,eval_mul,va,vc] using h
  have h:=(rootMultiplicity_pos zero).mpr c
  unfold P
  rw[d,LD,<-eq_rootMultiplicity_map (jK).injective]
  omega
 let γ:=ext (ji (C γ0))
 have m:γ≠0:=uyd _ (C_ne_zero.mpr v)
 have T:ord x γ=0:=uiZ x _
 have o:=(_root_.map_ne_zero ext).mpr O
 have t:=uyd _ D.GV
 have N:Q*V+P=ext (ji jF)*ext (ji (D.gj 2))*(γ*ext R)^2:=by
  have e:ji q*(Ec s+ji z)+ji (p+q*z)=
     ji jF*ji (D.gj 2)*(ji (C γ0)*R)^2:=by
   rw[map_add,map_mul,mul_add,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero,A]
  simpa only[Q,V,P,z,γ,map_add,map_mul,map_pow] using congrArg ext e
 have w:=uhn x (N.symm ▸ mul_ne_zero (mul_ne_zero n t) (pow_ne_zero 2 (mul_ne_zero m o))) u F
 rw[N,sC x (mul_ne_zero n t) (pow_ne_zero 2 (mul_ne_zero m o)),sC x n t,
  tI x (mul_ne_zero m o),sC x m o] at w
 clear*-w a T f
 omega
lemma hKo{D:kA}(S:pX D)
  (p0:S.P0≠0)(p q r:K[X])(qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (w:q^2=(D.gj 2*D.gj 1).derivative)(y:r^2=(D.gj 1*D.gj 0).derivative)
  (x:L)
  (f:Fb D x=1)
  (N:TN D x=1)
  (R T:E)(norm:(D.f1.map ji).eval (Ec S)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (cap:∀i,D.k i<=3)
  (al:2*max 0 (-ord x (ext (ukS S p q)))<=ord x (ext (ji (D.gj 2)))+2):
  1<=2*ord x (ext (PE p q r))+2*ord x (ext (Uy S q r))+
   8+ord x (ext (ji (D.gj 2))) /\
   (ord x (ext (ji (D.gj 2)))=1 ->
    ord x (ext (PE p q r))+ord x (ext (Uy S q r))= -4 ->
    ord x (ext (PE p q r))= -2):=by
 let v:=ext (Ec S)
 let P:=ext (ji p)
 let Q:=ext (ji q)
 let B:=ext (ji r)
 let M:=ext (ji jF)
 let k:=ext (PE p q r)
 let J:=ext (ukS S p q)
 let U:=ext (Uy S q r)
 have l:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have o:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have kN:k≠0:=(_root_.map_ne_zero ext).mpr (ukF S p q r p2 w y)
 have uN:U≠0:=(_root_.map_ne_zero ext).mpr (ukT S p0 q r w y)
 have j:x∈uxJ D:=by
  by_contra h
  unfold Fb at f
  rw[if_neg h] at f
  omega
 obtain⟨i,_,ix'⟩:=Finset.mem_map.mp j
 have s:ord x M=1:=ulo x ⟨i,ix'.symm⟩
 have n:M*J=Q*v+P:=by
  have h:ji jF*ukS S p q=ji q*Ec S+ji p:=by
   unfold ukS
   rw[mul_comm (ji jF),div_mul_cancel₀ _ Mn]
  simpa only[M,J,Q,P,v,map_mul,map_add] using congrArg ext h
 have A:M^2*k=P^2+Q*B:=by
  have h:(ji jF)^2*PE p q r=(ji p)^2+ji q*ji r:=by
   unfold PE
   rw[mul_comm ((ji jF)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only[M,k,P,Q,B,map_mul,map_pow,map_add] using congrArg ext h
 have g:M^2*U=B+Q*v^2:=by
  have h:(ji jF)^2*Uy S q r=ji r+ji q*(Ec S)^2:=by
   unfold Uy
   rw[mul_comm ((ji jF)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only[M,U,B,Q,v,map_mul,map_pow,map_add] using congrArg ext h
 have P0:0<=ord x P:=by dsimp only[P];rw[LD];positivity
 have W:0<=ord x Q:=by dsimp only[Q];rw[LD];positivity
 have V:0<=ord x B:=by dsimp only[B];rw[LD];positivity
 have Pv:0<=ord x (P^2*v):=umt S 2 0 p p2 x
 have F:0<=ord x (Q^2*v):=umt S 2 1 q w x
 have Bv:0<=ord x (B^2*v):=umt S 1 0 r y x
 have e:max 0 (-ord x v)-2<=ord x k:=by
  have h:=cMP (p:=P) (q:=Q) (r:=B) (M:=M) (v:=v) (k:=k)
   x l o kN A P0 W V Pv F Bv
  rw[s] at h
  omega
 let m:=max 0 (-ord x v)
 let a:=ord x (ext (ji (D.gj 2)))
 have an:0<=a:=by unfold a;rw[LD];positivity
 change 2*max 0 (-ord x J)<=a+2 at al
 change 1<=2*ord x k+2*ord x U+8+a/\(a=1->ord x k+ord x U= -4->ord x k= -2)
 have H:0<=m:=le_max_left _ _
 have mq:m<=2*ord x Q:=by
  by_cases z:v=0
  ·unfold m
   rw[z,uli]
   omega
  rw[sC x (pow_ne_zero _ l) z,tI x l] at F
  unfold m
  omega
 have uq:Q*v^2=0\/max (-2*m) (min 0 (1+ord x J)-m)<=ord x (Q*v^2):=by
  by_cases z:v=0
  ·left;rw[z,zero_pow (by decide:2≠0),mul_zero]
  have t:Q*v=M*J+P:=by rw[n,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have qv:=mul_ne_zero l z
  have lj:M*J=0\/1+ord x J<=ord x (M*J):=by
   by_cases b:J=0
   ·left;rw[b,mul_zero]
   right;rw[sC x o b,s]
  have b:=uhn x (show M*J+P≠0 by rw[<-t];exact qv) lj (.inr P0)
  rw[<-t,sC x l z] at b
  right
  rw[sC x l (pow_ne_zero _ z),tI x z]
  clear*-b W
  unfold m
  omega
 have u:=uhn x (show B+Q*v^2≠0 by rw[<-g];exact mul_ne_zero (pow_ne_zero _ o) uN)
  (.inr V) uq
 rw[<-g,sC x (pow_ne_zero _ o) uN,tI x o,s] at u
 change m-2<=ord x k at e
 by_cases c:a=0\/0<m
 ·have O:0<m->ext (Ec S+ji (C 0))≠0 /\
    ord x (ext (Ec S+ji (C 0)))=1-Fb D x-m:=by
   intro hm
   rw[map_zero,map_zero,add_zero,f]
   change v≠0/\ord x v=_
   unfold m at hm ⊢
   constructor
   ·intro z;rw[z,uli] at hm;omega
   omega
  have d:=eiS S p q r qn p2 w y R T norm x 0 1 m s H mq O N c
  have vn:0<=PA D x:=by unfold PA;split<;>omega
  change m+1<=ord x k-4*PA D x+2*Fb D x at d
  clear*-al an H f u d vn
  omega
 clear*-H c u an e
 omega
