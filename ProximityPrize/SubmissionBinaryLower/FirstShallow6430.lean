import ProximityPrize.SubmissionBinaryLower.SquarePlaces6430
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ujB
open Polynomial ubl lY ubQ ucb
open Fl Hv ucZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500
section NativeGlobal311
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority:=high) "X" => Polynomial.X
attribute [local irreducible] jF
private lemma nz(p:K[X])(a:p≠0):ji p≠0:=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
private lemma Mn:ji jF≠0:=nz _ (fun z=>by
 have h:=UZ
 rw[z,natDegree_zero] at h
 omega)
lemma lPn{D:kA}{s:pX D}
  {p q:K[X]}{R T:E}(A:CQ s p q R T)
  (p0:s.P0≠0)(bn:D.gj 1≠0)(qn:q≠0)(r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (J:q^2=(D.gj 2*D.gj 1).derivative)(N:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0)(Tn:T≠0)(norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (cap:∀ i,D.k i<=3)(x:L):
  let o:=ord x (ext A.lU.next)
  let a:=ord x (ext (ji (D.gj 2)))
  let k:=ord x (ext (PE p q r))-4*PA D x
  let e:= -ord x (ext (Uy s q r))
  (o= -1->a=0->k= -2->e=2->False) /\
   (Fb D x=0->o=1->a<=1->k=0->e=0->False):=by
 let a:=ext (ji (D.gj 2))
 let f:=ext A.lU.next
 let k:=ext (PE p q r)
 let u:=ext (Uy s q r)
 let Q:=ext (ji q)
 let l:=ext (ji (C (jF.coeff 1)))
 let O:=ext (Hj (St D))
 let t:=ext T
 let w:=ext R
 let c:=PA D x
 have F:0<=c:=by unfold c PA;split<;>decide
 have S:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.GV)
 have fn:f≠0:=(_root_.map_ne_zero ext).mpr A.lU.next_ne
 have ln:l≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have kn:k≠0:=(_root_.map_ne_zero ext).mpr (ukF s p q r p2 J N)
 have W:u≠0:=(_root_.map_ne_zero ext).mpr (ukT s p0 q r J N)
 have M:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have P:w≠0:=(_root_.map_ne_zero ext).mpr Rn
 have tn:t≠0:=(_root_.map_ne_zero ext).mpr Tn
 have hq:Q=f*ext (ji A.G)^2:=by
  have h:ji q=A.lU.next*(ji A.G)^2:=A.lU.wronskian
  simpa only[Q,f,map_mul,map_pow] using congrArg ext h
 have gn:ext (ji A.G)≠0:=fun z=>M (by rw[hq,z,zero_pow (by decide),mul_zero])
 have θ:=congrArg (ord x) hq
 rw[sC x fn (pow_ne_zero _ gn),tI x gn] at θ
 have q0:0<=ord x Q:=by unfold Q;rw[LD];positivity
 have m (h:ord x f= -1\/ord x f=1):1<=ord x Q:=by clear*-h θ q0;omega
 have H:k+Q*u=l*a^2*w^4:=by
  have eq:=utn s p q r p2 J N R T norm
  have wd:Q*u=k+l*a^2*w^4:=by
   simpa only[Q,u,k,l,a,w,map_add,map_mul,map_pow] using congrArg ext eq
  rw[wd,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have lc:ord x l=0:=uiZ x _
 have b:ord x (k+Q*u)=2*ord x a+4*ord x w:=by
  rw[H,sC x (mul_ne_zero ln (pow_ne_zero _ S)) (pow_ne_zero _ P),
   sC x ln (pow_ne_zero _ S),tI x S,tI x P,lc]
  simp
 have g:=sC x M W
 constructor
 ·change ord x f= -1->ord x a=0->ord x k-4*c= -2 -> -ord x u=2->False
  intro v a0 k2 V
  have U:=m (Or.inl v)
  have zc:c=0:=by
   have y:=(A.u15 bn x).1
   change -Fb D x<=ord x f at y
   by_contra cn
   have h3:x∈uil D:=by
    by_contra z
    exact cn (if_neg z)
   obtain⟨i,hi,ix⟩:=Finset.mem_map.mp h3
   have ki:=(Finset.mem_filter.mp hi).2
   have zz:Fb D x=0:=by
    apply if_neg
    intro h
    obtain⟨j,hj,jx⟩:=Finset.mem_map.mp h
    have ij:=BinaryIRSProfile.domain.injective ((jK).injective (ix.trans jx.symm))
    have kj:=(Finset.mem_filter.mp hj).2
    rw[ij] at ki
    clear*-ki kj;omega
   clear*-y zz v;omega
  clear*-zc g U k2 V kn M W a0 b
  have oo:=(uiJ x kn (mul_ne_zero M W) (by omega)).2
  omega
 ·change Fb D x=0->ord x f=1->ord x a<=1 ->
   ord x k-4*c=0 -> -ord x u=0->False
  intro ii v aa kk V
  have U:=m (Or.inr v)
  have nk:k+Q*u≠0:=by rw[H];exact mul_ne_zero (mul_ne_zero ln (pow_ne_zero 2 S)) (pow_ne_zero 4 P)
  have oo:=uhn x nk
   (Or.inr (show 0<=ord x k by clear*-kk F;omega)) (Or.inr (show 0<=ord x (Q*u) by clear*-g V U;omega))
  have we:0<=ord x w:=by clear*-oo b aa;omega
  have tt:max 0 (-ord x t)+4*c<=ord x k+3*Fb D x:=
   u7t s p0 bn p q r qn p2 J N R T Tn norm cap x
  have t0:0<=ord x t:=by clear*-tt ii kk;omega
  have n:u=O*w^2+Q*t^2:=by
   have eq:Uy s q r=
     Hj (St D)*R^2+ji q*T^2:=by
    unfold Uy
    rw[add_comm (ji r),(u4w s p q r p2 J N R T norm).1,
     mul_comm ((ji jF)^2),mul_div_cancel_right₀ _ (pow_ne_zero _ Mn)]
   simpa only[u,O,w,Q,t,map_add,map_mul,map_pow] using congrArg ext eq
  have B:O=f*ext (ji A.lU.den)^2:=by
   simpa only[O,f,map_mul,map_pow] using congrArg ext A.lU.odd_eq
  have dn:=(_root_.map_ne_zero ext).mpr (nz _ A.lU.abU)
  have wa:O≠0:=B.symm ▸ mul_ne_zero fn (pow_ne_zero _ dn)
  have wb:1<=ord x (O*w^2):=by
   have d0:0<=ord x (ext (ji A.lU.den)):=by rw[LD];positivity
   rw[sC x wa (pow_ne_zero _ P),tI x P,B,sC x fn (pow_ne_zero _ dn),tI x dn]
   clear*-we v d0;omega
  have wc:1<=ord x (Q*t^2):=by rw[sC x M (pow_ne_zero _ tn),tI x tn];clear*-U t0;omega
  have d:=uhn x (n ▸ W) (Or.inr wb) (Or.inr wc)
  rw[<-n] at d
  clear*-V d;omega
lemma hJk{D:kA}{s:pX D}
  {p q:K[X]}{R T:E}(A:CQ s p q R T)
  (p0:s.P0≠0)(bn:D.gj 1≠0)(qn:q≠0)(r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (y:q^2=(D.gj 2*D.gj 1).derivative)(B:r^2=(D.gj 1*D.gj 0).derivative)
  (W:R≠0)(Tn:T≠0)(norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (cap:∀ i,D.k i<=3)(x:L):
  let o:=ord x (ext A.lU.next)
  let a:=ord x (ext (ji (D.gj 2)))
  let k:=ord x (ext (PE p q r))-4*PA D x
  let e:= -ord x (ext (Uy s q r))
  TN D x=1->o=1->k= -2->e=2->2<=a:=by
 let a:=ext (ji (D.gj 2))
 let f:=ext A.lU.next
 let k:=ext (PE p q r)
 let u:=ext (Uy s q r)
 let Q:=ext (ji q)
 let l:=ext (ji (C (jF.coeff 1)))
 let O:=ext (Hj (St D))
 let t:=ext T
 let w:=ext R
 let c:=PA D x
 have wa:0<=c:=by unfold c PA;split<;>decide
 have H:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.GV)
 have fn:f≠0:=(_root_.map_ne_zero ext).mpr A.lU.next_ne
 have ln:l≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have kn:k≠0:=(_root_.map_ne_zero ext).mpr (ukF s p q r p2 y B)
 have un:u≠0:=(_root_.map_ne_zero ext).mpr (ukT s p0 q r y B)
 have S:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have wn:w≠0:=(_root_.map_ne_zero ext).mpr W
 have tn:t≠0:=(_root_.map_ne_zero ext).mpr Tn
 have hq:Q=f*ext (ji A.G)^2:=by
  have h:ji q=A.lU.next*(ji A.G)^2:=A.lU.wronskian
  simpa only[Q,f,map_mul,map_pow] using congrArg ext h
 have F:ext (ji A.G)≠0:=fun z=>S (by rw[hq,z,zero_pow (by decide),mul_zero])
 have θ:=congrArg (ord x) hq
 rw[sC x fn (pow_ne_zero _ F),tI x F] at θ
 have q0:0<=ord x Q:=by unfold Q;rw[LD];positivity
 have m (h:ord x f= -1\/ord x f=1):1<=ord x Q:=by clear*-h θ q0;omega
 have P:k+Q*u=l*a^2*w^4:=by
  have n:=utn s p q r p2 y B R T norm
  have U:Q*u=k+l*a^2*w^4:=by
   simpa only[Q,u,k,l,a,w,map_add,map_mul,map_pow] using congrArg ext n
  rw[U,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have lc:ord x l=0:=uiZ x _
 have d:ord x (k+Q*u)=2*ord x a+4*ord x w:=by
  rw[P,sC x (mul_ne_zero ln (pow_ne_zero _ H)) (pow_ne_zero _ wn),
   sC x ln (pow_ne_zero _ H),tI x H,tI x wn,lc]
  simp
 have g:=sC x S un
 change TN D x=1->ord x f=1->ord x k-4*c= -2 -> -ord x u=2->2<=ord x a
 intro b fo v lu
 have ht:=m (Or.inr fo)
 have V:c=0:=by
  have N:x∈ui8 D:=by
   by_contra h
   rw[TN,if_neg h] at b;omega
  obtain⟨j,hj,hx⟩:=Finset.mem_map.mp N
  have ix:x=jK (BinaryIRSProfile.domain j):=hx.symm
  have wb:D.k j=1:=(Finset.mem_filter.mp hj).2
  exact(upg D j x ix).trans (if_neg (by omega))
 have J:0<=ord x a:=by unfold a;rw[LD];positivity
 have oo:=(uiJ x kn (mul_ne_zero S un) (by clear*-V g ht v lu;omega)).2
 by_contra! M
 have n:ord x a=1:=by clear*-v V M oo d J;omega
 have wr:0<=ord x w:=eg8 A qn r p2 y B W x b n v
 clear*-v n V oo d wr
 omega
