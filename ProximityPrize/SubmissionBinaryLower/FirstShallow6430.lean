import ProximityPrize.SubmissionBinaryLower.SquarePlaces6430
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ujB
open Polynomial ubl ubY ubQ ucb
open ucB ucP ucZ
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
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom
private lemma nz (p:K[X])(a:p≠0):planeMap p≠0 :=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private lemma Mn:planeMap Ndom≠0:=nz _ (fun z=>by
 have h:=udu;rw[z,natDegree_zero] at h;omega)
lemma uCDr {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T)(p0:s.P0≠0)(bn:D.gj 1≠0)(qn:q≠0)(r:K[X])(p2:p ^ 2=(D.gj 2*D.gj 0).derivative)(b:q ^ 2=(D.gj 2*D.gj 1).derivative)(e:r ^ 2=(D.gj 1*D.gj 0).derivative)(Rn:R≠0)(Tn:T≠0)(norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(cap:∀ i,D.k i<=3)(x:L) :
  let o:=ord x (ext A.layer.next);let a:=ord x (ext (planeMap (D.gj 2)));let k:=ord x (ext (udG p q r))-4*udQ D x;let loss:=-ord x (ext (ud5 s q r))
  (o= -1 -> a=0 -> k= -2 -> loss=2 -> False) /\
   (ucY D x=0 -> o=1 -> a<=1 -> k=0 -> loss=0 -> False):=by
 let a:=ext (planeMap (D.gj 2));let f:=ext A.layer.next;let k:=ext (udG p q r);let u:=ext (ud5 s q r);let Q:=ext (planeMap q);let l:=ext (planeMap (C (Ndom.coeff 1)));let O:=ext (rationalOdd (udN D));let t:=ext T;let w:=ext R;let c:=udQ D x;have aj:0 <= c:=by unfold c udQ;split<;>decide
 have an:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc);have y:f≠0:=(_root_.map_ne_zero ext).mpr A.layer.next_ne;have ln:l≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1));have kn:k≠0:=(_root_.map_ne_zero ext).mpr (ukF s p q r p2 b e);have un:u≠0:=(_root_.map_ne_zero ext).mpr (ukT s p0 q r b e);have d:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn);have g:w≠0:=(_root_.map_ne_zero ext).mpr Rn;have tn:t≠0:=(_root_.map_ne_zero ext).mpr Tn
 have hq:Q=f*ext (planeMap A.G)^2:=by
  have h:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian;simpa only [Q,f,map_mul,map_pow] using congrArg ext h
 have gn:ext (planeMap A.G)≠0:=fun z=>d (by rw[hq,z,zero_pow (by decide),mul_zero])
 have θ:=congrArg (ord x) hq;rw[ord_mul x y (pow_ne_zero _ gn),ord_pow x gn] at θ;have q0:0<=ord x Q:=by unfold Q;rw[ucj];positivity
 have ae (h:ord x f= -1\/ord x f=1):1<= ord x Q:=by clear*-h θ q0;omega
 have ai:k+Q*u=l*a^2*w^4:=by
  have v:=utn s p q r p2 b e R T norm
  have ao:Q*u=k+l*a^2*w^4:=by
   simpa only [Q,u,k,l,a,w,map_add,map_mul,map_pow] using congrArg ext v
  rw[ao,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have lc:ord x l=0:=uiZ x _
 have ab:ord x (k+Q*u)=2*ord x a+4*ord x w:=by
  rw[ai,ord_mul x (mul_ne_zero ln (pow_ne_zero _ an)) (pow_ne_zero _ g),
   ord_mul x ln (pow_ne_zero _ an),ord_pow x an,ord_pow x g,lc]
  simp
 have ad:=ord_mul x d un;constructor
 .change ord x f= -1 -> ord x a=0 -> ord x k-4*c= -2 -> -ord x u=2 -> False
  intro fo a0 k2 lu;have m:=ae (Or.inl fo)
  have zc:c=0:=by
   have ag:=(A.u15 bn x).1;change -ucY D x<= ord x f at ag
   by_contra cn
   have h3:x∈uil D:=by
    by_contra z
    exact cn (if_neg z)
   obtain ⟨i,hi,ix⟩:=Finset.mem_map.mp h3;have ki:=(Finset.mem_filter.mp hi).2
   have zz:ucY D x=0:=by
    apply if_neg;intro h;obtain ⟨j,hj,jx⟩:=Finset.mem_map.mp h;have ij:=BinaryIRSProfile.domain.injective ((jK).injective (ix.trans jx.symm));have kj:=(Finset.mem_filter.mp hj).2;rw[ij] at ki;clear*-ki kj;omega
   clear*-ag zz fo;omega
  clear*-zc ad m k2 lu kn d un a0 ab;have oo:=(uiJ x kn (mul_ne_zero d un) (by omega)).2
  omega
 .change ucY D x=0 -> ord x f=1 -> ord x a<=1 ->
   ord x k-4*c=0 -> -ord x u=0 -> False
  intro ii fo aa kk lu;have m:=ae (Or.inr fo);have nk:k+Q*u≠0:=by rw[ai];exact mul_ne_zero (mul_ne_zero ln (pow_ne_zero 2 an)) (pow_ne_zero 4 g)
  have oo:=uhn x nk
   (Or.inr (show 0<= ord x k by clear*-kk aj;omega)) (Or.inr (show 0<= ord x (Q*u) by clear*-ad lu m;omega))
  have ap:0<= ord x w:=by clear*-oo ab aa;omega
  have tt:max 0 (-ord x t)+4*c<= ord x k+3*ucY D x :=
   u7t s p0 bn p q r qn p2 b e R T Tn norm cap x
  have t0:0<= ord x t:=by clear*-tt ii kk;omega
  have af:u=O*w^2+Q*t^2:=by
   have v:ud5 s q r =
     rationalOdd (udN D)*R^2+planeMap q*T^2:=by
    unfold ud5
    rw[add_comm (planeMap r),(u4w s p q r p2 b e R T norm).1,
     mul_comm ((planeMap Ndom)^2),mul_div_cancel_right₀ _ (pow_ne_zero _ Mn)]
   simpa only [u,O,w,Q,t,map_add,map_mul,map_pow] using congrArg ext v
  have ah:O=f*ext (planeMap A.layer.den)^2:=by
   simpa only [O,f,map_mul,map_pow] using congrArg ext A.layer.odd_eq
  have n:=(_root_.map_ne_zero ext).mpr (nz _ A.layer.den_ne);have ak:O≠0:=ah.symm ▸ mul_ne_zero y (pow_ne_zero _ n)
  have al:1<= ord x (O*w^2):=by
   have d0:0<=ord x (ext (planeMap A.layer.den)):=by rw[ucj];positivity
   rw[ord_mul x ak (pow_ne_zero _ g),ord_pow x g,ah,ord_mul x y (pow_ne_zero _ n),ord_pow x n];clear*-ap fo d0;omega
  have am:1<= ord x (Q*t^2):=by rw[ord_mul x d (pow_ne_zero _ tn),ord_pow x tn];clear*-m t0;omega
  have ac:=uhn x (af ▸ un) (Or.inr al) (Or.inr am);rw[<-af] at ac;clear*-lu ac;omega
lemma uAu4 {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T)(p0:s.P0≠0)(bn:D.gj 1≠0)(qn:q≠0)(r:K[X])(p2:p ^ 2=(D.gj 2*D.gj 0).derivative)(e:q ^ 2=(D.gj 2*D.gj 1).derivative)(g:r ^ 2=(D.gj 1*D.gj 0).derivative)(y:R≠0)(Tn:T≠0)(norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(cap:∀ i,D.k i<=3)(x:L) :
  let o:=ord x (ext A.layer.next);let a:=ord x (ext (planeMap (D.gj 2)));let k:=ord x (ext (udG p q r))-4*udQ D x;let loss:=-ord x (ext (ud5 s q r))
  uem D x=1 -> o=1 -> k= -2 -> loss=2 -> 2<= a:=by
 let a:=ext (planeMap (D.gj 2));let f:=ext A.layer.next;let k:=ext (udG p q r);let u:=ext (ud5 s q r);let Q:=ext (planeMap q);let l:=ext (planeMap (C (Ndom.coeff 1)));let O:=ext (rationalOdd (udN D));let t:=ext T;let w:=ext R;let c:=udQ D x;have ag:0 <= c:=by unfold c udQ;split<;>decide
 have an:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc);have fn:f≠0:=(_root_.map_ne_zero ext).mpr A.layer.next_ne;have ln:l≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1));have kn:k≠0:=(_root_.map_ne_zero ext).mpr (ukF s p q r p2 e g);have un:u≠0:=(_root_.map_ne_zero ext).mpr (ukT s p0 q r e g);have m:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn);have wn:w≠0:=(_root_.map_ne_zero ext).mpr y;have tn:t≠0:=(_root_.map_ne_zero ext).mpr Tn
 have hq:Q=f*ext (planeMap A.G)^2:=by
  have h:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian;simpa only [Q,f,map_mul,map_pow] using congrArg ext h
 have gn:ext (planeMap A.G)≠0:=fun z=>m (by rw[hq,z,zero_pow (by decide),mul_zero])
 have θ:=congrArg (ord x) hq;rw[ord_mul x fn (pow_ne_zero _ gn),ord_pow x gn] at θ;have q0:0<=ord x Q:=by unfold Q;rw[ucj];positivity
 have ab (h:ord x f= -1\/ord x f=1):1<= ord x Q:=by clear*-h θ q0;omega
 have ae:k+Q*u=l*a^2*w^4:=by
  have d:=utn s p q r p2 e g R T norm
  have af:Q*u=k+l*a^2*w^4:=by
   simpa only [Q,u,k,l,a,w,map_add,map_mul,map_pow] using congrArg ext d
  rw[af,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have lc:ord x l=0:=uiZ x _
 have v:ord x (k+Q*u)=2*ord x a+4*ord x w:=by
  rw[ae,ord_mul x (mul_ne_zero ln (pow_ne_zero _ an)) (pow_ne_zero _ wn),
   ord_mul x ln (pow_ne_zero _ an),ord_pow x an,ord_pow x wn,lc]
  simp
 have aa:=ord_mul x m un;change uem D x=1 -> ord x f=1 -> ord x k-4*c= -2 -> -ord x u=2 -> 2<= ord x a;intro b fo k2 lu;have ht:=ab (Or.inr fo)
 have n:c=0:=by
  have ad:x∈ui8 D:=by
   by_contra h
   rw[uem,if_neg h] at b;omega
  obtain ⟨j,hj,hx⟩:=Finset.mem_map.mp ad;have ix:x=jK (BinaryIRSProfile.domain j):=hx.symm;have ah:D.k j=1:=(Finset.mem_filter.mp hj).2;exact (upg D j x ix).trans (if_neg (by omega))
 have ac:0<= ord x a:=by unfold a;rw[ucj];positivity
 have oo:=(uiJ x kn (mul_ne_zero m un) (by clear*-n aa ht k2 lu;omega)).2
 by_contra! low
 have d:ord x a=1:=by clear*-k2 n low oo v ac;omega
 have wr:0<=ord x w:=uAVx A qn r p2 e g y x b d k2;clear*-k2 d n oo v wr;omega
