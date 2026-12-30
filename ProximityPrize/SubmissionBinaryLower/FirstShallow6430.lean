import ProximityPrize.SubmissionBinaryLower.SquarePlaces6430
local notation "OD" a:arg b:arg c:arg => (by clear * - a b c;omega)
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
attribute [local irreducible] LY
private theorem nz (p:K[X]) (pn:p≠0):KT p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
private theorem Mn:KT LY≠0:=nz _ (fun z=>by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega)
theorem SDz {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} (A:Ym s p q R T)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (Kw:∀ i,D.k i<=3) (x:L):
  let o:=ord x (ext A.Ow.next)
  let a:=ord x (ext (KT (D.gj 2)))
  let k:=ord x (ext (udG p q r))-4*udQ D x
  let XC:= -ord x (ext (ud5 s q r))
  (o= -1 ->a=0 ->k= -2 ->XC=2 ->False)/\
   (oM D x=0 ->o=1 ->a<=1 ->k=0 ->XC=0 ->False):=by
 let a:=ext (KT (D.gj 2))
 let f:=ext A.Ow.next
 let k:=ext (udG p q r)
 let u:=ext (ud5 s q r)
 let Q:=ext (KT q)
 let l:=ext (KT (C (LY.coeff 1)))
 let O:=ext (ABB (udN D))
 let t:=ext T
 let w:=ext R
 let c:=udQ D x
 have K3:0<=c:=by unfold c udQ;split<;>decide
 have an:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc)
 have fn:f≠0:=(_root_.map_ne_zero ext).mpr A.Ow.next_ne
 have ln:l≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have kn:k≠0:=(_root_.map_ne_zero ext).mpr (ukF s p q r p2 q2 r2)
 have un:u≠0:=(_root_.map_ne_zero ext).mpr (ukT s p0 q r q2 r2)
 have qN:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have wn:w≠0:=(_root_.map_ne_zero ext).mpr Rn
 have tn:t≠0:=(_root_.map_ne_zero ext).mpr Tn
 have hq:Q=f*ext (KT A.G)^2:=by
  have h:KT q=A.Ow.next*(KT A.G)^2:=A.Ow.tX
  simpa only [Q,f,map_mul,map_pow] using congrArg ext h
 have gn:ext (KT A.G)≠0:=fun z=>qN (by rw[hq,z,zero_pow (by decide),mul_zero])
 have θ:=congrArg (ord x) hq
 rw[Tp x fn (pow_ne_zero _ gn),Vj x gn] at θ
 have q0:0<=ord x Q:=by unfold Q;rw[ucj];positivity
 have Dte (h:ord x f= -1\/ord x f=1):1<=ord x Q:=OD h θ q0
 have OJ:k+Q*u=l*a^2*w^4:=by
  have eq:=utn s p q r p2 q2 r2 R T norm
  have rel:Q*u=k+l*a^2*w^4:=by
   simpa only [Q,u,k,l,a,w,map_add,map_mul,map_pow] using congrArg ext eq
  rw[rel,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have lc:ord x l=0:=uiZ x _
 have K2:ord x (k+Q*u)=2*ord x a+4*ord x w:=by
  rw[OJ,Tp x (mul_ne_zero ln (pow_ne_zero _ an)) (pow_ne_zero _ wn),
   Tp x ln (pow_ne_zero _ an),Vj x an,Vj x wn,lc]
  simp
 have Cfr:=Tp x qN un
 constructor
 .change ord x f= -1 ->ord x a=0 ->ord x k-4*c= -2 -> -ord x u=2 ->False
  intro fo a0 k2 lu
  have ht:=Dte (Or.inl fo)
  have zc:c=0:=by
   have low:=(A.u15 bn x).1
   change -oM D x<=ord x f at low
   by_contra cn
   have h3:x∈uil D:=by
    by_contra z
    exact cn (if_neg z)
   obtain ⟨i,hi,ix⟩:=Finset.mem_map.mp h3
   have ki:=(Finset.mem_filter.mp hi).2
   have zz:oM D x=0:=by
    apply if_neg
    intro h
    obtain ⟨j,hj,jx⟩:=Finset.mem_map.mp h
    have ij:=BinaryIRSProfile.domain.injective ((jK).injective (ix.trans jx.symm))
    have kj:=(Finset.mem_filter.mp hj).2
    rw[ij] at ki
    clear * - ki kj; omega
   exact OD low zz fo
  clear * - zc Cfr ht k2 lu kn qN un a0 K2
  have oo:=(uiJ x kn (mul_ne_zero qN un) (by omega)).2
  omega
 .change oM D x=0 ->ord x f=1 ->ord x a<=1 ->
   ord x k-4*c=0 -> -ord x u=0 ->False
  intro ii fo aa kk lu
  have ht:=Dte (Or.inr fo)
  have nk:k+Q*u≠0:=by rw[OJ];exact mul_ne_zero (mul_ne_zero ln (pow_ne_zero 2 an)) (pow_ne_zero 4 wn)
  have oo:=uhn x nk
   (Or.inr (show 0<= ord x k by clear * - kk K3; omega)) (Or.inr (show 0<= ord x (Q*u) by clear * - Cfr lu ht; omega))
  have rw0:0<=ord x w:=OD oo K2 aa
  have tt:max 0 (-ord x t)+4*c<=ord x k+3*oM D x:=
   u7t s p0 bn p q r qn p2 q2 r2 R T Tn norm Kw x
  have t0:0<=ord x t:=OD tt ii kk
  have cmp:u=O*w^2+Q*t^2:=by
   have eq:ud5 s q r=
     ABB (udN D)*R^2+KT q*T^2:=by
    unfold ud5
    rw[add_comm (KT r),(u4w s p q r p2 q2 r2 R T norm).1,
     mul_comm ((KT LY)^2),mul_div_cancel_right₀ _ (pow_ne_zero _ Mn)]
   simpa only [u,O,w,Q,t,map_add,map_mul,map_pow] using congrArg ext eq
  have odd:O=f*ext (KT A.Ow.den)^2:=by
   simpa only [O,f,map_mul,map_pow] using congrArg ext A.Ow.odd_eq
  have dn:=(_root_.map_ne_zero ext).mpr (nz _ A.Ow.ASI)
  have onz:O≠0:=odd.symm ▸ mul_ne_zero fn (pow_ne_zero _ dn)
  have oo1:1<=ord x (O*w^2):=by
   have d0:0<=ord x (ext (KT A.Ow.den)):=by rw[ucj];positivity
   rw[Tp x onz (pow_ne_zero _ wn),Vj x wn,odd,Tp x fn (pow_ne_zero _ dn),Vj x dn]
   exact OD rw0 fo d0
  have K4:1<= ord x (Q*t^2):=by rw[Tp x qN (pow_ne_zero _ tn),Vj x tn]; clear * - ht t0; omega
  have final:=uhn x (cmp ▸ un) (Or.inr oo1) (Or.inr K4)
  rw[<-cmp] at final
  clear * - lu final; omega
theorem MxV {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} (A:Ym s p q R T)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (Kw:∀ i,D.k i<=3) (x:L):
  let o:=ord x (ext A.Ow.next)
  let a:=ord x (ext (KT (D.gj 2)))
  let k:=ord x (ext (udG p q r))-4*udQ D x
  let XC:= -ord x (ext (ud5 s q r))
  uem D x=1 ->o=1 ->k= -2 ->XC=2 ->2<=a:=by
 let a:=ext (KT (D.gj 2))
 let f:=ext A.Ow.next
 let k:=ext (udG p q r)
 let u:=ext (ud5 s q r)
 let Q:=ext (KT q)
 let l:=ext (KT (C (LY.coeff 1)))
 let O:=ext (ABB (udN D))
 let t:=ext T
 let w:=ext R
 let c:=udQ D x
 have K3:0<=c:=by unfold c udQ;split<;>decide
 have an:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc)
 have fn:f≠0:=(_root_.map_ne_zero ext).mpr A.Ow.next_ne
 have ln:l≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have kn:k≠0:=(_root_.map_ne_zero ext).mpr (ukF s p q r p2 q2 r2)
 have un:u≠0:=(_root_.map_ne_zero ext).mpr (ukT s p0 q r q2 r2)
 have qN:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have wn:w≠0:=(_root_.map_ne_zero ext).mpr Rn
 have tn:t≠0:=(_root_.map_ne_zero ext).mpr Tn
 have hq:Q=f*ext (KT A.G)^2:=by
  have h:KT q=A.Ow.next*(KT A.G)^2:=A.Ow.tX
  simpa only [Q,f,map_mul,map_pow] using congrArg ext h
 have gn:ext (KT A.G)≠0:=fun z=>qN (by rw[hq,z,zero_pow (by decide),mul_zero])
 have θ:=congrArg (ord x) hq
 rw[Tp x fn (pow_ne_zero _ gn),Vj x gn] at θ
 have q0:0<=ord x Q:=by unfold Q;rw[ucj];positivity
 have Dte (h:ord x f= -1\/ord x f=1):1<=ord x Q:=OD h θ q0
 have OJ:k+Q*u=l*a^2*w^4:=by
  have eq:=utn s p q r p2 q2 r2 R T norm
  have rel:Q*u=k+l*a^2*w^4:=by
   simpa only [Q,u,k,l,a,w,map_add,map_mul,map_pow] using congrArg ext eq
  rw[rel,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have lc:ord x l=0:=uiZ x _
 have K2:ord x (k+Q*u)=2*ord x a+4*ord x w:=by
  rw[OJ,Tp x (mul_ne_zero ln (pow_ne_zero _ an)) (pow_ne_zero _ wn),
   Tp x ln (pow_ne_zero _ an),Vj x an,Vj x wn,lc]
  simp
 have Cfr:=Tp x qN un
 change uem D x=1 ->ord x f=1 ->ord x k-4*c= -2 -> -ord x u=2 ->2<=ord x a
 intro b fo k2 lu
 have ht:=Dte (Or.inr fo)
 have zc:c=0:=by
  have mem:x∈ui8 D:=by
   by_contra h
   rw[uem,if_neg h] at b;omega
  obtain ⟨j,hj,hx⟩:=Finset.mem_map.mp mem
  have ix:x=jK (BinaryIRSProfile.domain j):=hx.symm
  have one:D.k j=1:=(Finset.mem_filter.mp hj).2
  exact (upg D j x ix).trans (if_neg (by omega))
 have an0:0<=ord x a:=by unfold a;rw[ucj];positivity
 have oo:=(uiJ x kn (mul_ne_zero qN un) (by clear * - zc Cfr ht k2 lu;omega)).2
 by_contra! low
 have eq:ord x a=1:=by clear * - k2 zc low oo K2 an0;omega
 have wr:0<=ord x w:=ICz A qn r p2 q2 r2 Rn x b eq k2
 clear * - k2 eq zc oo K2 wr
 omega
