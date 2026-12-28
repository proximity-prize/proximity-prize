import ProximityPrize.SubmissionBinaryLower.FlatContact70
import ProximityPrize.SubmissionBinaryLower.FlatSums70
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uxW
open ucP
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
attribute [local irreducible] Ndom
set_option maxRecDepth 4900
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
theorem zli {D:ubN} (bn:D.gj 1≠0)
   (On:xvp (udN D)≠0)
   (od:xmE (xvp (udN D))=0)
   (x:L):0<=ord x (ext (xvp (udN D)))/\
    ord x (ext (planeMap (D.gj 2)))<=2*ord x (ext (xvp (udN D)))+2:=by
 have cn:=nz _ (mul_ne_zero D.ucc bn)
 have bn':udN D≠0:=div_ne_zero cn Mn
 have ha:=ucj x (D.gj 2)
 have low:ord x (ext (planeMap (D.gj 2)))-1<=ord x (ext (udN D)):=by
  rw[udN,map_div₀,ord_div x (kdV cn) (kdV Mn),
   map_mul,map_mul,ord_mul x (kdV (nz _ D.ucc)) (kdV (nz _ bn)),
   ucj,ucj]
  by_cases loc:∃ i,x=jK (BinaryIRSProfile.domain i)
  ·rw[ulo x loc];omega
  rw[usX x loc];omega
 have e:xmE (ext (udN D))=(ext (xvp (udN D)))^2:=by
  rw[uh8,←map_pow];rfl
 have up:=ugV x (kdV bn') (e.symm ▸ pow_ne_zero 2 (kdV On))
 rw[e,ord_pow x (kdV On)] at up
 have ev:=kdU x On od
 omega
theorem KdO {D:ubN}
  (s:ubh D) (p0:s.P0≠0)
  (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (On:xvp (udN D)≠0)
  (qd:q.derivative=0) (prod:umN D q=0)
  (R T:E) (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (cap:∀i,D.k i<=3) (Rn:R≠0)
  {cost:ℤ} (wn:(R/T)^4+planeMap Ndom≠0) (wc:xdc ((R/T)^4+planeMap Ndom)<=cost)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
  Bound ((D.gj 2).natDegree) (xdc (xvp (udN D)))
    (xdc (udG p q r)) (xdc (ud5 s q r))
    (xdc R) (xdc T) (D.n0+D.n1) D.n1 (xdc (udN D)) (uby.denominator (D.gj 2)).natDegree D.n3 cost:=by
 have bn:D.gj 1≠0:=fun z=> p0 (ksc s z)
 have bN:udN D≠0:=div_ne_zero (nz _ (mul_ne_zero D.ucc bn)) Mn
 let k:=udG p q r
 let u:=ud5 s q r
 let Q:=planeMap q
 let a:=planeMap (D.gj 2)
 let o:=xvp (udN D)
 let lam:=planeMap (C (Ndom.coeff 1))
 have kn:k≠0:=ukF s p q r p2 q2 r2
 have un:u≠0:=ukT s p0 q r q2 r2
 have qN:Q≠0:=nz _ qn
 have an:a≠0:=nz _ D.ucc
 have ln:lam≠0:=nz _ (C_ne_zero.mpr ue4.2.1)
 have ld:xdc lam=0:=by unfold lam;rw[spatialDegree_algebraMap,natDegree_C,Nat.cast_zero]
 have qd':xmE Q=0:=by unfold Q;rw[ufU,qd,map_zero]
 have od:xmE o=0:=by
  change xmE (Q*o)=0 at prod
  rw[ugO,qd',zero_mul,zero_add] at prod
  exact (mul_eq_zero.mp prod).resolve_left qN
 obtain ⟨comp,_,kd⟩:=u4w s p q r p2 q2 r2 R T norm
 have kd':xmE k=0:=by
  change xmE k=umN D q*R^2 at kd
  rw[kd,prod,zero_mul]
 have rel:u=o*R^2+Q*T^2:=by
  unfold u ud5
  rw[add_comm (planeMap r),comp,mul_comm ((planeMap Ndom)^2),mul_div_cancel_right₀ _ (pow_ne_zero _ Mn)]
 have ud:xmE u=0:=by
  rw[rel,ufR,ugO,ugO,od,qd',
   uhJ,uhJ]
  ring
 let d:Data:=⟨a,Q,o,k,u,R,T,lam,an,qN,On,kn,un,Rn,Tn,ln,fun x=> uiZ x _,ld,
  rel,utn s p q r p2 q2 r2 R T norm,od⟩
 have vd:xmE d.V=0:=by
  change xmE (k*u)=0
  rw[ugO,kd',ud,mul_zero,zero_mul,zero_add]
 obtain ⟨γ,γ4,lin⟩:=u0r s p q p2 q2 R T norm
 have gn:γ≠0:=by
  intro eq;apply ue4.2.1;rw[←γ4,eq,zero_pow (by decide)]
 have gl:(planeMap (C γ)^2)^2=lam:=by
  unfold lam
  rw[←γ4,map_pow,map_pow];ring
 have sites (x:L):Data.Site d x (uem D x) (ucY D x)/\
    (uk3 D x=0\/uk3 D x=1/\
     4-3*ucY D x<=Data.atX x d.k/\4-3*ucY D x<=Data.atX x d.P/\
     4<=Data.atX x d.V+max 0 (-(Data.atX x d.a+2*Data.atX x d.R))):=by
  let i:=uem D x
  let l:=ucY D x
  let A:=ord x (ext a)
  let J:=ord x (ext (ukS s p q))
  let B:=ord x (ext R)
  let Zk:=ord x (ext k)
  let U:=ord x (ext u)
  have ja:J=A+2*B:=by
   have h:ukS s p q=a*(planeMap (C γ)*R)^2:=by
    unfold ukS
    rw[lin,mul_assoc,mul_comm (planeMap Ndom),mul_div_cancel_right₀ _ Mn]
   have nn:=kdV (nz _ (C_ne_zero.mpr gn))
   unfold J A B
   rw[h,map_mul,map_pow,map_mul,ord_mul x (kdV an) (pow_ne_zero _ (mul_ne_zero nn (kdV Rn))),
    ord_pow x (mul_ne_zero nn (kdV Rn)),ord_mul x nn (kdV Rn),uiZ]
   simp
  have fj:2*max 0 (-J)<=A-A%2+2*l:=K86 s bn p q r qn p2 q2 r2 On qd prod R T norm cap x
  have v0: -4*l<=Zk+max 0 (-J)+U:=(kPb s p0 bn p q r qn p2 q2 r2 R T Tn norm cap x).1
  have t0:max 0 (-ord x (ext T))+4*uk3 D x<=Zk+3*l:=
   u7t s p0 bn p q r qn p2 q2 r2 R T Tn norm cap x
  have lo:l=0\/l=1:=by unfold l ucY;split<;>simp
  have io:i=0\/i=1:=by unfold i uem;split<;>simp
  have il:i<=l:=(u0v D x).2
  have ha:0<=A:=by unfold A a;rw[ucj];positivity
  have hq:0<=ord x (ext Q):=by unfold Q;rw[ucj];positivity
  have th:0<=uk3 D x:=by unfold uk3;split<;>omega
  have ek:Zk%2=0:=kdU x kn kd'
  have one (h:i=1):1<=2*Zk+2*U+8+A/\(A=1->Zk+U= -4->Zk= -2)/\(J< -1->J-2<=Zk+U):=by
   have l1:l=1:=by clear * - il h lo;omega
   exact K83 s p0 p q r qn p2 q2 r2 x l1 h R T norm cap (by change 2*max 0 (-J)<=A+2;clear * - fj l1;omega)
  constructor
  swap
  ·by_cases tr:x∈uqV D
   ·have tr1:uk3 D x=1:=if_pos tr
    have trb:4<=Zk+max 0 (-J)+U:=K87 s p0 bn p q r qn p2 q2 r2 cap primitive x tr
    refine .inr ⟨tr1,?_,?_,?_⟩
    ·change 4-3*l<=Zk;clear * - t0 tr1;omega
    ·rw[d.atP];change 4-3*l<=Zk+ord x (ext T);clear * - t0 tr1;omega
    ·rw[d.atV];change 4<=Zk+U+max 0 (-(A+2*B));clear * - ja trb;omega
   exact .inl (if_neg tr)
  refine ⟨lo,io,il,ha,hq,(zli bn On od x).1,(zli bn On od x).2,ek,kdU x d.vn vd,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·change -2*l<=Zk;clear * - lo ek t0 th;omega
  ·rw[d.atP];change -3*l<=Zk+ord x (ext T);clear * - t0 th;omega
  ·rw[d.atV];change i<=2*(Zk+U)+8*l+A
   rcases io with i0|i1
   ·rcases lo with l0|l1
    ·clear * - i0 l0 fj v0;omega
    by_cases jp:J<0
    ·have h: -3<=Zk+(-J)+U:=kPd s p0 p q r qn p2 q2 r2 x l1 jp
     clear * - i0 l1 h fj;omega
    clear * - i0 l1 v0 ha jp;omega
   have h:=(one i1).1
   clear * - h i1 il;omega
  ·rw[ja] at fj;exact fj
  ·rw[d.atV];change -4*l<=Zk+U+max 0 (-(A+2*B));clear * - ja v0;omega
  ·rw[d.atV];intro i1 a1 v4
   exact K85 (s:=s) γ gn lin qn r p2 q2 r2 Rn x i1 a1 ((one i1).2.1 a1 v4)
  ·have deriv:xmE (ext (planeMap (D.gj 2*D.gj 1)))=(ext Q)^2:=by
    rw[uh8,ufU,←q2,map_pow,map_pow]
   have w:=ugV x (kdV (nz _ (mul_ne_zero D.ucc bn))) (deriv.symm ▸ pow_ne_zero 2 (kdV qN))
   rw[deriv,ord_pow x (kdV qN),map_mul,map_mul,ord_mul x (kdV an) (kdV (nz _ bn)),ucj x (D.gj 1)] at w
   change A-A%2<=2*ord x (ext Q)
   unfold A
   clear * - w
   omega
  ·intro i1
   rw[d.atV];change A+2*B< -1->A+2*B-2<=Zk+U
   rw[←ja];exact (one i1).2.2
 have ht:=d.uCMF D rfl (fun x=>(sites x).1) cap (fun x=>(sites x).2) (K3x q q2) bN gl kd' vd qd' wn wc
 change Bound (xdc (planeMap (D.gj 2))) _ _ _ _ _ _ _ _ _ _ _ at ht
 rw[spatialDegree_algebraMap] at ht
 exact ht
end ProximityPrize.SubmissionBinaryLower.ubQ.uxW
