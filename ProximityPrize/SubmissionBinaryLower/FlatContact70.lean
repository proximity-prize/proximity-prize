import ProximityPrize.SubmissionBinaryLower.FlatPivot70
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
set_option maxHeartbeats 650000
open uACv
private theorem uyd (z:K[X]) (h:z≠0):ext (planeMap z)≠0:=kdV (nz _ h)
theorem K84 {D:ubN} (S:ubh D)
  (p0:S.P0≠0) (bn:D.gj 1≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E) (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (cap: ∀ i,D.k i<=3)
  (gate:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<332187001+1053*(D.n3:ℤ)):
  R≠0/\4*xdc R=2097152+4*xdc T/\
  524288+4*(D.n3:ℤ)<=xdc R+xdc (udG p q r)+
   3*((D.n0+D.n1:ℕ):ℤ)/\
  (R/T)^4+planeMap Ndom≠0/\
  xdc ((R/T)^4+planeMap Ndom)<=
   ((D.W_F:ℤ)-5242874)+4*max 0 (xdc (planeValue S)-wY)-((D.gj 2).natDegree:ℤ)-2097156-4*xdc T:=by
 let a:=planeMap (D.gj 2)
 let M:=planeMap Ndom
 let H:=(D.f1.map planeMap).eval (planeValue S)
 let k:=udG p q r
 let U:=M*T^4
 let w:=R^4+U
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let ε:=max 0 (xdc (planeValue S)-wY)
 have aN:=nz _ D.ucc
 have mn:M≠0:=Mn
 have Md:=ue4.2.1
 have md:xmE M=planeMap (C (Ndom.coeff 1)):=by
  dsimp only[M]
  rw[ufU,ue4.1]
 have mDn:xmE M≠0:=md.symm ▸ nz _ (C_ne_zero.mpr Md)
 have mU:ord (0:K) (xmE M)=0:=by rw[md,ord_algebraMap,rootMultiplicity_C,Nat.cast_zero]
 have HN:H≠0:=(u4a (0:K) aN mn Tn mDn mU norm).1
 have UN:U≠0:=mul_ne_zero mn (pow_ne_zero _ Tn)
 have form:H/a=M^3*w:=by
  unfold w U
  rw[norm]
  ring
 have wn:w≠0:=fun z=> div_ne_zero HN aN (by rw[form,z,mul_zero])
 have h:=kqv S HN
 change xdc H<=t+4194300+4*ε at h
 have hT:=K9j S p0 bn p q r qn p2 q2 r2 R T Tn norm cap
 have a8:=K9l S p0 bn p q r qn p2 q2 r2 R T Tn norm cap
 change -xdc T+4*(D.n3:ℤ)<=xdc k+3*l at a8
 have kN:k≠0:=ukF S p q r p2 q2 r2
 have kcap':=u4z S kN p2 q2 r2
 change xdc k+ε+5<=2*((D.W_F:ℤ)+1-5242875) at kcap'
 have kcap:xdc k+ε+5<=2*t:=by unfold t;omega
 have A:=D.uh3 2
 have wf:=D.hWF_lo
 change (D.gj 2).natDegree<=D.W_F+1-5242875 at A
 change 5242875<=D.W_F+1 at wf
 have acap:((D.gj 2).natDegree:ℤ)<=t:=by unfold t;omega
 have dw:=congrArg xdc form
 rw[ufz HN aN,uc8 (pow_ne_zero _ mn) wn,udA mn] at dw
 dsimp only[a,M] at dw
 rw[spatialDegree_algebraMap,spatialDegree_algebraMap,udu] at dw
 have dU:xdc U=2097152+4*xdc T:=by
  unfold U
  rw[uc8 mn (pow_ne_zero _ Tn),udA Tn]
  dsimp only[M]
  rw[spatialDegree_algebraMap,udu]
  rfl
 have dominant (b:xdc U<=xdc w):False:=by
  have a7:((D.gj 2).natDegree:ℤ)+8388608+4*xdc T<=xdc H:=by omega
  change 1000*t+1360*l<332187001+1053*(D.n3:ℤ) at gate
  have v0:0<=(D.n3:ℤ):=by positivity
  have l0:0<=l:=by unfold l;positivity
  clear * - a8 kcap h a7 acap gate v0 l0
  omega
 have Rn:R≠0:=by
  intro z
  apply dominant
  unfold w
  rw[z,zero_pow (by decide:(4:ℕ)≠0),zero_add]
 have same:4*xdc R=2097152+4*xdc T:=by
  by_contra h
  have p:xdc (R^4)≠xdc U:=by
   rw[udA Rn,dU]
   exact h
  rcases lt_or_gt_of_ne p with left|right
  ·have d:=(usV (pow_ne_zero _ Rn) UN left).2
   apply dominant
   change xdc U<=xdc (R^4+U)
   rw[d]
  ·have d:=(usV UN (pow_ne_zero _ Rn) right).2
   apply dominant
   change xdc U<=xdc (R^4+U)
   rw[add_comm,d]
   exact right.le
 have dif:(R/T)^4+planeMap Ndom=w/T^4:=by
  unfold w U M
  rw[div_pow,add_div,mul_div_cancel_right₀ _ (pow_ne_zero _ Tn)]
 rw[dif,ufz wn (pow_ne_zero _ Tn),udA Tn]
 refine ⟨Rn,same,?_,div_ne_zero wn (pow_ne_zero _ Tn),?_⟩
 swap
 ·unfold t ε at h
  clear * - dw h
  norm_num at dw ⊢
  omega
 change 524288+4*(D.n3:ℤ)<=xdc R+xdc k+3*l
 omega
private theorem uAS8 (x:L) {p q r M k:FractionRing L[X]}
  (qn:q≠0) (Mn:M≠0) (kn:k≠0)
  (det:M^2*k=p^2+q*r) (s:ℤ)
  (pB:p=0\/s<=2*ord x p) (rB:r=0\/s<=ord x q+ord x r):
  s-2*ord x M<=ord x k:=by
 have pb:p^2=0\/s<=ord x (p^2):=by
  by_cases z:p=0
  ·exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0)])
  rw[ord_pow x z]
  exact Or.inr (by simpa only [Nat.cast_ofNat] using pB.resolve_left z)
 have qb:q*r=0\/s<=ord x (q*r):=by
  by_cases z:r=0
  ·exact Or.inl (by rw[z,mul_zero])
  rw[ord_mul x qn z]
  exact Or.inr (rB.resolve_left z)
 have m:=uhn x (det ▸ mul_ne_zero (pow_ne_zero _ Mn) kn) pb qb
 rw[min_self,←det,ord_mul x (pow_ne_zero _ Mn) kn,ord_pow x Mn] at m
 omega
theorem K85 {D:ubN} {s:ubh D} {p q:K[X]} {R:E}
  (γ0:K) (a8:γ0≠0)
  (lin:planeMap q*planeValue s+planeMap p=planeMap Ndom*planeMap (D.gj 2)*(planeMap (C γ0)*R)^2) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (x:L) (b:uem D x=1)
  (a:ord x (ext (planeMap (D.gj 2)))=1)
  (k:ord x (ext (udG p q r))= -2):
  0<=ord x (ext R):=by
 have mem:x∈ui8 D:=by
  by_contra h
  rw[uem,if_neg h] at b;omega
 obtain ⟨j,hj,hx⟩:=Finset.mem_map.mp mem
 have ix:x=jK (BinaryIRSProfile.domain j):=hx.symm
 have one:D.k j=1:=(Finset.mem_filter.mp hj).2
 have cc:udQ D x=0:=(upg D j x ix).trans (if_neg (by omega))
 have loc:ord x (ext (planeMap Ndom))=1:=ulo x ⟨j,ix⟩
 have mn:ext (planeMap Ndom)≠0:=uyd _ (fun h=> by
  have hd:=udu
  rw[h,natDegree_zero] at hd;omega)
 have kn:=(_root_.map_ne_zero ext).mpr (ukF s p q r p2 q2 r2)
 let z:=C (D.y j)
 let P:=ext (planeMap (p+q*z))
 let V:=ext (planeValue s+planeMap z)
 let Q:=ext (planeMap q)
 have q0:0<=ord x Q:=by unfold Q;rw[ucj];positivity
 have qn':=uyd _ qn
 have fit:Q*V=0\/1<=ord x (Q*V):=by
  by_cases zero:V=0
  ·left;rw[zero,mul_zero]
  right
  rw[ord_mul x qn' zero]
  change 1<=ord x Q+ord x V
  by_contra! low
  obtain ⟨hp,hr⟩:=kTL s j one p q r p2 q2 r2 x ix zero
  change P=0\/1<=2*ord x P+ord x V at hp
  change _=0\/1<=2*ord x (ext (planeMap (r+q*z^2)))+ord x V at hr
  have h:=uAS8 x qn' mn kn (kTJ p q r z)
   1 (hp.imp_right (by intro w;change 1<=2*ord x P;omega))
   (hr.imp_right (by intro w;change 1<=ord x Q+ord x (ext (planeMap (r+q*z^2)));omega))
  clear * - h k cc loc
  omega
 have ph:P=0\/1<=ord x P:=by
  by_cases zero:p+q*z=0
  ·left;unfold P;rw[zero,map_zero,map_zero]
  right
  have va:(D.gj 2).eval (BinaryIRSProfile.domain j)=0:=by
   rw[ix,ucj,←eq_rootMultiplicity_map (jK).injective] at a
   exact (rootMultiplicity_pos D.ucc).mp (by omega)
  have vc:(D.f1.eval z).eval (BinaryIRSProfile.domain j)=0:=by
   have dv:(Polynomial.X-C (BinaryIRSProfile.domain j))^(2*D.k j-1)∣D.f1.eval z:=uqS j
   rw[one,show 2*(1:ℕ)-1=1 by decide,pow_one] at dv
   exact dvd_iff_isRoot.mp dv
  have vanish:(p+q*z).eval (BinaryIRSProfile.domain j)=0:=by
   have h:=congrArg (Polynomial.eval (BinaryIRSProfile.domain j))
    (urZ p q r z p2 q2 r2).1
   rw[eval_pow,derivative_mul] at h
   simpa [eval_add,eval_mul,va,vc] using h
  have h:=(rootMultiplicity_pos zero).mpr vanish
  unfold P
  rw[ix,ucj,←eq_rootMultiplicity_map (jK).injective]
  omega
 let γ:=ext (planeMap (C γ0))
 have gn:γ≠0:=uyd _ (C_ne_zero.mpr a8)
 have go:ord x γ=0:=uiZ x _
 have rn:=(_root_.map_ne_zero ext).mpr Rn
 have an:=uyd _ D.ucc
 have eq:Q*V+P=ext (planeMap Ndom)*ext (planeMap (D.gj 2))*(γ*ext R)^2:=by
  have a7:planeMap q*(planeValue s+planeMap z)+planeMap (p+q*z)=
     planeMap Ndom*planeMap (D.gj 2)*(planeMap (C γ0)*R)^2:=by
   rw[map_add,map_mul,mul_add,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero,lin]
  simpa only [Q,V,P,z,γ,map_add,map_mul,map_pow] using congrArg ext a7
 have w:=uhn x (eq.symm ▸ mul_ne_zero (mul_ne_zero mn an) (pow_ne_zero 2 (mul_ne_zero gn rn))) fit ph
 rw[eq,ord_mul x (mul_ne_zero mn an) (pow_ne_zero 2 (mul_ne_zero gn rn)),ord_mul x mn an,
  ord_pow x (mul_ne_zero gn rn),ord_mul x gn rn] at w
 clear * - w a go loc
 omega
theorem K83 {D:ubN} (S:ubh D)
  (p0:S.P0≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (x:L)
  (a7:ucY D x=1)
  (one:uem D x=1)
  (R T:E) (norm:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (cap:∀i,D.k i<=3)
  (al:2*max 0 (-ord x (ext (ukS S p q)))<=ord x (ext (planeMap (D.gj 2)))+2) :
  1<=2*ord x (ext (udG p q r))+2*ord x (ext (ud5 S q r))+
   8+ord x (ext (planeMap (D.gj 2)))/\
   (ord x (ext (planeMap (D.gj 2)))=1 →
    ord x (ext (udG p q r))+ord x (ext (ud5 S q r))= -4 →
    ord x (ext (udG p q r))= -2)/\
   (ord x (ext (ukS S p q))< -1 →
    ord x (ext (ukS S p q))-2<=ord x (ext (udG p q r))+ord x (ext (ud5 S q r))):=by
 let v:=ext (planeValue S)
 let P:=ext (planeMap p)
 let Q:=ext (planeMap q)
 let B:=ext (planeMap r)
 let M:=ext (planeMap Ndom)
 let k:=ext (udG p q r)
 let J:=ext (ukS S p q)
 let U:=ext (ud5 S q r)
 have qN:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have mN:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have kN:k≠0:=(_root_.map_ne_zero ext).mpr (ukF S p q r p2 q2 r2)
 have uN:U≠0:=(_root_.map_ne_zero ext).mpr (ukT S p0 q r q2 r2)
 have a8:x∈uxJ D:=by
  by_contra h
  unfold ucY at a7
  rw[if_neg h] at a7
  omega
 obtain ⟨i,_,ix'⟩:=Finset.mem_map.mp a8
 have me:ord x M=1:=ulo x ⟨i,ix'.symm⟩
 have line:M*J=Q*v+P:=by
  have h:planeMap Ndom*ukS S p q=planeMap q*planeValue S+planeMap p:=by
   unfold ukS
   rw[mul_comm (planeMap Ndom),div_mul_cancel₀ _ Mn]
  simpa only [M,J,Q,P,v,map_mul,map_add] using congrArg ext h
 have det:M^2*k=P^2+Q*B:=by
  have h:(planeMap Ndom)^2*udG p q r=(planeMap p)^2+planeMap q*planeMap r:=by
   unfold udG
   rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,k,P,Q,B,map_mul,map_pow,map_add] using congrArg ext h
 have quot:M^2*U=B+Q*v^2:=by
  have h:(planeMap Ndom)^2*ud5 S q r=planeMap r+planeMap q*(planeValue S)^2:=by
   unfold ud5
   rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,U,B,Q,v,map_mul,map_pow,map_add] using congrArg ext h
 have P0:0<=ord x P:=by dsimp only[P];rw[ucj];positivity
 have Q0:0<=ord x Q:=by dsimp only[Q];rw[ucj];positivity
 have B0:0<=ord x B:=by dsimp only[B];rw[ucj];positivity
 have Pv:0<=ord x (P^2*v):=umt S 2 0 p p2 x
 have Qv:0<=ord x (Q^2*v):=umt S 2 1 q q2 x
 have Bv:0<=ord x (B^2*v):=umt S 1 0 r r2 x
 have kBound:max 0 (-ord x v)-2<=ord x k:=by
  have h:=kSO (p:=P) (q:=Q) (r:=B) (M:=M) (v:=v) (k:=k)
   x qN mN kN det P0 Q0 B0 Pv Qv Bv
  rw[me] at h
  omega
 let m:=max 0 (-ord x v)
 let a:=ord x (ext (planeMap (D.gj 2)))
 have an:0<=a:=by unfold a;rw[ucj];positivity
 change 2*max 0 (-ord x J)<=a+2 at al
 change 1<=2*ord x k+2*ord x U+8+a/\(a=1->ord x k+ord x U= -4->ord x k= -2)/\(ord x J< -1->ord x J-2<=ord x k+ord x U)
 have ma:0<=m:=le_max_left _ _
 have mq:m<=2*ord x Q:=by
  by_cases z:v=0
  ·unfold m
   rw[z,uli]
   omega
  rw[ord_mul x (pow_ne_zero _ qN) z,ord_pow x qN] at Qv
  unfold m
  omega
 have uq:Q*v^2=0\/max (-2*m) (min 0 (1+ord x J)-m)<=ord x (Q*v^2):=by
  by_cases z:v=0
  ·left;rw[z,zero_pow (by decide:2≠0),mul_zero]
  have t:Q*v=M*J+P:=by rw[line,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have qv:=mul_ne_zero qN z
  have lj:M*J=0\/1+ord x J<=ord x (M*J):=by
   by_cases b:J=0
   ·left;rw[b,mul_zero]
   right;rw[ord_mul x mN b,me]
  have b:=uhn x (show M*J+P≠0 by rw[←t];exact qv) lj (.inr P0)
  rw[←t,ord_mul x qN z] at b
  right
  rw[ord_mul x qN (pow_ne_zero _ z),ord_pow x z]
  clear * - b Q0
  unfold m
  omega
 have u:=uhn x (show B+Q*v^2≠0 by rw[←quot];exact mul_ne_zero (pow_ne_zero _ mN) uN)
  (.inr B0) uq
 rw[←quot,ord_mul x (pow_ne_zero _ mN) uN,ord_pow x mN,me] at u
 change m-2<=ord x k at kBound
 by_cases c:a=0\/0<m
 ·have pos:0<m->ext (planeValue S+planeMap (C 0))≠0/\
    ord x (ext (planeValue S+planeMap (C 0)))=1-ucY D x-m:=by
   intro hm
   rw[map_zero,map_zero,add_zero,a7]
   change v≠0/\ord x v=_
   unfold m at hm ⊢
   constructor
   ·intro z;rw[z,uli] at hm;omega
   omega
  have d:=kMY S p q r qn p2 q2 r2 R T norm x 0 1 m me ma mq pos one c
  have vn:0<=udQ D x:=by unfold udQ;split<;>omega
  change m+1<=ord x k-4*udQ D x+2*ucY D x at d
  clear * - al an ma a7 u d vn
  omega
 clear * - ma c u an kBound
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.uxW
