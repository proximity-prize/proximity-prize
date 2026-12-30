import ProximityPrize.SubmissionBinaryLower.FlatPivot70
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uxW
open ucP
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
attribute [local irreducible] LY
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
private theorem uyd (z:K[X]) (h:z≠0):ext (KT z)≠0:=AQs (nz _ h)
theorem SEE {D:Mt} (S:Ra D)
  (p0:S.P0≠0) (bn:D.gj 1≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E) (Tn:T≠0) (norm:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (Kw:∀ i,D.k i<=3)
  (gate:1000*((D.Mg:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<334947001+1053*(D.n3:ℤ)):
  R≠0/\ 4*Mb R=2097152+4*Mb T/\
  524288+4*(D.n3:ℤ)<=Mb R+Mb (udG p q r)+
   3*((D.n0+D.n1:ℕ):ℤ):=by
 let a:=KT (D.gj 2)
 let M:=KT LY
 let H:=(D.f1.map KT).eval (iV S)
 let k:=udG p q r
 let U:=M*T^4
 let w:=R^4+U
 let t:ℤ:=(D.Mg:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let ε:=max 0 (Mb (iV S)-wY)
 have aN:=nz _ D.ucc
 have mn:M≠0:=Mn
 have Md:=ue4.2.1
 have md:Ou M=KT (C (LY.coeff 1)):=by
  dsimp only[M]
  rw[ufU,ue4.1]
 have mDn:Ou M≠0:=md.symm ▸ nz _ (C_ne_zero.mpr Md)
 have mU:ord (0:K) (Ou M)=0:=by rw[md,AKm,rootMultiplicity_C,Nat.cast_zero]
 have HN:H≠0:=(u4a (0:K) aN mn Tn mDn mU norm).1
 have UN:U≠0:=mul_ne_zero mn (pow_ne_zero _ Tn)
 have form:H/a=M^3*w:=by
  unfold w U
  rw[norm]
  ring
 have wn:w≠0:=fun z=>div_ne_zero HN aN (by rw[form,z,mul_zero])
 have h:=H9U S HN
 change Mb H<=t+4194300+4*ε at h
 have hT:=Mr0 S p0 bn p q r qn p2 q2 r2 R T Tn norm Kw
 have hT3:=Mr1 S p0 bn p q r qn p2 q2 r2 R T Tn norm Kw
 change -Mb T+4*(D.n3:ℤ)<=Mb k+3*l at hT3
 have kN:k≠0:=ukF S p q r p2 q2 r2
 have IvJ:=u4z S kN p2 q2 r2
 change Mb k+ε+5<=2*((D.Mg:ℤ)+1-5242875) at IvJ
 have US:Mb k+ε+5<=2*t:=by unfold t;omega
 have A:=D.uh3 2
 have wf:=D.ARc
 change (D.gj 2).natDegree<=D.Mg+1-5242875 at A
 change 5242875<=D.Mg+1 at wf
 have Eca:((D.gj 2).natDegree:ℤ)<=t:=by unfold t;omega
 have dw:=congrArg Mb form
 rw[ufz HN aN,uc8 (pow_ne_zero _ mn) wn,udA mn] at dw
 dsimp only[a,M] at dw
 rw[AAJ,AAJ,udu] at dw
 have dU:Mb U=2097152+4*Mb T:=by
  unfold U
  rw[uc8 mn (pow_ne_zero _ Tn),udA Tn]
  dsimp only[M]
  rw[AAJ,udu]
  rfl
 have dominant (b:Mb U<=Mb w):False:=by
  have Ile:((D.gj 2).natDegree:ℤ)+8388608+4*Mb T<=Mb H:=by omega
  change 1000*t+1360*l<334947001+1053*(D.n3:ℤ) at gate
  have v0:0<=(D.n3:ℤ):=by positivity
  have l0:0<=l:=by unfold l;positivity
  clear * - hT3 US h Ile Eca gate v0 l0
  omega
 have Rn:R≠0:=by
  intro z
  apply dominant
  unfold w
  rw[z,zero_pow (by decide:(4:ℕ)≠0),zero_add]
 have oY:4*Mb R=2097152+4*Mb T:=by
  by_contra h
  have p:Mb (R^4)≠Mb U:=by
   rw[udA Rn,dU]
   exact h
  rcases lt_or_gt_of_ne p with left|right
  .have d:=(usV (pow_ne_zero _ Rn) UN left).2
   apply dominant
   change Mb U<=Mb (R^4+U)
   rw[d]
  .have d:=(usV UN (pow_ne_zero _ Rn) right).2
   apply dominant
   change Mb U<=Mb (R^4+U)
   rw[add_comm,d]
   exact right.le
 refine ⟨Rn,oY,?_⟩
 change 524288+4*(D.n3:ℤ)<=Mb R+Mb k+3*l
 omega
private theorem IAa (x:L) {p q r M k:FractionRing L[X]}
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
theorem Sik {D:Mt} {s:Ra D} {p q:K[X]} {R:E}
  (γ0:K) (gn0:γ0≠0)
  (lin:KT q*iV s+KT p=KT LY*KT (D.gj 2)*(KT (C γ0)*R)^2) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (x:L) (b:uem D x=1)
  (a:ord x (ext (KT (D.gj 2)))=1)
  (k:ord x (ext (udG p q r))= -2):
  0<=ord x (ext R):=by
 have mem:x∈ui8 D:=by
  by_contra h
  rw[uem,if_neg h] at b;omega
 obtain ⟨j,hj,hx⟩:=Finset.mem_map.mp mem
 have ix:x=jK (BinaryIRSProfile.domain j):=hx.symm
 have one:D.k j=1:=(Finset.mem_filter.mp hj).2
 have cc:udQ D x=0:=(upg D j x ix).trans (if_neg (by omega))
 have loc:ord x (ext (KT LY))=1:=ulo x ⟨j,ix⟩
 have mn:ext (KT LY)≠0:=uyd _ (fun h=>by
  have hd:=udu
  rw[h,natDegree_zero] at hd;omega)
 have kn:=(_root_.map_ne_zero ext).mpr (ukF s p q r p2 q2 r2)
 let z:=C (D.y j)
 let P:=ext (KT (p+q*z))
 let V:=ext (iV s+KT z)
 let Q:=ext (KT q)
 have q0:0<=ord x Q:=by unfold Q;rw[ucj];positivity
 have qn':=uyd _ qn
 have SP:Q*V=0\/1<=ord x (Q*V):=by
  by_cases zero:V=0
  .left;rw[zero,mul_zero]
  right
  rw[Tp x qn' zero]
  change 1<=ord x Q+ord x V
  by_contra! low
  obtain ⟨hp,hr⟩:=ICq s j one p q r p2 q2 r2 x ix zero
  change P=0\/1<=2*ord x P+ord x V at hp
  change _=0\/1<=2*ord x (ext (KT (r+q*z^2)))+ord x V at hr
  have h:=IAa x qn' mn kn (G3Q p q r z)
   1 (hp.imp_right (by intro w;change 1<=2*ord x P;omega))
   (hr.imp_right (by intro w;change 1<=ord x Q+ord x (ext (KT (r+q*z^2)));omega))
  clear * - h k cc loc
  omega
 have ph:P=0\/1<=ord x P:=by
  by_cases zero:p+q*z=0
  .left;unfold P;rw[zero,map_zero,map_zero]
  right
  have va:(D.gj 2).eval (BinaryIRSProfile.domain j)=0:=by
   rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective] at a
   exact (rootMultiplicity_pos D.ucc).mp (by omega)
  have vc:(D.f1.eval z).eval (BinaryIRSProfile.domain j)=0:=by
   have dv:(Polynomial.X-C (BinaryIRSProfile.domain j))^(2*D.k j-1)∣D.f1.eval z:=uqS j
   rw[one,show 2*(1:ℕ)-1=1 by decide,pow_one] at dv
   exact dvd_iff_isRoot.mp dv
  have Adi:(p+q*z).eval (BinaryIRSProfile.domain j)=0:=by
   have h:=congrArg (Polynomial.eval (BinaryIRSProfile.domain j))
    (urZ p q r z p2 q2 r2).1
   rw[eval_pow,derivative_mul] at h
   simpa [eval_add,eval_mul,va,vc] using h
  have h:=(rootMultiplicity_pos zero).mpr Adi
  unfold P
  rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
  omega
 let γ:=ext (KT (C γ0))
 have gn:γ≠0:=uyd _ (C_ne_zero.mpr gn0)
 have go:ord x γ=0:=uiZ x _
 have rn:=(_root_.map_ne_zero ext).mpr Rn
 have an:=uyd _ D.ucc
 have eq:Q*V+P=ext (KT LY)*ext (KT (D.gj 2))*(γ*ext R)^2:=by
  have K2:KT q*(iV s+KT z)+KT (p+q*z)=
     KT LY*KT (D.gj 2)*(KT (C γ0)*R)^2:=by
   rw[map_add,map_mul,mul_add,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero,lin]
  simpa only [Q,V,P,z,γ,map_add,map_mul,map_pow] using congrArg ext K2
 have w:=uhn x (eq.symm ▸ mul_ne_zero (mul_ne_zero mn an) (pow_ne_zero 2 (mul_ne_zero gn rn))) SP ph
 rw[eq,Tp x (mul_ne_zero mn an) (pow_ne_zero 2 (mul_ne_zero gn rn)),Tp x mn an,
  Vj x (mul_ne_zero gn rn),Tp x gn rn] at w
 clear * - w a go loc
 omega
theorem MyJ {D:Mt} (S:Ra D)
  (p0:S.P0≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (x:L)
  (DgN:oM D x=1)
  (one:uem D x=1)
  (R T:E) (norm:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (Kw:∀i,D.k i<=3)
  (al:2*max 0 (-ord x (ext (ukS S p q)))<=ord x (ext (KT (D.gj 2)))+2):
  1<=2*ord x (ext (udG p q r))+2*ord x (ext (ud5 S q r))+
   8+ord x (ext (KT (D.gj 2)))/\
   (ord x (ext (KT (D.gj 2)))=1 ->
    ord x (ext (udG p q r))+ord x (ext (ud5 S q r))= -4 ->
    ord x (ext (udG p q r))= -2):=by
 let v:=ext (iV S)
 let P:=ext (KT p)
 let Q:=ext (KT q)
 let B:=ext (KT r)
 let M:=ext (KT LY)
 let k:=ext (udG p q r)
 let J:=ext (ukS S p q)
 let U:=ext (ud5 S q r)
 have qN:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have mN:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have kN:k≠0:=(_root_.map_ne_zero ext).mpr (ukF S p q r p2 q2 r2)
 have uN:U≠0:=(_root_.map_ne_zero ext).mpr (ukT S p0 q r q2 r2)
 have Gcj:x∈uxJ D:=by
  by_contra h
  unfold oM at DgN
  rw[if_neg h] at DgN
  omega
 obtain ⟨i,_,ix'⟩:=Finset.mem_map.mp Gcj
 have me:ord x M=1:=ulo x ⟨i,ix'.symm⟩
 have line:M*J=Q*v+P:=by
  have h:KT LY*ukS S p q=KT q*iV S+KT p:=by
   unfold ukS
   rw[mul_comm (KT LY),div_mul_cancel₀ _ Mn]
  simpa only [M,J,Q,P,v,map_mul,map_add] using congrArg ext h
 have det:M^2*k=P^2+Q*B:=by
  have h:(KT LY)^2*udG p q r=(KT p)^2+KT q*KT r:=by
   unfold udG
   rw[mul_comm ((KT LY)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,k,P,Q,B,map_mul,map_pow,map_add] using congrArg ext h
 have quot:M^2*U=B+Q*v^2:=by
  have h:(KT LY)^2*ud5 S q r=KT r+KT q*(iV S)^2:=by
   unfold ud5
   rw[mul_comm ((KT LY)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,U,B,Q,v,map_mul,map_pow,map_add] using congrArg ext h
 have P0:0<=ord x P:=by dsimp only[P];rw[ucj];positivity
 have Q0:0<=ord x Q:=by dsimp only[Q];rw[ucj];positivity
 have B0:0<=ord x B:=by dsimp only[B];rw[ucj];positivity
 have Pv:0<=ord x (P^2*v):=umt S 2 0 p p2 x
 have Qv:0<=ord x (Q^2*v):=umt S 2 1 q q2 x
 have Bv:0<=ord x (B^2*v):=umt S 1 0 r r2 x
 have Dnz:max 0 (-ord x v)-2<=ord x k:=by
  have h:=GBE (p:=P) (q:=Q) (r:=B) (M:=M) (v:=v) (k:=k)
   x qN mN kN det P0 Q0 B0 Pv Qv Bv
  rw[me] at h
  omega
 let m:=max 0 (-ord x v)
 let a:=ord x (ext (KT (D.gj 2)))
 have an:0<=a:=by unfold a;rw[ucj];positivity
 change 2*max 0 (-ord x J)<=a+2 at al
 change 1<=2*ord x k+2*ord x U+8+a/\ (a=1->ord x k+ord x U= -4->ord x k= -2)
 have ma:0<=m:=le_max_left _ _
 have mq:m<=2*ord x Q:=by
  by_cases z:v=0
  .unfold m
   rw[z,uli]
   omega
  rw[Tp x (pow_ne_zero _ qN) z,Vj x qN] at Qv
  unfold m
  omega
 have uq:Q*v^2=0\/max (-2*m) (min 0 (1+ord x J)-m)<=ord x (Q*v^2):=by
  by_cases z:v=0
  .left;rw[z,zero_pow (by decide:2≠0),mul_zero]
  have t:Q*v=M*J+P:=by rw[line,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have qv:=mul_ne_zero qN z
  have lj:M*J=0\/1+ord x J<=ord x (M*J):=by
   by_cases b:J=0
   .left;rw[b,mul_zero]
   right;rw[Tp x mN b,me]
  have b:=uhn x (show M*J+P≠0 by rw[<-t];exact qv) lj (.inr P0)
  rw[<-t,Tp x qN z] at b
  right
  rw[Tp x qN (pow_ne_zero _ z),Vj x z]
  clear * - b Q0
  unfold m
  omega
 have u:=uhn x (show B+Q*v^2≠0 by rw[<-quot];exact mul_ne_zero (pow_ne_zero _ mN) uN)
  (.inr B0) uq
 rw[<-quot,Tp x (pow_ne_zero _ mN) uN,Vj x mN,me] at u
 change m-2<=ord x k at Dnz
 by_cases c:a=0\/0<m
 .have pos:0<m->ext (iV S+KT (C 0))≠0/\
    ord x (ext (iV S+KT (C 0)))=1-oM D x-m:=by
   intro hm
   rw[map_zero,map_zero,add_zero,DgN]
   change v≠0/\ord x v=_
   unfold m at hm ⊢
   constructor
   .intro z;rw[z,uli] at hm;omega
   omega
  have d:=IEe S p q r qn p2 q2 r2 R T norm x 0 1 m me ma mq pos one c
  have vn:0<=udQ D x:=by unfold udQ;split<;>omega
  change m+1<=ord x k-4*udQ D x+2*oM D x at d
  clear * - al an ma DgN u d vn
  omega
 clear * - ma c u an Dnz
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.uxW
