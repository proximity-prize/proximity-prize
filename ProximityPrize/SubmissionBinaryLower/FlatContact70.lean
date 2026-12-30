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
private lemma uyd (z:K[X])(h:z≠0) : ext (planeMap z)≠0:=en70 (nz _ h)
lemma uCEF {D:ubN}(S:ubh D)(p0:S.P0≠0)(bn:D.gj 1≠0)(p q r:K[X])(qn:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(g:q^2=(D.gj 2*D.gj 1).derivative)(j:r^2=(D.gj 1*D.gj 0).derivative)(R T:E)(c:T≠0)(norm:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(cap: ∀ i,D.k i<=3)(x:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<334947001+1053*(D.n3:ℤ)):
  R≠0 /\ 4*spatialDegree R=2097152+4*spatialDegree T /\
  524288+4*(D.n3:ℤ)<= spatialDegree R+spatialDegree (udG p q r)+
   3*((D.n0+D.n1:ℕ):ℤ):=by
 let a:=planeMap (D.gj 2);let M:=planeMap Ndom;let H:=(D.f1.map planeMap).eval (planeValue S);let k:=udG p q r;let U:=M*T^4;let w:=R^4+U;let t:ℤ:=(D.W_F:ℤ)-5242874;let l:ℤ:=(D.n0+D.n1:ℕ);let ε:=max 0 (spatialDegree (planeValue S)-wY);have o:=nz _ D.ucc;have e:M≠0:=Mn;have Md:=ue4.2.1
 have md:rationalDerivative M=planeMap (C (Ndom.coeff 1)):=by
  dsimp only[M];rw[ufU,ue4.1]
 have ae:rationalDerivative M≠0:=md.symm ▸ nz _ (C_ne_zero.mpr Md);have mU:ord (0:K) (rationalDerivative M)=0:=by rw[md,ord_algebraMap,rootMultiplicity_C,Nat.cast_zero]
 have n:H≠0:=(u4a (0:K) o e c ae mU norm).1;have UN:U≠0:=mul_ne_zero e (pow_ne_zero _ c)
 have v:H/a=M^3*w:=by
  unfold w U;rw[norm];ring
 have wn:w≠0:=fun z=> div_ne_zero n o (by rw[v,z,mul_zero])
 have h:=uA9p S n;change spatialDegree H<= t+4194300+4*ε at h;have hT:=uA9Z S p0 bn p q r qn p2 g j R T c norm cap;have y:=uA9a S p0 bn p q r qn p2 g j R T c norm cap;change -spatialDegree T+4*(D.n3:ℤ)<= spatialDegree k+3*l at y;have kN:k≠0:=ukF S p q r p2 g j;have ab:=u4z S kN p2 g j;change spatialDegree k+ε+5<=2*((D.W_F:ℤ)+1-5242875) at ab;have kcap:spatialDegree k+ε+5<=2*t:=by unfold t;omega
 have A:=D.uh3 2;have wf:=D.hWF_lo;change (D.gj 2).natDegree<= D.W_F+1-5242875 at A;change 5242875<= D.W_F+1 at wf;have ac:((D.gj 2).natDegree:ℤ)<= t:=by unfold t;omega
 have s:=congrArg spatialDegree v;rw[ufz n o,uc8 (pow_ne_zero _ e) wn,udA e] at s;dsimp only[a,M] at s;rw[spatialDegree_algebraMap,spatialDegree_algebraMap,udu] at s
 have dU:spatialDegree U=2097152+4*spatialDegree T:=by
  unfold U;rw[uc8 e (pow_ne_zero _ c),udA c];dsimp only[M];rw[spatialDegree_algebraMap,udu]
  rfl
 have m (b:spatialDegree U<= spatialDegree w):False:=by
  have aa:((D.gj 2).natDegree:ℤ)+8388608+4*spatialDegree T<= spatialDegree H:=by omega
  change 1000*t+1360*l<334947001+1053*(D.n3:ℤ) at x;have v0:0<=(D.n3:ℤ):=by positivity
  have l0:0<= l:=by unfold l;positivity
  clear*-y kcap h aa ac x v0 l0;omega
 have f:R≠0:=by
  intro z;apply m;unfold w;rw[z,zero_pow (by decide:(4:ℕ)≠0),zero_add]
 have ad:4*spatialDegree R=2097152+4*spatialDegree T:=by
  by_contra h
  have p:spatialDegree (R^4)≠spatialDegree U:=by
   rw[udA f,dU];exact h
  rcases lt_or_gt_of_ne p with left|right
  .have d:=(usV (pow_ne_zero _ f) UN left).2
   apply m;change spatialDegree U<= spatialDegree (R^4+U);rw[d]
  .have d:=(usV UN (pow_ne_zero _ f) right).2
   apply m;change spatialDegree U<= spatialDegree (R^4+U);rw[add_comm,d];exact right.le
 refine ⟨f,ad,?_⟩;change 524288+4*(D.n3:ℤ)<= spatialDegree R+spatialDegree k+3*l;omega
private lemma uAS8 (x:L) {p q r M k:FractionRing L[X]}(g:q≠0)(a:M≠0)(c:k≠0)(b:M^2*k=p^2+q*r)(s:ℤ)(d:p=0\/s<=2*ord x p)(rB:r=0\/s<= ord x q+ord x r):
  s-2*ord x M<= ord x k:=by
 have e:p^2=0\/s<= ord x (p^2):=by
  by_cases z:p=0
  .exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0)])
  rw[ord_pow x z];exact Or.inr (by simpa only [Nat.cast_ofNat] using d.resolve_left z)
 have f:q*r=0\/s<= ord x (q*r):=by
  by_cases z:r=0
  .exact Or.inl (by rw[z,mul_zero])
  rw[ord_mul x g z];exact Or.inr (rB.resolve_left z)
 have m:=uhn x (b ▸ mul_ne_zero (pow_ne_zero _ a) c) e f;rw[min_self,<-b,ord_mul x (pow_ne_zero _ a) c,ord_pow x a] at m;omega
lemma uDG4 {D:ubN} {s:ubh D} {p q:K[X]} {R:E}(γ0:K)(v:γ0≠0)(aa:planeMap q*planeValue s+planeMap p=planeMap Ndom*planeMap (D.gj 2)*(planeMap (C γ0)*R)^2)(qn:q≠0)(r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)(e:q^2=(D.gj 2*D.gj 1).derivative)(f:r^2=(D.gj 1*D.gj 0).derivative)(Rn:R≠0)(x:L)(b:uem D x=1)(a:ord x (ext (planeMap (D.gj 2)))=1)(k:ord x (ext (udG p q r))= -2):
  0<=ord x (ext R):=by
 have ab:x∈ui8 D:=by
  by_contra h
  rw[uem,if_neg h] at b;omega
 obtain ⟨j,hj,hx⟩:=Finset.mem_map.mp ab;have ix:x=jK (BinaryIRSProfile.domain j):=hx.symm;have i:D.k j=1:=(Finset.mem_filter.mp hj).2;have cc:udQ D x=0:=(upg D j x ix).trans (if_neg (by omega))
 have g:ord x (ext (planeMap Ndom))=1:=ulo x ⟨j,ix⟩
 have c:ext (planeMap Ndom)≠0:=uyd _ (fun h=> by
  have hd:=udu;rw[h,natDegree_zero] at hd;omega)
 have kn:=(_root_.map_ne_zero ext).mpr (ukF s p q r p2 e f);let z:=C (D.y j);let P:=ext (planeMap (p+q*z));let V:=ext (planeValue s+planeMap z);let Q:=ext (planeMap q);have q0:0<=ord x Q:=by unfold Q;rw[ucj];positivity
 have l:=uyd _ qn
 have t:Q*V=0\/1<= ord x (Q*V):=by
  by_cases zero:V=0
  .left;rw[zero,mul_zero]
  right
  rw[ord_mul x l zero];change 1<=ord x Q+ord x V
  by_contra! low
  obtain ⟨hp,hr⟩:=uAVf s j i p q r p2 e f x ix zero;change P=0\/1<=2*ord x P+ord x V at hp;change _=0\/1<=2*ord x (ext (planeMap (r+q*z^2)))+ord x V at hr
  have h:=uAS8 x l c kn (uAGq p q r z)
   1 (hp.imp_right (by intro w;change 1<=2*ord x P;omega))
   (hr.imp_right (by intro w;change 1<= ord x Q+ord x (ext (planeMap (r+q*z^2)));omega))
  clear*-h k cc g;omega
 have ph:P=0\/1<= ord x P:=by
  by_cases zero:p+q*z=0
  .left;unfold P;rw[zero,map_zero,map_zero]
  right
  have va:(D.gj 2).eval (BinaryIRSProfile.domain j)=0:=by
   rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective] at a;exact (rootMultiplicity_pos D.ucc).mp (by omega)
  have vc:(D.f1.eval z).eval (BinaryIRSProfile.domain j)=0:=by
   have m:(Polynomial.X-C (BinaryIRSProfile.domain j))^(2*D.k j-1)∣D.f1.eval z:=uqS j;rw[i,show 2*(1:ℕ)-1=1 by decide,pow_one] at m
   exact dvd_iff_isRoot.mp m
  have n:(p+q*z).eval (BinaryIRSProfile.domain j)=0:=by
   have h:=congrArg (Polynomial.eval (BinaryIRSProfile.domain j))
    (urZ p q r z p2 e f).1
   rw[eval_pow,derivative_mul] at h;simpa [eval_add,eval_mul,va,vc] using h
  have h:=(rootMultiplicity_pos zero).mpr n;unfold P;rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective];omega
 let γ:=ext (planeMap (C γ0));have gn:γ≠0:=uyd _ (C_ne_zero.mpr v);have go:ord x γ=0:=uiZ x _;have d:=(_root_.map_ne_zero ext).mpr Rn;have an:=uyd _ D.ucc
 have eq:Q*V+P=ext (planeMap Ndom)*ext (planeMap (D.gj 2))*(γ*ext R)^2:=by
  have o:planeMap q*(planeValue s+planeMap z)+planeMap (p+q*z)=
     planeMap Ndom*planeMap (D.gj 2)*(planeMap (C γ0)*R)^2:=by
   rw[map_add,map_mul,mul_add,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero,aa]
  simpa only [Q,V,P,z,γ,map_add,map_mul,map_pow] using congrArg ext o
 have w:=uhn x (eq.symm ▸ mul_ne_zero (mul_ne_zero c an) (pow_ne_zero 2 (mul_ne_zero gn d))) t ph
 rw[eq,ord_mul x (mul_ne_zero c an) (pow_ne_zero 2 (mul_ne_zero gn d)),ord_mul x c an,
  ord_pow x (mul_ne_zero gn d),ord_mul x gn d] at w
 clear*-w a go g;omega
lemma uAvF {D:ubN}(S:ubh D)(p0:S.P0≠0)(p q r:K[X])(qn:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(j:q^2=(D.gj 2*D.gj 1).derivative)(l:r^2=(D.gj 1*D.gj 0).derivative)(x:L)(g:ucY D x=1)(ad:uem D x=1)(R T:E)(norm:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(cap:∀i,D.k i<=3)(al:2*max 0 (-ord x (ext (ukS S p q)))<=ord x (ext (planeMap (D.gj 2)))+2) :
  1<=2*ord x (ext (udG p q r))+2*ord x (ext (ud5 S q r))+
   8+ord x (ext (planeMap (D.gj 2))) /\
   (ord x (ext (planeMap (D.gj 2)))=1 ->
    ord x (ext (udG p q r))+ord x (ext (ud5 S q r))= -4 ->
    ord x (ext (udG p q r))= -2):=by
 let v:=ext (planeValue S);let P:=ext (planeMap p);let Q:=ext (planeMap q);let B:=ext (planeMap r);let M:=ext (planeMap Ndom);let k:=ext (udG p q r);let J:=ext (ukS S p q);let U:=ext (ud5 S q r);have e:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn);have f:M≠0:=(_root_.map_ne_zero ext).mpr Mn;have kN:k≠0:=(_root_.map_ne_zero ext).mpr (ukF S p q r p2 j l);have uN:U≠0:=(_root_.map_ne_zero ext).mpr (ukT S p0 q r j l)
 have aa:x∈uxJ D:=by
  by_contra h
  unfold ucY at g;rw[if_neg h] at g;omega
 obtain ⟨i,_,ix'⟩:=Finset.mem_map.mp aa;have me:ord x M=1:=ulo x ⟨i,ix'.symm⟩
 have ab:M*J=Q*v+P:=by
  have h:planeMap Ndom*ukS S p q=planeMap q*planeValue S+planeMap p:=by
   unfold ukS;rw[mul_comm (planeMap Ndom),div_mul_cancel₀ _ Mn]
  simpa only [M,J,Q,P,v,map_mul,map_add] using congrArg ext h
 have ac:M^2*k=P^2+Q*B:=by
  have h:(planeMap Ndom)^2*udG p q r=(planeMap p)^2+planeMap q*planeMap r:=by
   unfold udG;rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,k,P,Q,B,map_mul,map_pow,map_add] using congrArg ext h
 have o:M^2*U=B+Q*v^2:=by
  have h:(planeMap Ndom)^2*ud5 S q r=planeMap r+planeMap q*(planeValue S)^2:=by
   unfold ud5;rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,U,B,Q,v,map_mul,map_pow,map_add] using congrArg ext h
 have P0:0<= ord x P:=by dsimp only[P];rw[ucj];positivity
 have w:0<= ord x Q:=by dsimp only[Q];rw[ucj];positivity
 have s:0<= ord x B:=by dsimp only[B];rw[ucj];positivity
 have Pv:0<= ord x (P^2*v):=umt S 2 0 p p2 x;have y:0<= ord x (Q^2*v):=umt S 2 1 q j x;have Bv:0<= ord x (B^2*v):=umt S 1 0 r l x
 have n:max 0 (-ord x v)-2<= ord x k:=by
  have h:=uAFf (p:=P) (q:=Q) (r:=B) (M:=M) (v:=v) (k:=k)
   x e f kN ac P0 w s Pv y Bv
  rw[me] at h;omega
 let m:=max 0 (-ord x v);let a:=ord x (ext (planeMap (D.gj 2)));have an:0<=a:=by unfold a;rw[ucj];positivity
 change 2*max 0 (-ord x J)<=a+2 at al;change 1<=2*ord x k+2*ord x U+8+a /\ (a=1-> ord x k+ord x U= -4-> ord x k= -2);have ma:0<=m:=le_max_left _ _
 have mq:m<=2*ord x Q:=by
  by_cases z:v=0
  .unfold m
   rw[z,uli];omega
  rw[ord_mul x (pow_ne_zero _ e) z,ord_pow x e] at y;unfold m;omega
 have uq:Q*v^2=0\/max (-2*m) (min 0 (1+ord x J)-m)<=ord x (Q*v^2):=by
  by_cases z:v=0
  .left;rw[z,zero_pow (by decide:2≠0),mul_zero]
  have t:Q*v=M*J+P:=by rw[ab,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have qv:=mul_ne_zero e z
  have lj:M*J=0\/1+ord x J<=ord x (M*J):=by
   by_cases b:J=0
   .left;rw[b,mul_zero]
   right;rw[ord_mul x f b,me]
  have b:=uhn x (show M*J+P≠0 by rw[<-t];exact qv) lj (.inr P0)
  rw[<-t,ord_mul x e z] at b
  right
  rw[ord_mul x e (pow_ne_zero _ z),ord_pow x z];clear*-b w;unfold m;omega
 have u:=uhn x (show B+Q*v^2≠0 by rw[<-o];exact mul_ne_zero (pow_ne_zero _ f) uN)
  (.inr s) uq
 rw[<-o,ord_mul x (pow_ne_zero _ f) uN,ord_pow x f,me] at u;change m-2<= ord x k at n
 by_cases c:a=0\/0<m
 .have pos:0<m->ext (planeValue S+planeMap (C 0))≠0 /\
    ord x (ext (planeValue S+planeMap (C 0)))=1-ucY D x-m:=by
   intro hm;rw[map_zero,map_zero,add_zero,g];change v≠0/\ord x v=_;unfold m at hm ⊢;constructor
   .intro z;rw[z,uli] at hm;omega
   omega
  have d:=uAjD S p q r qn p2 j l R T norm x 0 1 m me ma mq pos ad c;have vn:0<=udQ D x:=by unfold udQ;split<;>omega
  change m+1<=ord x k-4*udQ D x+2*ucY D x at d;clear*-al an ma g u d vn;omega
 clear*-ma c u an n;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.uxW
