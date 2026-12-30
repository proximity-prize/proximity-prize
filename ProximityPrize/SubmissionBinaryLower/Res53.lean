import ProximityPrize.SubmissionBinaryLower.PayD53
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
open scoped BigOperators
attribute [local irreducible] Ndom
noncomputable section
namespace uct
section
open udk ubY.ubh
local notation "∂" => rationalDerivative
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E} {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
lemma nz {u:K[X]}(un:u≠0):planeMap u≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr un
lemma nzL {u:K[X]}(un:u≠0):ext (planeMap u)≠0:=(_root_.map_ne_zero ext).mpr (nz un)
lemma wr (i j:Fin 3) {z:K[X]}(e:z^2=(D.gj i*D.gj j).derivative) :
 ∂ (ext (planeMap (D.gj i))*ext (planeMap (D.gj j)))=ext (planeMap z)^2:=by
 rw[<-map_mul,<-map_mul,uh8,ufU,
  <-e,map_pow,map_pow]
lemma derivV (s:ubh D):∂ (planeValue s)=planeDerivative s:=by
 let δ:=s.p.comp (Polynomial.X^2);have b:δ≠0:=fun z=> s.hp ((uhb _).mp z)
 have a:=nz b;change ∂ (planeMap s.R/planeMap δ)=planeMap s.R.derivative/planeMap δ
 rw[uv7 _ _ a,ufU,
  ufU,show δ.derivative=0 from uif s.p,
  map_zero,mul_zero,add_zero]
 field_simp
lemma hform (s:ubh D)(P:EL):
 form D.f1 P=ext (planeMap (D.gj 2))*P^4+ext (planeMap (D.gj 1))*P^2+ext (planeMap (D.gj 0)):=by
 rw[form,(unF s).1]
 simp only[quartic,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
  Polynomial.map_X,eval_add,eval_mul,eval_C,eval_pow,eval_X]
lemma hfV (s:ubh D):form D.f1 (ext (planeValue s))=
  ext ((D.f1.map planeMap).eval (planeValue s)):=by rw[hform s,(unF s).1];simp only[quartic,eval_add,eval_mul,eval_C,eval_pow,eval_X,map_add,map_mul,map_pow]
lemma fform (s:ubh D)(P:EL):
 form D.f0 P=(P+ext (planeValue s))*∂ (form D.f1 P)+∂ (ext (planeValue s))*form D.f1 P:=by
 have t:∂ (P^4)=0:=by rw[show P^4=(P^2)^2 by ring,uhJ]
 rw[form,(unF s).2,hform s]
 simp only[quartic,(unF s).1,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
  Polynomial.map_pow,Polynomial.map_X,eval_add,eval_mul,eval_C,eval_pow,eval_X]
 simp only[ufR,ugO,t,uhJ,
  uh8,ufU,derivV,mul_zero,add_zero]
lemma dform (s:ubh D)(P:EL):
 quad D P=∂ (ext (planeMap (D.gj 1))*(ext (planeValue s)+P)):=by
 have a:D.f0.coeff 2=(D.Pj 1).comp (Polynomial.X^2):=D.uvp 1
 rw[quad,mul_add,ufR,<-map_mul,uh8,
  us8 s,a]
lemma onform (s:ubh D) {P:EL}(e:form D.f0 P=form D.f1 P*∂ P):
 (ext (planeValue s)+P)*∂ (form D.f1 P)=form D.f1 P*∂ (ext (planeValue s)+P):=by rw[fform s P,add_comm P] at e;rw[ufR];linear_combination e-form D.f1 P*(CharTwo.add_self_eq_zero (∂ (ext (planeValue s))))
lemma dorder (data:A.TerminalData B r)(f:q≠0)(x:L) :
 let v:=∂ (ext (planeMap (D.gj 1))*(ext (planeValue s)+ext (planeMap p)/ext (planeMap q)))
 v≠0/\ord x v=2*(ord x (ext (planeMap Ndom))+ord x (ext R)-
  ord x (ext (planeMap A.G))+ord x (ext A.P)):=by
 have m:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian;have n:planeMap A.G≠0:=fun z=> nz f (by rw[m,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have a (u:E) (hn:u≠0):ext u≠0:=(_root_.map_ne_zero ext).mpr hn;have g:=a _ n;have k:=nzL (C_ne_zero.mpr A.gamma_ne)
 have b:=nzL (show Ndom≠0 by
  intro z;have h:=udu;rw[z,natDegree_zero] at h;omega)
 have c:ext A.P≠0:=by
  apply a;intro z;have e:=A.cross_eq B;rw[z] at e;exact mul_ne_zero B.next_ne (pow_ne_zero 2 (nz data.cross_ne)) e.symm
 have j:=a _ data.R_ne
 have d:∂ (planeMap (D.gj 1)*(planeValue s+planeMap p/planeMap q))=
   (planeMap (C A.gamma)*planeMap Ndom*R/planeMap A.G*A.P)^2:=by
  rw[mul_add,ufR,rationalDerivative,rationalDerivative,(A.uAHD f).1,
   add_pow_char _ _ 2,add_comm,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have z:=congrArg ext d
 rw[<-uh8,map_mul,map_add,map_div₀ ext (planeMap p) (planeMap q),map_pow,
  map_mul ext _ A.P,map_div₀ ext _ (planeMap A.G),map_mul ext _ R,map_mul ext _ (planeMap Ndom)] at z
 dsimp only;rw[z];have u:=mul_ne_zero k b;have w:=mul_ne_zero u j;have i:=div_ne_zero w g;have l:=mul_ne_zero i c;refine ⟨pow_ne_zero 2 l,?_⟩;rw[ord_pow x l,ord_mul x i c,ord_div x w g,ord_mul x u j,ord_mul x k b,uiZ];simp only[zero_add,Nat.cast_ofNat]
def Limits (n:TerminalPointNumbers)(N O:ℤ):Prop:=
 let a:=n.leading;let w:=n.secondNumerator-n.firstDirection;let e:=n.finalSource;let r:=2*n.terminalDenominator+e;let q:=n.wronskianOrder;let h:=a+3*N+e-4*w;let d:=2*(N+n.secondNumerator-w+r)-e-q
 0<=O/\(h<=O\/h+(n.middle+N)<=2*O)/\d<O /\
 4*q-2*a+h-(n.middle+N)+4*d+3<=6*O/\8*q-5*a+h+8*d+5<=12*O
lemma valid (data:A.TerminalData B r)(g:D.gj 1≠0)(k:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(q2:q^2=(D.gj 2*D.gj 1).derivative)
 {x:L} {a:TerminalSiteKind}(v:TerminalSiteAt D x a)
 {m:ℤ}(d:TerminalPointRows a (data.pointNumbers x m))
 {O:ℕ}(aa:3*a.isNode+a.threeCredit-2*a.lowAllowance<=max 1 (O:ℤ))(h:Limits (data.pointNumbers x m) a.isNode O):Valid D x O:=by
 let n:=data.pointNumbers x m;obtain ⟨me,ai,av'⟩:=v.site_values;have av:ord x (ext (planeMap (D.gj 2)))=n.leading:=rfl
 have i:ord x (ext (planeMap (D.gj 1)))=n.middle+a.isNode:=by
  rw[<-me];exact (sub_add_cancel _ _).symm
 have l:ord x (ext (planeMap q))=n.wronskianOrder:=rfl;have f:=data.uAB7 x;dsimp only at f;rw[<-hfV s,me] at f;let j:=n.leading+3*a.isNode+n.finalSource-4*(n.secondNumerator-n.firstDirection)
 have b:ord x (form D.f1 (ext (planeValue s)))=j:=by
  rw[f.2];change n.leading+3*a.isNode+n.finalSource+4*(n.firstDirection-n.secondNumerator)=_;dsimp[j];ring
 obtain ⟨dn,de⟩:=dorder data k x;rw[me] at de
 have y:2*(a.isNode+n.firstDirection-n.firstNumerator+n.crossOrder)=
   2*(a.isNode+n.secondNumerator-(n.secondNumerator-n.firstDirection)+
   (2*n.terminalDenominator+n.finalSource))-n.finalSource-n.wronskianOrder:=by
  have w:n.wronskianOrder=n.firstCoefficient+2*n.firstNumerator:=d.wronskian;have z:n.firstCoefficient=2*n.secondCoefficient+n.finalSource:=d.second_factor;have t:n.terminalDenominator=n.secondCoefficient+n.crossPolynomial:=d.D_eq;have c:n.crossOrder=n.secondCoefficient+2*n.crossPolynomial:=d.umD;clear*-w z t c;omega
 have val:=de.trans y;obtain ⟨oc,hc,dc,rb,ra⟩:=h;constructor
 .rw[ucj] at me
  unfold uw5;rw[me,av',ai];omega
 refine ⟨g,?_⟩;intro P hn e;have eq:=onform s e;have o:=f.1;rw[hform s] at eq hn o b ⊢;rw[dform s];apply bound x (nzL D.ucc) (nzL g) (nzL k) (wr 2 1 q2) (wr 2 0 p2) eq hn o dn
 .rw[b,i];exact hc
 .rw[val];exact dc
 .rw[b,av,i,l,val];exact rb
 .rw[b,av,l,val];exact ra
end
section
open ube
def Meter (b:TerminalSiteKind)(n:TerminalPointNumbers)(ρ:ℤ):Prop:=
 let a:=n.leading;let w:=n.secondNumerator-n.firstDirection;let j:=b.lowAllowance;let R:=8*n.determinantRoot-4*w+a+n.finalSource
 ∀ O:ℤ,Limits n b.isNode O ->
 3*b.isNode+b.threeCredit-2*j<=max 1 O ->
 5*R+15*b.isNode-42*j-31-15*min a (max 1 (n.middle+b.isNode))-20*O+(if a≠1 /\ (0<O \/ b.isNode=n.finalSource \/ 1<a) then 10 else 0)<=2*ρ /\
 (O=0 -> 5*R+35*b.isNode-25-21*j<=ρ)
lemma income {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E} {A:NativeAlphaData s p q R T}
 {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}(data:A.TerminalData B r)(y:D.gj 1≠0)(qn:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(o:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)(cut f:K[X]) {x:L} {b:TerminalSiteKind}(e:TerminalSiteAt D x b)
 {m:ℤ}(d:TerminalPointRows b (data.pointNumbers x m))(c:rootMultiplicity x (cut.map jK)=0)(t:rootMultiplicity x (f.map jK)=0):
 Meter b (data.pointNumbers x m) (uhB D cut f x):=by
 let n:=data.pointNumbers x m
 have ro:ord x (ext (planeMap D.ResY))=11*ord x (ext (planeMap Ndom))+n.leading+n.finalSource+
   4*n.resultantDirection:=data.resultant_order p2 o r2 x
 have av:ord x (ext (planeMap (D.gj 2)))=n.leading:=rfl;obtain ⟨me,al,_⟩:=e.site_values;rw[me,ucj] at ro;rw[ucj] at me av
 have rr:((D.ResY.map jK).rootMultiplicity x:ℤ)=11*b.isNode+
  (8*n.determinantRoot-4*(n.secondNumerator-n.firstDirection)+n.leading+n.finalSource):=by
  have det:n.determinant=2*n.determinantRoot:=d.det_eq;have sv:n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator:=d.S_eq;rw[ro,sv,det];ring
 have jp:0<=b.lowAllowance:=by cases b<;>decide
 have ne:0<=b.isNode:=by cases b<;>decide
 unfold Meter;intro a w i v O lim mini;have g:0<=O:=by have z:=lim.1;omega
 have sp:Limits n b.isNode (O.toNat:ℤ):=by rw[Int.toNat_of_nonneg g];exact lim
 have h:=valid data y qn p2 o e d (by rw[Int.toNat_of_nonneg g];exact mini) sp
 let due:=25+20*(Ndom.map jK).rootMultiplicity x+21*b.lowAllowance.toNat
 have j:(due:ℤ)=25+20*b.isNode+21*b.lowAllowance:=by
  unfold due
  push_cast
  rw[me,Int.toNat_of_nonneg jp]
 have rs:((D.ResY.map jK).rootMultiplicity x:ℤ)=11*b.isNode+v:=rr
 have le:((cash D x ((D.ResY.map jK).rootMultiplicity x) due):ℤ)<=(uhB D cut f x:ℤ):=by
  apply Int.ofNat_le.mpr;unfold uhB;rw[c,t,al,ite_eq_left (show (0:ℕ)=0/\(0:ℕ)=0 from ⟨rfl,rfl⟩)];exact le_trans (le_max_right _ _) (le_max_right _ _)
 constructor
 .by_cases ok:0<O.toNat\/((D.ResY.map jK).rootMultiplicity x)≠5\/0<((D.gj 2).map jK).rootMultiplicity x\/27<=due
  case neg =>
   have ne:0<=b.isNode:=by cases b<;>decide
   have z:O=0:=by omega
   have ez:b.isNode≠n.finalSource:=by
    intro eq;have vv:=rs;unfold v at vv;omega
   have ll:=d.leading_nonneg;split_ifs <;> omega
  have k:ord x (ext (planeMap (D.gj 1)))=n.middle+b.isNode:=by
   have val:=e.site_values.1;rw[<-val];exact (sub_add_cancel _ _).symm
  rw[ucj] at k;have l:=uBX9 (R:=((D.ResY.map jK).rootMultiplicity x)) (due:=due) h (by unfold due;omega) ok
  rw[av,k,j,rs,Int.toNat_of_nonneg g] at l;change 5*v+15*b.isNode-42*b.lowAllowance-31-15*min n.leading (max 1 (n.middle+b.isNode))-20*O+(if n.leading≠1 /\ (0<O \/ b.isNode=n.finalSource \/ 1<n.leading) then 10 else 0)<=_;split_ifs at l ⊢<;>omega
 intro z;rw[z,Int.toNat_zero] at h;have l:=cash_zero (R:=((D.ResY.map jK).rootMultiplicity x)) (due:=due) h;rw[j,rs] at l;change 5*v+35*b.isNode-25-21*b.lowAllowance<=_;linarith only[l,le]
def Cost (k r w a e i ρ N O:ℤ):Prop:=
 5*(8*k-4*w+a+e)+15*N-42*i-31-15*a-20*O<=2*ρ
def ZeroLimit (a w r i v:ℤ):ℤ:=
 max (max (3+v-2*i) (a+3-4*w)) (max (3*r-2*a+3) (max ((7*a-12*w-4*r+3)/2) (3*a-5*w-2*r+1)))
def HighLimit (a w r e i v:ℤ):ℤ:=max (2*r-w+1+e-a) (3*e+v-2*i)
def SZ (k r w a e i v ρ:ℤ):Prop:=
 k<=a-2*w\/0<=2*a-2*w-r/\(e=1→a<=2*r)/\Cost k r w a e i ρ 1 (ZeroLimit a w r i v)
def SH (k r w a e i v ρ:ℤ):Prop:=
 5*(8*k-4*w+a+e)+15*e-42*i-31-15*a-20*HighLimit a w r e i v+(if a≠1 then 10 else 0)<=2*ρ /\
 (2*r-w+e-a<0->3*e+v-2*i<=1->5*(8*k-4*w+a+e)+35*e-25-21*i<=ρ) /\
 (e=1 -> i=0 -> 1<a -> 2*r-w<a -> 80*k+5*w+40*a<=4*ρ+90*r+152)
lemma zero {c:TerminalSiteKind} {n:TerminalPointNumbers} {ρ:ℤ}(g:TerminalPointRows c n)(pay:Meter c n ρ)(aa:c.isNode=0 -> 0<n.firstNumerator -> n.initialSource=0)(i:n.secondNumerator=0):
 let w:=n.secondNumerator-n.firstDirection;let r:=2*n.terminalDenominator+n.finalSource
 SZ n.determinantRoot r w n.leading n.finalSource c.lowAllowance c.threeCredit ρ:=by
 intro w r
 by_cases k:n.determinantRoot<=n.leading-2*w
 .exact .inl k
 right
 have t:n.wronskianOrder=2*n.leading-2*w-r:=by
  have p:=g.polar_eq;have u:=g.polar_triangle;have v:=g.shift_triangle;have a:=g.phi_eq;have b:=g.w_eq;have d:=g.D_eq;have f:=g.second_factor;have e:=g.wronskian;dsimp[w,r] at *;clear*-k i p u v a b d f e;omega
 have ne:c.isNode<=1:=by cases c<;>decide
 have s:0<=c.isNode:=by cases c<;>decide
 have q:c.lowAllowance<=c.isNode:=by cases c<;>decide
 have h:=g.middle_lower;have l:=g.leading_nonneg;have z:=g.second_source_simple;have qe:0<=n.wronskianOrder:=by have:=g.effective_pole_nonneg;have:=g.effective_pole_cap;omega
 refine ⟨by omega,?_,?_⟩
 .intro he
  have m:c.isNode=0:=by
   by_contra bad
   have x:c.isNode=0\/c.isNode=1:=by cases c<;>decide
   have ac:c.isNode=1:=x.resolve_left bad;have eq:=g.originY1 ac;rw[i,ite_eq_right (by decide)] at eq
   omega
  have hw:w<r:=((uABY g).atZero i).2.1 he;have ad:=g.wronskian;have hs:=g.second_factor;have cd:=g.D_eq;have non:=g.cross_polynomial_nonneg;have fac:=g.first_factor;have ab:=g.first_source_simple;have source:=aa m;clear*-r w t hw ad hs cd non fac ab h q s m source;unfold r at *;omega
 have ie:n.finalSource+c.lowAllowance<=1:=by
  by_cases j:c.isNode=1
  .have o:=g.originY1 j
   rw[i,ite_eq_right (by decide)] at o
   omega
  omega
 let O:=ZeroLimit n.leading w r c.lowAllowance c.threeCredit
 have lo:3+c.threeCredit-2*c.lowAllowance<=O/\n.leading+3-4*w<=O/\3*r-2*n.leading+3<=O /\
  7*n.leading-12*w-4*r+2<=2*O/\3*n.leading-5*w-2*r+1<=O:=by
  unfold O ZeroLimit;omega
 have vn:0<=c.threeCredit:=by cases c<;>decide
 have li:Limits n c.isNode (O-1+c.isNode):=by
  unfold Limits;rw[t]
  have en:n.finalSource+c.isNode<=1:=by
   by_cases j:c.isNode=1
   .have o:=g.originY1 j
    rw[i,ite_eq_right (by decide)] at o
    omega
   omega
  clear*-lo s ne q h l z i ie en vn;dsimp only[w,r] at *;constructor<;>omega
 have y:=(pay _ li (by omega)).1
 change 5*(8*n.determinantRoot-4*w+n.leading+n.finalSource)+15*1-42*c.lowAllowance-31-15*n.leading-20*O<=_;dsimp[w] at *;split_ifs at y<;>omega
def cap67 (a w r e i v:ℤ):ℤ:=
 let N:=1-e
 max (3*N+v-2*i) (max (min (a+3*N+e-4*w) (2*N+r+1-2*w))
   (max (3*r-2*a+2*N-e+1)
    (max ((-a-12*w+8*r+10*N-3*e+i+8)/6) ((-4*a-20*w+16*r+19*N-7*e+16)/12))))
def SZ67 (k r w a e i v ρ:ℤ):Prop:=
 k<=a-2*w \/ 5*(8*k-4*w+a+e)+15*(1-e)-42*i-31-15*a-20*cap67 a w r e i v+
 (if a≠1 then 10 else 0)<=2*ρ
private lemma safe67 (a w r e i v N b:ℤ)(j:0<=e/\e<=1)(m:0<=N)(k:N+e<=1)(l:i<=N)(n:0<=v)(g:-i<=b)(f:b<=2*r+1-a):
 let O:=cap67 a w r e i v+N+e-1;let h:=a+3*N+e-4*w;let q:=2*a-2*w-r;let d:=2*(N-w+r)-e-q
 (3*N+v-2*i<=O) /\ 0<=O /\ (h<=O\/h+(b+N)<=2*O)/\d<O /\
 4*q-2*a+h-(b+N)+4*d+3<=6*O/\8*q-5*a+h+8*d+5<=12*O:=by
 let F:=cap67 a w r e i v;let M:=1-e
 have c:3*M+v-2*i<=F /\ min (a+3*M+e-4*w) (2*M+r+1-2*w)<=F /\
     3*r-2*a+2*M-e+1<=F /\
     -a-12*w+8*r+10*M-3*e+i+3<=6*F /\ -4*a-20*w+16*r+19*M-7*e+5<=12*F:=by
  unfold F M cap67;dsimp only;omega
 dsimp only;unfold F M at c;omega
lemma uCSW {c:TerminalSiteKind} {n:TerminalPointNumbers} {ρ:ℤ}(g:TerminalPointRows c n)(pay:Meter c n ρ)(aa:c.isNode=0 -> 0<n.firstNumerator -> n.initialSource=0)(i:n.secondNumerator=0):
 let w:=n.secondNumerator-n.firstDirection;let r:=2*n.terminalDenominator+n.finalSource
 SZ67 n.determinantRoot r w n.leading n.finalSource c.lowAllowance c.threeCredit ρ:=by
 intro w r
 by_cases k:n.determinantRoot<=n.leading-2*w
 .exact .inl k
 right
 have wh:n.wronskianOrder=2*n.leading-2*w-r:=by
  have p:=g.polar_eq;have u:=g.polar_triangle;have v:=g.shift_triangle;have a:=g.phi_eq;have b:=g.w_eq;have d:=g.D_eq;have f:=g.second_factor;have e:=g.wronskian;dsimp[w,r] at *;clear*-k i p u v a b d f e;omega
 have ne:c.isNode<=1:=by cases c<;>decide
 have x:0<=c.isNode:=by cases c<;>decide
 have t:c.lowAllowance<=c.isNode:=by cases c<;>decide
 have h:=g.middle_lower;have l:=g.leading_nonneg;have z:=g.second_source_simple;have qe:0<=n.wronskianOrder:=by have:=g.effective_pole_nonneg;have:=g.effective_pole_cap;omega
 have en:n.finalSource+c.isNode<=1:=by
  by_cases j:c.isNode=1
  .have o:=g.originY1 j
   rw[i,ite_eq_right (by decide)] at o
   omega
  omega
 have vn:0<=c.threeCredit:=by cases c<;>decide
 have s:n.middle<=2*r+1-n.leading:=by
  have h0:=g.first_factor;have h1:=g.second_factor;have h2:=g.D_eq;have h3:=g.cross_polynomial_nonneg;have h4:=g.first_source_simple;clear*-r h0 h1 h2 h3 h4;unfold r;omega
 have m:=safe67 n.leading w r n.finalSource c.lowAllowance c.threeCredit c.isNode
    n.middle (by omega) x (by omega) t vn h s
 let O:=cap67 n.leading w r n.finalSource c.lowAllowance c.threeCredit
 have y:Limits n c.isNode (O+c.isNode+n.finalSource-1):=by
  unfold Limits;dsimp only;rw[wh];simpa only[O,w,r,i,add_zero] using m.2
 have q:=(pay _ y (by have:=m.1;unfold O;omega)).1
 have dd:n.finalSource<=r:=by
  have:=g.D_eq;have:=g.cross_polynomial_nonneg;have:=g.second_factor;have:=g.uiX;unfold r;omega
 have ab:n.leading=0 -> 0<O+c.isNode+n.finalSource-1:=by
  intro hl;have ee:=g.second_source_simple;unfold O cap67;dsimp only
  omega
 split_ifs at q ⊢ <;> (dsimp only[O,w,r] at *;omega)
lemma zero78 {a:TerminalSiteKind} {n:TerminalPointNumbers} {ρ:ℤ}(c:TerminalPointRows a n)(pay:Meter a n ρ)(b:n.secondNumerator=0)(i:2*n.terminalDenominator+n.finalSource=3)(w:2≤n.secondNumerator-n.firstDirection):
 5≤n.leading ∧ 1≤n.determinantRoot ∧
 40*n.determinantRoot+5*n.leading-60≤ρ:=by
 have sh:=uABY c;have f:n.finalSource=1:=by have:=c.second_source_simple;omega
 have l:a.isNode=0:=by
  have j:=c.originY1;have v:a.isNode=0∨a.isNode=1:=by cases a <;> decide
  by_contra h
  specialize j (by omega)
  rw[b,if_neg (by decide : ¬(0:ℤ)<0)] at j
  omega
 have d:a.lowAllowance=0 ∧ a.threeCredit=0:=by
  clear*-l
  cases a <;> first | exact ⟨rfl,rfl⟩ | contradiction
 have z:=(sh.atZero b).2.1 f;have x:=(sh.basic b.ge).2.2;have ha:=sh.lead;have u:=sh.pay;have m:=sh.mid;have e:=sh.factor;have y:=sh.org;have p:=sh.poly;have g:=sh.num;have q:=c.wronskian;have s:=sh.triP;have o:n.firstDirection= -2:=by omega
 have k:1≤n.determinantRoot:=by omega
 have al:5≤n.leading:=by
  clear*-u m e y p g s o b i d k;omega
 have r:Limits n a.isNode 0:=by
  unfold Limits;clear*-l m e y p g q o b i u f al d;constructor<;>omega
 have t:=(pay 0 r (by omega)).2 rfl
 exact ⟨al,k,by omega⟩
lemma high {a:TerminalSiteKind} {n:TerminalPointNumbers} {ρ:ℤ}(c:TerminalPointRows a n)(pay:Meter a n ρ)(d:0<n.secondNumerator):
 let w:=n.secondNumerator-n.firstDirection;let r:=2*n.terminalDenominator+n.finalSource
 r<w -> w=2*n.secondNumerator+n.leading-r ->
 SH n.determinantRoot r w n.leading n.finalSource a.lowAllowance a.threeCredit ρ:=by
 intro w r hw he;have sh:=uABY c
 have q:n.wronskianOrder=r:=by
  have g:n.crossPolynomial<n.secondNumerator:=lt_of_not_ge fun h=>not_le.mpr hw (sh.atFar d h).2
  rw[c.wronskian,(sh.cross d).1 g];exact sh.pay.symm
 have e:a.isNode=n.finalSource:=by
  have o:a.isNode=0\/a.isNode=1:=by cases a<;>decide
  rcases o with o|o
  .exact o.trans (c.exteriorY1 o d).symm
  rw[o,c.originY1 o,if_pos d]
 have p:0<=a.isNode/\a.isNode<=1:=by cases a<;>decide
 have m:a.lowAllowance<=a.isNode:=by cases a<;>decide
 have h:=c.middle_lower;have l:=c.leading_nonneg;have t:0<=a.threeCredit:=by cases a<;>decide
 have f (O:ℤ) (nn:0<=O) (en:2*r-w+1+n.finalSource-n.leading<=O):Limits n a.isNode O:=by
  unfold Limits;rw[q];clear*-p e m h l hw he d nn en;dsimp only[w,r] at *;constructor<;>omega
 constructor
 .let O:=HighLimit n.leading w r n.finalSource a.lowAllowance a.threeCredit
  have lo:2*r-w+1+n.finalSource-n.leading<=O/\3*n.finalSource+a.threeCredit-2*a.lowAllowance<=O:=by
   unfold O HighLimit;omega
  have b:=(pay _ (f O (by omega) lo.1) (by omega)).1
  rw[e] at b;simp only[eq_self,or_true,true_or,and_true] at b;unfold O at b;unfold w r at *;split_ifs at b ⊢ <;> omega
 constructor
 .intro x y
  have b:=(pay _ (f 0 (by decide) (by omega)) (by omega)).2 rfl
  rw[e] at b;exact b
 intro i il al hot
 have s:a.threeCredit=0:=by
  have z:a≠.three:=fun eq=>by have:=c.three_leading eq;omega
  clear*-z
  cases a <;> first | rfl | contradiction
 have j:2*n.middle<=4*n.secondNumerator+4*r-5*w:=by
  have g:n.crossPolynomial<n.secondNumerator:=lt_of_not_ge fun u=>not_le.mpr hw (sh.atFar d u).2
  have k:=(sh.cross d).1 g;have ur:=sh.pay;have shift:=sh.shift;have mp:=sh.midpay;have wr:=sh.wr;have pa:=sh.parity;have em:=c.effective_pole_nonneg;clear*-k ur shift mp wr pa hot he il h i hw em;unfold r w at *;omega
 have b:=(pay 3 (f 3 (by decide) (by omega)) (by omega)).1
 rw[if_pos (show n.leading≠1 /\ ((0:ℤ)<3 \/ a.isNode=n.finalSource \/ 1<n.leading) by omega)] at b
 clear*-b j h he il e i;unfold r w at *;omega
end
end uct
end
end ProximityPrize.SubmissionBinaryLower.ubQ
end
set_option maxHeartbeats 5500000
set_option maxRecDepth 3600
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
noncomputable section
open ucP
local notation "E" => FractionRing K[X]
local notation "ext" => (extend jK)
open ube ucD.Jet49
structure Reserve53 (k r w e v i a G ρ T u:ℤ):Prop where
 pos:0<=ρ
 pole:0<=T/\T%2=0/\(T>0 -> v=0)/\(u=0\/(u=1/\3<=a/\1<=k+i/\2<=r+i)) /\
  (u=1 -> T%4=2)/\(u=0 -> T%4=0)
 floor:8*k-4*w-34-31*i+a+e<=ρ
 large:0<8*k-4*w-34-31*i -> 5*(8*k-4*w-34-31*i)-40*r+66<=3*(ρ+8*T+4*u)
 fixed:0<T -> 5*(8*k-4*w+a+e)-18*T+10*u<=ρ
 fixed67:0<T -> 5*(8*k-4*w+a+e)-4*T+10*u+48*i-28<=ρ
 tight:G=0 -> 2*w-2*i<=a/\a<=2*r+1+i
 zero:G=0 -> T=0 -> 0<=8*k-4*w-34-31*i+a+e ->
  5*(8*k-4*w+a+e)-40*r+10*a-2<=3*(ρ+34+31*i)
 mid:0<G -> r+i<w -> r-e<2*(w-G-i) -> 0<=8*k-4*w-34-31*i+a+e ->
  5*(8*k-4*w-34-31*i)-20*r+10*w-5*a+66<=3*(ρ+8*T)
 direct:0<G -> r+i<w -> T=0 -> e=0 -> 34<=8*k-4*w+a+e ->
  5*(8*k-4*w+a+e)-104-20*(2*r-w)-10*a<=3*ρ
 litZ:G=0 -> T=0 -> uct.SZ k r w a e i v ρ
 litZ67:G=0 -> T=0 -> uct.SZ67 k r w a e i v ρ
 three78:G=0 → v≤0 ∨ w≤ -1 ∧ e≤0 ∧ 5≤2*k-w ∧ 2≤r ∧ a≤1 ∧ 1≤a
 zero78:G=0 -> T=0 -> r=3 -> 2≤w -> 5≤a ∧ 1≤k ∧ 40*k+5*a-60≤ρ
 litH:0<G -> r<w -> w=2*G+a-r -> T=0 -> uct.SH k r w a e i v ρ
lemma Reserve53.raw {ρ:ℤ}(a:0<=ρ): Reserve53 0 0 0 0 0 0 0 0 ρ 0 0:=by constructor<;>intros<;>(first | omega | left;omega)
lemma uDis {i a h u y g G e p m k w r:ℤ}(s:uuC i a h u y g G e p m k w r)(z:G=0):2*w-2*i<=a/\a<=2*r+1+i:=by have wk:=(s.atZero z).1;have low:=s.low;have c:=s.poly;have b:=s.factor;have pay:=s.pay;have num:=s.num;have mid:=s.mid;have f:=s.triP;have org:=s.org;have d:=(s.basic z.ge).2.1;clear*-z wk low c b pay num mid f org d;omega
private lemma uCNH {A B R due P:ℕ} {ρ:ℤ}(a:((min ((R-due)+(if due<=R then uiW R A B else 0))
      ((R-due)+4*(R-due+34-9*P)):ℕ):ℤ)<=ρ) :
  (R:ℤ)-due<=ρ/\(due<=R ->
  5*((R:ℤ)-due)+2*due+18-20*B-10*A<=3*ρ\/15*((R:ℤ)-due)+408-108*P<=3*ρ):=by refine ⟨by omega,fun ok=>?_⟩;rw[ite_eq_left ok] at a;unfold uiW at a;omega
private lemma uCNG {A B R N P:ℕ} {a h k r w e i d G ρ:ℤ}(ab:i=0\/i=1)(rn:0<=r)(n:0<=a)(ad:e=0\/e=1)(v:a+h<=2*r+1)(x: -i<=h)(dn:0<=d)(b:(P:ℤ)=2*d)(o:(A:ℤ)=a+4*d-2*(d%2))(p:(B:ℤ)=h+2*d+N)(g:(R:ℤ)=11*N+8*k-4*w+a+e+16*d+2*(d%2))(pm:0<G -> r+i<w -> r-e<2*(w-G-i) -> 2*h+w<=2*r/\w<=2*r+i)(t:let due:=34+11*N+31*i.toNat+8*P
     ((min ((R-due)+(if due<=R then uiW R A B else 0))
      ((R-due)+4*(R-due+34-9*P)):ℕ):ℤ)<=ρ) :
  8*k-4*w-34-31*i+a+e<=ρ /\
  (0<8*k-4*w-34-31*i -> 5*(8*k-4*w-34-31*i)-40*r+66<=3*(ρ+8*P+4*(d%2))) /\
  (P=0 -> 0<=8*k-4*w-34-31*i+a+e ->
   5*(8*k-4*w+a+e)-40*r+10*a-2<=3*(ρ+34+31*i)) /\
  (0<G -> r+i<w -> r-e<2*(w-G-i) -> 0<=8*k-4*w-34-31*i+a+e ->
   5*(8*k-4*w-34-31*i)-20*r+10*w-5*a+66<=3*(ρ+8*P)):=by
 let due:=34+11*N+31*i.toNat+8*P;have f:(due:ℤ)=34+11*N+31*i+8*P:=by unfold due;omega
 have s:((min ((R-due)+(if due<=R then uiW R A B else 0))
      ((R-due)+4*(R-due+34-9*P)):ℕ):ℤ)<=ρ:=t
 clear t;obtain ⟨base,more⟩:=uCNH s;have c:0<=d%2:=by omega
 have l:0<=e:=by omega
 have y:0<= i:=by omega
 have iu:i<=1:=by omega
 have q:0<=(N:ℤ):=by omega
 have pn:0<=(P:ℤ):=by omega
 have a0:a<=2*r+1+i:=by
  have h0: -i<=h:=x;omega
 clear s ab ad dn x;have m:8*k-4*w-34-31*i+a+e<=ρ:=by linarith only[f,base,g,b,c]
 refine ⟨m,?_,?_,?_⟩
 .intro ac
  have j:due<=R:=by omega
  rcases more j with cash|cap
  .linarith only[cash,g,f,b,c,n,l,v,o,p,y,q]
  .linarith only[cap,m,g,f,b,c,n,l,ac,rn]
 .intro z hi
  have j:due<=R:=by omega
  have zz:(P:ℤ)=0:=by omega
  rcases more j with cash|cap
  .linarith only[cash,g,f,b,c,v,o,p,q,zz]
  .linarith only[cap,g,f,b,c,zz,a0,rn,iu,hi]
 intro gp up bill hi;obtain ⟨mh,wc⟩:=pm gp up bill;have j:due<=R:=by omega
 rcases more j with cash|cap
 .linarith only[cash,g,f,b,c,l,mh,o,p,y,q]
 .linarith only[cap,m,g,f,b,c,l,wc,iu,n,hi]
def up7 (a:TerminalSiteKind)(n:TerminalPointNumbers)(c p ρ:ℤ):Prop :=
  ∀d m:ℤ,c=0 -> p=2*d -> 0<=d -> (0<d -> a.threeCredit=0) ->
   (d%2=1 -> 4*d+d%2<=n.leading/\2*d+d%2<=n.middle+a.lowAllowance /\
    2*d+d%2<=n.determinantRoot+a.lowAllowance) ->
   uuC a.lowAllowance (n.leading-4*d+2*(d%2)) (n.middle-2*d)
    (n.firstCoefficient-3*d+d%2) n.initialSource n.firstNumerator n.secondNumerator n.finalSource
    n.crossPolynomial m (n.determinantRoot-2*d)
    (n.secondNumerator-n.firstDirection-d+d%2) (2*n.terminalDenominator+n.finalSource-3*d+d%2) ->
   Reserve53 (n.determinantRoot-2*d) (2*n.terminalDenominator+n.finalSource-3*d+d%2)
    (n.secondNumerator-n.firstDirection-d+d%2) n.finalSource a.threeCredit a.lowAllowance
    (n.leading-4*d+2*(d%2)) n.secondNumerator ρ (2*d) (d%2)
lemma up7.free {a:TerminalSiteKind} {n:TerminalPointNumbers} {ρ:ℤ}(b:TerminalPointRows a n)(d:up7 a n 0 0 ρ):
  Reserve53 n.determinantRoot (2*n.terminalDenominator+n.finalSource) (n.secondNumerator-n.firstDirection)
   n.finalSource a.threeCredit a.lowAllowance n.leading n.secondNumerator ρ 0 0:=by have sh:=uABY b;specialize d 0 n.effectivePole rfl rfl (by decide) (by intro h;omega) (by intro h;omega);simpa using d (by simpa using sh)
lemma up7.fixed {c:TerminalSiteKind} {n:TerminalPointNumbers} {ρ d B m:ℤ}(e:TerminalPointRows c n)(raw:uuB d c n B m)(pay:up7 c n 0 (2*d) ρ):
  Reserve53 (n.determinantRoot-2*d) (2*n.terminalDenominator+n.finalSource-3*d+d%2)
   (n.secondNumerator-n.firstDirection-d+d%2) n.finalSource c.threeCredit c.lowAllowance
   (n.leading-4*d+2*(d%2)) n.secondNumerator ρ (2*d) (d%2):=
 pay d _ rfl rfl (le_trans (by decide) raw.pos) (fun _=>raw.three)
  (fun _=>⟨raw.a,raw.b,raw.det⟩) (raw.normalize e)
private lemma uDiq {n:TerminalPointNumbers} {b:TerminalSiteKind}
  {x:L} {A B:Polynomial L} {R c p N ρ:ℕ}(bn:B≠0)(a:TerminalPointRows b n)(aa:(A.rootMultiplicity x:ℤ)=n.leading)(bb:(B.rootMultiplicity x:ℤ)=n.middle+N)(r:(R:ℤ)=11*(N:ℤ)+n.leading+n.finalSource+4*n.resultantDirection)(ni:b.lowAllowance<=N)(w:uqw x A B R (34+11*N+31*b.lowAllowance.toNat+20*c+8*p) (9*p)<=ρ)(ab:p≠0 -> u02 R c p b.lowAllowance.toNat<=ρ)(j:c=0→p=0->uct.Meter b n ρ)(ae:uAYh b n c p ρ)(y:b.isNode=0 -> 0<n.firstNumerator -> n.initialSource=0):up7 b n c p ρ:=by
 intro d m c0 p2 dn v0 odd sh;have e:c=0:=Int.ofNat_eq_zero.mp c0;have de:=a.det_eq;have o:=a.S_eq;have rn:=(sh.basic a.second_numerator_nonneg).1
 have ac:n.leading-4*d+2*(d%2)+(n.middle-2*d)<=
   2*(2*n.terminalDenominator+n.finalSource-3*d+d%2)+1:=by
  have eq:=sh.factor;have ur:=sh.pay;have poly:=sh.poly;have org:=sh.org;clear*-eq ur poly org;omega
 simp only[uqw,cash51,upW,ite_eq_right bn,e,mul_zero,add_zero] at w
 have po:=uCNG (A:=A.rootMultiplicity x) (B:=B.rootMultiplicity x) (R:=R) (N:=N)
  (ρ:=(ρ:ℤ)) (k:=n.determinantRoot-2*d) (i:=b.lowAllowance) (d:=d)
  sh.low rn sh.lead sh.src ac sh.mid dn p2 (by clear*-aa;omega) (by clear*-bb;omega)
  (by clear*-r o de;omega) (uA80 sh) (Int.ofNat_le.mpr w)
 obtain ⟨floor,large,z,mid⟩:=po;rw[p2] at large mid;refine ⟨by omega,?_,floor,large,?_,?_,uDis sh,fun _ h=>z (by omega),mid,?_,?_,?_,?_,?_,?_⟩
 .have lo:=sh.low
  clear*-ac odd v0 dn lo;refine ⟨by omega,by omega,fun h=>v0 (by omega),?_,by omega,by omega⟩
  by_cases h:d%2=1
  .have:=odd h
   right
   omega
  left
  omega
 .intro hp
  have g:p≠0:=by omega
  have h:=ab g;rw[u02,ite_eq_right g,e] at h;clear*-r o de p2 h ni;omega
 .intro hp
  have g:p≠0:=by omega
  have h:=ab g;rw[u02,ite_eq_right g,e] at h;clear*-r o de p2 h ni;omega
 .intro q up zz fe hi
  have f:d=0:=by omega
  subst d;simp only[Int.zero_emod,mul_zero,sub_zero,add_zero] at up hi ⊢;exact ae c0 (by omega) q up fe hi
 .intro z t
  have f:d=0:=by omega
  have l:=uct.zero a (j e (by omega)) y z
  subst d;simpa only[Int.zero_emod,mul_zero,sub_zero,add_zero] using l
 .intro z t
  have f:d=0:=by omega
  have l:=uct.uCSW a (j e (by omega)) y z
  subst d;simpa only[Int.zero_emod,mul_zero,sub_zero,add_zero] using l
 .intro ad
  by_cases s:b.threeCredit≤0
  .exact Or.inl s
  right
  have kn:b=.three:=by cases b <;> first | rfl | contradiction | exact False.elim (s (by decide))
  subst b;have v:TerminalSiteKind.three.threeCredit=1:=rfl;have f:d=0:=by omega
  have org:=a.originY1 rfl;rw[ad,if_neg (by decide : ¬(0:ℤ)<0)] at org
  have th:=a.three_resultant rfl;have lead:=a.three_leading rfl;have mid:=a.three_middle rfl;have ag:=a.first_factor;have ah:=a.first_source_simple;have pol:=a.polar_triangle;have pe:=a.polar_eq;have af:=a.D_eq;have num:=a.first_numerator_nonneg;have sec:=a.second_factor;have xp:=a.cross_polynomial_nonneg;have ai:=a.phi_eq;have we:=a.w_eq;clear*-f org th lead mid ag ah pol pe af num sec xp ai we o de ad;subst d;simp only[Int.zero_emod,mul_zero,sub_zero,add_zero];omega
 .intro z t
  have f:d=0:=by omega
  have l:=uct.zero78 a (j e (by omega)) z
  subst d;simpa only[Int.zero_emod,mul_zero,sub_zero,add_zero] using l
 .intro q hw he ht
  have f:d=0:=by omega
  subst d;simp only[Int.zero_emod,mul_zero,sub_zero,add_zero] at hw he ⊢;exact uct.high a (j e (by omega)) q hw he
lemma NativeAlphaData.TerminalData.utH {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} {A:NativeAlphaData s p q R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r:K[X]}(data:A.TerminalData B r)(p2:p^2=(D.gj 2*D.gj 0).derivative)(k:q^2=(D.gj 2*D.gj 1).derivative)(l:r^2=(D.gj 1*D.gj 0).derivative)(cut b:K[X])(x:L) {a:TerminalSiteKind}(c:TerminalSiteAt D x a)
  {m:ℤ}(j:TerminalPointRows a (data.pointNumbers x m))(g:D.gj 1≠0)(qn:q≠0)(d:uAYh a (data.pointNumbers x m) (ord x (ext (planeMap cut))) (ord x (ext (planeMap b)))
   (uhB D cut b x))
  : up7 a (data.pointNumbers x m) (ord x (ext (planeMap cut))) (ord x (ext (planeMap b)))
   (uhB D cut b x):=by
 let n:=data.pointNumbers x m
 have o:ord x (ext (planeMap D.ResY))=11*ord x (ext (planeMap Ndom))+n.leading+n.finalSource+
   4*n.resultantDirection:=data.resultant_order p2 k l x
 have e:ord x (ext (planeMap (D.gj 2)))=n.leading:=rfl
 have f:ord x (ext (planeMap (D.gj 1)))=n.middle+ord x (ext (planeMap Ndom)):=by
  change _=_-_+_
  exact (sub_add_cancel _ _).symm
 obtain ⟨node,low,_⟩:=c.site_values
 rw[ucj] at e
 rw[ucj,ucj] at f o
 rw[ucj,ucj] at d ⊢
 have nb:(D.gj 1).map jK≠0:=fun h=>g ((Polynomial.map_injective jK (jK).injective) (by simpa using h))
 rw[ucj] at node
 have ni:a.lowAllowance<=a.isNode:=by cases a<;>decide
 have w:a.isNode=0 -> 0<(data.pointNumbers x m).firstNumerator -> (data.pointNumbers x m).initialSource=0:=by
  intro t ha
  have y:Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.layer.locator
  have cp:IsCoprime A.G A.layer.den:=by
   obtain ⟨u,v,h⟩:=A.layer.coprime
   let iv:=C A.gamma⁻¹
   have unit:iv*C A.gamma=1:=by rw[show iv=C A.gamma⁻¹ from rfl,<-C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
   refine ⟨u*iv,v-u*iv*A.nu,?_⟩
   unfold NativeAlphaData.G alphaG
   calc
    _=u*(iv*C A.gamma)*A.layer.num+v*A.layer.den:=by ring
    _=_:=by rw[unit,mul_one,h]
  have mn:Ndom≠0:=by
   intro z
   have h:=udu
   rw[z,natDegree_zero] at h
   omega
  have O:ord x (ext (planeMap Ndom))=0:=c.site_values.1.trans t
  change 0<ord x (ext (planeMap A.G)) at ha
  change ord x (ext (planeMap A.Y))=0
  rw[ucj] at ha O ⊢
  have i:(A.G.map jK).eval x=0:=by
   by_contra nx
   rw[rootMultiplicity_eq_zero nx,Nat.cast_zero] at ha
   exact lt_irrefl _ ha
  have dm:(A.layer.den.map jK).eval x≠0:=by
   intro en
   obtain ⟨u,v,h⟩:=cp.map (Polynomial.mapRingHom jK)
   have H:=congrArg (eval x) h
   change (u*A.G.map jK+v*A.layer.den.map jK).eval x=(1:L[X]).eval x at H
   simp only[eval_add,eval_mul,eval_one,i,en,mul_zero,add_zero] at H
   exact zero_ne_one H
  have mm:(Ndom.map jK).eval x≠0:=by
   intro z
   have u:=(rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr mn)).mpr z
   omega
  have ym:(A.Y.map jK).eval x≠0:=by
   intro z
   have H:=congrArg (fun p:K[X]=> (p.map jK).eval x) y
   simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,eval_mul,eval_pow,eval_add,
    z,i,mul_zero,zero_pow (by decide:(4:ℕ)≠0),add_zero] at H
   exact mul_ne_zero mm (pow_ne_zero 4 dm) H
  rw[rootMultiplicity_eq_zero ym,Nat.cast_zero]
 apply uDiq nb j e f o (ni.trans node.ge) _ _ (uct.income data g qn p2 k l cut b c j) d w
 .unfold uhB
  rw[low]
  exact le_max_left _ _
 intro pn
 unfold uhB
 rw[low,ite_eq_right (by simp[pn])]
 exact le_trans (le_max_left _ _) (le_max_right _ _)
