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
local notation "∂" => xmE
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E} {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem nz {u:K[X]} (un:u≠0):planeMap u≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr un
theorem nzL {u:K[X]} (un:u≠0):ext (planeMap u)≠0:=(_root_.map_ne_zero ext).mpr (nz un)
theorem wr (i j:Fin 3) {z:K[X]} (e:z^2=(D.gj i*D.gj j).derivative) :
 ∂ (ext (planeMap (D.gj i))*ext (planeMap (D.gj j)))=ext (planeMap z)^2:=by
 rw[←map_mul,←map_mul,uh8,ufU,
  ←e,map_pow,map_pow]
theorem jBI (s:ubh D):∂ (planeValue s)=kBM s:=by
 let δ:=s.p.comp (Polynomial.X^2)
 have dn:δ≠0:=fun z=> s.hp ((uhb _).mp z)
 have non:=nz dn
 change ∂ (planeMap s.R/planeMap δ)=planeMap s.R.derivative/planeMap δ
 rw[uv7 _ _ non,ufU,
  ufU,show δ.derivative=0 from uif s.p,
  map_zero,mul_zero,add_zero]
 field_simp
theorem hform (s:ubh D) (P:EL):
 form D.f1 P=ext (planeMap (D.gj 2))*P^4+ext (planeMap (D.gj 1))*P^2+ext (planeMap (D.gj 0)):=by
 rw[form,(unF s).1]
 simp only[quartic,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
  Polynomial.map_X,eval_add,eval_mul,eval_C,eval_pow,eval_X]
theorem hfV (s:ubh D):form D.f1 (ext (planeValue s))=
  ext ((D.f1.map planeMap).eval (planeValue s)):=by
 rw[hform s,(unF s).1]
 simp only[quartic,eval_add,eval_mul,eval_C,eval_pow,eval_X,map_add,map_mul,map_pow]
theorem fform (s:ubh D) (P:EL):
 form D.f0 P=(P+ext (planeValue s))*∂ (form D.f1 P)+∂ (ext (planeValue s))*form D.f1 P:=by
 have t:∂ (P^4)=0:=by rw[show P^4=(P^2)^2 by ring,uhJ]
 rw[form,(unF s).2,hform s]
 simp only[quartic,(unF s).1,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
  Polynomial.map_pow,Polynomial.map_X,eval_add,eval_mul,eval_C,eval_pow,eval_X]
 simp only[ufR,ugO,t,uhJ,
  uh8,ufU,jBI,mul_zero,add_zero]
theorem dform (s:ubh D) (P:EL):
 quad D P=∂ (ext (planeMap (D.gj 1))*(ext (planeValue s)+P)):=by
 have ph:D.f0.coeff 2=(D.Pj 1).comp (Polynomial.X^2):=D.uvp 1
 rw[quad,mul_add,ufR,←map_mul,uh8,
  us8 s,ph]
theorem onform (s:ubh D) {P:EL} (e:form D.f0 P=form D.f1 P*∂ P):
 (ext (planeValue s)+P)*∂ (form D.f1 P)=form D.f1 P*∂ (ext (planeValue s)+P):=by
 rw[fform s P,add_comm P] at e
 rw[ufR]
 linear_combination e-form D.f1 P*(CharTwo.add_self_eq_zero (∂ (ext (planeValue s))))
theorem dorder (data:A.TerminalData B r) (qn:q≠0) (x:L) :
 let v:=∂ (ext (planeMap (D.gj 1))*(ext (planeValue s)+ext (planeMap p)/ext (planeMap q)))
 v≠0/\ord x v=2*(ord x (ext (planeMap Ndom))+ord x (ext R)-
  ord x (ext (planeMap A.G))+ord x (ext A.P)):=by
 have ge:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
 have gn:planeMap A.G≠0:=fun z=> nz qn (by rw[ge,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have en (u:E) (hn:u≠0):ext u≠0:=(_root_.map_ne_zero ext).mpr hn
 have g:=en _ gn
 have sn:=nzL (C_ne_zero.mpr A.gamma_ne)
 have mn:=nzL (show Ndom≠0 by
  intro z
  have h:=udu
  rw[z,natDegree_zero] at h
  omega)
 have pn:ext A.P≠0:=by
  apply en
  intro z
  have e:=A.cross_eq B
  rw[z] at e
  exact mul_ne_zero B.next_ne (pow_ne_zero 2 (nz data.cross_ne)) e.symm
 have rn:=en _ data.R_ne
 have d:∂ (planeMap (D.gj 1)*(planeValue s+planeMap p/planeMap q))=
   (planeMap (C A.gamma)*planeMap Ndom*R/planeMap A.G*A.P)^2:=by
  rw[mul_add,ufR,xmE,xmE,(A.uAHD qn).1,
   add_pow_char _ _ 2,add_comm,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have z:=congrArg ext d
 rw[←uh8,map_mul,map_add,map_div₀ ext (planeMap p) (planeMap q),map_pow,
  map_mul ext _ A.P,map_div₀ ext _ (planeMap A.G),map_mul ext _ R,map_mul ext _ (planeMap Ndom)] at z
 dsimp only
 rw[z]
 have u:=mul_ne_zero sn mn
 have w:=mul_ne_zero u rn
 have i:=div_ne_zero w g
 have l:=mul_ne_zero i pn
 refine ⟨pow_ne_zero 2 l,?_⟩
 rw[ord_pow x l,ord_mul x i pn,ord_div x w g,ord_mul x u rn,ord_mul x sn mn,uiZ]
 simp only[zero_add,Nat.cast_ofNat]
def jBF (n:TerminalPointNumbers) (N O:ℤ):Prop:=
 let a:=n.leading
 let w:=n.secondNumerator-n.firstDirection
 let e:=n.finalSource
 let r:=2*n.terminalDenominator+e
 let q:=n.wronskianOrder
 let h:=a+3*N+e-4*w
 let d:=2*(N+n.secondNumerator-w+r)-e-q
 0<=O/\(h<=O\/h+(n.middle+N)<=2*O)/\d<O/\
 4*q-2*a+h-(n.middle+N)+4*d+3<=6*O/\8*q-5*a+h+8*d+5<=12*O
theorem valid (data:A.TerminalData B r) (bn:D.gj 1≠0) (qn:q≠0)
 (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
 {x:L} {kind:TerminalSiteKind} (atSite:TerminalSiteAt D x kind)
 {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m))
 {O:ℕ} (mini:3*kind.isNode+kind.threeCredit-2*kind.lowAllowance<=max 1 (O:ℤ))
 (h:jBF (data.pointNumbers x m) kind.isNode O):Valid D x O:=by
 let n:=data.pointNumbers x m
 obtain ⟨me,ai,av'⟩:=atSite.site_values
 have av:ord x (ext (planeMap (D.gj 2)))=n.leading:=rfl
 have bv:ord x (ext (planeMap (D.gj 1)))=n.middle+kind.isNode:=by
  rw[←me];exact (sub_add_cancel _ _).symm
 have qv:ord x (ext (planeMap q))=n.wronskianOrder:=rfl
 have sv:=data.uAB7 x
 dsimp only at sv
 rw[←hfV s,me] at sv
 let hv:=n.leading+3*kind.isNode+n.finalSource-4*(n.secondNumerator-n.firstDirection)
 have aj:ord x (form D.f1 (ext (planeValue s)))=hv:=by
  rw[sv.2]
  change n.leading+3*kind.isNode+n.finalSource+4*(n.firstDirection-n.secondNumerator)=_
  dsimp[hv];ring
 obtain ⟨dn,de⟩:=dorder data qn x
 rw[me] at de
 have dval:2*(kind.isNode+n.firstDirection-n.firstNumerator+n.crossOrder)=
   2*(kind.isNode+n.secondNumerator-(n.secondNumerator-n.firstDirection)+
   (2*n.terminalDenominator+n.finalSource))-n.finalSource-n.wronskianOrder:=by
  have w:n.wronskianOrder=n.firstCoefficient+2*n.firstNumerator:=pr.wronskian
  have z:n.firstCoefficient=2*n.secondCoefficient+n.finalSource:=pr.second_factor
  have t:n.terminalDenominator=n.secondCoefficient+n.crossPolynomial:=pr.D_eq
  have c:n.crossOrder=n.secondCoefficient+2*n.crossPolynomial:=pr.umD
  clear * - w z t c
  omega
 have val:=de.trans dval
 obtain ⟨oc,hc,dc,rb,ra⟩:=h
 constructor
 ·rw[ucj] at me
  unfold uw5
  rw[me,av',ai];omega
 refine ⟨bn,?_⟩
 intro P hn e
 have eq:=onform s e
 have vn:=sv.1
 rw[hform s] at eq hn vn aj ⊢
 rw[dform s]
 apply bound x (nzL D.ucc) (nzL bn) (nzL qn) (wr 2 1 q2) (wr 2 0 p2) eq hn vn dn
 ·rw[aj,bv];exact hc
 ·rw[val];exact dc
 ·rw[aj,av,bv,qv,val];exact rb
 ·rw[aj,av,qv,val];exact ra
end
section
open ube
def jBG (kind:TerminalSiteKind) (n:TerminalPointNumbers) (ρ:ℤ):Prop:=
 let a:=n.leading
 let w:=n.secondNumerator-n.firstDirection
 let j:=kind.lowAllowance
 let R:=8*n.determinantRoot-4*w+a+n.finalSource
 ∀ O:ℤ,jBF n kind.isNode O →
 3*kind.isNode+kind.threeCredit-2*j<=max 1 O →
 5*R+15*kind.isNode-42*j-31-15*min a (max 1 (n.middle+kind.isNode))-20*O+(if a≠1/\(0<O\/kind.isNode=n.finalSource\/1<a) then 10 else 0)<=2*ρ /\
 (O=0->5*R+35*kind.isNode-25-21*j<=ρ)
theorem income {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E} {A:NativeAlphaData s p q R T}
 {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
 (data:A.TerminalData B r) (bn:D.gj 1≠0) (qn:q≠0)
 (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
 (r2:r^2=(D.gj 1*D.gj 0).derivative)
 (cut pole:K[X]) {x:L} {kind:TerminalSiteKind} (atSite:TerminalSiteAt D x kind)
 {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m))
 (c:rootMultiplicity x (cut.map jK)=0) (t:rootMultiplicity x (pole.map jK)=0):
 jBG kind (data.pointNumbers x m) (uhB D cut pole x):=by
 let n:=data.pointNumbers x m
 have ro:ord x (ext (planeMap D.ResY))=11*ord x (ext (planeMap Ndom))+n.leading+n.finalSource+
   4*n.resultantDirection:=data.resultant_order p2 q2 r2 x
 have av:ord x (ext (planeMap (D.gj 2)))=n.leading:=rfl
 obtain ⟨me,al,_⟩:=atSite.site_values
 rw[me,ucj] at ro
 rw[ucj] at me av
 have rr:((D.ResY.map jK).rootMultiplicity x:ℤ)=11*kind.isNode+
  (8*n.determinantRoot-4*(n.secondNumerator-n.firstDirection)+n.leading+n.finalSource):=by
  have det:n.determinant=2*n.determinantRoot:=pr.det_eq
  have sv:n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator:=pr.S_eq
  rw[ro,sv,det]
  ring
 have jp:0<=kind.lowAllowance:=by cases kind<;>decide
 have ne:0<=kind.isNode:=by cases kind<;>decide
 unfold jBG
 intro a w i v O lim mini
 have nn:0<=O:=by have z:=lim.1;omega
 have sp:jBF n kind.isNode (O.toNat:ℤ):=by rw[Int.toNat_of_nonneg nn];exact lim
 have h:=valid data bn qn p2 q2 atSite pr (by rw[Int.toNat_of_nonneg nn];exact mini) sp
 let due:=25+20*(Ndom.map jK).rootMultiplicity x+21*kind.lowAllowance.toNat
 have dueEq:(due:ℤ)=25+20*kind.isNode+21*kind.lowAllowance:=by
  unfold due
  push_cast
  rw[me,Int.toNat_of_nonneg jp]
 have rs:((D.ResY.map jK).rootMultiplicity x:ℤ)=11*kind.isNode+v:=rr
 have le:((cash D x ((D.ResY.map jK).rootMultiplicity x) due):ℤ)<=(uhB D cut pole x:ℤ):=by
  apply Int.ofNat_le.mpr
  unfold uhB
  rw[c,t,al,ite_eq_left (show (0:ℕ)=0/\(0:ℕ)=0 from ⟨rfl,rfl⟩)]
  exact le_trans (le_max_right _ _) (le_max_right _ _)
 constructor
 ·by_cases ok:0<O.toNat\/((D.ResY.map jK).rootMultiplicity x)≠5\/0<((D.gj 2).map jK).rootMultiplicity x\/27<=due
  case neg =>
   have ne:0<=kind.isNode:=by cases kind<;>decide
   have z:O=0:=by omega
   have ez:kind.isNode≠n.finalSource:=by
    intro eq
    have vv:=rs
    unfold v at vv
    omega
   have ll:=pr.leading_nonneg
   split_ifs <;> omega
  have bv:ord x (ext (planeMap (D.gj 1)))=n.middle+kind.isNode:=by
   have val:=atSite.site_values.1
   rw[←val]
   exact (sub_add_cancel _ _).symm
  rw[ucj] at bv
  have l:=kJQ (R:=((D.ResY.map jK).rootMultiplicity x)) (due:=due) h (by unfold due;omega) ok
  rw[av,bv,dueEq,rs,Int.toNat_of_nonneg nn] at l
  change 5*v+15*kind.isNode-42*kind.lowAllowance-31-15*min n.leading (max 1 (n.middle+kind.isNode))-20*O+(if n.leading≠1/\(0<O\/kind.isNode=n.finalSource\/1<n.leading) then 10 else 0)<=_
  split_ifs at l ⊢<;>omega
 intro z
 rw[z,Int.toNat_zero] at h
 have l:=cash_zero (R:=((D.ResY.map jK).rootMultiplicity x)) (due:=due) h
 rw[dueEq,rs] at l
 change 5*v+35*kind.isNode-25-21*kind.lowAllowance<=_
 linarith only[l,le]
def Cost (k r w a e i ρ N O:ℤ):Prop:=
 5*(8*k-4*w+a+e)+15*N-42*i-31-15*a-20*O<=2*ρ
def ZeroLimit (a w r i v:ℤ):ℤ:=
 max (max (3+v-2*i) (a+3-4*w)) (max (3*r-2*a+3) (max ((7*a-12*w-4*r+3)/2) (3*a-5*w-2*r+1)))
def HighLimit (a w r e i v:ℤ):ℤ:=max (2*r-w+1+e-a) (3*e+v-2*i)
def SZ (k r w a e i v ρ:ℤ):Prop:=
 k<=a-2*w\/0<=2*a-2*w-r/\(e=1->a<=2*r)/\Cost k r w a e i ρ 1 (ZeroLimit a w r i v)
def SH (k r w a e i v ρ:ℤ):Prop:=
 5*(8*k-4*w+a+e)+15*e-42*i-31-15*a-20*HighLimit a w r e i v+(if a≠1 then 10 else 0)<=2*ρ /\
 (2*r-w+e-a<0->3*e+v-2*i<=1->5*(8*k-4*w+a+e)+35*e-25-21*i<=ρ)/\
 (e=1->i=0->1<a->2*r-w<a->80*k+5*w+40*a<=4*ρ+90*r+152)
theorem zero {kind:TerminalSiteKind} {n:TerminalPointNumbers} {ρ:ℤ}
 (pr:TerminalPointRows kind n) (pay:jBG kind n ρ)
 (aj:kind.isNode=0->0<n.firstNumerator->n.initialSource=0)
 (hz:n.secondNumerator=0):
 let w:=n.secondNumerator-n.firstDirection
 let r:=2*n.terminalDenominator+n.finalSource
 SZ n.determinantRoot r w n.leading n.finalSource kind.lowAllowance kind.threeCredit ρ:=by
 intro w r
 by_cases k:n.determinantRoot<=n.leading-2*w
 ·exact .inl k
 right
 have wh:n.wronskianOrder=2*n.leading-2*w-r:=by
  have p:=pr.polar_eq
  have u:=pr.polar_triangle
  have v:=pr.shift_triangle
  have a:=pr.phi_eq
  have b:=pr.w_eq
  have d:=pr.D_eq
  have f:=pr.second_factor
  have e:=pr.wronskian
  dsimp[w,r] at *
  clear * - k hz p u v a b d f e
  omega
 have ne:kind.isNode<=1:=by cases kind<;>decide
 have l0:0<=kind.isNode:=by cases kind<;>decide
 have jp:kind.lowAllowance<=kind.isNode:=by cases kind<;>decide
 have h:=pr.middle_lower
 have l:=pr.leading_nonneg
 have z:=pr.second_source_simple
 have qe:0<=n.wronskianOrder:=by have:=pr.effective_pole_nonneg;have:=pr.effective_pole_cap;omega
 refine ⟨by omega,?_,?_⟩
 ·intro he
  have away:kind.isNode=0:=by
   by_contra bad
   have either:kind.isNode=0\/kind.isNode=1:=by cases kind<;>decide
   have node:kind.isNode=1:=either.resolve_left bad
   have eq:=pr.originY1 node
   rw[hz,ite_eq_right (by decide)] at eq
   omega
  have hw:w<r:=((kz4 pr).atZero hz).2.1 he
  have ak:=pr.wronskian
  have hs:=pr.second_factor
  have cd:=pr.D_eq
  have non:=pr.cross_polynomial_nonneg
  have fac:=pr.first_factor
  have head:=pr.first_source_simple
  have source:=aj away
  clear * - r w wh hw ak hs cd non fac head h jp l0 away source
  unfold r at *
  omega
 have ie:n.finalSource+kind.lowAllowance<=1:=by
  by_cases j:kind.isNode=1
  ·have o:=pr.originY1 j
   rw[hz,ite_eq_right (by decide)] at o
   omega
  omega
 let O:=ZeroLimit n.leading w r kind.lowAllowance kind.threeCredit
 have lo:3+kind.threeCredit-2*kind.lowAllowance<=O/\n.leading+3-4*w<=O/\3*r-2*n.leading+3<=O/\
  7*n.leading-12*w-4*r+2<=2*O/\3*n.leading-5*w-2*r+1<=O:=by
  unfold O ZeroLimit
  omega
 have vn:0<=kind.threeCredit:=by cases kind<;>decide
 have li:jBF n kind.isNode (O-1+kind.isNode):=by
  unfold jBF
  rw[wh]
  have en:n.finalSource+kind.isNode<=1:=by
   by_cases j:kind.isNode=1
   ·have o:=pr.originY1 j
    rw[hz,ite_eq_right (by decide)] at o
    omega
   omega
  clear * - lo l0 ne jp h l z hz ie en vn
  dsimp only[w,r] at *
  constructor<;>omega
 have bill:=(pay _ li (by omega)).1
 change 5*(8*n.determinantRoot-4*w+n.leading+n.finalSource)+15*1-42*kind.lowAllowance-31-15*n.leading-20*O<=_
 dsimp[w] at *
 split_ifs at bill<;>omega
def K0S (a w r e i v:ℤ):ℤ:=
 let N:=1-e
 max (3*N+v-2*i) (max (min (a+3*N+e-4*w) (2*N+r+1-2*w))
  (max (3*r-2*a+2*N-e+1)
   (max ((-a-12*w+8*r+10*N-3*e+i+8)/6) ((-4*a-20*w+16*r+19*N-7*e+16)/12))))
def jBH (k r w a e i v ρ:ℤ):Prop:=
 k<=a-2*w\/5*(8*k-4*w+a+e)+15*(1-e)-42*i-31-15*a-20*K0S a w r e i v+
 (if a≠1 then 10 else 0)<=2*ρ
private theorem a7 (a w r e i v N b:ℤ)
 (ee:0<=e/\e<=1) (nn:0<=N) (en:N+e<=1) (ni:i<=N) (vn:0<=v)
 (bl:-i<=b) (bh:b<=2*r+1-a):
 let O:=K0S a w r e i v+N+e-1
 let h:=a+3*N+e-4*w
 let q:=2*a-2*w-r
 let d:=2*(N-w+r)-e-q
 (3*N+v-2*i<=O)/\0<=O/\(h<=O\/h+(b+N)<=2*O)/\d<O/\
 4*q-2*a+h-(b+N)+4*d+3<=6*O/\8*q-5*a+h+8*d+5<=12*O:=by
 let F:=K0S a w r e i v
 let M:=1-e
 have lo:3*M+v-2*i<=F/\min (a+3*M+e-4*w) (2*M+r+1-2*w)<=F/\
   3*r-2*a+2*M-e+1<=F/\
   -a-12*w+8*r+10*M-3*e+i+3<=6*F/\ -4*a-20*w+16*r+19*M-7*e+5<=12*F:=by
  unfold F M K0S
  dsimp only
  omega
 dsimp only
 unfold F M at lo
 omega
theorem jBJ {kind:TerminalSiteKind} {n:TerminalPointNumbers} {ρ:ℤ}
 (pr:TerminalPointRows kind n) (pay:jBG kind n ρ)
 (ext0:kind.isNode=0->0<n.firstNumerator->n.initialSource=0)
 (hz:n.secondNumerator=0):
 let w:=n.secondNumerator-n.firstDirection
 let r:=2*n.terminalDenominator+n.finalSource
 jBH n.determinantRoot r w n.leading n.finalSource kind.lowAllowance kind.threeCredit ρ:=by
 intro w r
 by_cases k:n.determinantRoot<=n.leading-2*w
 ·exact .inl k
 right
 have wh:n.wronskianOrder=2*n.leading-2*w-r:=by
  have p:=pr.polar_eq
  have u:=pr.polar_triangle
  have v:=pr.shift_triangle
  have a:=pr.phi_eq
  have b:=pr.w_eq
  have d:=pr.D_eq
  have f:=pr.second_factor
  have e:=pr.wronskian
  dsimp[w,r] at *
  clear * - k hz p u v a b d f e
  omega
 have ne:kind.isNode<=1:=by cases kind<;>decide
 have l0:0<=kind.isNode:=by cases kind<;>decide
 have jp:kind.lowAllowance<=kind.isNode:=by cases kind<;>decide
 have h:=pr.middle_lower
 have l:=pr.leading_nonneg
 have z:=pr.second_source_simple
 have qe:0<=n.wronskianOrder:=by have:=pr.effective_pole_nonneg;have:=pr.effective_pole_cap;omega
 have en:n.finalSource+kind.isNode<=1:=by
  by_cases j:kind.isNode=1
  ·have o:=pr.originY1 j
   rw[hz,ite_eq_right (by decide)] at o
   omega
  omega
 have vn:0<=kind.threeCredit:=by cases kind<;>decide
 have bh:n.middle<=2*r+1-n.leading:=by
  have h0:=pr.first_factor
  have h1:=pr.second_factor
  have h2:=pr.D_eq
  have h3:=pr.cross_polynomial_nonneg
  have h4:=pr.first_source_simple
  clear * - r h0 h1 h2 h3 h4
  unfold r
  omega
 have sm:=a7 n.leading w r n.finalSource kind.lowAllowance kind.threeCredit kind.isNode
    n.middle (by omega) l0 (by omega) jp vn h bh
 let O:=K0S n.leading w r n.finalSource kind.lowAllowance kind.threeCredit
 have li:jBF n kind.isNode (O+kind.isNode+n.finalSource-1):=by
  unfold jBF
  dsimp only
  rw[wh]
  simpa only [O,w,r,hz,add_zero] using sm.2
 have bill:=(pay _ li (by have:=sm.1;unfold O;omega)).1
 have dd:n.finalSource<=r:=by
  have:=pr.D_eq
  have:=pr.cross_polynomial_nonneg
  have:=pr.second_factor
  have:=pr.uiX
  unfold r
  omega
 have keep:n.leading=0->0<O+kind.isNode+n.finalSource-1:=by
  intro hl
  have ee:=pr.second_source_simple
  unfold O K0S;dsimp only
  omega
 split_ifs at bill ⊢ <;> (dsimp only [O,w,r] at *;omega)
theorem high {kind:TerminalSiteKind} {n:TerminalPointNumbers} {ρ:ℤ}
 (pr:TerminalPointRows kind n) (pay:jBG kind n ρ)
 (pos:0<n.secondNumerator):
 let w:=n.secondNumerator-n.firstDirection
 let r:=2*n.terminalDenominator+n.finalSource
 r<w->w=2*n.secondNumerator+n.leading-r →
 SH n.determinantRoot r w n.leading n.finalSource kind.lowAllowance kind.threeCredit ρ:=by
 intro w r hw he
 have sh:=kz4 pr
 have qr:n.wronskianOrder=r:=by
  have cp:n.crossPolynomial<n.secondNumerator:=lt_of_not_ge fun h=>not_le.mpr hw (sh.atFar pos h).2
  rw[pr.wronskian,(sh.cross pos).1 cp]
  exact sh.pay.symm
 have ne:kind.isNode=n.finalSource:=by
  have o:kind.isNode=0\/kind.isNode=1:=by cases kind<;>decide
  rcases o with o|o
  ·exact o.trans (pr.exteriorY1 o pos).symm
  rw[o,pr.originY1 o,if_pos pos]
 have l0:0<=kind.isNode/\kind.isNode<=1:=by cases kind<;>decide
 have jp:kind.lowAllowance<=kind.isNode:=by cases kind<;>decide
 have h:=pr.middle_lower
 have l:=pr.leading_nonneg
 have vn:0<=kind.threeCredit:=by cases kind<;>decide
 have eligible (O:ℤ) (nn:0<=O) (en:2*r-w+1+n.finalSource-n.leading<=O):jBF n kind.isNode O:=by
  unfold jBF
  rw[qr]
  clear * - l0 ne jp h l hw he pos nn en
  dsimp only[w,r] at *
  constructor<;>omega
 constructor
 ·let O:=HighLimit n.leading w r n.finalSource kind.lowAllowance kind.threeCredit
  have lo:2*r-w+1+n.finalSource-n.leading<=O/\3*n.finalSource+kind.threeCredit-2*kind.lowAllowance<=O:=by
   unfold O HighLimit
   omega
  have bill:=(pay _ (eligible O (by omega) lo.1) (by omega)).1
  rw[ne] at bill
  simp only [eq_self,or_true,true_or,and_true] at bill
  unfold O at bill
  unfold w r at *
  split_ifs at bill ⊢ <;> omega
 constructor
 ·intro x y
  have bill:=(pay _ (eligible 0 (by decide) (by omega)) (by omega)).2 rfl
  rw[ne] at bill
  exact bill
 intro fe il al hot
 have vc:kind.threeCredit=0:=by
  have z:kind≠.three:=fun eq=>by have:=pr.three_leading eq;omega
  clear * - z
  cases kind <;> first|rfl|contradiction
 have aj:2*n.middle<=4*n.secondNumerator+4*r-5*w:=by
  have cp:n.crossPolynomial<n.secondNumerator:=lt_of_not_ge fun u=>not_le.mpr hw (sh.atFar pos u).2
  have gg:=(sh.cross pos).1 cp
  have ur:=sh.pay
  have shift:=sh.shift
  have mp:=sh.midpay
  have wr:=sh.wr
  have pa:=sh.parity
  have em:=pr.effective_pole_nonneg
  clear * - gg ur shift mp wr pa hot he il h fe hw em
  unfold r w at *
  omega
 have bill:=(pay 3 (eligible 3 (by decide) (by omega)) (by omega)).1
 rw[if_pos (show n.leading≠1/\((0:ℤ)<3\/kind.isNode=n.finalSource\/1<n.leading) by omega)] at bill
 clear * - bill aj h he il ne fe
 unfold r w at *
 omega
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
 pole:0<=T/\T%2=0/\(T>0->v=0)/\(u=0\/(u=1/\3<=a/\1<=k+i/\2<=r+i))/\
  (u=1->T%4=2)/\(u=0->T%4=0)
 floor:8*k-4*w-34-31*i+a+e<=ρ
 large:0<8*k-4*w-34-31*i->5*(8*k-4*w-34-31*i)-40*r+66<=3*(ρ+8*T+4*u)
 fixed:0<T->5*(8*k-4*w+a+e)-18*T+10*u<=ρ
 fixed67:0<T->5*(8*k-4*w+a+e)-4*T+10*u+48*i-28<=ρ
 tight:G=0->2*w-2*i<=a/\a<=2*r+1+i
 zero:G=0->T=0->0<=8*k-4*w-34-31*i+a+e →
  5*(8*k-4*w+a+e)-40*r+10*a-2<=3*(ρ+34+31*i)
 mid:0<G->r+i<w->r-e<2*(w-G-i)->0<=8*k-4*w-34-31*i+a+e →
  5*(8*k-4*w-34-31*i)-20*r+10*w-5*a+66<=3*(ρ+8*T)
 direct:0<G->r+i<w->T=0->e=0->34<=8*k-4*w+a+e →
  5*(8*k-4*w+a+e)-104-20*(2*r-w)-10*a<=3*ρ
 litZ:G=0->T=0->uct.SZ k r w a e i v ρ
 litZ67:G=0->T=0->uct.jBH k r w a e i v ρ
 litH:0<G->r<w->w=2*G+a-r->T=0->uct.SH k r w a e i v ρ
theorem Reserve53.raw {ρ:ℤ} (pos:0<=ρ): Reserve53 0 0 0 0 0 0 0 0 ρ 0 0:=by
 constructor<;>intros<;>(first|omega|left;omega)
theorem jBK {i a h u y g G e p m k w r:ℤ} (s:uuC i a h u y g G e p m k w r)
  (z:G=0):2*w-2*i<=a/\a<=2*r+1+i:=by
 have wk:=(s.atZero z).1
 have low:=s.low
 have pol:=s.poly
 have fac:=s.factor
 have pay:=s.pay
 have num:=s.num
 have mid:=s.mid
 have tr:=s.triP
 have org:=s.org
 have bk:=(s.basic z.ge).2.1
 clear * - z wk low pol fac pay num mid tr org bk
 omega
private theorem a8 {A B R due P:ℕ} {ρ:ℤ}
  (paid:((min ((R-due)+(if due<=R then uiW R A B else 0))
   ((R-due)+4*(R-due+34-9*P)):ℕ):ℤ)<=ρ) :
  (R:ℤ)-due<=ρ/\(due<=R →
  5*((R:ℤ)-due)+2*due+18-20*B-10*A<=3*ρ\/15*((R:ℤ)-due)+408-108*P<=3*ρ):=by
 refine ⟨by omega,fun ok=>?_⟩
 rw[ite_eq_left ok] at paid
 unfold uiW at paid
 omega
private theorem a9 {A B R N P:ℕ} {a h k r w e i d G ρ:ℤ}
  (low:i=0\/i=1) (rn:0<=r) (lead:0<=a) (src:e=0\/e=1)
  (add:a+h<=2*r+1) (hm: -i<=h) (dn:0<=d) (pole:(P:ℤ)=2*d)
  (aa:(A:ℤ)=a+4*d-2*(d%2)) (bb:(B:ℤ)=h+2*d+N)
  (ro:(R:ℤ)=11*N+8*k-4*w+a+e+16*d+2*(d%2))
  (pm:0<G->r+i<w->r-e<2*(w-G-i)->2*h+w<=2*r/\w<=2*r+i)
  (paid:let due:=34+11*N+31*i.toNat+8*P
     ((min ((R-due)+(if due<=R then uiW R A B else 0))
      ((R-due)+4*(R-due+34-9*P)):ℕ):ℤ)<=ρ) :
  8*k-4*w-34-31*i+a+e<=ρ /\
  (0<8*k-4*w-34-31*i->5*(8*k-4*w-34-31*i)-40*r+66<=3*(ρ+8*P+4*(d%2)))/\
  (P=0->0<=8*k-4*w-34-31*i+a+e →
   5*(8*k-4*w+a+e)-40*r+10*a-2<=3*(ρ+34+31*i))/\
  (0<G->r+i<w->r-e<2*(w-G-i)->0<=8*k-4*w-34-31*i+a+e →
   5*(8*k-4*w-34-31*i)-20*r+10*w-5*a+66<=3*(ρ+8*P)):=by
 let due:=34+11*N+31*i.toNat+8*P
 have hd:(due:ℤ)=34+11*N+31*i+8*P:=by unfold due;omega
 have paid':((min ((R-due)+(if due<=R then uiW R A B else 0))
      ((R-due)+4*(R-due+34-9*P)):ℕ):ℤ)<=ρ:=paid
 clear paid
 obtain ⟨base,more⟩:=a8 paid'
 have da:0<=d%2:=by omega
 have ee:0<=e:=by omega
 have ia:0<=i:=by omega
 have iu:i<=1:=by omega
 have sn:0<=(N:ℤ):=by omega
 have pn:0<=(P:ℤ):=by omega
 have a0:a<=2*r+1+i:=by
  have h0: -i<=h:=hm
  omega
 clear paid' low src dn hm
 have floor:8*k-4*w-34-31*i+a+e<=ρ:=by linarith only[hd,base,ro,pole,da]
 refine ⟨floor,?_,?_,?_⟩
 ·intro pos
  have ok:due<=R:=by omega
  rcases more ok with cash|cap
  ·linarith only[cash,ro,hd,pole,da,lead,ee,add,aa,bb,ia,sn]
  ·linarith only[cap,floor,ro,hd,pole,da,lead,ee,pos,rn]
 ·intro z hi
  have ok:due<=R:=by omega
  have zz:(P:ℤ)=0:=by omega
  rcases more ok with cash|cap
  ·linarith only[cash,ro,hd,pole,da,add,aa,bb,sn,zz]
  ·linarith only[cap,ro,hd,pole,da,zz,a0,rn,iu,hi]
 intro gp up bill hi
 obtain ⟨mh,wc⟩:=pm gp up bill
 have ok:due<=R:=by omega
 rcases more ok with cash|cap
 ·linarith only[cash,ro,hd,pole,da,ee,mh,aa,bb,ia,sn]
 ·linarith only[cap,floor,ro,hd,pole,da,ee,wc,iu,lead,hi]
def up7 (kind:TerminalSiteKind) (n:TerminalPointNumbers) (c p ρ:ℤ):Prop:=
 ∀d m:ℤ,c=0->p=2*d->0<=d->(0<d->kind.threeCredit=0) →
  (d%2=1->4*d+d%2<=n.leading/\2*d+d%2<=n.middle+kind.lowAllowance/\
   2*d+d%2<=n.determinantRoot+kind.lowAllowance) →
  uuC kind.lowAllowance (n.leading-4*d+2*(d%2)) (n.middle-2*d)
   (n.firstCoefficient-3*d+d%2) n.initialSource n.firstNumerator n.secondNumerator n.finalSource
   n.crossPolynomial m (n.determinantRoot-2*d)
   (n.secondNumerator-n.firstDirection-d+d%2) (2*n.terminalDenominator+n.finalSource-3*d+d%2) →
  Reserve53 (n.determinantRoot-2*d) (2*n.terminalDenominator+n.finalSource-3*d+d%2)
   (n.secondNumerator-n.firstDirection-d+d%2) n.finalSource kind.threeCredit kind.lowAllowance
   (n.leading-4*d+2*(d%2)) n.secondNumerator ρ (2*d) (d%2)
theorem up7.free {kind:TerminalSiteKind} {n:TerminalPointNumbers} {ρ:ℤ}
  (pr:TerminalPointRows kind n) (d:up7 kind n 0 0 ρ):
  Reserve53 n.determinantRoot (2*n.terminalDenominator+n.finalSource) (n.secondNumerator-n.firstDirection)
   n.finalSource kind.threeCredit kind.lowAllowance n.leading n.secondNumerator ρ 0 0:=by
 have sh:=kz4 pr
 specialize d 0 n.effectivePole rfl rfl (by decide) (by intro h;omega) (by intro h;omega)
 simpa using d (by simpa using sh)
theorem up7.fixed {kind:TerminalSiteKind} {n:TerminalPointNumbers} {ρ d B m:ℤ}
  (pr:TerminalPointRows kind n) (raw:uuB d kind n B m) (pay:up7 kind n 0 (2*d) ρ):
  Reserve53 (n.determinantRoot-2*d) (2*n.terminalDenominator+n.finalSource-3*d+d%2)
   (n.secondNumerator-n.firstDirection-d+d%2) n.finalSource kind.threeCredit kind.lowAllowance
   (n.leading-4*d+2*(d%2)) n.secondNumerator ρ (2*d) (d%2):=
 pay d _ rfl rfl (le_trans (by decide) raw.pos) (fun _=>raw.three)
  (fun _=>⟨raw.a,raw.b,raw.det⟩) (raw.normalize pr)
private theorem ab {n:TerminalPointNumbers} {kind:TerminalSiteKind}
  {x:L} {A B:Polynomial L} {R c p N ρ:ℕ} (bn:B≠0)
  (pr:TerminalPointRows kind n)
  (aa:(A.rootMultiplicity x:ℤ)=n.leading) (bb:(B.rootMultiplicity x:ℤ)=n.middle+N)
  (ro:(R:ℤ)=11*(N:ℤ)+n.leading+n.finalSource+4*n.resultantDirection)
  (ni:kind.lowAllowance<=N)
  (guard:uqw x A B R (34+11*N+31*kind.lowAllowance.toNat+20*c+8*p) (9*p)<=ρ)
  (pole:p≠0->u02 R c p kind.lowAllowance.toNat<=ρ)
  (meter:c=0->p=0->uct.jBG kind n ρ)
  (direct:kz6 kind n c p ρ)
  (aj:kind.isNode=0->0<n.firstNumerator->n.initialSource=0):up7 kind n c p ρ:=by
 intro d m c0 p2 dn v0 odd sh
 have cp:c=0:=Int.ofNat_eq_zero.mp c0
 have de:=pr.det_eq
 have sr:=pr.S_eq
 have rn:=(sh.basic pr.second_numerator_nonneg).1
 have add: n.leading-4*d+2*(d%2)+(n.middle-2*d)<=
   2*(2*n.terminalDenominator+n.finalSource-3*d+d%2)+1:=by
  have eq:=sh.factor
  have ur:=sh.pay
  have poly:=sh.poly
  have org:=sh.org
  clear * - eq ur poly org
  omega
 simp only[uqw,kqx,upW,ite_eq_right bn,cp,mul_zero,add_zero] at guard
 have po:=a9 (A:=A.rootMultiplicity x) (B:=B.rootMultiplicity x) (R:=R) (N:=N)
  (ρ:=(ρ:ℤ)) (k:=n.determinantRoot-2*d) (i:=kind.lowAllowance) (d:=d)
  sh.low rn sh.lead sh.src add sh.mid dn p2 (by clear * - aa;omega) (by clear * - bb;omega)
  (by clear * - ro sr de;omega) (kz7 sh) (Int.ofNat_le.mpr guard)
 obtain ⟨floor,large,z,mid⟩:=po
 rw[p2] at large mid
 refine ⟨by omega,?_,floor,large,?_,?_,jBK sh,fun _ h=>z (by omega),mid,?_,?_,?_,?_⟩
 ·have lo:=sh.low
  clear * - add odd v0 dn lo
  refine ⟨by omega,by omega,fun h=>v0 (by omega),?_,by omega,by omega⟩
  by_cases h:d%2=1
  ·have:=odd h
   right
   omega
  left
  omega
 ·intro hp
  have hn:p≠0:=by omega
  have h:=pole hn
  rw[u02,ite_eq_right hn,cp] at h
  clear * - ro sr de p2 h ni
  omega
 ·intro hp
  have hn:p≠0:=by omega
  have h:=pole hn
  rw[u02,ite_eq_right hn,cp] at h
  clear * - ro sr de p2 h ni
  omega
 ·intro gp up zz fe hi
  have dz:d=0:=by omega
  subst d
  simp only[Int.zero_emod,mul_zero,sub_zero,add_zero] at up hi ⊢
  exact direct c0 (by omega) gp up fe hi
 ·intro z t
  have dz:d=0:=by omega
  have l:=uct.zero pr (meter cp (by omega)) aj z
  subst d
  simpa only [Int.zero_emod,mul_zero,sub_zero,add_zero] using l
 ·intro z t
  have dz:d=0:=by omega
  have l:=uct.jBJ pr (meter cp (by omega)) aj z
  subst d
  simpa only [Int.zero_emod,mul_zero,sub_zero,add_zero] using l
 ·intro gp hw he ht
  have dz:d=0:=by omega
  subst d
  simp only[Int.zero_emod,mul_zero,sub_zero,add_zero] at hw he ⊢
  exact uct.high pr (meter cp (by omega)) gp hw he
theorem NativeAlphaData.TerminalData.utH {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} {A:NativeAlphaData s p q R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r:K[X]}
  (data:A.TerminalData B r)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (cut pole:K[X]) (x:L) {kind:TerminalSiteKind} (atSite:TerminalSiteAt D x kind)
  {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m))
  (bn:D.gj 1≠0) (qn:q≠0)
  (direct:kz6 kind (data.pointNumbers x m) (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole)))
   (uhB D cut pole x))
  : up7 kind (data.pointNumbers x m) (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole)))
   (uhB D cut pole x):=by
 let n:=data.pointNumbers x m
 have ro:ord x (ext (planeMap D.ResY))=11*ord x (ext (planeMap Ndom))+n.leading+n.finalSource+
   4*n.resultantDirection:=data.resultant_order p2 q2 r2 x
 have aa:ord x (ext (planeMap (D.gj 2)))=n.leading:=rfl
 have bb:ord x (ext (planeMap (D.gj 1)))=n.middle+ord x (ext (planeMap Ndom)):=by
  change _=_-_+_
  exact (sub_add_cancel _ _).symm
 obtain ⟨node,low,_⟩:=atSite.site_values
 rw[ucj] at aa
 rw[ucj,ucj] at bb ro
 rw[ucj,ucj] at direct ⊢
 have nb:(D.gj 1).map jK≠0:=fun h=>bn ((Polynomial.map_injective jK (jK).injective) (by simpa using h))
 rw[ucj] at node
 have ni:kind.lowAllowance<=kind.isNode:=by cases kind<;>decide
 have aj:kind.isNode=0->0<(data.pointNumbers x m).firstNumerator->(data.pointNumbers x m).initialSource=0:=by
  intro away ha
  have loc:Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.layer.locator
  have cp:IsCoprime A.G A.layer.den:=by
   obtain ⟨u,v,h⟩:=A.layer.coprime
   let iv:=C A.gamma⁻¹
   have unit:iv*C A.gamma=1:=by rw[show iv=C A.gamma⁻¹ from rfl,←C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
   refine ⟨u*iv,v-u*iv*A.nu,?_⟩
   unfold NativeAlphaData.G k3u
   calc
    _=u*(iv*C A.gamma)*A.layer.num+v*A.layer.den:=by ring
    _=_:=by rw[unit,mul_one,h]
  have mn:Ndom≠0:=by
   intro z
   have h:=udu
   rw[z,natDegree_zero] at h
   omega
  have O:ord x (ext (planeMap Ndom))=0:=atSite.site_values.1.trans away
  change 0<ord x (ext (planeMap A.G)) at ha
  change ord x (ext (planeMap A.Y))=0
  rw[ucj] at ha O ⊢
  have gm:(A.G.map jK).eval x=0:=by
   by_contra nx
   rw[rootMultiplicity_eq_zero nx,Nat.cast_zero] at ha
   exact lt_irrefl _ ha
  have dm:(A.layer.den.map jK).eval x≠0:=by
   intro en
   obtain ⟨u,v,h⟩:=cp.map (Polynomial.mapRingHom jK)
   have H:=congrArg (eval x) h
   change (u*A.G.map jK+v*A.layer.den.map jK).eval x=(1:L[X]).eval x at H
   simp only[eval_add,eval_mul,eval_one,gm,en,mul_zero,add_zero] at H
   exact zero_ne_one H
  have mm:(Ndom.map jK).eval x≠0:=by
   intro z
   have u:=(rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr mn)).mpr z
   omega
  have ym:(A.Y.map jK).eval x≠0:=by
   intro z
   have H:=congrArg (fun p:K[X]=> (p.map jK).eval x) loc
   simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,eval_mul,eval_pow,eval_add,
    z,gm,mul_zero,zero_pow (by decide:(4:ℕ)≠0),add_zero] at H
   exact mul_ne_zero mm (pow_ne_zero 4 dm) H
  rw[rootMultiplicity_eq_zero ym,Nat.cast_zero]
 apply ab nb pr aa bb ro (ni.trans node.ge) _ _ (uct.income data bn qn p2 q2 r2 cut pole atSite pr) direct aj
 ·unfold uhB
  rw[low]
  exact le_max_left _ _
 intro pn
 unfold uhB
 rw[low,ite_eq_right (by simp[pn])]
 exact le_trans (le_max_left _ _) (le_max_right _ _)
set_option maxHeartbeats 2500000 in
theorem NativeAlphaData.TerminalData.bonus75 {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} {A:NativeAlphaData s p q R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r:K[X]}
  (data:A.TerminalData B r)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (cut pole:K[X]) (x:L) {kind:TerminalSiteKind} (atSite:TerminalSiteAt D x kind)
  {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m))
  (bn:D.gj 1≠0) (qn:q≠0)
  (hc:ord x (ext (planeMap cut))=0) (hp:ord x (ext (planeMap pole))=0)
  (rs:Reserve53 (data.pointNumbers x m).determinantRoot
    (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource)
    ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection)
    (data.pointNumbers x m).finalSource kind.threeCredit kind.lowAllowance (data.pointNumbers x m).leading
    (data.pointNumbers x m).secondNumerator (uhB D cut pole x) 0 0) :
  let n:=data.pointNumbers x m
  n.secondNumerator=0->2*n.terminalDenominator+n.finalSource=0 →
  n.secondNumerator-n.firstDirection=0->kind.lowAllowance=0->kind.threeCredit=0 →
  (n.determinantRoot=2->6<=(uhB D cut pole x:ℤ))/\(n.determinantRoot=4->37<=(uhB D cut pole x:ℤ)):=by
 intro n hz hr hw hi hv
 have ro:ord x (ext (planeMap D.ResY))=11*ord x (ext (planeMap Ndom))+n.leading+n.finalSource+
   4*n.resultantDirection:=data.resultant_order p2 q2 r2 x
 have aa:ord x (ext (planeMap (D.gj 2)))=n.leading:=rfl
 have bb:ord x (ext (planeMap (D.gj 1)))=n.middle+ord x (ext (planeMap Ndom)):=by
  change _=_-_+_
  exact (sub_add_cancel _ _).symm
 obtain ⟨node,low,_⟩:=atSite.site_values
 rw[ucj] at aa
 rw[ucj,ucj] at bb ro
 rw[ucj] at hc hp
 have nb:(D.gj 1).map jK≠0:=fun h=>bn ((Polynomial.map_injective jK (jK).injective) (by simpa using h))
 rw[ucj] at node
 have ni:kind.lowAllowance<=kind.isNode:=by cases kind<;>decide
 have aj:kind.isNode=0->0<(data.pointNumbers x m).firstNumerator->(data.pointNumbers x m).initialSource=0:=by
  intro away ha
  have loc:Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.layer.locator
  have cp:IsCoprime A.G A.layer.den:=by
   obtain ⟨u,v,h⟩:=A.layer.coprime
   let iv:=C A.gamma⁻¹
   have unit:iv*C A.gamma=1:=by rw[show iv=C A.gamma⁻¹ from rfl,←C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
   refine ⟨u*iv,v-u*iv*A.nu,?_⟩
   unfold NativeAlphaData.G k3u
   calc
    _=u*(iv*C A.gamma)*A.layer.num+v*A.layer.den:=by ring
    _=_:=by rw[unit,mul_one,h]
  have mn:Ndom≠0:=by
   intro z
   have h:=udu
   rw[z,natDegree_zero] at h
   omega
  have O:ord x (ext (planeMap Ndom))=0:=atSite.site_values.1.trans away
  change 0<ord x (ext (planeMap A.G)) at ha
  change ord x (ext (planeMap A.Y))=0
  rw[ucj] at ha O ⊢
  have gm:(A.G.map jK).eval x=0:=by
   by_contra nx
   rw[rootMultiplicity_eq_zero nx,Nat.cast_zero] at ha
   exact lt_irrefl _ ha
  have dm:(A.layer.den.map jK).eval x≠0:=by
   intro en
   obtain ⟨u,v,h⟩:=cp.map (Polynomial.mapRingHom jK)
   have H:=congrArg (eval x) h
   change (u*A.G.map jK+v*A.layer.den.map jK).eval x=(1:L[X]).eval x at H
   simp only[eval_add,eval_mul,eval_one,gm,en,mul_zero,add_zero] at H
   exact zero_ne_one H
  have mm:(Ndom.map jK).eval x≠0:=by
   intro z
   have u:=(rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr mn)).mpr z
   omega
  have ym:(A.Y.map jK).eval x≠0:=by
   intro z
   have H:=congrArg (fun p:K[X]=> (p.map jK).eval x) loc
   simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,eval_mul,eval_pow,eval_add,
    z,gm,mul_zero,zero_pow (by decide:(4:ℕ)≠0),add_zero] at H
   exact mul_ne_zero mm (pow_ne_zero 4 dm) H
  rw[rootMultiplicity_eq_zero ym,Nat.cast_zero]
 have tight:=rs.tight hz
 have lit:=rs.litZ67 hz rfl
 have ey:n.finalSource=0:=by
  have es:=pr.second_source_simple
  change n.finalSource=0\/n.finalSource=1 at es
  omega
 have ak:n.leading=0\/n.leading=1:=by
  change 2*(n.secondNumerator-n.firstDirection)-2*kind.lowAllowance<=n.leading/\
    n.leading<=2*(2*n.terminalDenominator+n.finalSource)+1+kind.lowAllowance at tight
  omega
 change uct.jBH n.determinantRoot (2*n.terminalDenominator+n.finalSource)
   (n.secondNumerator-n.firstDirection) n.leading n.finalSource kind.lowAllowance kind.threeCredit
   (uhB D cut pole x) at lit
 rw[hr,hw,hi,hv,ey] at lit
 constructor
 ·intro h2
  rcases ak with az|au
  ·rw[az,h2] at lit
   norm_num[uct.jBH,uct.K0S] at lit
   omega
  have am:n.middle=0/\n.initialSource=1/\0<n.firstNumerator:=by
   change TerminalPointRows kind n at pr
   have p:=pr.polar_eq
   have u:=pr.polar_triangle
   have v:=pr.shift_triangle
   have a:=pr.phi_eq
   have b:=pr.w_eq
   have d:=pr.D_eq
   have f:=pr.second_factor
   have ee:=pr.wronskian
   have cp:=pr.cross_polynomial_nonneg
   have mf:=pr.first_factor
   have ao:=pr.first_source_simple
   have ml:=pr.middle_lower
   clear * - h2 au hz hr hw hi ey p u v a b d f ee cp mf ao ml
   omega
  have one:kind.isNode=1:=by
   have ne:kind.isNode≠0:=fun z=>by
    have eq:n.initialSource=0:=aj z am.2.2
    omega
   cases kind<;>simp_all only[TerminalSiteKind.isNode]<;>omega
  change TerminalPointRows kind n at pr
  have rd:=pr.S_eq
  have de:=pr.det_eq
  have rr:rootMultiplicity x (D.ResY.map jK)=28:=by omega
  have ma:rootMultiplicity x ((D.gj 2).map jK)=1:=by omega
  have mb:rootMultiplicity x ((D.gj 1).map jK)=1:=by omega
  have cn:rootMultiplicity x (cut.map jK)=0:=by omega
  have pn:rootMultiplicity x (pole.map jK)=0:=by omega
  have nn:rootMultiplicity x (Ndom.map jK)=1:=by omega
  apply Int.ofNat_le.mpr
  unfold uhB
  apply le_trans _ (le_max_right _ _)
  apply le_trans _ (le_max_right _ _)
  rw[if_pos ⟨cn,pn⟩,low,hi,nn,rr]
  unfold uct.cash
  apply le_trans _ (le_max_right _ _)
  simp[uct.kJG,ma,mb]
 intro h4
 rcases ak with h|h <;>rw[h,h4] at lit <;>norm_num[uct.jBH,uct.K0S] at lit <;>omega
