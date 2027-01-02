import ProximityPrize.SubmissionBinaryLower.PayD53
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Fl Hv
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
attribute [local irreducible] jF
noncomputable section
namespace uct
section
open VE lY.pX
local notation "∂" => rationalDerivative
variable {D:kA} {s:pX D} {p q r:K[X]} {R T:E} {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
lemma nz {u:K[X]} (a:u≠0):ji u≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr a
lemma nzL {u:K[X]} (a:u≠0):ext (ji u)≠0:=(_root_.map_ne_zero ext).mpr (nz a)
lemma wr (i j:Fin 3) {z:K[X]} (e:z^2=(D.gj i*D.gj j).derivative):
 ∂ (ext (ji (D.gj i))*ext (ji (D.gj j)))=ext (ji z)^2:=by
 rw[←map_mul,←map_mul,uh8,ufU,
  ←e,map_pow,map_pow]
lemma i6h (s:pX D):∂ (Ec s)=dut s:=by
 let δ:=s.p.comp (Polynomial.X^2)
 have b:δ≠0:=fun z=> s.hp ((uhb _).mp z)
 have a:=nz b
 change ∂ (ji s.R/ji δ)=ji s.R.derivative/ji δ
 rw[uv7 _ _ a,ufU,
  ufU,show δ.derivative=0 from uif s.p,
  map_zero,mul_zero,add_zero]
 field_simp
lemma aXr (s:pX D) (P:EL):
 form D.f1 P=ext (ji (D.gj 2))*P^4+ext (ji (D.gj 1))*P^2+ext (ji (D.gj 0)):=by
 rw[form,(unF s).1]
 simp only[quartic,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
  Polynomial.map_X,eval_add,eval_mul,eval_C,eval_pow,eval_X]
lemma hfV (s:pX D):form D.f1 (ext (Ec s))=
  ext ((D.f1.map ji).eval (Ec s)):=by
 rw[aXr s,(unF s).1]
 simp only[quartic,eval_add,eval_mul,eval_C,eval_pow,eval_X,map_add,map_mul,map_pow]
lemma jmq (s:pX D) (P:EL):
 form D.f0 P=(P+ext (Ec s))*∂ (form D.f1 P)+∂ (ext (Ec s))*form D.f1 P:=by
 have t:∂ (P^4)=0:=by rw[show P^4=(P^2)^2 by ring,uhJ]
 rw[form,(unF s).2,aXr s]
 simp only[quartic,(unF s).1,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
  Polynomial.map_pow,Polynomial.map_X,eval_add,eval_mul,eval_C,eval_pow,eval_X]
 simp only[ufR,TA,t,uhJ,
  uh8,ufU,i6h,mul_zero,add_zero]
lemma jlX (s:pX D) (P:EL):
 aG3 D P=∂ (ext (ji (D.gj 1))*(ext (Ec s)+P)):=by
 have a:D.f0.coeff 2=(D.Pj 1).comp (Polynomial.X^2):=D.uvp 1
 rw[aG3,mul_add,ufR,←map_mul,uh8,
  us8 s,a]
lemma jaa (s:pX D) {P:EL} (e:form D.f0 P=form D.f1 P*∂ P):
 (ext (Ec s)+P)*∂ (form D.f1 P)=form D.f1 P*∂ (ext (Ec s)+P):=by
 rw[jmq s P,add_comm P] at e
 rw[ufR]
 linear_combination e-form D.f1 P*(CharTwo.add_self_eq_zero (∂ (ext (Ec s))))
lemma i7Q (data:A.OR B r) (f:q≠0) (x:L):
 let v:=∂ (ext (ji (D.gj 1))*(ext (Ec s)+ext (ji p)/ext (ji q)))
 v≠0/\ord x v=2*(ord x (ext (ji jF))+ord x (ext R)-
  ord x (ext (ji A.G))+ord x (ext A.P)):=by
 have m:ji q=A.lU.next*(ji A.G)^2:=A.lU.wronskian
 have n:ji A.G≠0:=fun z=> nz f (by rw[m,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have a (u:E) (hn:u≠0):ext u≠0:=(_root_.map_ne_zero ext).mpr hn
 have g:=a _ n
 have k:=nzL (C_ne_zero.mpr A.gamma_ne)
 have b:=nzL (show jF≠0 by
  intro z
  have h:=UZ
  rw[z,natDegree_zero] at h
  omega)
 have c:ext A.P≠0:=by
  apply a
  intro z
  have e:=A.aIC B
  rw[z] at e
  exact mul_ne_zero B.next_ne (pow_ne_zero 2 (nz data.a2g)) e.symm
 have j:=a _ data.am0
 have d:∂ (ji (D.gj 1)*(Ec s+ji p/ji q))=
   (ji (C A.gamma)*ji jF*R/ji A.G*A.P)^2:=by
  rw[mul_add,ufR,rationalDerivative,rationalDerivative,(A.cMT f).1,
   add_pow_char _ _ 2,add_comm,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have z:=congrArg ext d
 rw[←uh8,map_mul,map_add,map_div₀ ext (ji p) (ji q),map_pow,
  map_mul ext _ A.P,map_div₀ ext _ (ji A.G),map_mul ext _ R,map_mul ext _ (ji jF)] at z
 dsimp only
 rw[z]
 have u:=mul_ne_zero k b
 have w:=mul_ne_zero u j
 have i:=div_ne_zero w g
 have l:=mul_ne_zero i c
 refine⟨pow_ne_zero 2 l,?_⟩
 rw[tI x l,sC x i c,Xq x w g,sC x u j,sC x k b,uiZ]
 simp only[zero_add,Nat.cast_ofNat]
def aW4 (n:TerminalPointNumbers) (N O:ℤ):Prop:=
 let a:=n.leading
 let w:=n.secondNumerator-n.firstDirection
 let e:=n.finalSource
 let r:=2*n.terminalDenominator+e
 let q:=n.wronskianOrder
 let h:=a+3*N+e-4*w
 let d:=2*(N+n.secondNumerator-w+r)-e-q
 0≤O/\(h≤O\/h+(n.middle+N)≤2*O)/\d<O ∧
 4*q-2*a+h-(n.middle+N)+4*d+3≤6*O/\8*q-5*a+h+8*d+5≤12*O
lemma valid (data:A.OR B r) (v:D.gj 1≠0) (N:q≠0)
 (p2:p^2=(D.gj 2*D.gj 0).derivative) (W:q^2=(D.gj 2*D.gj 1).derivative)
 {x:L} {a:oY} (b:ax8 D x a)
 {m:ℤ} (k:aaH a (data.Em x m))
 {O:ℕ} (M:3*a.isNode+a.RO-2*a.qW≤max 1 (O:ℤ))
 (h:aW4 (data.Em x m) a.isNode O):Valid D x O:=by
 let n:=data.Em x m
 obtain⟨j,S,o⟩:=b.aiF
 have u:ord x (ext (ji (D.gj 2)))=n.leading:=rfl
 have y:ord x (ext (ji (D.gj 1)))=n.middle+a.isNode:=by
  rw[←j];exact(sub_add_cancel _ _).symm
 have Q:ord x (ext (ji q))=n.wronskianOrder:=rfl
 have l:=data.cLB x
 dsimp only at l
 rw[←hfV s,j] at l
 let J:=n.leading+3*a.isNode+n.finalSource-4*(n.secondNumerator-n.firstDirection)
 have d:ord x (form D.f1 (ext (Ec s)))=J:=by
  rw[l.2]
  change n.leading+3*a.isNode+n.finalSource+4*(n.firstDirection-n.secondNumerator)=_
  dsimp[J];ring
 obtain⟨U,C⟩:=i7Q data N x
 rw[j] at C
 have g:2*(a.isNode+n.firstDirection-n.firstNumerator+n.crossOrder)=
   2*(a.isNode+n.secondNumerator-(n.secondNumerator-n.firstDirection)+
   (2*n.terminalDenominator+n.finalSource))-n.finalSource-n.wronskianOrder:=by
  have w:n.wronskianOrder=n.firstCoefficient+2*n.firstNumerator:=k.wronskian
  have z:n.firstCoefficient=2*n.secondCoefficient+n.finalSource:=k.second_factor
  have t:n.terminalDenominator=n.secondCoefficient+n.crossPolynomial:=k.D_eq
  have c:n.crossOrder=n.secondCoefficient+2*n.crossPolynomial:=k.umD
  clear*-w z t c
  omega
 have f:=C.trans g
 obtain⟨oc,V,T,F,i⟩:=h
 constructor
 ·rw[LD] at j
  unfold uw5
  rw[j,o,S];omega
 refine⟨v,?_⟩
 intro P H e
 have G:=jaa s e
 have R:=l.1
 rw[aXr s] at G H R d ⊢
 rw[jlX s]
 apply bound x (nzL D.GV) (nzL v) (nzL N) (wr 2 1 W) (wr 2 0 p2) G H R U
 ·rw[d,y];exact V
 ·rw[f];exact T
 ·rw[d,u,y,Q,f];exact F
 ·rw[d,u,Q,f];exact i
end
section
open jZ
def a6e (b:oY) (n:TerminalPointNumbers) (ρ:ℤ):Prop:=
 let a:=n.leading
 let w:=n.secondNumerator-n.firstDirection
 let j:=b.qW
 let R:=8*n.determinantRoot-4*w+a+n.finalSource
 ∀ O:ℤ,aW4 n b.isNode O →
 3*b.isNode+b.RO-2*j≤max 1 O →
 5*R+15*b.isNode-42*j-31-15*min a (max 1 (n.middle+b.isNode))-20*O+(if a≠1/\(0<O\/b.isNode=n.finalSource\/1<a) then 10 else 0)≤2*ρ ∧
 (O=0->5*R+35*b.isNode-25-21*j≤ρ)
lemma cxB {D:kA} {s:pX D} {p q r:K[X]} {R T:E} {A:CQ s p q R T}
 {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
 (data:A.OR B r) (U:D.gj 1≠0) (qn:q≠0)
 (p2:p^2=(D.gj 2*D.gj 0).derivative) (N:q^2=(D.gj 2*D.gj 1).derivative)
 (r2:r^2=(D.gj 1*D.gj 0).derivative)
 (jS f:K[X]) {x:L} {b:oY} (d:ax8 D x b)
 {m:ℤ} (k:aaH b (data.Em x m))
 (c:rootMultiplicity x (jS.map jK)=0) (t:rootMultiplicity x (f.map jK)=0):
 a6e b (data.Em x m) (uhB D jS f x):=by
 let n:=data.Em x m
 have P:ord x (ext (ji D.ResY))=11*ord x (ext (ji jF))+n.leading+n.finalSource+
   4*n.resultantDirection:=data.bXl p2 N r2 x
 have J:ord x (ext (ji (D.gj 2)))=n.leading:=rfl
 obtain⟨u,S,_⟩:=d.aiF
 rw[u,LD] at P
 rw[LD] at u J
 have rr:((D.ResY.map jK).rootMultiplicity x:ℤ)=11*b.isNode+
  (8*n.determinantRoot-4*(n.secondNumerator-n.firstDirection)+n.leading+n.finalSource):=by
  have o:n.determinant=2*n.determinantRoot:=k.det_eq
  have sv:n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator:=k.S_eq
  rw[P,sv,o]
  ring
 have V:0≤b.qW:=by cases b<;>decide
 have F:0≤b.isNode:=by cases b<;>decide
 unfold a6e
 intro a w i v O g j
 have y:0≤O:=by have z:=g.1;omega
 have sp:aW4 n b.isNode (O.toNat:ℤ):=by rw[Int.toNat_of_nonneg y];exact g
 have h:=valid data U qn p2 N d k (by rw[Int.toNat_of_nonneg y];exact j) sp
 let GO:=25+20*(jF.map jK).rootMultiplicity x+21*b.qW.toNat
 have e:(GO:ℤ)=25+20*b.isNode+21*b.qW:=by
  unfold GO
  push_cast
  rw[u,Int.toNat_of_nonneg V]
 have G:((D.ResY.map jK).rootMultiplicity x:ℤ)=11*b.isNode+v:=rr
 have W:((cash D x ((D.ResY.map jK).rootMultiplicity x) GO):ℤ)≤(uhB D jS f x:ℤ):=by
  apply Int.ofNat_le.mpr
  unfold uhB
  rw[c,t,S,ite_eq_left (show (0:ℕ)=0/\(0:ℕ)=0 from ⟨rfl,rfl⟩)]
  exact le_trans (le_max_right _ _) (le_max_right _ _)
 constructor
 ·by_cases ok:0<O.toNat\/((D.ResY.map jK).rootMultiplicity x)≠5\/0<((D.gj 2).map jK).rootMultiplicity x\/27≤GO
  case neg=>
   have F:0≤b.isNode:=by cases b<;>decide
   have z:O=0:=by omega
   have ez:b.isNode≠n.finalSource:=by
    intro eq
    have vv:=G
    unfold v at vv
    omega
   have ll:=k.leading_nonneg
   split_ifs <;> omega
  have M:ord x (ext (ji (D.gj 1)))=n.middle+b.isNode:=by
   have H:=d.aiF.1
   rw[←H]
   exact(sub_add_cancel _ _).symm
  rw[LD] at M
  have l:=lki (R:=((D.ResY.map jK).rootMultiplicity x)) (GO:=GO) h (by unfold GO;omega) ok
  rw[J,M,e,G,Int.toNat_of_nonneg y] at l
  change 5*v+15*b.isNode-42*b.qW-31-15*min n.leading (max 1 (n.middle+b.isNode))-20*O+(if n.leading≠1/\(0<O\/b.isNode=n.finalSource\/1<n.leading) then 10 else 0)≤_
  split_ifs at l ⊢<;>omega
 intro z
 rw[z,Int.toNat_zero] at h
 have l:=iEB (R:=((D.ResY.map jK).rootMultiplicity x)) (GO:=GO) h
 rw[e,G] at l
 change 5*v+35*b.isNode-25-21*b.qW≤_
 linarith only[l,W]
def gAr (k r w a e i ρ N O:ℤ):Prop:=
 5*(8*k-4*w+a+e)+15*N-42*i-31-15*a-20*O≤2*ρ
def dyj (a w r i v:ℤ):ℤ:=
 max (max (3+v-2*i) (a+3-4*w)) (max (3*r-2*a+3) (max ((7*a-12*w-4*r+3)/2) (3*a-5*w-2*r+1)))
def byV (a w r e i v:ℤ):ℤ:=max (2*r-w+1+e-a) (3*e+v-2*i)
def SZ (k r w a e i v ρ:ℤ):Prop:=
 k≤a-2*w\/0≤2*a-2*w-r/\(e=1->a≤2*r)/\gAr k r w a e i ρ 1 (dyj a w r i v)
def SH (k r w a e i v ρ:ℤ):Prop:=
 5*(8*k-4*w+a+e)+15*e-42*i-31-15*a-20*byV a w r e i v+(if a≠1 then 10 else 0)≤2*ρ ∧
 (2*r-w+e-a<0->3*e+v-2*i≤1->5*(8*k-4*w+a+e)+35*e-25-21*i≤ρ) ∧
 (e=1->i=0->1<a->2*r-w<a->80*k+5*w+40*a≤4*ρ+90*r+152)
lemma zero {c:oY} {n:TerminalPointNumbers} {ρ:ℤ}
 (g:aaH c n) (pay:a6e c n ρ)
 (y:c.isNode=0->0<n.firstNumerator->n.initialSource=0)
 (t:n.secondNumerator=0):
 let w:=n.secondNumerator-n.firstDirection
 let r:=2*n.terminalDenominator+n.finalSource
 SZ n.determinantRoot r w n.leading n.finalSource c.qW c.RO ρ:=by
 intro w r
 by_cases k:n.determinantRoot≤n.leading-2*w
 ·exact .inl k
 right
 have N:n.wronskianOrder=2*n.leading-2*w-r:=by
  have p:=g.polar_eq
  have u:=g.polar_triangle
  have v:=g.shift_triangle
  have a:=g.amv
  have b:=g.w_eq
  have d:=g.D_eq
  have f:=g.second_factor
  have e:=g.wronskian
  dsimp[w,r] at *
  clear*-k t p u v a b d f e
  omega
 have F:c.isNode≤1:=by cases c<;>decide
 have M:0≤c.isNode:=by cases c<;>decide
 have J:c.qW≤c.isNode:=by cases c<;>decide
 have h:=g.middle_lower
 have l:=g.leading_nonneg
 have z:=g.second_source_simple
 have qe:0≤n.wronskianOrder:=by have:=g.effective_pole_nonneg;have:=g.effective_pole_cap;omega
 refine⟨by omega,?_,?_⟩
 ·intro S
  have s:c.isNode=0:=by
   by_contra C
   have m:c.isNode=0\/c.isNode=1:=by cases c<;>decide
   have B:c.isNode=1:=m.resolve_left C
   have R:=g.originY1 B
   rw[t,ite_eq_right (by decide)] at R
   omega
  have U:w<r:=((b9P g).aW6 t).2.1 S
  have G:=g.wronskian
  have T:=g.second_factor
  have P:=g.D_eq
  have H:=g.cross_polynomial_nonneg
  have D:=g.first_factor
  have A:=g.first_source_simple
  have q:=y s
  clear*-r w N U G T P H D A h J M s q
  unfold r at *
  omega
 have V:n.finalSource+c.qW≤1:=by
  by_cases j:c.isNode=1
  ·have o:=g.originY1 j
   rw[t,ite_eq_right (by decide)] at o
   omega
  omega
 let O:=dyj n.leading w r c.qW c.RO
 have i:3+c.RO-2*c.qW≤O/\n.leading+3-4*w≤O/\3*r-2*n.leading+3≤O ∧
  7*n.leading-12*w-4*r+2≤2*O/\3*n.leading-5*w-2*r+1≤O:=by
  unfold O dyj
  omega
 have vn:0≤c.RO:=by cases c<;>decide
 have W:aW4 n c.isNode (O-1+c.isNode):=by
  unfold aW4
  rw[N]
  have Q:n.finalSource+c.isNode≤1:=by
   by_cases j:c.isNode=1
   ·have o:=g.originY1 j
    rw[t,ite_eq_right (by decide)] at o
    omega
   omega
  clear*-i M F J h l z t V Q vn
  dsimp only[w,r] at *
  constructor<;>omega
 have x:=(pay _ W (by omega)).1
 change 5*(8*n.determinantRoot-4*w+n.leading+n.finalSource)+15*1-42*c.qW-31-15*n.leading-20*O≤_
 dsimp[w] at *
 split_ifs at x<;>omega
def b4i (a w r e i v:ℤ):ℤ:=
 let N:=1-e
 max (3*N+v-2*i) (max (min (a+3*N+e-4*w) (2*N+r+1-2*w))
   (max (3*r-2*a+2*N-e+1)
    (max ((-a-12*w+8*r+10*N-3*e+i+8)/6) ((-4*a-20*w+16*r+19*N-7*e+16)/12))))
def gHI (k r w a e i v ρ:ℤ):Prop:=
 k≤a-2*w\/5*(8*k-4*w+a+e)+15*(1-e)-42*i-31-15*min a (2*r+3-a)-20*b4i a w r e i v+
 (if a≠1 then 10 else 0)≤2*ρ
private lemma jb6 (a w r e i v N b:ℤ)
 (j:0≤e/\e≤1) (m:0≤N) (k:N+e≤1) (l:i≤N) (n:0≤v)
 (g:-i≤b) (f:b≤2*r+1-a):
 let O:=b4i a w r e i v+N+e-1
 let h:=a+3*N+e-4*w
 let q:=2*a-2*w-r
 let d:=2*(N-w+r)-e-q
 (3*N+v-2*i≤O)/\0≤O/\(h≤O\/h+(b+N)≤2*O)/\d<O ∧
 4*q-2*a+h-(b+N)+4*d+3≤6*O/\8*q-5*a+h+8*d+5≤12*O:=by
 let F:=b4i a w r e i v
 let M:=1-e
 have c:3*M+v-2*i≤F/\min (a+3*M+e-4*w) (2*M+r+1-2*w)≤F ∧
     3*r-2*a+2*M-e+1≤F ∧
     -a-12*w+8*r+10*M-3*e+i+3≤6*F ∧ -4*a-20*w+16*r+19*M-7*e+5≤12*F:=by
  unfold F M b4i
  dsimp only
  omega
 dsimp only
 unfold F M at c
 omega
lemma l0g {c:oY} {n:TerminalPointNumbers} {ρ:ℤ}
 (g:aaH c n) (pay:a6e c n ρ)
 (s:c.isNode=0->0<n.firstNumerator->n.initialSource=0)
 (q:n.secondNumerator=0):
 let w:=n.secondNumerator-n.firstDirection
 let r:=2*n.terminalDenominator+n.finalSource
 gHI n.determinantRoot r w n.leading n.finalSource c.qW c.RO ρ:=by
 intro w r
 by_cases k:n.determinantRoot≤n.leading-2*w
 ·exact .inl k
 right
 have P:n.wronskianOrder=2*n.leading-2*w-r:=by
  have p:=g.polar_eq
  have u:=g.polar_triangle
  have v:=g.shift_triangle
  have a:=g.amv
  have b:=g.w_eq
  have d:=g.D_eq
  have f:=g.second_factor
  have e:=g.wronskian
  dsimp[w,r] at *
  clear*-k q p u v a b d f e
  omega
 have U:c.isNode≤1:=by cases c<;>decide
 have J:0≤c.isNode:=by cases c<;>decide
 have H:c.qW≤c.isNode:=by cases c<;>decide
 have h:=g.middle_lower
 have l:=g.leading_nonneg
 have z:=g.second_source_simple
 have V:0≤n.wronskianOrder:=by have:=g.effective_pole_nonneg;have:=g.effective_pole_cap;omega
 have S:n.finalSource+c.isNode≤1:=by
  by_cases j:c.isNode=1
  ·have o:=g.originY1 j
   rw[q,ite_eq_right (by decide)] at o
   omega
  omega
 have N:0≤c.RO:=by cases c<;>decide
 have y:n.middle≤2*r+1-n.leading:=by
  have A:=g.first_factor
  have B:=g.second_factor
  have C:=g.D_eq
  have D:=g.cross_polynomial_nonneg
  have G:=g.first_source_simple
  clear*-r A B C D G
  unfold r
  omega
 have x:=jb6 n.leading w r n.finalSource c.qW c.RO c.isNode
    n.middle (by omega) J (by omega) H N h y
 let O:=b4i n.leading w r n.finalSource c.qW c.RO
 have M:aW4 n c.isNode (O+c.isNode+n.finalSource-1):=by
  unfold aW4
  dsimp only
  rw[P]
  simpa only[O,w,r,q,add_zero] using x.2
 have m:=(pay _ M (by have:=x.1;unfold O;omega)).1
 have Q:n.finalSource≤r:=by
  have:=g.D_eq
  have:=g.cross_polynomial_nonneg
  have:=g.second_factor
  have:=g.uiX
  unfold r
  omega
 have t:n.leading=0->0<O+c.isNode+n.finalSource-1:=by
  intro T
  have R:=g.second_source_simple
  unfold O b4i;dsimp only
  omega
 split_ifs at m ⊢ <;> (dsimp only[O,w,r] at *;omega)
lemma cx6 {a:oY} {n:TerminalPointNumbers} {ρ:ℤ}
 (e:aaH a n) (pay:a6e a n ρ)
 (c:n.secondNumerator=0)
 (r:2*n.terminalDenominator+n.finalSource=3)
 (B:2≤n.secondNumerator-n.firstDirection):
 5≤n.leading/\1≤n.determinantRoot ∧
 40*n.determinantRoot+5*n.leading-60≤ρ:=by
 have b:=b9P e
 have o:n.finalSource=1:=by have:=e.second_source_simple;omega
 have t:a.isNode=0:=by
  have s:=e.originY1
  have A:a.isNode=0\/a.isNode=1:=by cases a <;> decide
  by_contra h
  specialize s (by omega)
  rw[c,if_neg (by decide: ¬(0:ℤ)<0)] at s
  omega
 have d:a.qW=0/\a.RO=0:=by
  clear*-t
  cases a <;> first | exact⟨rfl,rfl⟩ | contradiction
 have D:= (b.aW6 c).2.1 o
 have C:= (b.basic c.ge).2.2
 have z:=b.alW
 have u:=b.pay
 have m:=b.mid
 have l:=b.factor
 have y:=b.org
 have p:=b.poly
 have g:=b.num
 have q:=e.wronskian
 have x:=b.triP
 have v:n.firstDirection= -2:=by omega
 have k:1≤n.determinantRoot:=by omega
 have f:5≤n.leading:=by
  clear*-u m l y p g x v c r d k
  omega
 have w:aW4 n a.isNode 0:=by
  unfold aW4
  clear*-t m l y p g q v c r u o f d
  constructor<;>omega
 have j:=(pay 0 w (by omega)).2 rfl
 exact⟨f,k,by omega⟩
lemma high {a:oY} {n:TerminalPointNumbers} {ρ:ℤ}
 (f:aaH a n) (pay:a6e a n ρ)
 (d:0<n.secondNumerator):
 let w:=n.secondNumerator-n.firstDirection
 let r:=2*n.terminalDenominator+n.finalSource
 r<w->w=2*n.secondNumerator+n.leading-r →
 SH n.determinantRoot r w n.leading n.finalSource a.qW a.RO ρ:=by
 intro w r j p
 have e:=b9P f
 have J:n.wronskianOrder=r:=by
  have m:n.crossPolynomial<n.secondNumerator:=lt_of_not_ge fun h=>not_le.mpr j (e.bab d h).2
  rw[f.wronskian,(e.ab7 d).1 m]
  exact e.pay.symm
 have k:a.isNode=n.finalSource:=by
  have o:a.isNode=0\/a.isNode=1:=by cases a<;>decide
  rcases o with o|o
  ·exact o.trans (f.exteriorY1 o d).symm
  rw[o,f.originY1 o,if_pos d]
 have D:0≤a.isNode/\a.isNode≤1:=by cases a<;>decide
 have C:a.qW≤a.isNode:=by cases a<;>decide
 have h:=f.middle_lower
 have l:=f.leading_nonneg
 have Q:0≤a.RO:=by cases a<;>decide
 have c (O:ℤ) (nn:0≤O) (en:2*r-w+1+n.finalSource-n.leading≤O):aW4 n a.isNode O:=by
  unfold aW4
  rw[J]
  clear*-D k C h l j p d nn en
  dsimp only[w,r] at *
  constructor<;>omega
 constructor
 ·let O:=byV n.leading w r n.finalSource a.qW a.RO
  have G:2*r-w+1+n.finalSource-n.leading≤O/\3*n.finalSource+a.RO-2*a.qW≤O:=by
   unfold O byV
   omega
  have b:=(pay _ (c O (by omega) G.1) (by omega)).1
  rw[k] at b
  simp only[eq_self,or_true,true_or,and_true] at b
  unfold O at b
  unfold w r at *
  split_ifs at b ⊢ <;> omega
 constructor
 ·intro x y
  have b:=(pay _ (c 0 (by decide) (by omega)) (by omega)).2 rfl
  rw[k] at b
  exact b
 intro s t N q
 have P:a.RO=0:=by
  have z:a≠.three:=fun A=>by have:=f.three_leading A;omega
  clear*-z
  cases a <;> first | rfl | contradiction
 have g:2*n.middle≤4*n.secondNumerator+4*r-5*w:=by
  have m:n.crossPolynomial<n.secondNumerator:=lt_of_not_ge fun u=>not_le.mpr j (e.bab d u).2
  have B:=(e.ab7 d).1 m
  have M:=e.pay
  have shift:=e.shift
  have mp:=e.midpay
  have wr:=e.wr
  have H:=e.agX
  have v:=f.effective_pole_nonneg
  clear*-B M shift mp wr H q p t h s j v
  unfold r w at *
  omega
 have b:=(pay 3 (c 3 (by decide) (by omega)) (by omega)).1
 rw[if_pos (show n.leading≠1/\((0:ℤ)<3\/a.isNode=n.finalSource\/1<n.leading) by omega)] at b
 clear*-b g h p t k s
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
open Polynomial ubl lY Fl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
noncomputable section
open Hv
local notation "E" => FractionRing K[X]
local notation "ext" => (extend jK)
open jZ Ew.afk
structure bOz (k r w e v i a G ρ T u:ℤ):Prop where
 pos:0≤ρ
 OY:0≤T/\T%2=0/\(T>0->v=0)/\(u=0\/(u=1/\3≤a/\1≤k+i/\2≤r+i)) ∧
  (u=1->T%4=2)/\(u=0->T%4=0)
 floor:8*k-4*w-34-31*i+a+e≤ρ
 large:0<8*k-4*w-34-31*i->5*(8*k-4*w-34-31*i)-40*r+66≤3*(ρ+8*T+4*u)
 fixed:0<T->5*(8*k-4*w+a+e)-18*T+10*u≤ρ
 fixed67:0<T->5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤ρ
 tight:G=0->2*w-2*i≤a/\a≤2*r+1+i
 zero:G=0->T=0->0≤8*k-4*w-34-31*i+a+e →
  5*(8*k-4*w+a+e)-40*r+10*a-2≤3*(ρ+34+31*i)
 mid:0<G->r+i<w->r-e<2*(w-G-i)->0≤8*k-4*w-34-31*i+a+e →
  5*(8*k-4*w-34-31*i)-20*r+10*w-5*a+66≤3*(ρ+8*T)
 direct:0<G->r+i<w->T=0->e=0->34≤8*k-4*w+a+e →
  5*(8*k-4*w+a+e)-104-20*(2*r-w)-10*a≤3*ρ
 litZ:G=0->T=0->uct.SZ k r w a e i v ρ
 litZ67:G=0->T=0->uct.gHI k r w a e i v ρ
 three78:G=0->v≤0\/w≤ -1/\e≤0/\5≤2*k-w/\2≤r/\a≤1/\1≤a
 cx6:G=0 -> T=0 -> r=3 -> 2≤w -> 5≤a/\1≤k/\40*k+5*a-60≤ρ
 litH:0<G->r<w->w=2*G+a-r->T=0->uct.SH k r w a e i v ρ
lemma bOz.raw {ρ:ℤ} (a:0≤ρ):bOz 0 0 0 0 0 0 0 0 ρ 0 0:=by
 constructor<;>intros<;>(first | omega | left;omega)
lemma mLT {i a h u y g G e p m k w r:ℤ} (s:uuC i a h u y g G e p m k w r)
  (z:G=0):2*w-2*i≤a/\a≤2*r+1+i:=by
 have j:=(s.aW6 z).1
 have low:=s.low
 have c:=s.poly
 have b:=s.factor
 have pay:=s.pay
 have num:=s.num
 have mid:=s.mid
 have f:=s.triP
 have org:=s.org
 have d:=(s.basic z.ge).2.1
 clear*-z j low c b pay num mid f org d
 omega
private lemma lWT {A B R GO P:ℕ} {ρ:ℤ}
  (paid:((min ((R-GO)+(if GO≤R then uiW R A B else 0))
      ((R-GO)+4*(R-GO+34-9*P)):ℕ):ℤ)≤ρ):
  (R:ℤ)-GO≤ρ/\(GO≤R →
  5*((R:ℤ)-GO)+2*GO+18-20*B-10*A≤3*ρ\/15*((R:ℤ)-GO)+408-108*P≤3*ρ):=by
 refine⟨by omega,fun a=>?_⟩
 rw[ite_eq_left a] at paid
 unfold uiW at paid
 omega
private lemma lWS {A B R N P:ℕ} {a h k r w e i d G ρ:ℤ}
  (D:i=0\/i=1) (T:0≤r) (j:0≤a) (M:e=0\/e=1)
  (q:a+h≤2*r+1) (O: -i≤h) (W:0≤d) (b:(P:ℤ)=2*d)
  (x:(A:ℤ)=a+4*d-2*(d%2)) (y:(B:ℤ)=h+2*d+N)
  (p:(R:ℤ)=11*N+8*k-4*w+a+e+16*d+2*(d%2))
  (pm:0<G->r+i<w->r-e<2*(w-G-i)->2*h+w≤2*r/\w≤2*r+i)
  (paid:let GO:=34+11*N+31*i.toNat+8*P
     ((min ((R-GO)+(if GO≤R then uiW R A B else 0))
      ((R-GO)+4*(R-GO+34-9*P)):ℕ):ℤ)≤ρ):
  8*k-4*w-34-31*i+a+e≤ρ ∧
  (0<8*k-4*w-34-31*i->5*(8*k-4*w-34-31*i)-40*r+66≤3*(ρ+8*P+4*(d%2))) ∧
  (P=0->0≤8*k-4*w-34-31*i+a+e →
   5*(8*k-4*w+a+e)-40*r+10*a-2≤3*(ρ+34+31*i)) ∧
  (0<G->r+i<w->r-e<2*(w-G-i)->0≤8*k-4*w-34-31*i+a+e →
   5*(8*k-4*w-34-31*i)-20*r+10*w-5*a+66≤3*(ρ+8*P)):=by
 let GO:=34+11*N+31*i.toNat+8*P
 have o:(GO:ℤ)=34+11*N+31*i+8*P:=by unfold GO;omega
 have m:((min ((R-GO)+(if GO≤R then uiW R A B else 0))
      ((R-GO)+4*(R-GO+34-9*P)):ℕ):ℤ)≤ρ:=paid
 clear paid
 obtain⟨s,l⟩:=lWT m
 have n:0≤d%2:=by omega
 have v:0≤e:=by omega
 have Q:0≤ i:=by omega
 have S:i≤1:=by omega
 have J:0≤(N:ℤ):=by omega
 have pn:0≤(P:ℤ):=by omega
 have V:a≤2*r+1+i:=by
  have h0: -i≤h:=O
  omega
 clear m D M W O
 have f:8*k-4*w-34-31*i+a+e≤ρ:=by linarith only[o,s,p,b,n]
 refine⟨f,?_,?_,?_⟩
 ·intro H
  have u:GO≤R:=by omega
  rcases l u with c|g
  ·linarith only[c,p,o,b,n,j,v,q,x,y,Q,J]
  ·linarith only[g,f,p,o,b,n,j,v,H,T]
 ·intro z C
  have u:GO≤R:=by omega
  have U:(P:ℤ)=0:=by omega
  rcases l u with c|g
  ·linarith only[c,p,o,b,n,q,x,y,J,U]
  ·linarith only[g,p,o,b,n,U,V,T,S,C]
 intro F up t C
 obtain⟨mh,wc⟩:=pm F up t
 have u:GO≤R:=by omega
 rcases l u with c|g
 ·linarith only[c,p,o,b,n,v,mh,x,y,Q,J]
 ·linarith only[g,f,p,o,b,n,v,wc,S,j,C]
def up7 (a:oY) (n:TerminalPointNumbers) (c p ρ:ℤ):Prop:=
  ∀d m:ℤ,c=0->p=2*d->0≤d->(0<d->a.RO=0) →
   (d%2=1->4*d+d%2≤n.leading/\2*d+d%2≤n.middle+a.qW ∧
    2*d+d%2≤n.determinantRoot+a.qW) →
   uuC a.qW (n.leading-4*d+2*(d%2)) (n.middle-2*d)
    (n.firstCoefficient-3*d+d%2) n.initialSource n.firstNumerator n.secondNumerator n.finalSource
    n.crossPolynomial m (n.determinantRoot-2*d)
    (n.secondNumerator-n.firstDirection-d+d%2) (2*n.terminalDenominator+n.finalSource-3*d+d%2) →
   bOz (n.determinantRoot-2*d) (2*n.terminalDenominator+n.finalSource-3*d+d%2)
    (n.secondNumerator-n.firstDirection-d+d%2) n.finalSource a.RO a.qW
    (n.leading-4*d+2*(d%2)) n.secondNumerator ρ (2*d) (d%2)
lemma up7.free {a:oY} {n:TerminalPointNumbers} {ρ:ℤ}
  (b:aaH a n) (d:up7 a n 0 0 ρ):
  bOz n.determinantRoot (2*n.terminalDenominator+n.finalSource) (n.secondNumerator-n.firstDirection)
   n.finalSource a.RO a.qW n.leading n.secondNumerator ρ 0 0:=by
 have c:=b9P b
 specialize d 0 n.effectivePole rfl rfl (by decide) (by intro h;omega) (by intro h;omega)
 simpa using d (by simpa using c)
lemma up7.fixed {c:oY} {n:TerminalPointNumbers} {ρ d B m:ℤ}
  (e:aaH c n) (raw:uuB d c n B m) (pay:up7 c n 0 (2*d) ρ):
  bOz (n.determinantRoot-2*d) (2*n.terminalDenominator+n.finalSource-3*d+d%2)
   (n.secondNumerator-n.firstDirection-d+d%2) n.finalSource c.RO c.qW
   (n.leading-4*d+2*(d%2)) n.secondNumerator ρ (2*d) (d%2):=
 pay d _ rfl rfl (le_trans (by decide) raw.pos) (fun _=>raw.three)
  (fun _=>⟨raw.a,raw.b,raw.det⟩) (raw.normalize e)
private lemma mLS {n:TerminalPointNumbers} {a:oY}
  {x:L} {A B:Polynomial L} {R c p N ρ:ℕ} (bn:B≠0)
  (b:aaH a n)
  (aa:(A.rootMultiplicity x:ℤ)=n.leading) (bb:(B.rootMultiplicity x:ℤ)=n.middle+N)
  (F:(R:ℤ)=11*(N:ℤ)+n.leading+n.finalSource+4*n.resultantDirection)
  (ni:a.qW≤N)
  (j:uqw x A B R (34+11*N+31*a.qW.toNat+20*c+8*p) (9*p)≤ρ)
  (s:p≠0->u02 R c p a.qW.toNat≤ρ)
  (f:c=0->p=0->uct.a6e a n ρ)
  (q:fmj a n c p ρ)
  (r:a.isNode=0->0<n.firstNumerator->n.initialSource=0):up7 a n c p ρ:=by
 intro d m c0 M dn v0 H g
 have u:c=0:=Int.ofNat_eq_zero.mp c0
 have J:=b.det_eq
 have O:=b.S_eq
 have rn:=(g.basic b.second_numerator_nonneg).1
 have C:n.leading-4*d+2*(d%2)+(n.middle-2*d)≤
   2*(2*n.terminalDenominator+n.finalSource-3*d+d%2)+1:=by
  have eq:=g.factor
  have ur:=g.pay
  have poly:=g.poly
  have org:=g.org
  clear*-eq ur poly org
  omega
 simp only[uqw,aTa,upW,ite_eq_right bn,u,mul_zero,add_zero] at j
 have po:=lWS (A:=A.rootMultiplicity x) (B:=B.rootMultiplicity x) (R:=R) (N:=N)
  (ρ:=(ρ:ℤ)) (k:=n.determinantRoot-2*d) (i:=a.qW) (d:=d)
  g.low rn g.alW g.src C g.mid dn M (by clear*-aa;omega) (by clear*-bb;omega)
  (by clear*-F O J;omega) (k3C g) (Int.ofNat_le.mpr j)
 obtain⟨w,o,z,mid⟩:=po
 rw[M] at o mid
 refine⟨by omega,?_,w,o,?_,?_,mLT g,fun _ h=>z (by omega),mid,?_,?_,?_,?_,?_,?_⟩
 ·have lo:=g.low
  clear*-C H v0 dn lo
  refine⟨by omega,by omega,fun h=>v0 (by omega),?_,by omega,by omega⟩
  by_cases h:d%2=1
  ·have:=H h
   right
   omega
  left
  omega
 ·intro hp
  have D:p≠0:=by omega
  have h:=s D
  rw[u02,ite_eq_right D,u] at h
  clear*-F O J M h ni
  omega
 ·intro hp
  have D:p≠0:=by omega
  have h:=s D
  rw[u02,ite_eq_right D,u] at h
  clear*-F O J M h ni
  omega
 ·intro S up zz fe hi
  have y:d=0:=by omega
  subst d
  simp only[Int.zero_emod,mul_zero,sub_zero,add_zero] at up hi ⊢
  exact q c0 (by omega) S up fe hi
 ·intro z t
  have y:d=0:=by omega
  have l:=uct.zero b (f u (by omega)) r z
  subst d
  simpa only[Int.zero_emod,mul_zero,sub_zero,add_zero] using l
 ·intro z t
  have y:d=0:=by omega
  have l:=uct.l0g b (f u (by omega)) r z
  subst d
  simpa only[Int.zero_emod,mul_zero,sub_zero,add_zero] using l
 .intro G
  by_cases e:a.RO≤0
  · exact Or.inl e
  right
  have kn:a=.three:=by cases a <;> first | rfl | contradiction | exact False.elim (e (by decide))
  subst a
  have v:oY.three.RO=1:=rfl
  have y:d=0:=by omega
  have org:=b.originY1 rfl
  rw[G,if_neg (by decide: ¬(0:ℤ)<0)] at org
  have th:=b.three_resultant rfl
  have alW:=b.three_leading rfl
  have mid:=b.three_middle rfl
  have Q:=b.first_factor
  have U:=b.first_source_simple
  have W:=b.polar_triangle
  have pe:=b.polar_eq
  have P:=b.D_eq
  have T:=b.first_numerator_nonneg
  have wa:=b.second_factor
  have xp:=b.cross_polynomial_nonneg
  have V:=b.amv
  have we:=b.w_eq
  clear*-y org th alW mid Q U W pe P T wa xp V we O J G
  subst d
  simp only[Int.zero_emod,mul_zero,sub_zero,add_zero]
  omega
 .intro z t
  have y:d=0:=by omega
  have l:=uct.cx6 b (f u (by omega)) z
  subst d
  simpa only[Int.zero_emod,mul_zero,sub_zero,add_zero] using l
 ·intro S hw he ht
  have y:d=0:=by omega
  subst d
  simp only[Int.zero_emod,mul_zero,sub_zero,add_zero] at hw he ⊢
  exact uct.high b (f u (by omega)) S hw he
lemma CQ.OR.utH {D:kA} {s:pX D}
  {p q:K[X]} {R T:E} {A:CQ s p q R T}
  {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q} {r:K[X]}
  (data:A.OR B r)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (P:q^2=(D.gj 2*D.gj 1).derivative) (S:r^2=(D.gj 1*D.gj 0).derivative)
  (jS c:K[X]) (x:L) {a:oY} (b:ax8 D x a)
  {m:ℤ} (N:aaH a (data.Em x m))
  (J:D.gj 1≠0) (qn:q≠0)
  (d:fmj a (data.Em x m) (ord x (ext (ji jS))) (ord x (ext (ji c)))
   (uhB D jS c x))
  :up7 a (data.Em x m) (ord x (ext (ji jS))) (ord x (ext (ji c)))
   (uhB D jS c x):=by
 let n:=data.Em x m
 have U:ord x (ext (ji D.ResY))=11*ord x (ext (ji jF))+n.leading+n.finalSource+
   4*n.resultantDirection:=data.bXl p2 P S x
 have w:ord x (ext (ji (D.gj 2)))=n.leading:=rfl
 have y:ord x (ext (ji (D.gj 1)))=n.middle+ord x (ext (ji jF)):=by
  change _=_-_+_
  exact(sub_add_cancel _ _).symm
 obtain⟨e,k,_⟩:=b.aiF
 rw[LD] at w
 rw[LD,LD] at y U
 rw[LD,LD] at d ⊢
 have nb:(D.gj 1).map jK≠0:=fun h=>J ((Polynomial.map_injective jK (jK).injective) (by simpa using h))
 rw[LD] at e
 have ni:a.qW≤a.isNode:=by cases a<;>decide
 have g:a.isNode=0->0<(data.Em x m).firstNumerator->(data.Em x m).initialSource=0:=by
  intro f o
  have t:jF*A.lU.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.lU.amW
  have V:IsCoprime A.G A.lU.den:=by
   obtain⟨u,v,h⟩:=A.lU.coprime
   let j:=C A.gamma⁻¹
   have l:j*C A.gamma=1:=by rw[show j=C A.gamma⁻¹ from rfl,←C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
   refine⟨u*j,v-u*j*A.nu,?_⟩
   unfold CQ.G aDT
   calc
    _=u*(j*C A.gamma)*A.lU.num+v*A.lU.den:=by ring
    _=_:=by rw[l,mul_one,h]
  have mn:jF≠0:=by
   intro z
   have h:=UZ
   rw[z,natDegree_zero] at h
   omega
  have O:ord x (ext (ji jF))=0:=b.aiF.1.trans f
  change 0<ord x (ext (ji A.G)) at o
  change ord x (ext (ji A.Y))=0
  rw[LD] at o O ⊢
  have M:(A.G.map jK).eval x=0:=by
   by_contra nx
   rw[rootMultiplicity_eq_zero nx,Nat.cast_zero] at o
   exact lt_irrefl _ o
  have W:(A.lU.den.map jK).eval x≠0:=by
   intro i
   obtain⟨u,v,h⟩:=V.map (Polynomial.mapRingHom jK)
   have H:=congrArg (eval x) h
   change (u*A.G.map jK+v*A.lU.den.map jK).eval x=(1:L[X]).eval x at H
   simp only[eval_add,eval_mul,eval_one,M,i,mul_zero,add_zero] at H
   exact zero_ne_one H
  have F:(jF.map jK).eval x≠0:=by
   intro z
   have u:=(rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr mn)).mpr z
   omega
  have ym:(A.Y.map jK).eval x≠0:=by
   intro z
   have H:=congrArg (fun p:K[X]=> (p.map jK).eval x) t
   simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,eval_mul,eval_pow,eval_add,
    z,M,mul_zero,zero_pow (by decide:(4:ℕ)≠0),add_zero] at H
   exact mul_ne_zero F (pow_ne_zero 4 W) H
  rw[rootMultiplicity_eq_zero ym,Nat.cast_zero]
 apply mLS nb N w y U (ni.trans e.ge) _ _ (uct.cxB data J qn p2 P S jS c b N) d g
 ·unfold uhB
  rw[k]
  exact le_max_left _ _
 intro pn
 unfold uhB
 rw[k,ite_eq_right (by simp[pn])]
 exact le_trans (le_max_left _ _) (le_max_right _ _)
