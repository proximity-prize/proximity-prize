import ProximityPrize.SubmissionBinaryLower.FourthJetMint49
import ProximityPrize.SubmissionBinaryLower.PackOfFourthMoveCharge47
set_option Elab.async false
set_option linter.all false
section UnitFourthJetChargeValue49
set_option maxHeartbeats 900000
set_option maxRecDepth 3600
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Fl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
noncomputable section
section
open Ew.afk
def u02 (R c p i:ℕ):ℕ:=
 if p=0 then 0 else 5*R-(100*c+44*p+min (14*p) 28+7*i)
def uhB (D:kA) (r a:K[X]) (v:L):=
 max (uqw v ((D.gj 2).map jK) ((D.gj 1).map jK) (rootMultiplicity v (D.ResY.map jK))
  (34+11*rootMultiplicity v (jF.map jK)+31*(Fb D v).toNat+
   20*rootMultiplicity v (r.map jK)+8*rootMultiplicity v (a.map jK))
  (9*rootMultiplicity v (a.map jK)))
  (max (if rootMultiplicity v (r.map jK)=0/\rootMultiplicity v (a.map jK)=0 /\
     rootMultiplicity v (jF.map jK)=0 then
   uoT v (rootMultiplicity v (D.ResY.map jK)) ((D.gj 2).map jK)
    ((D.gj 1).map jK) ((D.f0.coeff 2).map jK)
  else u02 (rootMultiplicity v (D.ResY.map jK)) (rootMultiplicity v (r.map jK))
   (rootMultiplicity v (a.map jK)) (Fb D v).toNat)
   (if rootMultiplicity v (r.map jK)=0/\rootMultiplicity v (a.map jK)=0 then
    uct.cash D v (rootMultiplicity v (D.ResY.map jK))
     (25+20*rootMultiplicity v (jF.map jK)+21*(Fb D v).toNat)
    else 0))
lemma k3D {d u b f mode c e j g ds:ℤ} {p h a o:ℕ}
  (l:c=2*d) (m:e=c+u-j) (n:0<=b) (s:0<=f) (k:0<=mode)
  (q:(p:ℤ)=11*(h:ℤ)+b+f+4*e)
  (r:g=0\/g=b) (sel:ds=j-u):
  8*(d-2*(a:ℤ)-(o:ℤ))-4*(ds+(a:ℤ))+g-34-31*mode <=
  ((p-(34+11*h+31*mode.toNat+20*a+8*o):ℕ):ℤ):=by
 omega
def ujD (D:kA) (r a:K[X]):=
 ∑v∈(D.ResY.map jK).roots.toFinset,uhB D r a v
lemma usT (D:kA) (r c:K[X]) (S:Finset L):
  (∑v∈S,uhB D r c v)<=ujD D r c:=by
 let V:=(D.ResY.map jK).roots.toFinset
 have g:(∑v∈V∪S,uhB D r c v)=ujD D r c:=by
  symm
  apply Finset.sum_subset (show V⊆V∪S from Finset.subset_union_left)
  intro z _ h
  have e:rootMultiplicity z (D.ResY.map jK)=0:=by
   rw[<-count_roots]
   exact Multiset.count_eq_zero.mpr fun m=>h (Multiset.mem_toFinset.mpr m)
  unfold uhB
  rw[e]
  have k (u v w:ℕ):u02 0 u v w=0:=by unfold u02;split<;>omega
  have j (a b f:L[X]):uoT z 0 a b f=0:=by simp[uoT]
  have d (u i:ℕ):uct.cash D z 0 (25+20*u+21*i)=0:=by
   have h:=uct.f0t D z (R:=0) (GO:=25+20*u+21*i) (by omega)
   omega
  rw[k,j,ite_self,d,ite_self,max_self,max_eq_left (Nat.zero_le _)]
  rw[uqw,(cMI).2 (by omega)]
  omega
 exact(Finset.sum_le_sum_of_subset Finset.subset_union_right).trans_eq g
def aK8 (D:kA) (r t u:K[X]):=
 ujD D r (t^2*u)-(u.natDegree+9*t.natDegree)
end
section
open Hv
local notation "E" => FractionRing K[X]
local notation "ext" => (extend jK)
section
end
section
lemma CQ.OR.u7y {D:kA} {s:pX D}
  {p q:K[X]} {R T:E} {A:CQ s p q R T}
  {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q} {r:K[X]}
  (data:A.OR B r)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (t:q^2=(D.gj 2*D.gj 1).derivative) (u:r^2=(D.gj 1*D.gj 0).derivative)
  (jS c:K[X]) (x:L) {b:oY} (d:ax8 D x b)
  {m:ℤ} (e:aaH b (data.Em x m)):
  let n:=data.Em x m
  8*(n.determinantRoot-2*ord x (ext (ji jS))-ord x (ext (ji c)))-
   4*(n.secondNumerator-n.firstDirection+ord x (ext (ji jS)))-34-31*b.qW<=
   (uhB D jS c x:ℤ):=by
 let n:=data.Em x m
 have f:n.determinant=2*n.determinantRoot:=e.det_eq
 have w:n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator:=e.S_eq
 have l:0<=n.leading:=e.leading_nonneg
 have v:0<=n.finalSource:=by
  rcases e.second_source_simple with h|h<;>change n.finalSource=_ at h<;>omega
 have(k:oY):0<=k.qW:=by cases k<;>decide
 have j:=this b
 obtain⟨node,low,_⟩:=d.aiF
 have g:ord x (ext (ji D.ResY))=11*ord x (ext (ji jF))+n.leading+n.finalSource+
   4*n.resultantDirection:=data.bXl p2 t u x
 rw[LD,LD] at g
 unfold uhB
 apply le_trans _ (Int.ofNat_le.mpr (le_max_left _ _))
 apply le_trans _ (Int.ofNat_le.mpr Ew.afk.k4n)
 rw[LD,LD,low]
 simpa only[add_zero] using k3D (a:=rootMultiplicity x (jS.map jK)) (o:=rootMultiplicity x (c.map jK)) f w l v j g (Or.inl rfl) rfl
end
end
end
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitFourthJetChargeValue49
section UnitPayD53
section
set_option maxHeartbeats 2000000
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
def urP (s p:ℤ):ℤ:=if 0<s+2*p then 66 else 0
private lemma hNI {a b R c d e:ℕ} {n r s:ℤ}
  (g:c=0) (j:0<=n)
  (k:2*(d:ℤ)<=a) (l:(d:ℤ)<=4*r)
  (f:(a:ℤ)+b<=2*r+2*d+e+1)
  (h:s+34+31*n+11*e+a+8*d<=(R:ℤ)):
  5*s-40*r+urP s d<=3*((min ((R-(34+11*e+31*n.toNat+20*c+8*d))+
   (if 34+11*e+31*n.toNat+20*c+8*d<=R then uiW R a b else 0))
   ((R-(34+11*e+31*n.toNat+20*c+8*d))+4*(R-(34+11*e+31*n.toNat+20*c+8*d)+34-9*d)):ℕ):ℤ):=by
 unfold uiW urP
 split_ifs<;>omega
private lemma lJ6 {n:TerminalPointNumbers} {b:oY}
  (c:aaH b n):
  0<=2*n.terminalDenominator+n.finalSource/\n.firstCoefficient<=2*n.terminalDenominator+n.finalSource:=by
 have h:=c.second_factor
 have u:=c.D_eq
 have k:=c.cross_polynomial_nonneg
 have w:=c.umD
 have z:=c.cross_nonneg
 have s:=c.second_source_simple
 have l:=c.uiX
 have a:b.qW<=1:=by cases b<;>decide
 omega
private lemma lJ7 {n:TerminalPointNumbers} {e:oY}
  {x:L} {q o:Polynomial L} {R c f g:ℕ}
  (r:o≠0)
  (j:aaH e n)
  (p:uwW (c:ℤ) (f:ℤ) e n)
  (G:(q.rootMultiplicity x:ℤ)=n.leading)
  (H:(o.rootMultiplicity x:ℤ)=n.middle+g)
  (I:(R:ℤ)=11*(g:ℤ)+n.leading+n.finalSource+4*n.resultantDirection):
  5*(8*(n.determinantRoot-2*(c:ℤ)-(f:ℤ))-
   4*(n.secondNumerator-n.firstDirection+(c:ℤ))-34-31*e.qW)-
  40*(2*n.terminalDenominator+n.finalSource-c-f)+
  urP (8*(n.determinantRoot-2*(c:ℤ)-(f:ℤ))-
   4*(n.secondNumerator-n.firstDirection+(c:ℤ))-34-31*e.qW) f <=
   3*(uqw x q o R (34+11*g+31*e.qW.toNat+20*c+8*f) (9*f):ℤ):=by
 have s:0<=e.qW/\e.qW<=1:=by cases e<;>decide
 have A:=j.det_eq
 have M:=j.S_eq
 have J:=j.second_source_simple
 have C:=j.first_factor
 have D:=j.first_source_simple
 obtain⟨r0,r1⟩:=lJ6 j
 rcases p with ⟨y,t⟩|⟨t,h⟩|⟨y,d,B,m,t,h⟩
 ·simp only[uqw,aTa,upW,ite_eq_right r]
  apply hNI (by omega) s.1<;>omega
 ·obtain⟨u,v,w,z⟩:=h.paid j
  unfold urP;split_ifs<;>omega
 ·have l:=h.a
  have u:=h.b
  have k:=h.pos
  simp only[uqw,aTa,upW,ite_eq_right r]
  apply hNI (by omega) s.1<;>omega
lemma CQ.OR.egz {D:kA} {s:pX D}
  {p q:K[X]} {R T:E} {A:CQ s p q R T}
  {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q} {r:K[X]}
  (data:A.OR B r)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (o:q^2=(D.gj 2*D.gj 1).derivative) (t:r^2=(D.gj 1*D.gj 0).derivative)
  (jS a:K[X]) (x:L) {b:oY} (c:ax8 D x b)
  {m:ℤ} (l:aaH b (data.Em x m))
  (j:D.gj 1≠0)
  (d:uwW (ord x (ext (ji jS))) (ord x (ext (ji a))) b (data.Em x m))
  :let n:=data.Em x m
  5*(8*(n.determinantRoot-2*ord x (ext (ji jS))-ord x (ext (ji a)))-
   4*(n.secondNumerator-n.firstDirection+ord x (ext (ji jS)))-34-31*b.qW)-
  40*(2*n.terminalDenominator+n.finalSource-ord x (ext (ji jS))-ord x (ext (ji a)))+
  urP (8*(n.determinantRoot-2*ord x (ext (ji jS))-ord x (ext (ji a)))-
   4*(n.secondNumerator-n.firstDirection+ord x (ext (ji jS)))-34-31*b.qW) (ord x (ext (ji a)))<=
   3*(uhB D jS a x:ℤ):=by
 let n:=data.Em x m
 have g:ord x (ext (ji D.ResY))=11*ord x (ext (ji jF))+n.leading+n.finalSource+
   4*n.resultantDirection:=data.bXl p2 o t x
 have e:ord x (ext (ji (D.gj 2)))=n.leading:=rfl
 have f:ord x (ext (ji (D.gj 1)))=n.middle+ord x (ext (ji jF)):=by
  change _=_-_+_
  exact(sub_add_cancel _ _).symm
 obtain⟨_,low,_⟩:=c.aiF
 rw[LD] at e
 rw[LD,LD] at f g d
 unfold uhB
 rw[LD,LD,low]
 have k:(D.gj 1).map jK≠0:=fun h=>j ((Polynomial.map_injective jK (jK).injective) (by simpa using h))
 exact(lJ7 k l d e f g).trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (le_max_left _ _)) (by decide))
end
end ProximityPrize.SubmissionBinaryLower.ubQ
end
set_option maxHeartbeats 2000000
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
section
lemma b9P {b:oY} {n:TerminalPointNumbers} (a:aaH b n):
  uuC b.qW n.leading n.middle n.firstCoefficient n.initialSource
  n.firstNumerator n.secondNumerator n.finalSource n.crossPolynomial n.effectivePole
  n.determinantRoot (n.secondNumerator-n.firstDirection) (2*n.terminalDenominator+n.finalSource):=by
 obtain⟨_,_,_,_,_,_,hi,_,_,src⟩:=uod a
 have g:=a.second_factor
 have e:=a.wronskian
 have j:=a.D_eq
 have c:b.qW=1->b.isNode=1:=by
  cases b<;>decide
 refine⟨hi,a.leading_nonneg,a.middle_lower,a.uiX,a.first_source_simple,
  a.second_source_simple,a.first_numerator_nonneg,a.cross_polynomial_nonneg,a.effective_pole_nonneg,
  a.first_factor,by omega,by omega,?_,?_,?_,?_,fun i=>a.originY (c i),?_,src,?_,?_,?_,?_⟩
 ·rw[<-e];exact a.effective_pole_cap
 ·have f:=a.determinant_lower
  unfold TerminalPointNumbers.GP at f
  have k:=a.det_eq
  omega
 ·have x:=a.aJQ
  have y:=a.Di
  have z:=a.amv
  omega
 ·have x:=a.middle_plane
  have y:=a.umD
  unfold TerminalPointNumbers.HG TerminalPointNumbers.GP at x
  clear*-x y e g
  omega
 ·intro z i
  have o:=a.originY1 (c i)
  simp[z] at o
  exact o
 ·intro d
  exact⟨fun h=>(ukb a d h).1,fun h=>(unb a d h).1⟩
 all_goals
  have x:=a.w_eq
  have y:=a.amv
  have z:=a.polar_eq
  first
  | have t:=a.polar_triangle;clear*-x y z t;omega
  | have t:=a.root_triangle;clear*-x y z t;omega
  | have t:=a.shift_triangle;clear*-x y z t;omega
lemma k3C {i a h u y g G e p m k w r:ℤ} (s:uuC i a h u y g G e p m k w r)
  (b:0<G) (z:r+i<w) (c:r-e<2*(w-G-i)):2*h+w<=2*r/\w<=2*r+i:=by
 have j:=s.low
 have v:=(s.basic b.le).1
 have o:p<G:=by
  by_contra! d
  have t:=(s.bab b d).2
  omega
 have f:=(s.ab7 b).1 o
 have q:=s.pay
 have x:=s.shift
 have mp:=s.midpay
 have n:w-i<=m:=by omega
 have l:=s.wr
 clear*-mp n f q c j l
 omega
end
section
local notation (priority:=high) "X" => Polynomial.X
set_option maxHeartbeats 1100000
private lemma lke {x:L} {a b v u:L[X]} {o:ℤ}
  (l:a*v+b*u≠0) (m:((a*v+b*u).rootMultiplicity x:ℤ)<=o)
  (g:o+2<=b.rootMultiplicity x):v≠0/\(a.rootMultiplicity x:ℤ)+v.rootMultiplicity x<=o:=by
 let n:ℕ:=(o+1).toNat
 have e:¬ (X-C x)^n∣a*v+b*u:=by
  intro h
  have j:=(le_rootMultiplicity_iff l).mpr h
  unfold n at j
  omega
 have h:¬ (X-C x)^n∣a*v:=fun d=>e (dvd_add d (dvd_mul_of_dvd_left
  ((pow_dvd_pow _ (show n<=b.rootMultiplicity x by unfold n;omega)).trans (pow_rootMultiplicity_dvd b x)) _))
 have f:a*v≠0:=fun z=>h (by rw[z];exact dvd_zero _)
 have k:v≠0:=right_ne_zero_of_mul f
 have c:=mt (le_rootMultiplicity_iff f).mp h
 rw[rootMultiplicity_mul f] at c
 unfold n at c
 exact⟨k,by omega⟩
private lemma mmH {s:FractionRing L[X]} {x:L} {c:K} {w:ℤ}
  (b:0<w) (a:s+ext (ji (C c))≠0)
  (le:ord x (s+ext (ji (C c)))<=-w):s≠0/\ord x s<=-w:=by
 by_cases h:ext (ji (C c))=0
 ·rw[h,add_zero] at a le
  exact⟨a,le⟩
 have t:=uiJ x a (neg_ne_zero.mpr h)
  (by rw[cdO x h,uiZ];omega)
 rw[add_neg_cancel_right] at t
 exact⟨t.1,t.2.le.trans le⟩
private lemma mf4 {D:kA} {s:pX D} {q:K[X]}
  (n:q≠0) (m:q^2=(D.gj 2*D.gj 1).derivative)
  {x:L} {w r:ℤ} (b:ord x (ext (ji q))=r)
  (a:ext (Ec s)≠0/\ord x (ext (Ec s))<=-w)
  (c:2*r-w+2<=(((D.gj 1).map jK).rootMultiplicity x:ℤ)):
  (D.f0.coeff 2).map jK≠0/\(((D.gj 2).map jK).rootMultiplicity x:ℤ)+
  ((D.f0.coeff 2).map jK).rootMultiplicity x<=2*r-w:=by
 have h:ext (ji q)≠0:=(_root_.map_ne_zero ext).mpr
  ((_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr n)
 have k:=uy7 s 2 1
 have d:D.f0.coeff 2=(D.Pj 1).comp (X^2):=D.uvp 1
 have e:D.f0.coeff 4=(D.Pj 2).comp (X^2):=D.uvp 2
 rw[<-m,<-d,<-e] at k
 let U:=D.gj 2*D.f0.coeff 2+D.gj 1*D.f0.coeff 4
 have j:ext (ji U)=(ext (ji q))^2*ext (Ec s):=by
  unfold U
  rw[<-k,map_mul,map_pow,map_pow]
 have o:U≠0:=by
  intro z
  have l:=mul_ne_zero (pow_ne_zero 2 h) a.1
  rw[<-j,z,map_zero,map_zero] at l
  exact l rfl
 have g:U.map jK≠0:=fun z=>o ((Polynomial.map_injective jK (jK).injective) (by simpa using z))
 have f:((U.map jK).rootMultiplicity x:ℤ)<=2*r-w:=by
  rw[<- LD,j,sC x (pow_ne_zero 2 h) a.1,tI x h,b]
  have p:=a.2
  omega
 unfold U at g f
 rw[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul] at g f
 exact lke g f c
private lemma l7Y {a:oY} {n:TerminalPointNumbers}
  (c:aaH a n) (d:0<n.secondNumerator)
  (r:2*n.terminalDenominator+n.finalSource+a.qW<n.secondNumerator-n.firstDirection)
  (g:n.finalSource=0) {m:ℤ}
  (q:n.shiftedLoss<=max 0 (2*m-n.wronskianOrder)+2*a.qW):
  a.isNode=0/\a.qW=0/\n.wronskianOrder=2*n.terminalDenominator+n.finalSource /\
  0<n.secondNumerator-n.firstDirection/\n.secondNumerator-n.firstDirection<=m:=by
 have b:=b9P c
 have k:a.isNode=0/\a.qW=0:=by
  have o:=c.originY1
  rw[ite_eq_left d] at o
  cases a<;>simp[oY.isNode,oY.qW,g] at o ⊢
 have l:n.crossPolynomial<n.secondNumerator:=by
  by_contra! h
  have t:=(b.bab d h).2
  omega
 have j:=(b.ab7 d).1 l
 have p:=(b.basic d.le).1
 have s:=b.pay
 have f:=c.wronskian
 have Di:=c.Di
 have e:=c.amv
 clear*-k j p s f Di e q r
 omega
private lemma lvQ {x:L} {R:ℕ} {a b v:L[X]} {o:ℤ}
  (c:b≠0) (EV:34<=R)
  (pay:o+2<=(b.rootMultiplicity x:ℤ)->v≠0/\(a.rootMultiplicity x:ℤ)+v.rootMultiplicity x<=o):
  5*(R:ℤ)-104-20*o-10*a.rootMultiplicity x<=
   3*(max (uqw x a b R 34 0) (uoT x R a b v):ℕ):=by
 by_cases d:o+2<=(b.rootMultiplicity x:ℤ)
 ·obtain⟨vn,lo⟩:=pay d
  have e:25<=R/\v≠0/\v.rootMultiplicity x+2<=b.rootMultiplicity x:=⟨by omega,vn,by omega⟩
  rw[uoT,ite_eq_left e]
  omega
 simp only[uqw,aTa,upW,ite_eq_left EV,ite_eq_right c,uiW]
 omega
def fmj (a:oY) (n:TerminalPointNumbers) (c p ρ:ℤ):Prop:=
  c=0->p=0->0<n.secondNumerator ->
  2*n.terminalDenominator+n.finalSource+a.qW<n.secondNumerator-n.firstDirection ->
  n.finalSource=0 ->
  let b:=8*n.determinantRoot-4*(n.secondNumerator-n.firstDirection)+n.leading+n.finalSource
  34<=b->5*b-104-20*(2*(2*n.terminalDenominator+n.finalSource)-
   (n.secondNumerator-n.firstDirection))-10*n.leading<=3*ρ
lemma CQ.OR.uso {D:kA} {s:pX D}
  {p q:K[X]} {R T:E} {A:CQ s p q R T}
  {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q} {r:K[X]}
  (data:A.OR B r) (p0:s.P0≠0) (I:D.gj 1≠0) (N:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (z:q^2=(D.gj 2*D.gj 1).derivative) (O:r^2=(D.gj 1*D.gj 0).derivative)
  (V:T≠0) (norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (cap: ∀ i,D.k i<=3)
  (a: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L)
  {b:oY} (c:ax8 D x b)
  (jS d:K[X]) {f:ℤ} (w:aaH b (data.Em x f)):
  fmj b (data.Em x f) (ord x (ext (ji jS))) (ord x (ext (ji d)))
   (uhB D jS d x):=by
 obtain⟨y,e,m,site,me,aReg,bh,ol,factor,qOrd,m0,mθ,kC,uC,vO,pos,cO,zB,yB,oB,
  polar,polarLower,payer,wL,tL,nodes⟩:=
  ft7 A B p0 I N r p2 z O data.am0 V data norm width cap a x
 let n:=data.Em x f
 obtain⟨me',allow,three⟩:=c.aiF
 intro J M gp up F xR j
 rw[allow] at uC
 obtain⟨nn,ii,wr,w0,wle⟩:=l7Y w gp up F uC
 have W:e=0:=me.symm.trans (me'.trans nn)
 obtain⟨vn,vl⟩:=pos (by clear*-w0 wle;omega)
 rw[map_add] at vn vl
 rw[W,allow,ii] at vl
 have o:=mmH w0 vn (vl.le.trans (by clear*-wle;omega))
 have u:=mf4 N z (s:=s) (x:=x) wr o
 have G:ord x (ext (ji D.ResY))=11*ord x (ext (ji jF))+n.leading+n.finalSource+
   4*n.resultantDirection:=data.bXl p2 z O x
 have H:ord x (ext (ji (D.gj 2)))=n.leading:=rfl
 rw[nn,LD] at me'
 rw[LD,LD] at G
 rw[LD] at H J M
 have P:((D.ResY.map jK).rootMultiplicity x:ℤ)=xR:=by
  have g:=w.det_eq
  have U:=w.S_eq
  clear*-g U G me'
  change _=8*n.determinantRoot-4*(n.secondNumerator-n.firstDirection)+n.leading+n.finalSource
  change _=11*_+n.leading+n.finalSource+4*n.resultantDirection at G
  change n.determinant=2*n.determinantRoot at g
  change n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator at U
  omega
 have nb:(D.gj 1).map jK≠0:=fun h=>I ((Polynomial.map_injective jK (jK).injective) (by simpa using h))
 have S:=lvQ (R:=(D.ResY.map jK).rootMultiplicity x) nb
  (by clear*-P j;omega) u
 rw[H,P] at S
 have t:=Int.ofNat_eq_zero.mp me'
 have l:=Int.ofNat_eq_zero.mp J
 have v:=Int.ofNat_eq_zero.mp M
 simp only[uhB,allow,ii,t,l,v,Int.toNat_zero,mul_zero,add_zero,and_self,ite_true]
 exact S.trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr
   (max_le_max le_rfl (le_max_left _ _))) (by decide))
