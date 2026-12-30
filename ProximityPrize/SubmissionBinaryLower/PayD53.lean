import ProximityPrize.SubmissionBinaryLower.FourthJetMint49
import ProximityPrize.SubmissionBinaryLower.PackOfFourthMoveCharge47
set_option Elab.async false
set_option linter.all false
section UnitFourthJetChargeValue49
set_option maxHeartbeats 900000
set_option maxRecDepth 3600
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
noncomputable section
section
open ucD.Jet49
def u02 (R c p i:ℕ):ℕ :=
 if p=0 then 0 else 5*R-(100*c+44*p+min (14*p) 28+7*i)
def uhB (D:ubN)(r a:K[X])(v:L):=
 max (uqw v ((D.gj 2).map jK) ((D.gj 1).map jK) (rootMultiplicity v (D.ResY.map jK))
  (34+11*rootMultiplicity v (Ndom.map jK)+31*(ucY D v).toNat+
   20*rootMultiplicity v (r.map jK)+8*rootMultiplicity v (a.map jK))
  (9*rootMultiplicity v (a.map jK)))
  (max (if rootMultiplicity v (r.map jK)=0/\rootMultiplicity v (a.map jK)=0 /\
     rootMultiplicity v (Ndom.map jK)=0 then
   uoT v (rootMultiplicity v (D.ResY.map jK)) ((D.gj 2).map jK)
    ((D.gj 1).map jK) ((D.f0.coeff 2).map jK)
  else u02 (rootMultiplicity v (D.ResY.map jK)) (rootMultiplicity v (r.map jK))
   (rootMultiplicity v (a.map jK)) (ucY D v).toNat)
   (if rootMultiplicity v (r.map jK)=0/\rootMultiplicity v (a.map jK)=0 then
    uct.cash D v (rootMultiplicity v (D.ResY.map jK))
     (25+20*rootMultiplicity v (Ndom.map jK)+21*(ucY D v).toNat)
    else 0))
lemma uA84 {d u b g mode e f i c ds:ℤ} {p h a o:ℕ}(k:e=2*d)(l:f=e+u-i)(m:0<=b)(r:0<=g)(j:0<=mode)(n:(p:ℤ)=11*(h:ℤ)+b+g+4*f)(q:c=0\/c=b)(sel:ds=i-u) :
  8*(d-2*(a:ℤ)-(o:ℤ))-4*(ds+(a:ℤ))+c-34-31*mode <=
  ((p-(34+11*h+31*mode.toNat+20*a+8*o):ℕ):ℤ):=by
 omega
def ujD (D:ubN)(r a:K[X]):=
 ∑v∈(D.ResY.map jK).roots.toFinset,uhB D r a v
lemma usT (D:ubN)(r c:K[X])(S:Finset L):
  (∑v∈S,uhB D r c v)<= ujD D r c:=by
 let V:=(D.ResY.map jK).roots.toFinset
 have g:(∑v∈V∪S,uhB D r c v)=ujD D r c:=by
  symm
  apply Finset.sum_subset (show V⊆V∪S from Finset.subset_union_left);intro z _ h
  have e:rootMultiplicity z (D.ResY.map jK)=0:=by
   rw[<-count_roots];exact Multiset.count_eq_zero.mpr fun m=>h (Multiset.mem_toFinset.mpr m)
  unfold uhB;rw[e];have zz (u v w:ℕ):u02 0 u v w=0:=by unfold u02;split<;>omega
  have j (a b f:L[X]):uoT z 0 a b f=0:=by simp[uoT]
  have d (u i:ℕ):uct.cash D z 0 (25+20*u+21*i)=0:=by
   have h:=uct.cash_le D z (R:=0) (due:=25+20*u+21*i) (by omega)
   omega
  rw[zz,j,ite_self,d,ite_self,max_self,max_eq_left (Nat.zero_le _)];rw[uqw,(uAD1).2 (by omega)]
  omega
 exact (Finset.sum_le_sum_of_subset Finset.subset_union_right).trans_eq g
def back49 (D:ubN)(r t u:K[X]):=
 ujD D r (t^2*u)-(u.natDegree+9*t.natDegree)
end
section
open ucP
local notation "E" => FractionRing K[X]
local notation "ext" => (extend jK)
section
end
section
lemma NativeAlphaData.TerminalData.u7y {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} {A:NativeAlphaData s p q R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r:K[X]}(data:A.TerminalData B r)(p2:p^2=(D.gj 2*D.gj 0).derivative)(j:q^2=(D.gj 2*D.gj 1).derivative)(l:r^2=(D.gj 1*D.gj 0).derivative)(cut d:K[X])(x:L) {b:TerminalSiteKind}(f:TerminalSiteAt D x b)
  {m:ℤ}(c:TerminalPointRows b (data.pointNumbers x m)):
  let n:=data.pointNumbers x m
  8*(n.determinantRoot-2*ord x (ext (planeMap cut))-ord x (ext (planeMap d)))-
   4*(n.secondNumerator-n.firstDirection+ord x (ext (planeMap cut)))-34-31*b.lowAllowance<=
   (uhB D cut d x:ℤ):=by
 let n:=data.pointNumbers x m;have det:n.determinant=2*n.determinantRoot:=c.det_eq;have v:n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator:=c.S_eq;have i:0<= n.leading:=c.leading_nonneg
 have t:0<= n.finalSource:=by
  rcases c.second_source_simple with h|h<;>change n.finalSource=_ at h<;>omega
 have (k:TerminalSiteKind):0<= k.lowAllowance:=by cases k<;> decide
 have g:=this b;obtain ⟨node,low,_⟩:=f.site_values
 have e:ord x (ext (planeMap D.ResY))=11*ord x (ext (planeMap Ndom))+n.leading+n.finalSource+
   4*n.resultantDirection:=data.resultant_order p2 j l x
 rw[ucj,ucj] at e;unfold uhB;apply le_trans _ (Int.ofNat_le.mpr (le_max_left _ _));apply le_trans _ (Int.ofNat_le.mpr ucD.Jet49.uAzh);rw[ucj,ucj,low];simpa only[add_zero] using uA84 (a:=rootMultiplicity x (cut.map jK)) (o:=rootMultiplicity x (d.map jK)) det v i t g e (Or.inl rfl) rfl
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
def urP (s p:ℤ):ℤ:=if 0<s+2*p then 66 else 0
private lemma uAzj {a b R c d e:ℕ} {n r s:ℤ}(g:c=0)(i:0<= n)(j:2*(d:ℤ)<=a)(k:(d:ℤ)<=4*r)(f:(a:ℤ)+b<=2*r+2*d+e+1)(h:s+34+31*n+11*e+a+8*d<=(R:ℤ)) :
  5*s-40*r+urP s d<=3*((min ((R-(34+11*e+31*n.toNat+20*c+8*d))+
   (if 34+11*e+31*n.toNat+20*c+8*d<=R then uiW R a b else 0))
   ((R-(34+11*e+31*n.toNat+20*c+8*d))+4*(R-(34+11*e+31*n.toNat+20*c+8*d)+34-9*d)):ℕ):ℤ):=by
 unfold uiW urP;split_ifs<;>omega
private lemma uC7X {n:TerminalPointNumbers} {c:TerminalSiteKind}(b:TerminalPointRows c n):
  0<=2*n.terminalDenominator+n.finalSource/\n.firstCoefficient<=2*n.terminalDenominator+n.finalSource:=by
 have h:=b.second_factor;have u:=b.D_eq;have k:=b.cross_polynomial_nonneg;have w:=b.umD;have z:=b.cross_nonneg;have s:=b.second_source_simple;have l:=b.uiX;have a:c.lowAllowance<=1:=by cases c<;>decide
 omega
private lemma uC7Y {n:TerminalPointNumbers} {kind:TerminalSiteKind}
  {x:L} {A0 B0:Polynomial L} {R c pole node:ℕ}
  (bn:B0≠0)
  (pr:TerminalPointRows kind n)
  (mov:uwW (c:ℤ) (pole:ℤ) kind n)
  (aa:(A0.rootMultiplicity x:ℤ)=n.leading)
  (bb:(B0.rootMultiplicity x:ℤ)=n.middle+node)
  (ro:(R:ℤ)=11*(node:ℤ)+n.leading+n.finalSource+4*n.resultantDirection) :
  5*(8*(n.determinantRoot-2*(c:ℤ)-(pole:ℤ))-
   4*(n.secondNumerator-n.firstDirection+(c:ℤ))-34-31*kind.lowAllowance)-
  40*(2*n.terminalDenominator+n.finalSource-c-pole)+
  urP (8*(n.determinantRoot-2*(c:ℤ)-(pole:ℤ))-
   4*(n.secondNumerator-n.firstDirection+(c:ℤ))-34-31*kind.lowAllowance) pole <=
   3*(uqw x A0 B0 R (34+11*node+31*kind.lowAllowance.toNat+20*c+8*pole) (9*pole):ℤ):=by
 have lm:0<=kind.lowAllowance/\kind.lowAllowance<=1:=by cases kind <;>decide
 have det:=pr.det_eq
 have sr:=pr.S_eq
 have sn:=pr.second_source_simple
 have fst:=pr.first_factor
 have src:=pr.first_source_simple
 obtain ⟨r0,r1⟩:=uC7X pr
 rcases mov with ⟨cc,pp⟩|⟨pp,raw⟩|⟨cc,d,B,m,pp,raw⟩
 .simp only[uqw,cash51,upW,ite_eq_right bn]
  apply uAzj (by omega) lm.1<;>omega
 .obtain ⟨u,v,w,z⟩:=raw.paid pr
  unfold urP;split_ifs<;>omega
 .have l:=raw.a
  have u:=raw.b
  have k:=raw.pos
  simp only[uqw,cash51,upW,ite_eq_right bn]
  apply uAzj (by omega) lm.1<;>omega
theorem NativeAlphaData.TerminalData.uAV5 {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} {A:NativeAlphaData s p q R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r:K[X]}
  (data:A.TerminalData B r)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (cut pole:K[X]) (x:L) {kind:TerminalSiteKind} (atSite:TerminalSiteAt D x kind)
  {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m))
  (bn:D.gj 1≠0)
  (mov:uwW (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole))) kind (data.pointNumbers x m))
  : let n:=data.pointNumbers x m
  5*(8*(n.determinantRoot-2*ord x (ext (planeMap cut))-ord x (ext (planeMap pole)))-
   4*(n.secondNumerator-n.firstDirection+ord x (ext (planeMap cut)))-34-31*kind.lowAllowance)-
  40*(2*n.terminalDenominator+n.finalSource-ord x (ext (planeMap cut))-ord x (ext (planeMap pole)))+
  urP (8*(n.determinantRoot-2*ord x (ext (planeMap cut))-ord x (ext (planeMap pole)))-
   4*(n.secondNumerator-n.firstDirection+ord x (ext (planeMap cut)))-34-31*kind.lowAllowance) (ord x (ext (planeMap pole)))<=
   3*(uhB D cut pole x:ℤ):=by
 let n:=data.pointNumbers x m
 have ro:ord x (ext (planeMap D.ResY))=11*ord x (ext (planeMap Ndom))+n.leading+n.finalSource+
   4*n.resultantDirection:=data.resultant_order p2 q2 r2 x
 have aa:ord x (ext (planeMap (D.gj 2)))=n.leading:=rfl
 have bb:ord x (ext (planeMap (D.gj 1)))=n.middle+ord x (ext (planeMap Ndom)):=by
  change _=_-_+_
  exact (sub_add_cancel _ _).symm
 obtain ⟨_,low,_⟩:=atSite.site_values
 rw[ucj] at aa
 rw[ucj,ucj] at bb ro mov
 unfold uhB
 rw[ucj,ucj,low]
 have nb:(D.gj 1).map jK≠0:=fun h=>bn ((Polynomial.map_injective jK (jK).injective) (by simpa using h))
 exact (uC7Y nb pr mov aa bb ro).trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (le_max_left _ _)) (by decide))
end
end ProximityPrize.SubmissionBinaryLower.ubQ
end
set_option maxHeartbeats 2000000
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
section
lemma uABY {b:TerminalSiteKind} {n:TerminalPointNumbers}(a:TerminalPointRows b n) :
  uuC b.lowAllowance n.leading n.middle n.firstCoefficient n.initialSource
  n.firstNumerator n.secondNumerator n.finalSource n.crossPolynomial n.effectivePole
  n.determinantRoot (n.secondNumerator-n.firstDirection) (2*n.terminalDenominator+n.finalSource):=by
 obtain ⟨_,_,_,_,_,_,hi,_,_,src⟩:=uod a;have f:=a.second_factor;have ow:=a.wronskian;have de:=a.D_eq
 have c:b.lowAllowance=1 -> b.isNode=1:=by
  cases b<;>decide
 refine ⟨hi,a.leading_nonneg,a.middle_lower,a.uiX,a.first_source_simple,
  a.second_source_simple,a.first_numerator_nonneg,a.cross_polynomial_nonneg,a.effective_pole_nonneg,
  a.first_factor,by omega,by omega,?_,?_,?_,?_,fun i=>a.originY (c i),?_,src,?_,?_,?_,?_⟩
 .rw[<-ow];exact a.effective_pole_cap
 .have e:=a.determinant_lower
  unfold TerminalPointNumbers.halfPole at e;have g:=a.det_eq;omega
 .have x:=a.shift_cap
  have y:=a.loss;have z:=a.phi_eq;omega
 .have x:=a.middle_plane
  have y:=a.umD;unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole at x;clear*-x y ow f;omega
 .intro z i
  have o:=a.originY1 (c i);simp[z] at o;exact o
 .intro d
  exact ⟨fun h=>(ukb a d h).1,fun h=>(unb a d h).1⟩
 all_goals
  have x:=a.w_eq;have y:=a.phi_eq;have z:=a.polar_eq
  first
  | have t:=a.polar_triangle;clear*-x y z t;omega
  | have t:=a.root_triangle;clear*-x y z t;omega
  | have t:=a.shift_triangle;clear*-x y z t;omega
lemma uA80 {i a h u y g G e p m k w r:ℤ}(s:uuC i a h u y g G e p m k w r)(b:0<G)(up:r+i<w)(c:r-e<2*(w-G-i)):2*h+w<=2*r/\w<=2*r+i:=by
 have f:=s.low;have o:=(s.basic b.le).1
 have n:p<G:=by
  by_contra! ge
  have lo:=(s.atFar b ge).2;omega
 have d:=(s.cross b).1 n;have ur:=s.pay;have sh:=s.shift;have j:=s.midpay;have l:w-i <= m:=by omega
 have mm:=s.wr;clear*-j l d ur c f mm;omega
end
section
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1100000
private lemma uBWy {x:L} {a b v u:L[X]} {o:ℤ}(g:a*v+b*u≠0)(j:((a*v+b*u).rootMultiplicity x:ℤ)<=o)(i:o+2<=b.rootMultiplicity x):v≠0/\(a.rootMultiplicity x:ℤ)+v.rootMultiplicity x<=o:=by
 let n:ℕ:=(o+1).toNat
 have c:¬ (X-C x)^n∣a*v+b*u:=by
  intro h;have e:=(le_rootMultiplicity_iff g).mpr h;unfold n at e;omega
 have h:¬ (X-C x)^n∣a*v:=fun d=>c (dvd_add d (dvd_mul_of_dvd_left
  ((pow_dvd_pow _ (show n<=b.rootMultiplicity x by unfold n;omega)).trans (pow_rootMultiplicity_dvd b x)) _))
 have av:a*v≠0:=fun z=>h (by rw[z];exact dvd_zero _)
 have f:v≠0:=right_ne_zero_of_mul av;have bound:=mt (le_rootMultiplicity_iff av).mp h;rw[rootMultiplicity_mul av] at bound;unfold n at bound;exact ⟨f,by omega⟩
private lemma uDLH {s:FractionRing L[X]} {x:L} {c:K} {w:ℤ}(b:0<w)(a:s+ext (planeMap (C c))≠0)(le:ord x (s+ext (planeMap (C c)))<= -w): s≠0/\ord x s<= -w:=by
 by_cases h:ext (planeMap (C c))=0
 .rw[h,add_zero] at a le
  exact ⟨a,le⟩
 have t:=uiJ x a (neg_ne_zero.mpr h)
  (by rw[ord_neg x h,uiZ];omega)
 rw[add_neg_cancel_right] at t;exact ⟨t.1,t.2.le.trans le⟩
private lemma uD1x {D:ubN} {s:ubh D} {q:K[X]}(j:q≠0)(i:q^2=(D.gj 2*D.gj 1).derivative)
  {x:L} {w r:ℤ}(e:ord x (ext (planeMap q))=r)(a:ext (planeValue s)≠0/\ord x (ext (planeValue s))<= -w)(f:2*r-w+2<=(((D.gj 1).map jK).rootMultiplicity x:ℤ)) :
  (D.f0.coeff 2).map jK≠0/\(((D.gj 2).map jK).rootMultiplicity x:ℤ)+
  ((D.f0.coeff 2).map jK).rootMultiplicity x<=2*r-w:=by
 have c:ext (planeMap q)≠0:=(_root_.map_ne_zero ext).mpr
  ((_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr j)
 have d:=uy7 s 2 1;have g:D.f0.coeff 2=(D.Pj 1).comp (X^2):=D.uvp 1;have h:D.f0.coeff 4=(D.Pj 2).comp (X^2):=D.uvp 2;rw[<-i,<-g,<-h] at d;let U:=D.gj 2*D.f0.coeff 2+D.gj 1*D.f0.coeff 4
 have eq:ext (planeMap U)=(ext (planeMap q))^2*ext (planeValue s):=by
  unfold U;rw[<-d,map_mul,map_pow,map_pow]
 have k:U≠0:=by
  intro z;have zz:=mul_ne_zero (pow_ne_zero 2 c) a.1;rw[<-eq,z,map_zero,map_zero] at zz;exact zz rfl
 have b:U.map jK≠0:=fun z=>k ((Polynomial.map_injective jK (jK).injective) (by simpa using z))
 have le:((U.map jK).rootMultiplicity x:ℤ)<=2*r-w:=by
  rw[<- ucj,eq,ord_mul x (pow_ne_zero 2 c) a.1,ord_pow x c,e];have l:=a.2;omega
 unfold U at b le;rw[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul] at b le;exact uBWy b le f
private lemma uCcy {a:TerminalSiteKind} {n:TerminalPointNumbers}(b:TerminalPointRows a n)(d:0<n.secondNumerator)(up:2*n.terminalDenominator+n.finalSource+a.lowAllowance<n.secondNumerator-n.firstDirection)(f:n.finalSource=0) {m:ℤ}(uC:n.shiftedLoss<=max 0 (2*m-n.wronskianOrder)+2*a.lowAllowance) :
  a.isNode=0/\a.lowAllowance=0/\n.wronskianOrder=2*n.terminalDenominator+n.finalSource /\
  0<n.secondNumerator-n.firstDirection/\n.secondNumerator-n.firstDirection<=m:=by
 have c:=uABY b
 have h:a.isNode=0/\a.lowAllowance=0:=by
  have o:=b.originY1;rw[ite_eq_left d] at o
  cases a<;>simp[TerminalSiteKind.isNode,TerminalSiteKind.lowAllowance,f] at o ⊢
 have i:n.crossPolynomial<n.secondNumerator:=by
  by_contra! ge
  have lo:=(c.atFar d ge).2;omega
 have g:=(c.cross d).1 i;have j:=(c.basic d.le).1;have ur:=c.pay;have eq:=b.wronskian;have loss:=b.loss;have e:=b.phi_eq;clear*-h g j ur eq loss e uC up;omega
private lemma uBlt {x:L} {R:ℕ} {a b v:L[X]} {o:ℤ}(c:b≠0)(big:34<=R)(pay:o+2<=(b.rootMultiplicity x:ℤ)->v≠0/\(a.rootMultiplicity x:ℤ)+v.rootMultiplicity x<=o):
  5*(R:ℤ)-104-20*o-10*a.rootMultiplicity x<=
   3*(max (uqw x a b R 34 0) (uoT x R a b v):ℕ):=by by_cases d:o+2<=(b.rootMultiplicity x:ℤ);{obtain ⟨vn,lo⟩:=pay d;have e:25<=R/\v≠0/\v.rootMultiplicity x+2<=b.rootMultiplicity x:=⟨by omega,vn,by omega⟩;rw[uoT,ite_eq_left e];omega};simp only[uqw,cash51,upW,ite_eq_left big,ite_eq_right c,uiW];omega
def uAYh (b:TerminalSiteKind)(n:TerminalPointNumbers)(c p ρ:ℤ):Prop :=
  c=0 -> p=0 -> 0<n.secondNumerator ->
  2*n.terminalDenominator+n.finalSource+b.lowAllowance<n.secondNumerator-n.firstDirection ->
  n.finalSource=0 ->
  let a:=8*n.determinantRoot-4*(n.secondNumerator-n.firstDirection)+n.leading+n.finalSource
  34<=a -> 5*a-104-20*(2*(2*n.terminalDenominator+n.finalSource)-
   (n.secondNumerator-n.firstDirection))-10*n.leading<=3*ρ
lemma NativeAlphaData.TerminalData.uso {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} {A:NativeAlphaData s p q R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r:K[X]}(data:A.TerminalData B r)(p0:s.P0≠0)(l:D.gj 1≠0)(t:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(d:q^2=(D.gj 2*D.gj 1).derivative)(v:r^2=(D.gj 1*D.gj 0).derivative)(Tn:T≠0)(norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402)(cap: ∀ i,D.k i<=3)(ab: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)(x:L)
  {a:TerminalSiteKind}(ac:TerminalSiteAt D x a)(cut f:K[X]) {b:ℤ}(c:TerminalPointRows a (data.pointNumbers x b)) :
  uAYh a (data.pointNumbers x b) (ord x (ext (planeMap cut))) (ord x (ext (planeMap f)))
   (uhB D cut f x):=by
 obtain ⟨y,e,m,site,me,aReg,bh,ol,factor,qOrd,m0,mθ,kC,uC,vO,pos,cO,zB,yB,oB,
  polar,polarLower,payer,wL,tL,nodes⟩:=
  uAil A B p0 l t r p2 d v data.R_ne Tn data norm width cap ab x
 let n:=data.pointNumbers x b;obtain ⟨me',allow,three⟩:=ac.site_values;intro o hp gp up fe xR big;rw[allow] at uC;obtain ⟨nn,ii,wr,w0,wle⟩:=uCcy c gp up fe uC;have en:e=0:=me.symm.trans (me'.trans nn);obtain ⟨vn,vl⟩:=pos (by clear*-w0 wle;omega)
 rw[map_add] at vn vl;rw[en,allow,ii] at vl;have low:=uDLH w0 vn (vl.le.trans (by clear*-wle;omega))
 have pay:=uD1x t d (s:=s) (x:=x) wr low
 have ro:ord x (ext (planeMap D.ResY))=11*ord x (ext (planeMap Ndom))+n.leading+n.finalSource+
   4*n.resultantDirection:=data.resultant_order p2 d v x
 have j:ord x (ext (planeMap (D.gj 2)))=n.leading:=rfl;rw[nn,ucj] at me';rw[ucj,ucj] at ro;rw[ucj] at j o hp
 have w:((D.ResY.map jK).rootMultiplicity x:ℤ)=xR:=by
  have g:=c.det_eq;have z:=c.S_eq;clear*-g z ro me';change _=8*n.determinantRoot-4*(n.secondNumerator-n.firstDirection)+n.leading+n.finalSource;change _=11*_+n.leading+n.finalSource+4*n.resultantDirection at ro;change n.determinant=2*n.determinantRoot at g;change n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator at z;omega
 have nb:(D.gj 1).map jK≠0:=fun h=>l ((Polynomial.map_injective jK (jK).injective) (by simpa using h))
 have rs:=uBlt (R:=(D.ResY.map jK).rootMultiplicity x) nb
  (by clear*-w big;omega) pay
 rw[j,w] at rs;have ae:=Int.ofNat_eq_zero.mp me';have ad:=Int.ofNat_eq_zero.mp o;have af:=Int.ofNat_eq_zero.mp hp;simp only[uhB,allow,ii,ae,ad,af,Int.toNat_zero,mul_zero,add_zero,and_self,ite_true]
 exact rs.trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr
   (max_le_max le_rfl (le_max_left _ _))) (by decide))
end
end
