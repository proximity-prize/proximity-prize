import ProximityPrize.SubmissionBinaryLower.FourthJetMint49
import ProximityPrize.SubmissionBinaryLower.PackOfFourthMoveCharge47
set_option Elab.async false

set_option linter.all false

section UnitFourthJetChargeValue49
set_option maxHeartbeats 900000
set_option maxRecDepth 3600
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
noncomputable section
section
open B6407Prefix.Jet49
def poleCash53 (R c p i:ℕ):ℕ :=
 if p=0 then 0 else 5*R-(100*c+44*p+min (14*p) 28+7*i)
def refund49 (D:KerD45Data) (r pole:K[X]) (v:L):=
 max (guarded51 v ((D.gj 2).map jK) ((D.gj 1).map jK) (rootMultiplicity v (D.ResY.map jK))
  (34+11*rootMultiplicity v (Ndom.map jK)+31*(squarePolarAllowance D v).toNat+
   20*rootMultiplicity v (r.map jK)+8*rootMultiplicity v (pole.map jK))
  (9*rootMultiplicity v (pole.map jK)))
  (max (if rootMultiplicity v (r.map jK)=0∧rootMultiplicity v (pole.map jK)=0 ∧
     rootMultiplicity v (Ndom.map jK)=0 then
   creditD53 v (rootMultiplicity v (D.ResY.map jK)) ((D.gj 2).map jK)
    ((D.gj 1).map jK) ((D.f0.coeff 2).map jK)
  else poleCash53 (rootMultiplicity v (D.ResY.map jK)) (rootMultiplicity v (r.map jK))
   (rootMultiplicity v (pole.map jK)) (squarePolarAllowance D v).toNat)
   (if rootMultiplicity v (r.map jK)=0∧rootMultiplicity v (pole.map jK)=0 then
    Light54.cash D v (rootMultiplicity v (D.ResY.map jK))
     (25+20*rootMultiplicity v (Ndom.map jK)+21*(squarePolarAllowance D v).toNat)
    else 0))
theorem minRefund51 {d u lead src mode det dir r0 r1 ds:ℤ} {p h a o:ℕ}
  (dm:det=2*d) (dr:dir=det+u-r0) (ln:0≤lead) (sn:0≤src) (b0:0≤mode)
  (ro:(p:ℤ)=11*(h:ℤ)+lead+src+4*dir)
  (rr:r1=0∨r1=lead) (sel:ds=r0-u) :
  8*(d-2*(a:ℤ)-(o:ℤ))-4*(ds+(a:ℤ))+r1-34-31*mode ≤
  ((p-(34+11*h+31*mode.toNat+20*a+8*o):ℕ):ℤ) :=by
 omega
def rebate49 (D:KerD45Data) (r pole:K[X]):=
 ∑v∈(D.ResY.map jK).roots.toFinset,refund49 D r pole v
theorem refund49_sum (D:KerD45Data) (r pole:K[X]) (S:Finset L):
  (∑v∈S,refund49 D r pole v)≤ rebate49 D r pole:=by
 let V:=(D.ResY.map jK).roots.toFinset
 have eq:(∑v∈V∪S,refund49 D r pole v)=rebate49 D r pole:=by
  symm
  apply Finset.sum_subset (show V⊆V∪S from Finset.subset_union_left)
  intro z _ h
  have e:rootMultiplicity z (D.ResY.map jK)=0:=by
   rw[←count_roots]
   exact Multiset.count_eq_zero.mpr fun m=>h (Multiset.mem_toFinset.mpr m)
  unfold refund49
  rw[e]
  have zz (u v w:ℕ):poleCash53 0 u v w=0:=by unfold poleCash53;split<;>omega
  have zc (a b f:L[X]):creditD53 z 0 a b f=0:=by simp[creditD53]
  have cl (u i:ℕ):Light54.cash D z 0 (25+20*u+21*i)=0:=by
   have h:=Light54.cash_le D z (R:=0) (due:=25+20*u+21*i) (by omega)
   omega
  rw[zz,zc,ite_self,cl,ite_self,max_self,max_eq_left (Nat.zero_le _)]
  rw[guarded51,(cash_cap51).2 (by omega)]
  omega
 exact (Finset.sum_le_sum_of_subset Finset.subset_union_right).trans_eq eq
def back49 (D:KerD45Data) (r t u:K[X]):=
 rebate49 D r (t^2*u)-(u.natDegree+9*t.natDegree)
end
section
open B6407ExteriorNative
local notation "E" => FractionRing K[X]
local notation "ext" => (extend jK)
section
theorem NativeAlphaData.TerminalData.paypoint50 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} {A:NativeAlphaData s p q R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r:K[X]}
  (data:A.TerminalData B r)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (cut pole:K[X]) (x:L) {kind:TerminalSiteKind} (atSite:TerminalSiteAt D x kind)
  {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m)):
  let n:=data.pointNumbers x m
  8*(n.determinantRoot-2*ord x (ext (planeMap cut))-ord x (ext (planeMap pole)))-
   4*(n.secondNumerator-n.firstDirection+ord x (ext (planeMap cut)))+n.leading-34-31*kind.lowAllowance≤
   (refund49 D cut pole x:ℤ):=by
 let n:=data.pointNumbers x m
 have det:n.determinant=2*n.determinantRoot:=pr.det_eq
 have sr:n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator:=pr.S_eq
 have ln:0≤ n.leading:=pr.leading_nonneg
 have sn:0≤ n.finalSource:=by
  rcases pr.second_source_simple with h|h<;>change n.finalSource=_ at h<;>omega
 have (k:TerminalSiteKind):0≤ k.lowAllowance:=by cases k<;> decide
 have b0:=this kind
 obtain ⟨node,low,_⟩:=atSite.site_values
 have ro:ord x (ext (planeMap D.ResY))=11*ord x (ext (planeMap Ndom))+n.leading+n.finalSource+
   4*n.resultantDirection:=data.resultant_order p2 q2 r2 x
 rw[extended_polynomial_order,extended_polynomial_order] at ro
 unfold refund49
 apply le_trans _ (Int.ofNat_le.mpr (le_max_left _ _))
 apply le_trans _ (Int.ofNat_le.mpr B6407Prefix.Jet49.guard_base51)
 rw[extended_polynomial_order,extended_polynomial_order,low]
 exact minRefund51 det sr ln sn b0 ro (Or.inr rfl) rfl
end
section
theorem NativeAlphaData.TerminalData.paypoint49 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} {A:NativeAlphaData s p q R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r:K[X]}
  (data:A.TerminalData B r)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (cut pole:K[X]) (x:L) {kind:TerminalSiteKind} (atSite:TerminalSiteAt D x kind)
  {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m)):
  let n:=data.pointNumbers x m
  8*(n.determinantRoot-2*ord x (ext (planeMap cut))-ord x (ext (planeMap pole)))-
   4*(n.secondNumerator-n.firstDirection+ord x (ext (planeMap cut)))-34-31*kind.lowAllowance≤
   (refund49 D cut pole x:ℤ):=by
 let n:=data.pointNumbers x m
 have det:n.determinant=2*n.determinantRoot:=pr.det_eq
 have sr:n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator:=pr.S_eq
 have ln:0≤ n.leading:=pr.leading_nonneg
 have sn:0≤ n.finalSource:=by
  rcases pr.second_source_simple with h|h<;>change n.finalSource=_ at h<;>omega
 have (k:TerminalSiteKind):0≤ k.lowAllowance:=by cases k<;> decide
 have b0:=this kind
 obtain ⟨node,low,_⟩:=atSite.site_values
 have ro:ord x (ext (planeMap D.ResY))=11*ord x (ext (planeMap Ndom))+n.leading+n.finalSource+
   4*n.resultantDirection:=data.resultant_order p2 q2 r2 x
 rw[extended_polynomial_order,extended_polynomial_order] at ro
 unfold refund49
 apply le_trans _ (Int.ofNat_le.mpr (le_max_left _ _))
 apply le_trans _ (Int.ofNat_le.mpr B6407Prefix.Jet49.guard_base51)
 rw[extended_polynomial_order,extended_polynomial_order,low]
 simpa only [add_zero] using minRefund51 (a:=rootMultiplicity x (cut.map jK)) (o:=rootMultiplicity x (pole.map jK)) det sr ln sn b0 ro (Or.inl rfl) rfl
end
end
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitFourthJetChargeValue49

section UnitPayD53
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 3600
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
noncomputable section
open B6407ExteriorNative
local notation "E" => FractionRing K[X]
local notation "ext" => (extend jK)
open B6430Wall1R B6407Prefix.Jet49
def boost51 (s p:ℤ):ℤ:=if 0<s+2*p then 66 else 0
private theorem guarded_mul51 {a b R c pole node:ℕ} {n r s:ℤ}
  (hc:c=0) (hn:0≤ n)
  (hp:2*(pole:ℤ)≤a) (hr:(pole:ℤ)≤4*r)
  (hb:(a:ℤ)+b≤2*r+2*pole+node+1)
  (hh:s+34+31*n+11*node+a+8*pole≤(R:ℤ)) :
  5*s-40*r+boost51 s pole≤3*((min ((R-(34+11*node+31*n.toNat+20*c+8*pole))+
   (if 34+11*node+31*n.toNat+20*c+8*pole≤R then extra51 R a b else 0))
   ((R-(34+11*node+31*n.toNat+20*c+8*pole))+4*(R-(34+11*node+31*n.toNat+20*c+8*pole)+34-9*pole)):ℕ):ℤ):=by
 unfold extra51 boost51
 split_ifs<;>omega
private theorem point_floor51 {n:TerminalPointNumbers} {kind:TerminalSiteKind}
  (pr:TerminalPointRows kind n):
  0≤2*n.terminalDenominator+n.finalSource∧n.firstCoefficient≤2*n.terminalDenominator+n.finalSource:=by
 have h:=pr.second_factor
 have u:=pr.D_eq
 have k:=pr.cross_polynomial_nonneg
 have w:=pr.cross_formula
 have z:=pr.cross_nonneg
 have s:=pr.second_source_simple
 have l:=pr.source_lower
 have a:kind.lowAllowance≤1:=by cases kind<;>decide
 omega
private theorem point_guard51 {n:TerminalPointNumbers} {kind:TerminalSiteKind}
  {x:L} {A0 B0:Polynomial L} {R c pole node:ℕ}
  (bn:B0≠0)
  (pr:TerminalPointRows kind n)
  (mov:MoveAt48 (c:ℤ) (pole:ℤ) kind n)
  (aa:(A0.rootMultiplicity x:ℤ)=n.leading)
  (bb:(B0.rootMultiplicity x:ℤ)=n.middle+node)
  (ro:(R:ℤ)=11*(node:ℤ)+n.leading+n.finalSource+4*n.resultantDirection) :
  5*(8*(n.determinantRoot-2*(c:ℤ)-(pole:ℤ))-
   4*(n.secondNumerator-n.firstDirection+(c:ℤ))-34-31*kind.lowAllowance)-
  40*(2*n.terminalDenominator+n.finalSource-c-pole)+
  boost51 (8*(n.determinantRoot-2*(c:ℤ)-(pole:ℤ))-
   4*(n.secondNumerator-n.firstDirection+(c:ℤ))-34-31*kind.lowAllowance) pole ≤
   3*(guarded51 x A0 B0 R (34+11*node+31*kind.lowAllowance.toNat+20*c+8*pole) (9*pole):ℤ):=by
 have lm:0≤kind.lowAllowance∧kind.lowAllowance≤1:=by cases kind <;>decide
 have det:=pr.det_eq
 have sr:=pr.S_eq
 have sn:=pr.second_source_simple
 have fst:=pr.first_factor
 have src:=pr.first_source_simple
 obtain ⟨r0,r1⟩:=point_floor51 pr
 rcases mov with ⟨cc,pp⟩|⟨pp,raw⟩|⟨cc,d,B,m,pp,raw⟩
 ·simp only[guarded51,cash51,profit51,ite_eq_right bn]
  apply guarded_mul51 (by omega) lm.1<;>omega
 ·obtain ⟨u,v,w,z⟩:=raw.paid pr
  unfold boost51;split_ifs<;>omega
 ·have l:=raw.a
  have u:=raw.b
  have k:=raw.pos
  simp only[guarded51,cash51,profit51,ite_eq_right bn]
  apply guarded_mul51 (by omega) lm.1<;>omega
theorem NativeAlphaData.TerminalData.paypointBoost51 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} {A:NativeAlphaData s p q R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r:K[X]}
  (data:A.TerminalData B r)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (cut pole:K[X]) (x:L) {kind:TerminalSiteKind} (atSite:TerminalSiteAt D x kind)
  {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m))
  (bn:D.gj 1≠0)
  (mov:MoveAt48 (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole))) kind (data.pointNumbers x m))
  : let n:=data.pointNumbers x m
  5*(8*(n.determinantRoot-2*ord x (ext (planeMap cut))-ord x (ext (planeMap pole)))-
   4*(n.secondNumerator-n.firstDirection+ord x (ext (planeMap cut)))-34-31*kind.lowAllowance)-
  40*(2*n.terminalDenominator+n.finalSource-ord x (ext (planeMap cut))-ord x (ext (planeMap pole)))+
  boost51 (8*(n.determinantRoot-2*ord x (ext (planeMap cut))-ord x (ext (planeMap pole)))-
   4*(n.secondNumerator-n.firstDirection+ord x (ext (planeMap cut)))-34-31*kind.lowAllowance) (ord x (ext (planeMap pole)))≤
   3*(refund49 D cut pole x:ℤ):=by
 let n:=data.pointNumbers x m
 have ro:ord x (ext (planeMap D.ResY))=11*ord x (ext (planeMap Ndom))+n.leading+n.finalSource+
   4*n.resultantDirection:=data.resultant_order p2 q2 r2 x
 have aa:ord x (ext (planeMap (D.gj 2)))=n.leading:=rfl
 have bb:ord x (ext (planeMap (D.gj 1)))=n.middle+ord x (ext (planeMap Ndom)):=by
  change _=_-_+_
  exact (sub_add_cancel _ _).symm
 obtain ⟨_,low,_⟩:=atSite.site_values
 rw[extended_polynomial_order] at aa
 rw[extended_polynomial_order,extended_polynomial_order] at bb ro mov
 unfold refund49
 rw[extended_polynomial_order,extended_polynomial_order,low]
 have nb:(D.gj 1).map jK≠0:=fun h=>bn ((Polynomial.map_injective jK (jK).injective) (by simpa using h))
 exact (point_guard51 nb pr mov aa bb ro).trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (le_max_left _ _)) (by decide))
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end
set_option maxHeartbeats 2000000
set_option maxRecDepth 3600
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
noncomputable section
open B6407ExteriorNative
local notation "E" => FractionRing K[X]
local notation "ext" => (extend jK)
open B6430Wall1R B6407Prefix.Jet49
section
theorem plainShape52 {kind:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows kind n) :
  TShape47 kind.lowAllowance n.leading n.middle n.firstCoefficient n.initialSource
  n.firstNumerator n.secondNumerator n.finalSource n.crossPolynomial n.effectivePole
  n.determinantRoot (n.secondNumerator-n.firstDirection) (2*n.terminalDenominator+n.finalSource):=by
 obtain ⟨_,_,_,_,_,_,hi,_,_,src⟩:=wall1_basic pr
 have pe:=pr.second_factor
 have ow:=pr.wronskian
 have de:=pr.D_eq
 have node:kind.lowAllowance=1 → kind.isNode=1:=by
  cases kind<;>decide
 refine ⟨hi,pr.leading_nonneg,pr.middle_lower,pr.source_lower,pr.first_source_simple,
  pr.second_source_simple,pr.first_numerator_nonneg,pr.cross_polynomial_nonneg,pr.effective_pole_nonneg,
  pr.first_factor,by omega,by omega,?_,?_,?_,?_,fun i=>pr.originY (node i),?_,src,?_,?_,?_,?_⟩
 ·rw[←ow]; exact pr.effective_pole_cap
 ·have ht:=pr.determinant_lower
  unfold TerminalPointNumbers.halfPole at ht
  have du:=pr.det_eq
  omega
 ·have x:=pr.shift_cap
  have y:=pr.loss
  have z:=pr.phi_eq
  omega
 ·have x:=pr.middle_plane
  have y:=pr.cross_formula
  unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole at x
  clear * - x y ow pe
  omega
 ·intro z i
  have o:=pr.originY1 (node i)
  simp[z] at o
  exact o
 ·intro pos
  exact ⟨fun h=>(wall1_caseB_lt pr pos h).1,fun h=>(wall1_caseB_ge pr pos h).1⟩
 all_goals
  have x:=pr.w_eq
  have y:=pr.phi_eq
  have z:=pr.polar_eq
  first
  | have t:=pr.polar_triangle; clear * - x y z t; omega
  | have t:=pr.root_triangle; clear * - x y z t; omega
  | have t:=pr.shift_triangle; clear * - x y z t; omega
theorem middleHigh52 {i a h u y g G e p m k w r:ℤ} (s:TShape47 i a h u y g G e p m k w r)
  (pos:0<G) (up:r+i<w) (bill:r-e<2*(w-G-i)):2*h+w≤2*r∧w≤2*r+i:=by
 have i0:=s.low
 have rn:=(s.basic pos.le).1
 have pg:p<G:=by
  by_contra! ge
  have lo:=(s.atFar pos ge).2
  omega
 have gg:=(s.cross pos).1 pg
 have ur:=s.pay
 have sh:=s.shift
 have mp:=s.midpay
 have mw:w-i ≤ m:=by omega
 have mm:=s.wr
 clear * - mp mw gg ur bill i0 mm
 omega
def MidBill52 (i k r w a e G σ:ℤ):Prop :=
 8*k-4*w-34-31*i+a+e≤σ ∧
 (0<G → r+i<w → r-e<2*(w-G-i) → 0≤8*k-4*w-34-31*i+a+e →
  5*(8*k-4*w-34-31*i)-20*r+10*w-5*a+66≤3*σ)
private theorem cashMid52 {A B R node pole:ℕ} {i a h M e d r w G:ℤ}
  (ia:0 ≤ i) (iu:i≤1) (aa:0≤a) (ee:0≤e)
  (eqA:(A:ℤ)=a+4*d-2*(d%2)) (eqB:(B:ℤ)=h+2*d+node)
  (eqR:(R:ℤ)=11*node+A+e+M+34+31*i+12*d+4*(d%2))
  (dp:(pole:ℤ)=2*d)
  (md:0<G → r+i<w → r-e<2*(w-G-i) → 2*h+w≤2*r∧w≤2*r+i) :
  let due:=34+11*node+31*i.toNat+8*pole
  let σ:ℤ:=((min ((R-due)+(if due≤R then extra51 R A B else 0))
  ((R-due)+4*(R-due+34-9*pole)):ℕ):ℤ)+8*pole
  M+a+e≤σ∧(0<G → r+i<w → r-e<2*(w-G-i) → 0≤M+a+e →
  5*M-20*r+10*w-5*a+66≤3*σ):=by
 intro due σ
 have hd:(due:ℤ)=34+11*node+31*i+8*pole:=by unfold due; omega
 have v:M+a+e≤((R-due:ℕ):ℤ):=by omega
 constructor
 ·unfold σ
  omega
 intro gp up bill nonneg
 have mh:=md gp up bill
 have rr:due≤R:=by omega
 unfold σ extra51
 rw[if_pos rr]
 omega
def MidTicket52 (kind:TerminalSiteKind) (n:TerminalPointNumbers) (db dt σ:ℤ):Prop :=
 ∀ d m:ℤ,db=0 → dt=2*d →
  TShape47 kind.lowAllowance (n.leading-4*d+2*(d%2)) (n.middle-2*d)
   (n.firstCoefficient-3*d+d%2) n.initialSource n.firstNumerator n.secondNumerator n.finalSource
   n.crossPolynomial m (n.determinantRoot-2*d)
   (n.secondNumerator-n.firstDirection-d+d%2) (2*n.terminalDenominator+n.finalSource-3*d+d%2) →
  MidBill52 kind.lowAllowance (n.determinantRoot-2*d) (2*n.terminalDenominator+n.finalSource-3*d+d%2)
   (n.secondNumerator-n.firstDirection-d+d%2) (n.leading-4*d+2*(d%2)) n.finalSource n.secondNumerator σ
private theorem midTicketCore52 {n:TerminalPointNumbers} {kind:TerminalSiteKind}
  {x:L} {A B:Polynomial L} {R c p node:ℕ} (bn:B≠0)
  (pr:TerminalPointRows kind n)
  (aa:(A.rootMultiplicity x:ℤ)=n.leading) (bb:(B.rootMultiplicity x:ℤ)=n.middle+node)
  (ro:(R:ℤ)=11*(node:ℤ)+n.leading+n.finalSource+4*n.resultantDirection) :
  MidTicket52 kind n c p
   ((guarded51 x A B R (34+11*node+31*kind.lowAllowance.toNat+20*c+8*p) (9*p):ℤ)+8*p):=by
 intro d m hc hp sh
 have c0:c=0:=by omega
 have ia:=sh.low
 have ee:=pr.second_source_simple
 have de:=pr.det_eq
 have dr:=pr.S_eq
 simp only[guarded51,cash51,profit51,ite_eq_right bn,c0,mul_zero,add_zero]
 apply cashMid52 (h:=n.middle-2*d) (d:=d) (by omega) (by omega) sh.lead (by omega)
  (by omega) (by omega) (by omega) hp (middleHigh52 sh)
theorem NativeAlphaData.TerminalData.midTicket52 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} {A:NativeAlphaData s p q R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r:K[X]}
  (data:A.TerminalData B r)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (cut pole:K[X]) (x:L) {kind:TerminalSiteKind} (atSite:TerminalSiteAt D x kind)
  {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m))
  (bn:D.gj 1≠0)
  : MidTicket52 kind (data.pointNumbers x m) (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole)))
   ((refund49 D cut pole x:ℤ)+8*ord x (ext (planeMap pole))):=by
 let n:=data.pointNumbers x m
 have ro:ord x (ext (planeMap D.ResY))=11*ord x (ext (planeMap Ndom))+n.leading+n.finalSource+
   4*n.resultantDirection:=data.resultant_order p2 q2 r2 x
 have aa:ord x (ext (planeMap (D.gj 2)))=n.leading:=rfl
 have bb:ord x (ext (planeMap (D.gj 1)))=n.middle+ord x (ext (planeMap Ndom)):=by
  change _=_-_+_
  exact (sub_add_cancel _ _).symm
 obtain ⟨_,low,_⟩:=atSite.site_values
 rw[extended_polynomial_order] at aa
 rw[extended_polynomial_order,extended_polynomial_order] at bb ro
 unfold refund49
 rw[extended_polynomial_order,extended_polynomial_order,low]
 have nb:(D.gj 1).map jK≠0:=fun h=>bn ((Polynomial.map_injective jK (jK).injective) (by simpa using h))
 intro d m hc hp sh
 have mid:=midTicketCore52 nb pr aa bb ro d m hc hp sh
 unfold MidBill52 at mid ⊢
 exact ⟨mid.1.trans (add_le_add_left (Int.ofNat_le.mpr (le_max_left _ _)) _),
  fun g w h a=>(mid.2 g w h a).trans (mul_le_mul_of_nonneg_left
   (add_le_add_left (Int.ofNat_le.mpr (le_max_left _ _)) _) (by decide))⟩
end
section
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1100000
private theorem cancel53 {x:L} {a b v u:L[X]} {o:ℤ}
  (nz:a*v+b*u≠0) (le:((a*v+b*u).rootMultiplicity x:ℤ)≤o)
  (high:o+2≤b.rootMultiplicity x):v≠0∧(a.rootMultiplicity x:ℤ)+v.rootMultiplicity x≤o:= by
 let n:ℕ:=(o+1).toNat
 have small:¬ (X-C x)^n∣a*v+b*u:=by
  intro h
  have h':= (le_rootMultiplicity_iff nz).mpr h
  unfold n at h'
  omega
 have h:¬ (X-C x)^n∣a*v:=fun d=>small (dvd_add d (dvd_mul_of_dvd_left
  ((pow_dvd_pow _ (show n≤b.rootMultiplicity x by unfold n; omega)).trans (pow_rootMultiplicity_dvd b x)) _))
 have av:a*v≠0:=fun z=>h (by rw[z];exact dvd_zero _)
 have hv:v≠0:=right_ne_zero_of_mul av
 have bound:=mt (le_rootMultiplicity_iff av).mp h
 rw[rootMultiplicity_mul av] at bound
 unfold n at bound
 exact ⟨hv,by omega⟩
private theorem shift53 {s:FractionRing L[X]} {x:L} {c:K} {w:ℤ}
  (pos:0<w) (nz:s+ext (planeMap (C c))≠0)
  (le:ord x (s+ext (planeMap (C c)))≤ -w): s≠0∧ord x s≤ -w:=by
 by_cases h:ext (planeMap (C c))=0
 ·rw[h,add_zero] at nz le
  exact ⟨nz,le⟩
 have t:=ord_add_of_lt x nz (neg_ne_zero.mpr h)
  (by rw[ord_neg x h,extended_constant_order];omega)
 rw[add_neg_cancel_right] at t
 exact ⟨t.1,t.2.le.trans le⟩
private theorem wronsk53 {D:KerD45Data} {s:KerD45Syzygy D} {q:K[X]}
  (qn:q≠0) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  {x:L} {w r:ℤ} (qnOrd:ord x (ext (planeMap q))=r)
  (low:ext (planeValue s)≠0∧ord x (ext (planeValue s))≤ -w)
  (high:2*r-w+2≤(((D.gj 1).map jK).rootMultiplicity x:ℤ)) :
  (D.f0.coeff 2).map jK≠0∧(((D.gj 2).map jK).rootMultiplicity x:ℤ)+
  ((D.f0.coeff 2).map jK).rootMultiplicity x≤2*r-w:= by
 have qq:ext (planeMap q)≠0:=(_root_.map_ne_zero ext).mpr
  ((_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr qn)
 have hh:=native_plane_wronskian_product s 2 1
 have eq1:D.f0.coeff 2=(D.Pj 1).comp (X^2):=D.f0_coeff_even 1
 have eq2:D.f0.coeff 4=(D.Pj 2).comp (X^2):=D.f0_coeff_even 2
 rw[←q2,←eq1,←eq2] at hh
 let U:=D.gj 2*D.f0.coeff 2+D.gj 1*D.f0.coeff 4
 have eq:ext (planeMap U)=(ext (planeMap q))^2*ext (planeValue s):= by
  unfold U
  rw[←hh,map_mul,map_pow,map_pow]
 have rn:U≠0:=by
  intro z
  have zz:=mul_ne_zero (pow_ne_zero 2 qq) low.1
  rw[←eq,z,map_zero,map_zero] at zz
  exact zz rfl
 have nz:U.map jK≠0:=fun z=>rn ((Polynomial.map_injective jK (jK).injective) (by simpa using z))
 have le:((U.map jK).rootMultiplicity x:ℤ)≤2*r-w:=by
  rw[← extended_polynomial_order,eq,ord_mul x (pow_ne_zero 2 qq) low.1,ord_pow x qq,qnOrd]
  have vl:=low.2
  omega
 unfold U at nz le
 rw[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul] at nz le
 exact cancel53 nz le high
private theorem order53 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n) (gp:0<n.secondNumerator)
  (up:2*n.terminalDenominator+n.finalSource+kind.lowAllowance<n.secondNumerator-n.firstDirection)
  (fe:n.finalSource=0) {m:ℤ}
  (uC:n.shiftedLoss≤max 0 (2*m-n.wronskianOrder)+2*kind.lowAllowance) :
  kind.isNode=0∧kind.lowAllowance=0∧n.wronskianOrder=2*n.terminalDenominator+n.finalSource ∧
  0<n.secondNumerator-n.firstDirection∧n.secondNumerator-n.firstDirection≤m:=by
 have shape:=plainShape52 pr
 have nn:kind.isNode=0∧kind.lowAllowance=0:= by
  have o:=pr.originY1
  rw[ite_eq_left gp] at o
  cases kind<;>simp[TerminalSiteKind.isNode,TerminalSiteKind.lowAllowance,fe] at o ⊢
 have pg:n.crossPolynomial<n.secondNumerator:=by
  by_contra! ge
  have lo:=(shape.atFar gp ge).2
  omega
 have gg:=(shape.cross gp).1 pg
 have r0:=(shape.basic gp.le).1
 have ur:=shape.pay
 have eq:=pr.wronskian
 have loss:=pr.loss
 have phi:=pr.phi_eq
 clear * - nn gg r0 ur eq loss phi uC up
 omega
private theorem directCost53 {x:L} {R:ℕ} {a b v:L[X]} {o:ℤ}
  (bn:b≠0) (big:34≤R)
  (pay:o+2≤(b.rootMultiplicity x:ℤ)→v≠0∧(a.rootMultiplicity x:ℤ)+v.rootMultiplicity x≤o):
  5*(R:ℤ)-104-20*o-10*a.rootMultiplicity x≤
   3*(max (guarded51 x a b R 34 0) (creditD53 x R a b v):ℕ):= by
 by_cases hi:o+2≤(b.rootMultiplicity x:ℤ)
 ·obtain ⟨vn,lo⟩:=pay hi
  have ok:25≤R∧v≠0∧v.rootMultiplicity x+2≤b.rootMultiplicity x:=⟨by omega,vn,by omega⟩
  rw[creditD53,ite_eq_left ok]
  omega
 simp only[guarded51,cash51,profit51,ite_eq_left big,ite_eq_right bn,extra51]
 omega
def Direct53 (kind:TerminalSiteKind) (n:TerminalPointNumbers) (c p ρ:ℤ):Prop :=
  c=0 → p=0 → 0<n.secondNumerator →
  2*n.terminalDenominator+n.finalSource+kind.lowAllowance<n.secondNumerator-n.firstDirection →
  n.finalSource=0 →
  let xR:=8*n.determinantRoot-4*(n.secondNumerator-n.firstDirection)+n.leading+n.finalSource
  34≤xR → 5*xR-104-20*(2*(2*n.terminalDenominator+n.finalSource)-
   (n.secondNumerator-n.firstDirection))-10*n.leading≤3*ρ
theorem NativeAlphaData.TerminalData.direct53 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} {A:NativeAlphaData s p q R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r:K[X]}
  (data:A.TerminalData B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<518751)
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L)
  {kind:TerminalSiteKind} (atSite:TerminalSiteAt D x kind)
  (cut pole:K[X]) {m0':ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m0')) :
  Direct53 kind (data.pointNumbers x m0') (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole)))
   (refund49 D cut pole x) :=by
 obtain ⟨y,e,m,site,me,aReg,bh,ol,factor,qOrd,m0,mθ,kC,uC,vO,pos,cO,zB,yB,oB,
  polar,polarLower,payer,wL,tL,nodes⟩:=
  native_alpha_terminal_plane_orders_credit A B p0 bn qn r p2 q2 r2 data.R_ne Tn data norm width cap primitive x
 let n:=data.pointNumbers x m0'
 obtain ⟨me',allow,three⟩:=atSite.site_values
 intro hc hp gp up fe xR big
 rw[allow] at uC
 obtain ⟨nn,ii,wr,w0,wle⟩:=order53 pr gp up fe uC
 have en:e=0:=me.symm.trans (me'.trans nn)
 obtain ⟨vn,vl⟩:=pos (by clear * - w0 wle;omega)
 rw[map_add] at vn vl
 rw[en,allow,ii] at vl
 have low:=shift53 w0 vn (vl.le.trans (by clear * - wle;omega))
 have pay:=wronsk53 qn q2 (s:=s) (x:=x) wr low
 have ro:ord x (ext (planeMap D.ResY))=11*ord x (ext (planeMap Ndom))+n.leading+n.finalSource+
   4*n.resultantDirection:=data.resultant_order p2 q2 r2 x
 have aa:ord x (ext (planeMap (D.gj 2)))=n.leading:=rfl
 rw[nn,extended_polynomial_order] at me'
 rw[extended_polynomial_order,extended_polynomial_order] at ro
 rw[extended_polynomial_order] at aa hc hp
 have rn:((D.ResY.map jK).rootMultiplicity x:ℤ)=xR:=by
  have det:=pr.det_eq
  have ss:=pr.S_eq
  clear * - det ss ro me'
  change _=8*n.determinantRoot-4*(n.secondNumerator-n.firstDirection)+n.leading+n.finalSource
  change _=11*_+n.leading+n.finalSource+4*n.resultantDirection at ro
  change n.determinant=2*n.determinantRoot at det
  change n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator at ss
  omega
 have nb:(D.gj 1).map jK≠0:=fun h=>bn ((Polynomial.map_injective jK (jK).injective) (by simpa using h))
 have rs:=directCost53 (R:=(D.ResY.map jK).rootMultiplicity x) nb
  (by clear * - rn big;omega) pay
 rw[aa,rn] at rs
 have mn0:=Int.ofNat_eq_zero.mp me'
 have cn0:=Int.ofNat_eq_zero.mp hc
 have pn0:=Int.ofNat_eq_zero.mp hp
 simp only[refund49,allow,ii,mn0,cn0,pn0,Int.toNat_zero,mul_zero,add_zero,and_self,ite_true]
 exact rs.trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr
   (max_le_max le_rfl (le_max_left _ _))) (by decide))
end
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitPayD53
