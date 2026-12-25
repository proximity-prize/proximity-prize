import ProximityPrize.SubmissionBinaryLower.FourthJetMint49
import ProximityPrize.SubmissionBinaryLower.LightIdentity54
set_option linter.all false

set_option Elab.async false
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
