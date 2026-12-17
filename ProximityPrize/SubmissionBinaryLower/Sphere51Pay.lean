import ProximityPrize.SubmissionBinaryLower.PackOfFourthMoveCharge47
import ProximityPrize.SubmissionBinaryLower.FourthJetRefund49
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2200000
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
    5*s-40*r+boost51 s pole ≤ 3*((min ((R-(34+11*node+31*n.toNat+20*c+8*pole))+
      (if 34+11*node+31*n.toNat+20*c+8*pole≤R then extra51 R a b else 0))
      ((R-(34+11*node+31*n.toNat+20*c+8*pole))+4*(R-(34+11*node+31*n.toNat+20*c+8*pole)+34-9*pole)):ℕ):ℤ):=by
  unfold extra51 boost51
  split_ifs <;> omega

private theorem point_floor51 {n:TerminalPointNumbers} {kind:TerminalSiteKind}
    (pr:TerminalPointRows kind n):
    0≤2*n.terminalDenominator+n.finalSource ∧ n.firstCoefficient≤2*n.terminalDenominator+n.finalSource:=by
  have h:=pr.second_factor
  have u:=pr.D_eq
  have k:=pr.cross_polynomial_nonneg
  have w:=pr.cross_formula
  have z:=pr.cross_nonneg
  have s:=pr.second_source_simple
  have l:=pr.source_lower
  have a:kind.lowAllowance≤1:=by cases kind <;> decide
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
  · simp only [guarded51,cash51,profit51,ite_eq_right bn]
    apply guarded_mul51 (by omega) lm.1 <;> omega
  · obtain ⟨u,v,w,z⟩:=raw.paid pr
    unfold boost51;split_ifs <;> omega
  · have l:=raw.a
    have u:=raw.b
    have k:=raw.pos
    simp only [guarded51,cash51,profit51,ite_eq_right bn]
    apply guarded_mul51 (by omega) lm.1 <;> omega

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
    change _ = _-_+_
    exact (sub_add_cancel _ _).symm
  obtain ⟨_,low,_⟩:=atSite.site_values
  rw [extended_polynomial_order] at aa
  rw [extended_polynomial_order,extended_polynomial_order] at bb ro mov
  unfold refund49
  rw [extended_polynomial_order,extended_polynomial_order,low]
  have nb:(D.gj 1).map jK≠0:=fun h=>bn ((Polynomial.map_injective jK (jK).injective) (by simpa using h))
  exact point_guard51 nb pr mov aa bb ro

theorem NativeAlphaData.TerminalData.paypoint51 {D:KerD45Data} {s:KerD45Syzygy D}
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
    40*(2*n.terminalDenominator+n.finalSource-ord x (ext (planeMap cut))-ord x (ext (planeMap pole)))≤
      3*(refund49 D cut pole x:ℤ):=by
  have hi:=data.paypointBoost51 p2 q2 r2 cut pole x atSite pr bn mov
  exact le_trans (le_add_of_nonneg_right (show 0≤boost51 _ _ from by unfold boost51;split_ifs <;> omega)) hi

end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
