import ProximityPrize.SubmissionBinaryLower.FourthJetRefund49
set_option Elab.async false
set_option autoImplicit false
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

open B6407ExteriorNative
local notation "E" => FractionRing K[X]
local notation "ext" => (extend jK)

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
    rcases pr.second_source_simple with h|h <;> change n.finalSource=_ at h <;> omega
  have (k:TerminalSiteKind):0≤ k.lowAllowance:=by cases k<;> decide
  have b0:=this kind
  obtain ⟨node,low,_⟩:=atSite.site_values
  have ro:ord x (ext (planeMap D.ResY))=11*ord x (ext (planeMap Ndom))+n.leading+n.finalSource+
      4*n.resultantDirection:=data.resultant_order p2 q2 r2 x
  rw [extended_polynomial_order,extended_polynomial_order] at ro
  unfold refund49
  apply le_trans _ (Int.ofNat_le.mpr B6407Prefix.Jet49.guard_base51)
  rw [extended_polynomial_order,extended_polynomial_order,low]
  simpa only [add_zero] using minRefund51 (a:=rootMultiplicity x (cut.map jK)) (o:=rootMultiplicity x (pole.map jK)) det sr ln sn b0 ro (Or.inl rfl) rfl

end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
