import ProximityPrize.SubmissionBinaryLower.TShape60
set_option linter.all false

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
section
open B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
/-- A positive difference away from the second numerator costs at least
two orders of the leading coefficient at any site without a polar allowance. -/
theorem polar_site67 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
 (p:TerminalPointRows kind n) (g:n.secondNumerator=0) :
 n.secondNumerator-n.firstDirection≤0 ∨ 1≤kind.lowAllowance ∨ 2≤n.leading:=by
 by_cases hi:1≤kind.lowAllowance
 ·exact .inr (.inl hi)
 have h0:kind.lowAllowance=0:=by clear * - hi; cases kind <;>norm_num [TerminalSiteKind.lowAllowance] at *
 have wi: n.secondNumerator-n.firstDirection≤
    2*n.terminalDenominator+n.finalSource+kind.lowAllowance:=(wall1_caseA_bounds p g).2.2.2.1
 have pos:=p.source_lower
 have gf:=p.first_numerator_nonneg
 have cf:=p.cross_polynomial_nonneg
 have r:=p.second_factor
 have dt:=p.D_eq
 have p₀:=p.polar_triangle
 have p₁:=p.polar_eq
 have p₂:=p.phi_eq
 have p₃:=p.w_eq
 have m:=p.effective_pole_nonneg
 have d:=p.determinant_lower
 unfold TerminalPointNumbers.halfPole at d
 have k:=p.det_eq
 clear p
 omega
theorem polar_at67 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L) :
 ord x (ext (planeMap (A.secondG B)))=0 →
 ord x (ext (planeMap (A.secondG B)))-ord x (ext R)≤0 ∨
  1≤squarePolarAllowance D x ∨ 2≤ord x (ext (planeMap (D.gj 2))) :=by
 obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 rw [atSite.site_values.2.1]
 exact polar_site67 pr
end
end ProximityPrize.SubmissionBinaryLower.T60
