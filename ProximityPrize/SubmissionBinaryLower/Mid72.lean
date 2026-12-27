import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
section
open B6430Wall1R B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1700000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

local notation "jK" => (algebraMap K L)
/-- The order of the middle coefficient supplies a separate payment
    at small sites with a simple final source. -/
structure Mid72 (i k r e w g a y:ℤ):Prop where
 raw:0≤y+i
 odd:0<g → 3≤r → e=1 → a≤1 → (i=0 ∨ a=1) → 2≤y
 third:0<g → 3≤r → e=1 → a=0 → i=0 → 3≤y
 even:e=0 → i=0 → a=2 → 2≤y
 zero:k=0 → r=1 → g=0 → w=0 → i=0 → 2≤y

private theorem mid_local72 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
 (p:TerminalPointRows kind n) :
 Mid72 kind.lowAllowance n.determinantRoot (2*n.terminalDenominator+n.finalSource)
   n.finalSource (n.secondNumerator-n.firstDirection) n.secondNumerator n.leading n.middle:=by
 have f:=p.first_factor
 have e:=p.second_factor
 have ys:=p.first_source_simple
 have nl:=p.middle_lower
 have tl:=p.source_lower
 have hi:kind.lowAllowance≤1:=by cases kind <;>decide
 have cn:=p.cross_polynomial_nonneg
 have sr:2*n.terminalDenominator+n.finalSource=n.firstCoefficient+2*n.crossPolynomial:=by
  have q:=p.D_eq
  omega
 have origin (hg:0<n.secondNumerator) (he:n.finalSource=1)
     (hc:0<n.crossPolynomial):n.initialSource=1:=by
  have node:kind.isNode=1:=by
   have alt:kind.isNode=0 ∨ kind.isNode=1:=by cases kind <;>decide
   exact alt.resolve_left (fun hh=>by have:=p.exteriorY1 hh hg;omega)
  have z:=p.coprime_second
  have h:=p.cross_upper_first
  have nn:=p.first_denominator_nonneg
  have hf:0<n.firstNumerator:=by omega
  rw[p.originY node,if_pos hf]
 constructor
 ·omega
 ·intro hg hr he ha ha'
  by_cases hn:0<n.crossPolynomial
  ·have:=origin hg he hn;omega
  omega
 ·intro hg hr he ha hi0
  by_cases hn:0<n.crossPolynomial
  ·have:=origin hg he hn;omega
  omega
 ·intro he hi0 ha;omega
 ·intro hk hr hg hw hi0
  have fn:=p.first_numerator_nonneg
  have phi:=p.phi_eq
  have w:=p.w_eq
  have pt:=p.root_triangle
  have pol:=p.polar_eq
  omega
theorem mid_at72 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
    : Mid72 (squarePolarAllowance D x) (ord x (ext A.terminalK))
      (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))) (ord x (ext (A.terminalY B)))
      (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
      (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2))))
      (ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom))):=by
  obtain ⟨kind,h⟩:=exists_terminalSiteAt D input.cap x
  obtain ⟨m,p⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
    input.Tn input.norm input.width input.cap input.primitive x h
  obtain ⟨_,ai,av⟩:=h.site_values
  rw[ai]
  exact mid_local72 p
end
end ProximityPrize.SubmissionBinaryLower.T60
