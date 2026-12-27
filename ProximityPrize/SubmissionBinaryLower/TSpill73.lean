import ProximityPrize.SubmissionBinaryLower.TMiddle69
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

theorem spill73 {i r w g e q t m f c j b:ℤ}
    (h1:t=2*j+e) (h2:q=t+2*f) (h3:r=t+2*c) (h4:-i≤b)
    (h5:2*w-r≤max 0 (2*m-q)+2*i)
    (h6:f-i-(g-w)-(max 0 (q-(m+1)/2-b-i)+1)/2≤j+2*c)
    (hq:0≤q) (he:0≤e) (he1:e≤1) :
    2*w≤r+2*i ∨ w+e≤r+g+i:=by
  by_cases hs:2*w≤r+2*i
  ·exact Or.inl hs
  right
  have hm:1≤m:=by omega
  have hp:(max 0 (q-(m+1)/2-b-i)+1)/2≤q/2:=by omega
  omega

private theorem spill_local73 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
    (p:TerminalPointRows kind n) :
    let i:=kind.lowAllowance
    let g:=n.secondNumerator
    let r:=2*n.terminalDenominator+n.finalSource
    let w:=g-n.firstDirection
    2*w≤r+2*i ∨ w+n.finalSource≤r+g+i:=by
  intro i g r w
  have sr:r=n.firstCoefficient+2*n.crossPolynomial:=by
    have h:=p.second_factor
    have z:=p.D_eq
    unfold r
    omega
  have pair:2*n.shiftedRoot=r+n.wronskianOrder-2*w:=by
    have u:=p.w_eq
    have v:=p.phi_eq
    have q:=p.wronskian
    unfold w g;omega
  have pm:n.polarOrder=n.leading+2*n.secondNumerator-2*w:=by
    have a:=p.polar_eq
    unfold w g;omega
  have nq:0≤n.wronskianOrder:=by
    have u:=p.effective_pole_nonneg
    have v:=p.effective_pole_cap
    omega
  have shift:2*w-r≤max 0 (2*n.effectivePole-n.wronskianOrder)+2*kind.lowAllowance:=by
    have h:=p.shift_cap
    have l:=p.loss
    have v:=p.phi_eq
    unfold w g
    omega
  have cost:=p.middle_plane
  unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole at cost
  rw [p.cross_formula] at cost
  have fee : n.firstNumerator-kind.lowAllowance-(n.secondNumerator-w)-
      (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-kind.lowAllowance)+1)/2≤n.secondCoefficient+2*n.crossPolynomial:=by
    have eq:n.secondNumerator-w=n.firstDirection:=by unfold w g;omega
    rwa [eq]
  have src:=p.second_source_simple
  exact spill73 p.second_factor p.wronskian sr p.middle_lower shift fee nq (by omega) (by omega)

theorem spill_at73 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L) :
    let i:=squarePolarAllowance D x
    let e:=ord x (ext (A.terminalY B))
    let g:=ord x (ext (planeMap (A.secondG B)))
    let r:=2*ord x (ext (A.terminalD B))+e
    let w:=g-ord x (ext R)
    2*w≤r+2*i ∨ w+e≤r+g+i:=by
  obtain ⟨kind,h⟩:=exists_terminalSiteAt D input.cap x
  obtain ⟨m,p⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
    input.Tn input.norm input.width input.cap input.primitive x h
  obtain ⟨_,ai,av⟩:=h.site_values
  rw[ai]
  exact spill_local73 p
end
end ProximityPrize.SubmissionBinaryLower.T60
