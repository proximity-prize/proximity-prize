import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ucP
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
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
lemma uDdE {i r w g e q t m f c j b:ℤ}(h1:t=2*j+e)(h2:q=t+2*f)(h3:r=t+2*c)(h4:-i<=b)(h5:2*w-r<=max 0 (2*m-q)+2*i)(h6:f-i-(g-w)-(max 0 (q-(m+1)/2-b-i)+1)/2<=j+2*c)(n:0<=q)(h:0<=e)(d:e<=1) :
    2*w<=r+2*i \/ w+e<=r+g+i:=by
  by_cases a:2*w<=r+2*i
  .exact Or.inl a
  right
  have k:1<=m:=by omega
  have l:(max 0 (q-(m+1)/2-b-i)+1)/2<=q/2:=by omega
  omega
private lemma uDdF {b:TerminalSiteKind} {n:TerminalPointNumbers}(p:TerminalPointRows b n) :
    let i:=b.lowAllowance;let g:=n.secondNumerator;let r:=2*n.terminalDenominator+n.finalSource;let w:=g-n.firstDirection
    2*w<=r+2*i \/ w+n.finalSource<=r+g+i:=by
  intro i g r w
  have e:r=n.firstCoefficient+2*n.crossPolynomial:=by
    have h:=p.second_factor;have z:=p.D_eq;unfold r;omega
  have f:2*n.shiftedRoot=r+n.wronskianOrder-2*w:=by
    have u:=p.w_eq;have v:=p.phi_eq;have q:=p.wronskian;unfold w g;omega
  have k:n.polarOrder=n.leading+2*n.secondNumerator-2*w:=by
    have a:=p.polar_eq;unfold w g;omega
  have d:0<=n.wronskianOrder:=by
    have u:=p.effective_pole_nonneg;have v:=p.effective_pole_cap;omega
  have shift:2*w-r<=max 0 (2*n.effectivePole-n.wronskianOrder)+2*b.lowAllowance:=by
    have h:=p.shift_cap;have l:=p.loss;have v:=p.phi_eq;unfold w g;omega
  have c:=p.middle_plane;unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole at c;rw[p.umD] at c
  have fee:n.firstNumerator-b.lowAllowance-(n.secondNumerator-w)-
      (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-b.lowAllowance)+1)/2<=n.secondCoefficient+2*n.crossPolynomial:=by
    have eq:n.secondNumerator-w=n.firstDirection:=by unfold w g;omega
    rwa[eq]
  have j:=p.second_source_simple;exact uDdE p.second_factor p.wronskian e p.middle_lower shift fee d (by omega) (by omega)
lemma uBOC (data:A.TerminalData B r)(a:NativeInputs A r)(x:L) :
    let i:=ucY D x;let e:=ord x (ext (A.terminalY B));let g:=ord x (ext (planeMap (A.secondG B)));let r:=2*ord x (ext (A.terminalD B))+e;let w:=g-ord x (ext R)
    2*w<=r+2*i \/ w+e<=r+g+i:=by
  obtain ⟨kind,h⟩:=ujT D a.cap x
  obtain ⟨m,p⟩:=data.point_rows a.p0 a.bn a.qn a.p2 a.q2 a.r2
    a.Tn a.norm a.width a.cap a.primitive x h
  obtain ⟨_,ai,av⟩:=h.site_values;rw[ai];have b:=uDdF p;exact b
end
