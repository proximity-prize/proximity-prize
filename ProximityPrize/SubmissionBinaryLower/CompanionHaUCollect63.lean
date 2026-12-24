import ProximityPrize.SubmissionBinaryLower.CompanionHaUSum63
import ProximityPrize.SubmissionBinaryLower.CompanionHaUActiveRow63
import ProximityPrize.SubmissionBinaryLower.CompanionHaUFlatRow63
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000
section
open scoped Classical BigOperators
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative Companion32
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom

theorem haURows63 : HaURows63:=by
  intro flag o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w W cell pr aux
  cases flag
  ·exact row63ia (W:=W) cell pr aux
  exact row63if (W:=W) cell pr aux

theorem collectHaU63 {D:KerD45Data} {s:KerD45Syzygy D}
    {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
    (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
    (p2:p^2=(D.gj 2*D.gj 0).derivative)
    (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
    (Rn:R≠0) (Tn:T≠0) (Φn:A.secondPhi B≠0)
    (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
     (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<501249)
    (cap: ∀ i,D.k i≤3)
    (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
     D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    {c:Tag} {v w₀:G} (j:Pass A r c v w₀)
    (tr:spatialDegree R=spatialDegree T+524288)
    (hc:c=.ha):
    let k:=spatialDegree (nativeDeterminantValue p q r)-4*(D.n3:ℤ)
    let l:= -spatialDegree (nativeShiftedQuotient s q r)
    let pole:ℤ:=A.secondPhiPoleDegree B
    let i:ℤ:=(D.n0+D.n1:ℕ)
    let a:ℤ:=(D.gj 2).natDegree
    let d:=spatialDegree B.next
    let o:=spatialDegree A.layer.next
    let b:ℤ:=D.n1
    let z:ℤ:=(B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
    let y:ℤ:=A.layer.den.natDegree
    0≤4*k-8*pole+4*a+2*d+2*o-4*z+17*i-4*b+6*y+(spatialDegree R)+17*(D.n3:ℤ)+3*(height A+3) ∨
    0≤13*k-26*pole+11*a+22*d+2*o-9*z+52*i-2*b+52*y+52*(D.n3:ℤ)+26*(height A+3):=by
  exact collectHaUBy63 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive j tr hc haURows63

end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
