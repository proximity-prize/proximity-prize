import ProximityPrize.SubmissionBinaryLower.CrossObjective6430
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open AlphaTerminalLog6430
open B6407ScaledShearPullback (denominator)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
def GInput47 {D:KerD45Data} (s:KerD45Syzygy D):Prop:=
 ∃ (p q r:K[X]) (R T:E) (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q),
  NativeInputs A r∧rationalOdd (nativeBetaCoefficient D)≠0 ∧
  3*((D.W_F:ℤ)-5242874)+4*((D.n0+D.n1:ℕ):ℤ)<1048576+2*(D.n3:ℤ) ∧
  1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ))≤303665000+1195*(D.n3:ℤ) ∧
  1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤305140000+1142*(D.n3:ℤ) ∧
  ¬ CrossObjective6430 D
theorem GInput47.weighted52 {D:KerD45Data} {s:KerD45Syzygy D} (h:GInput47 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤318976)∧D.n0+D.n1≤15405 ∧
  D.n3≤12812∧243996≤(denominator (D.gj 2)).natDegree ∧
  1000*((D.W_F:ℤ)-5242874)+1599*((D.n0:ℤ)+D.n1)≤
    251400000+220*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ):=by
 obtain ⟨p,q,r,R,T,A,B,input,odd,g,i,j,bad⟩:=h
 exact (second_objective_or_cap_6430 A B r input odd g i j).resolve_left bad
theorem GInput47.boundStrong {D:KerD45Data} {s:KerD45Syzygy D} (h:GInput47 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤318976)∧D.n0+D.n1≤15405 ∧
  D.n3≤12812∧243996≤(denominator (D.gj 2)).natDegree:=by
 have := h.weighted52
 omega
theorem GInput47.bound {D:KerD45Data} {s:KerD45Syzygy D} (h:GInput47 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤318976)∧D.n0+D.n1≤24350 ∧
  D.n3≤12812∧243996≤(denominator (D.gj 2)).natDegree:=by
 have:=h.boundStrong
 omega
theorem GInput47.nonzero {D:KerD45Data} {s:KerD45Syzygy D} (h:GInput47 s):
  D.gj 1≠0:=by
 obtain ⟨_,_,_,_,_,_,_,input,_⟩:=h
 exact input.bn
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
