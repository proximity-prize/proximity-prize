import ProximityPrize.SubmissionBinaryLower.FiniteLedger65
import ProximityPrize.SubmissionBinaryLower.Price65
import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2000000
set_option maxRecDepth 5900
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
private theorem nz65 (p:K[X]) (pn:p≠0):planeMap p≠0 :=
 fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T} {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem TerminalData.resultant_degree65 (d:TerminalData A B r)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative) :
 (D.ResY.natDegree:ℤ)=11*2097152+(D.gj 2).natDegree+spatialDegree (planeMap (alphaY (C A.eta) B.num B.den))+4*spatialDegree d.S:=by
 let Y₁:=alphaY (C A.eta) B.num B.den
 have un:planeMap Y₁≠0:=nz65 _ (alphaY_separable B.coprime).ne_zero
 have an:=nz65 _ D.g2_ne_zero
 have mn:planeMap Ndom≠0:=nz65 _ (fun z => by
  have l:=locator_degree
  rw[z,natDegree_zero] at l
  omega)
 have gn:=nz65 _ (C_ne_zero.mpr A.gamma_ne)
 have eq:=congrArg spatialDegree (d.resultant p2 q2 r2)
 change spatialDegree (planeMap D.ResY)=spatialDegree
  ((planeMap (C A.gamma))^4*(planeMap Ndom)^11*planeMap (D.gj 2)*planeMap Y₁*d.S^4) at eq
 rw[spatialDegree_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero
  (pow_ne_zero 4 gn) (pow_ne_zero 11 mn)) an) un) (pow_ne_zero 4 d.S_ne),
  spatialDegree_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 gn) (pow_ne_zero 11 mn)) an) un,
  spatialDegree_mul (mul_ne_zero (pow_ne_zero 4 gn) (pow_ne_zero 11 mn)) an,
  spatialDegree_mul (pow_ne_zero 4 gn) (pow_ne_zero 11 mn),
  spatialDegree_pow gn,spatialDegree_pow mn,spatialDegree_pow d.S_ne,
  spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,
  spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,locator_degree] at eq
 push_cast at eq
 rw[spatialDegree_algebraMap]
 unfold Y₁ at eq
 omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData
end
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1R B6430Wall1Cuts BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

open B6407Prefix B6407Prefix.Sphere47 B6407Prefix.Sphere47.Graph47.Ledger
theorem native_gap65 (data:A.TerminalData B r) (input:NativeInputs A r)
  (ha:(D.gj 2).natDegree+5242874≤ D.W_F)
  (hb:(D.gj 1).natDegree+2+5242874≤2097152+D.W_F):
 gap65 (terminalCoordinates A B r)=(bonus65 D:ℚ):=by
 have deg:=(data.resultant_degree65 input.p2 input.q2 input.r2)
 have ht:=native_terminal_high_degrees data input.bn input.qn input.p0 input.q2 input.r2 input.width
 have rd:(resultant47 D).natDegree=D.ResY.natDegree:=by
  unfold resultant47 N47.h N47.f
  rw[resultant_map_map,coe_mapRingHom,natDegree_map]
  rfl
 have rv: (N47.R D:ℤ)=9*(D.W_F:ℤ)-26214370:=by unfold N47.R N47.H;omega
 have bv:(β65 D:ℤ)= (D.W_F:ℤ)-5242874-(D.gj 2).natDegree:=by unfold β65;omega
 have gv:(γ65 D:ℤ)= (D.W_F:ℤ)-3145724-(D.gj 1).natDegree:=by unfold γ65;omega
 unfold gap65 bonus65
 rw[rd,rv,bv,gv,deg,←ht.degree_S,←ht.degree_Y]
 simp only[terminalCoordinates]
 push_cast
 ring
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
