import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalDegrees6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaSecondInfinity6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5900

local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T} {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

theorem TerminalData.small_resultant_order (d : TerminalData A B r) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774) :
    2097152+18*(D.n3:ℤ)+3*spatialDegree A.layer.next+4*(A.layer.den.natDegree:ℤ)+2*spatialDegree A.P ≤
      ((D.gj 2).natDegree:ℤ)+4*spatialDegree (nativeDeterminantValue p q r)+
        2*spatialDegree (planeMap q*nativeShiftedQuotient s q r)+11*(D.n0:ℤ)+10*(D.n1:ℤ) := by
  let Y₁ := alphaY (C A.eta) B.num B.den
  have un : planeMap Y₁≠0 := nz _ (alphaY_separable B.coprime).ne_zero
  have an := nz _ D.g2_ne_zero
  have mn : planeMap Ndom≠0 := nz _ (fun z => by
    have l := locator_degree
    rw [z,natDegree_zero] at l
    omega)
  have gn := nz _ (C_ne_zero.mpr A.gamma_ne)
  have yd := congrArg spatialDegree B.factor
  change spatialDegree A.layer.next=spatialDegree (B.next^2*planeMap Y₁) at yd
  rw [spatialDegree_mul (pow_ne_zero 2 B.next_ne) un,spatialDegree_pow B.next_ne,
    spatialDegree_algebraMap] at yd
  have eq := congrArg spatialDegree (d.resultant p2 q2 r2)
  change spatialDegree (planeMap D.ResY)=spatialDegree
    ((planeMap (C A.gamma))^4*(planeMap Ndom)^11*planeMap (D.gj 2)*planeMap Y₁*d.S^4) at eq
  rw [spatialDegree_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero 4 gn) (pow_ne_zero 11 mn)) an) un) (pow_ne_zero 4 d.S_ne),
    spatialDegree_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 gn) (pow_ne_zero 11 mn)) an) un,
    spatialDegree_mul (mul_ne_zero (pow_ne_zero 4 gn) (pow_ne_zero 11 mn)) an,
    spatialDegree_mul (pow_ne_zero 4 gn) (pow_ne_zero 11 mn),
    spatialDegree_pow gn,spatialDegree_pow mn,spatialDegree_pow d.S_ne,
    spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,
    spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,locator_degree] at eq
  have poles := D.resOrdU0_le_natDegree
  have partition := D.n_sum_eq_N
  change D.n0+D.n1+D.n2+D.n3=2097152 at partition
  have parts : (D.n0:ℤ)+D.n1+D.n2+D.n3=2097152 := by exact_mod_cast partition
  have ord : (D.n1:ℤ)+11*D.n2+29*D.n3+18*D.nt≤D.ResY.natDegree := by exact_mod_cast poles
  have ph := congrArg spatialDegree A.layer.odd_eq
  have dn := nz _ A.layer.den_ne
  rw [spatialDegree_mul A.layer.next_ne (pow_ne_zero _ dn),spatialDegree_pow dn,spatialDegree_algebraMap] at ph
  have shifted := (d.signed_degree_rows bn qn q2 width).1
  norm_num at eq yd ph
  have deg : (D.ResY.natDegree:ℤ) = 20971520+((D.gj 2).natDegree:ℤ)+
      4*spatialDegree (nativeDeterminantValue p q r)+2*spatialDegree (planeMap q*nativeShiftedQuotient s q r)-
      3*spatialDegree A.layer.next-4*(A.layer.den.natDegree:ℤ)-2*spatialDegree A.P := by
    linarith only [eq, yd, ph, shifted]
  omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData
