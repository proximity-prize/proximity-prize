import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0Scalar
import ProximityPrize.SubmissionBinaryLower.BetaKernelNonzeroBoundRows
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

open Polynomial B6401Params B6407NativePlace B6407TerminalResultant B6407ExteriorNative
open B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

local notation "Fld" => BinaryIRSProfile.Field

set_option maxRecDepth 6500
set_option maxHeartbeats 2800000

private theorem derivative_square_degree (a b s : Fld[X]) (sq : s^2=(a*b).derivative) :
    2*s.natDegree≤a.natDegree+b.natDegree-1 := by
  have h := natDegree_derivative_le (a*b)
  rw [←sq,natDegree_pow] at h
  have prod : (a*b).natDegree≤a.natDegree+b.natDegree := natDegree_mul_le
  omega

/-- Signed infinity slack used in the unforced positive-level comparisons.
The actual degree is obtained directly from the three native Wronskians. -/
theorem positive_root_infinity_slack {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (G : PlaceInputs D p q r) :
    2*((D.gj 2).natDegree:ℤ)+4*spatialDegree data.R+5≤2*j0Weight D := by
  have mn : planeMap Ndom≠0 := by
    intro zero
    have e : Ndom=0 := (IsFractionRing.injective Fld[X] (FractionRing Fld[X])) (by simpa using zero)
    have degree := locator_degree
    rw [e,natDegree_zero] at degree
    omega
  have rel : Table.NonzeroFields.kval p q r=data.rootK^2 := by
    unfold Table.NonzeroFields.kval
    rw [data.determinant]
    field_simp
  have k : Table.NonzeroFields.kval p q r≠0 := by
    rw [rel]
    exact pow_ne_zero _ data.rootK_ne
  have degree := Table.NonzeroFields.k_degree_bound p q r k
  rw [rel,spatialDegree_pow data.rootK_ne,data.degree_rootK] at degree
  have a := D.natDegree_gj_le 2
  have b := D.natDegree_gj_le 1
  have c := D.natDegree_gj_le 0
  have lo := D.hWF_lo
  change (D.gj 2).natDegree≤D.W_F+1-5242875 at a
  change (D.gj 1).natDegree≤D.W_F+1-3145725 at b
  change (D.gj 0).natDegree≤D.W_F+1-1048575 at c
  change 5242875≤D.W_F+1 at lo
  have dp := derivative_square_degree _ _ _ G.pSquare
  have dq := derivative_square_degree _ _ _ G.qSquare
  have dr := derivative_square_degree _ _ _ G.rSquare
  unfold j0Weight
  omega


end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
