import ProximityPrize.SubmissionBinaryLower.GroupOfExteriorRootCount6407
import ProximityPrize.SubmissionBinaryLower.GroupOfHardScalarResidual6407
import ProximityPrize.SubmissionBinaryLower.GroupOfPrefixFiniteChart6407
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ExteriorNative

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6407Table4Common B6402HardFactor
open B6407HybridP64 (A linePow)
open B6407Table4Common.KerD45Data
open B6407HardScalarResidual (fits)
open B6401PointSurplus (twOrdGE_evalZLocal_sum evalZContact_sum_kerD)
open B6401FactorBound (cLiftZ evalZContact_cLiftZ)
open B6401ListAndMCA (evalZBiPoly)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

theorem det_zero (D:KerD45Data) (wf:D.W_F=5510000) (uniform: ∀ i,D.k i=2):
    D.detM=0:=by
  by_contra nd
  have v:=sum_ord_le_natDegree_of_dvd Finset.univ (fun i:I=> BinaryIRSProfile.domain i^2)
    domain_sq_injective D.detM nd _ (fun i _=> D.pow_dvd_detM i)
  have sum:(∑ i:I,detOrd (D.k i))=4194304:=by
    simp [uniform,KerD45Data.detOrd,BinaryIRSProfile.card_index]
  rw [sum] at v
  have p:=D.two_mul_natDegree_detM_le
  rw [wf] at p
  norm_num [wY] at p
  omega

end ProximityPrize.SubmissionBinaryLower.B6407ExteriorNative
