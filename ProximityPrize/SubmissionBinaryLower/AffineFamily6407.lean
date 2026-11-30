import ProximityPrize.SubmissionBinaryLower.Binary6407AffineBank
import ProximityPrize.SubmissionBinaryLower.UniformFamily6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407UniformFamily
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6407Table4Common
open B6407HybridP64 (A)
open B6401FactorBound (cLiftZ)
set_option autoImplicit false

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index


theorem native_affine_bound (D : KerD45Data) : 11009984<2*D.W_F+3*(N-D.n2) :=
  B6407UniformExclusion.affine_weight B6407UniformExclusion.affineBank D






end ProximityPrize.SubmissionBinaryLower.B6407UniformFamily
