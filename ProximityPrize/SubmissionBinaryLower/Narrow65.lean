import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
namespace ProximityPrize.SubmissionBinaryLower
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary B6407Table4Common
open scoped Classical
noncomputable def narrow65 (D:KerD45Data):Finset BinaryIRSProfile.Index:=
 (Finset.univ.filter fun i=> D.k i=2∧D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0).filter
  fun i => (D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 3=0
end ProximityPrize.SubmissionBinaryLower
