import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel1Local
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveAggregateLinear
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveEvenDegree
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint1

open Polynomial B6407NativePlace B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option maxRecDepth 6800
set_option maxHeartbeats 2800000

local notation "Fld" => BinaryIRSProfile.Field

noncomputable def packedExteriorFold {v : Fin 4} (P : PackedInput v)
    (explicit : LevelOneRootColumn → ℤ) (agg : AggregateWeights) : ℤ :=
  (∑ i,explicit ((boundedExteriorPalette v).get i)*P.extColumn i)+
  (∑ b : Fin 3,∑ c,let t:=P.exteriorBucket (positiveRootBucketAt b.succ) c
    agg.measure t.count t.tau t.leading t.middle t.ROrder)

noncomputable def packedOriginalFold {v : Fin 4} (P : PackedInput v)
    (explicit : LevelOneRootColumn → ℤ) (agg : AggregateWeights) : ℤ :=
  (∑ k,∑ i,explicit ((boundedOriginalPalette v (nodeKindOfIndex k)).get i)*
    P.nodeColumn (nodeKindOfIndex k) i)+
  (∑ b : Fin 3,∑ k,∑ c,let t:=P.originalBucket (positiveRootBucketAt b.succ) k c
    agg.measure t.count t.tau t.leading (t.middle-nodeShift k*t.count) t.ROrder)

noncomputable def packedOriginalCount {v : Fin 4} (P : PackedInput v) (k : Fin 3) : ℤ :=
  (∑ i,P.nodeColumn (nodeKindOfIndex k) i)+
    ((∑ c,(P.originalBucket .remainder k c).count)+
      (∑ c,(P.originalBucket .highPole k c).count)+
      (∑ c,(P.originalBucket .largeOrder k c).count))

noncomputable def packedPoleLeading {v : Fin 4} (P : PackedInput v) : ℤ :=
  (∑ i,(exteriorPalette i).leading*P.extPole i)+P.exteriorBig.leading+
    (∑ i,(nodePalette.get i).leading*P.nodePole i)+(∑ k,(P.originalBig k).leading)

noncomputable def packedPoleR {v : Fin 4} (P : PackedInput v) : ℤ :=
  -(∑ i,(exteriorPalette i).order*P.extPole i)-P.exteriorBig.pole+
    (∑ i,NodePole.rho (nodePalette.get i).pole*P.nodePole i)-(∑ k,(P.originalBig k).pole)

noncomputable def packedPoleEven {v : Fin 4} (P : PackedInput v) : ℤ :=
  (∑ i,PositiveLedger.evenOrder (exteriorPalette i).leading*P.extPole i)+
    (P.exteriorBig.leading-P.exteriorBig.count)+
    (∑ i,PositiveLedger.evenOrder (nodePalette.get i).leading*P.nodePole i)+
    (∑ k,((P.originalBig k).leading-(P.originalBig k).count))

variable {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
variable {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=1)

theorem packedExteriorFold_eq (explicit : LevelOneRootColumn→ℤ) (agg : AggregateWeights) :
    packedExteriorFold (nativeInput B hm) explicit agg =
      B.exteriorFold explicit (fun x => agg.measure 1 (tauOrder data x)
        (leadingOrder D x) (middleExteriorOrder D x) (ROrder data x)) := by
  unfold packedExteriorFold PositiveLedger.exteriorFold
  simp only [nativeInput]
  apply congrArg₂ (· + ·)
  · rfl
  · exact Finset.sum_congr rfl (fun b _ => exterior_bucket_linear B (positiveRootBucketAt b.succ) agg)

theorem packedOriginalFold_eq (explicit : LevelOneRootColumn→ℤ) (agg : AggregateWeights) :
    packedOriginalFold (nativeInput B hm) explicit agg =
      B.originalFold explicit (fun i => agg.measure 1 (nodeTau data i)
        (nodeLeading D i) (nodeMiddle D i) (nodeROrder data i)) := by
  unfold packedOriginalFold PositiveLedger.originalFold
  simp only [nativeInput]
  apply congrArg₂ (· + ·)
  · rfl
  · exact Finset.sum_congr rfl (fun b _ => original_bucket_linear B (positiveRootBucketAt b.succ) agg)

theorem packedOriginalCount_eq (k : Fin 3) :
    packedOriginalCount (nativeInput B hm) k=B.originalRootCount k := rfl

theorem packedPoleLeading_eq : packedPoleLeading (nativeInput B hm)=B.poleLeading := by
  simp only [packedPoleLeading, nativeInput, PositiveLedger.poleLeading]

theorem packedPoleEven_eq : packedPoleEven (nativeInput B hm)=B.evenPoleCost := by
  simp only [packedPoleEven, nativeInput, PositiveLedger.evenPoleCost]


end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint1
