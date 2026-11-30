import ProximityPrize.SubmissionBinaryLower.BetaKernelLevelOneRootBoxExterior16Uniform
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveRootColumns
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open Polynomial B6407NativePlace B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxRecDepth 6700
set_option maxHeartbeats 3100000
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure Fld

def positiveModeOrder (mode : Fin 4) : ℕ :=
  match mode.val with | 0 => 2 | 1 => 4 | 2 => 8 | _ => 16

def boundedOriginalPalette (mode : Fin 4) (kind : NodePole.Kind) : List LevelOneRootColumn :=
  match mode.val, kind with
  | 0, .H => rootBoxPaletteH2Uniform
  | 0, .T => rootBoxPaletteT2Uniform
  | 0, .B => rootBoxPaletteB2Uniform
  | 1, .H => rootBoxPaletteH4Uniform
  | 1, .T => rootBoxPaletteT4Uniform
  | 1, .B => rootBoxPaletteB4Uniform
  | 2, .H => rootBoxPaletteH8Uniform
  | 2, .T => rootBoxPaletteT8Uniform
  | 2, .B => rootBoxPaletteB8Uniform
  | _, .H => rootBoxPaletteH16Uniform
  | _, .T => rootBoxPaletteT16Uniform
  | _, .B => rootBoxPaletteB16Uniform

def boundedExteriorPalette (mode : Fin 4) : List LevelOneRootColumn :=
  match mode.val with
  | 0 => rootBoxPaletteExterior2Uniform
  | 1 => rootBoxPaletteExterior4Uniform
  | 2 => rootBoxPaletteExterior8Uniform
  | _ => rootBoxPaletteExterior16Uniform

variable {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
variable {data : NativeFlatBetaData S p q r}


noncomputable def boundedOriginalSites (F : NativeRootLevel data) (kind : NodePole.Kind) : Finset I :=
  (boundedPositiveNodes F).filter fun i => nodeKind (D.k i)=kind

theorem native_bounded_original_column (F : NativeRootLevel data) (G : PlaceInputs D p q r)
    (cap : ∀ i,D.k i≤4) (v : Fin 4) (eq : F.modeledOrder=positiveModeOrder v)
    (kind : NodePole.Kind) (i : I) (hi : i∈boundedOriginalSites F kind) :
    ∃ c∈boundedOriginalPalette v kind,
      dominatesRoot (nodeLeading D i) (nodeMiddle D i) (nodeROrder data i) c := by
  obtain ⟨m,rows⟩ := native_positive_node_box F G cap i (Finset.mem_filter.mp hi).1
  rw [(Finset.mem_filter.mp hi).2,eq] at rows
  fin_cases v <;> cases kind
  · exact rootBoxDominatesH2Uniform _ _ _ m _ rows
  · exact rootBoxDominatesT2Uniform _ _ _ m _ rows
  · exact rootBoxDominatesB2Uniform _ _ _ m _ rows
  · exact rootBoxDominatesH4Uniform _ _ _ m _ rows
  · exact rootBoxDominatesT4Uniform _ _ _ m _ rows
  · exact rootBoxDominatesB4Uniform _ _ _ m _ rows
  · exact rootBoxDominatesH8Uniform _ _ _ m _ rows
  · exact rootBoxDominatesT8Uniform _ _ _ m _ rows
  · exact rootBoxDominatesB8Uniform _ _ _ m _ rows
  · exact rootBoxDominatesH16Uniform _ _ _ m _ rows
  · exact rootBoxDominatesT16Uniform _ _ _ m _ rows
  · exact rootBoxDominatesB16Uniform _ _ _ m _ rows

theorem native_bounded_exterior_column (F : NativeRootLevel data) (G : PlaceInputs D p q r)
    (v : Fin 4) (eq : F.modeledOrder=positiveModeOrder v) (x : L) (hx : x∈boundedPositiveExterior F) :
    ∃ c∈boundedExteriorPalette v,
      dominatesRoot (leadingOrder D x) (middleExteriorOrder D x) (ROrder data x) c := by
  obtain ⟨m,rows⟩ := native_positive_exterior_box F G x hx
  rw [eq] at rows
  fin_cases v
  · exact rootBoxDominatesExterior2Uniform _ _ _ m _ rows
  · exact rootBoxDominatesExterior4Uniform _ _ _ m _ rows
  · exact rootBoxDominatesExterior8Uniform _ _ _ m _ rows
  · exact rootBoxDominatesExterior16Uniform _ _ _ m _ rows

noncomputable def nativeBoundedOriginal (F : NativeRootLevel data) (G : PlaceInputs D p q r)
    (cap : ∀ i,D.k i≤4) (v : Fin 4) (eq : F.modeledOrder=positiveModeOrder v) (kind : NodePole.Kind) :
    PositiveColumnAssignment (boundedOriginalPalette v kind) (boundedOriginalSites F kind)
      (nodeLeading D) (nodeMiddle D) (nodeROrder data)
      LevelOneRootColumn.leading LevelOneRootColumn.middle LevelOneRootColumn.order :=
  positiveColumnAssignment _ _ _ _ _ _ _ _ (native_bounded_original_column F G cap v eq kind)
    (by fin_cases v <;> cases kind <;> exact ⟨⟨0,by decide +kernel⟩⟩)

noncomputable def nativeBoundedExterior (F : NativeRootLevel data) (G : PlaceInputs D p q r)
    (v : Fin 4) (eq : F.modeledOrder=positiveModeOrder v) :
    PositiveColumnAssignment (boundedExteriorPalette v) (boundedPositiveExterior F)
      (leadingOrder D) (middleExteriorOrder D) (ROrder data)
      LevelOneRootColumn.leading LevelOneRootColumn.middle LevelOneRootColumn.order :=
  positiveColumnAssignment _ _ _ _ _ _ _ _ (native_bounded_exterior_column F G v eq)
    (by fin_cases v <;> exact ⟨⟨0,by decide +kernel⟩⟩)

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
