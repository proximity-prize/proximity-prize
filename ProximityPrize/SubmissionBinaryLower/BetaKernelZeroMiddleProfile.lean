import ProximityPrize.SubmissionBinaryLower.NativePlaceZeroMiddleSimple6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle
open B6407Table4Common B6407NativePlace B6407ScaledShearPullback
open scoped Classical

noncomputable def tax (D : KerD45Data) : ℕ := (denominator (D.gj 2)).natDegree

noncomputable def exceptional (D : KerD45Data) : ℕ := B6407H16Total.nativeExceptional D

noncomputable def finiteOnes (D : KerD45Data) : ℕ := (nativeFiniteOneSites D).card



theorem finiteOnes_le (D : KerD45Data) : finiteOnes D ≤ D.n1 := by
  change (nativeFiniteOneSites D).card ≤ _
  unfold nativeFiniteOneSites KerD45Data.n1
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩


end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle
