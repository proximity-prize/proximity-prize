import ProximityPrize.SubmissionBinaryLower.BandGeometryRep6411
import ProximityPrize.SubmissionBinaryLower.BetaKernelTableB
import ProximityPrize.SubmissionBinaryLower.NativePlaceBranch6407
import ProximityPrize.SubmissionBinaryLower.OrdinaryFamilyTickets6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6402HardFactor B6407Table4Common B6407NativePlace
open B6407Table4NonK B6407Table4K B6407NativeLabelAssembly

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem nativeWindow {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} {d : NativeAt f z P Az}
    (low : GeometricRepresentative d) : Window d.D := by
  refine ⟨?_, ?_⟩
  · have upper : (d.D.W_F : ℚ) ≤ 5543000 := by exact_mod_cast low.degreeHi
    change (d.D.W_F : ℚ) / 1048575 ≤ 28 / 5
    linarith
  · have lo := low.gapLo
    rw [gap_native] at lo
    rw [show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide +kernel]
    exact lo

theorem realizeA_gate {D : KerD45Data} (S : KerD45Syzygy D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774) (window : Window D) :
    (∀ i, 0 ≤ pointA S i) ∧ ∀ row ∈ aRows, RowSatLe (pointA S) row :=
  realizeA S Pnonzero (native_nonzero_P0_requires_M21 S Pnonzero gate) window



end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
