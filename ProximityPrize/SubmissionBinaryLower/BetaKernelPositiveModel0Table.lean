import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel0
import ProximityPrize.SubmissionBinaryLower.BetaKernelTableEndpoints
import ProximityPrize.SubmissionBinaryLower.BetaKernelTableLift
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.positiveBeta0
open B6407IntFarkas B6407Table4Common B6407Table4K
set_option maxHeartbeats 10000000
set_option maxRecDepth 12000

attribute [local irreducible] pointB
def tableSlot (i : Fin 49) : ℕ := 676 + i.val
theorem tableSlot_injective : Function.Injective tableSlot := by
  intro i j h
  apply Fin.ext
  unfold tableSlot at h
  omega
theorem tableSlot_nonzero (i : Fin 49) : tableSlot i ≠ 0 := by
  unfold tableSlot
  omega
noncomputable def withTableB {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S) (x : ℕ → ℚ) : ℕ → ℚ := overlay tableSlot (pointB S K) x
theorem withTableB_coord {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S) (x : ℕ → ℚ) (i : Fin 49) :
    withTableB S K x (tableSlot i) = pointB S K i :=
  overlay_slot tableSlot tableSlot_injective tableSlot_nonzero (pointB S K) x i

def realizedIndex (row : Fin 1) : ℕ := ![124] row

private theorem check0 : checkLift tableSlot bRow22 (sourceRow BetaKernel.positiveBeta0.rows 124) 8388608 1 = true := by decide +kernel

theorem realizedB (y : Fin 49 → ℚ) (x : ℕ → ℚ)
    (nn : ∀ i, 0 ≤ y i) (sat : ∀ row ∈ bRows, RowSatLe y row) (row : Fin 1) :
    BetaKernel.positiveBeta0.Holds (overlay tableSlot y x) (realizedIndex row) := by
  have slot := overlay_slot tableSlot tableSlot_injective tableSlot_nonzero y x
  have zero := overlay_zero tableSlot y x
  fin_cases row
  · change (sourceRow BetaKernel.positiveBeta0.rows 124).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow22 _ 8388608 1 check0 y _ zero slot (sat bRow22 (by simp [bRows]))


end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.positiveBeta0
