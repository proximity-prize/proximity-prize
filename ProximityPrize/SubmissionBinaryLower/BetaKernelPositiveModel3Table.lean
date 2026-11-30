import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel3
import ProximityPrize.SubmissionBinaryLower.BetaKernelTableEndpoints
import ProximityPrize.SubmissionBinaryLower.BetaKernelTableLift
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.positiveBeta3
open B6407IntFarkas B6407Table4Common B6407Table4K
set_option maxHeartbeats 10000000
set_option maxRecDepth 12000

attribute [local irreducible] pointB
def tableSlot (i : Fin 49) : ℕ := 863 + i.val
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

def realizedIndex (row : Fin 5) : ℕ := ![115, 116, 118, 117, 119] row

private theorem check0 : checkLift tableSlot bRow4 (sourceRow BetaKernel.positiveBeta3.rows 115) 8388608 1 = true := by decide +kernel
private theorem check1 : checkLift tableSlot bRow6 (sourceRow BetaKernel.positiveBeta3.rows 116) 8388608 1 = true := by decide +kernel
private theorem check2 : checkLift tableSlot bRow17 (sourceRow BetaKernel.positiveBeta3.rows 118) 8388608 1 = true := by decide +kernel
private theorem check3 : checkLift tableSlot bRow22 (sourceRow BetaKernel.positiveBeta3.rows 117) 8388608 1 = true := by decide +kernel
private theorem check4 : checkLift tableSlot bRow63 (sourceRow BetaKernel.positiveBeta3.rows 119) 4194304 1 = true := by decide +kernel

theorem realizedB (y : Fin 49 → ℚ) (x : ℕ → ℚ)
    (nn : ∀ i, 0 ≤ y i) (sat : ∀ row ∈ bRows, RowSatLe y row) (row : Fin 5) :
    BetaKernel.positiveBeta3.Holds (overlay tableSlot y x) (realizedIndex row) := by
  have slot := overlay_slot tableSlot tableSlot_injective tableSlot_nonzero y x
  have zero := overlay_zero tableSlot y x
  fin_cases row
  · change (sourceRow BetaKernel.positiveBeta3.rows 115).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow4 _ 8388608 1 check0 y _ zero slot (sat bRow4 (by simp [bRows]))
  · change (sourceRow BetaKernel.positiveBeta3.rows 116).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow6 _ 8388608 1 check1 y _ zero slot (sat bRow6 (by simp [bRows]))
  · change (sourceRow BetaKernel.positiveBeta3.rows 118).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow17 _ 8388608 1 check2 y _ zero slot (sat bRow17 (by simp [bRows]))
  · change (sourceRow BetaKernel.positiveBeta3.rows 117).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow22 _ 8388608 1 check3 y _ zero slot (sat bRow22 (by simp [bRows]))
  · change (sourceRow BetaKernel.positiveBeta3.rows 119).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow63 _ 4194304 1 check4 y _ zero slot (sat bRow63 (by simp [bRows]))


end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.positiveBeta3
