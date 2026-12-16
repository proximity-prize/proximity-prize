import ProximityPrize.SubmissionBinaryLower.BetaKernelTableRowsA
import ProximityPrize.SubmissionBinaryLower.BetaKernelTableVectorsA
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open Polynomial B6401Params B6407T4Rows B6407IntFarkas B6407Table4Common
open B6407Table4NonK B6407UniformExclusion

set_option maxHeartbeats 2600000
set_option maxRecDepth 5600

/-- The numerical window used by both frozen native table exports. -/
structure Window (D : KerD45Data) : Prop where
  upper : (D.W_F : ℚ) / wY ≤ 28 / 5
  gapLo : (0 : ℤ) ≤ (D.W_F : ℤ) - ((wY - 1 : ℕ) : ℤ) -
    ((D.a1 + 3 * D.a2 + 5 * D.a3 : ℕ) : ℤ) + (D.a0 : ℤ)

theorem Window.lower {D : KerD45Data} : (5242874 : ℚ) / 1048575 ≤ (D.W_F : ℚ) / wY := by
  have lo := D.hWF_lo
  change (5242874 : ℚ) / 1048575 ≤ (D.W_F : ℚ) / 1048575
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast (show 5242874 ≤ D.W_F by change 5242875 ≤ D.W_F + 1 at lo; omega)

theorem coordinatesA {D : KerD45Data} (S : KerD45Syzygy D) :
    let x := pointA S
    x 0 = D.n0 / (N : ℚ) ∧ x 1 = D.n1 / (N : ℚ) ∧
    x 2 = D.n2 / (N : ℚ) ∧ x 3 = D.n3 / (N : ℚ) ∧ x 4 = D.nt / (N : ℚ) ∧
    x 5 = D.a0 / (N : ℚ) ∧ x 6 = D.a1 / (N : ℚ) ∧
    x 7 = D.a2 / (N : ℚ) ∧ x 8 = D.a3 / (N : ℚ) ∧
    x 9 = 2 * S.p.natDegree / (N : ℚ) ∧ x 10 = S.R.natDegree / (N : ℚ) ∧
    x 11 = S.UP.natDegree / (N : ℚ) ∧ x 12 = S.M21.natDegree / (N : ℚ) ∧
    x 13 = S.M20.natDegree / (N : ℚ) ∧ x 14 = S.M10.natDegree / (N : ℚ) ∧
    x 15 = S.n1U / (N : ℚ) ∧ x 16 = S.n2U / (N : ℚ) ∧ x 17 = S.n3U / (N : ℚ) ∧
    x 22 = D.W_F / (wY : ℚ) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- All 31 common Table 4A rows hold on the actual fit and minor-degree
vector of this representative. The eight projected branches have M21 nonzero. -/
theorem realizeA {D : KerD45Data} (S : KerD45Syzygy D)
    (Pnonzero : S.P0 ≠ 0) (Mnonzero : S.M21 ≠ 0) (window : Window D) :
    (∀ i, 0 ≤ pointA S i) ∧ ∀ row ∈ aRows, RowSatLe (pointA S) row := by
  classical
  obtain ⟨w,r,v,u,m21,_,x,hx,nn,_,_,_,_,_,_,_,_,_,_,ub,eq⟩ :=
    table4_p0_sat_vector S Pnonzero 5242874 1048575 28 5 0 1 1 1
      (by decide) (by decide) (by decide) (by decide) Window.lower window.upper
      (by simpa using window.gapLo) (by omega)
  have wt : w = true := m21.trans (by simp [Mnonzero])
  clear m21
  subst w
  subst x
  exact ⟨nn, projectA r v u _ (fun row h => (ub row h).2) (fun row h => (eq row h).2)⟩


end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
