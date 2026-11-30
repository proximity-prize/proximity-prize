import ProximityPrize.SubmissionBinaryLower.BetaKernelTableA
import ProximityPrize.SubmissionBinaryLower.BetaKernelTableRowsB
import ProximityPrize.SubmissionBinaryLower.BetaKernelTableVectorsB
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open Polynomial B6401Params B6407T4Rows B6407IntFarkas B6407Table4Common
open B6407Table4K B6407Table4NonK B6407UniformExclusion

set_option maxHeartbeats 2600000
set_option maxRecDepth 5600

private theorem nativeDegreeB {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S)
    (i : ℕ) (hi : i < 48) (v : ℕ) (eq : geometryVec S K ⟨i, hi⟩ = v) :
    pointB S K ⟨i, Nat.lt_trans hi (by decide)⟩ = (v : ℚ) / (N : ℚ) :=
  (valueAt (geometryVec S K) D.W_F i hi).trans
    (congrArg (fun a : ℕ => (a : ℚ) / (N : ℚ)) eq)

theorem coordinatesB {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S) :
    let x := pointB S K
    x 0 = D.n0 / (N : ℚ) ∧ x 1 = D.n1 / (N : ℚ) ∧
    x 2 = D.n2 / (N : ℚ) ∧ x 3 = D.n3 / (N : ℚ) ∧ x 4 = D.nt / (N : ℚ) ∧
    x 5 = D.a0 / (N : ℚ) ∧ x 6 = D.a1 / (N : ℚ) ∧
    x 7 = D.a2 / (N : ℚ) ∧ x 8 = D.a3 / (N : ℚ) ∧
    x 9 = ((2 * S.p.natDegree : ℕ) : ℚ) / (N : ℚ) ∧ x 10 = K.K1.natDegree / (N : ℚ) ∧
    x 11 = (D.gj 2).natDegree / (N : ℚ) ∧ x 12 = (D.gj 1).natDegree / (N : ℚ) ∧
    x 13 = K.M0s.natDegree / (N : ℚ) ∧ x 14 = S.R.natDegree / (N : ℚ) ∧
    x 15 = S.UP.natDegree / (N : ℚ) ∧ x 16 = K.Lam1.natDegree / (N : ℚ) ∧
    x 17 = S.D1.natDegree / (N : ℚ) ∧ x 18 = S.n1U / (N : ℚ) ∧
    x 19 = S.n2U / (N : ℚ) ∧ x 20 = S.n3U / (N : ℚ) ∧ x 48 = D.W_F / (wY : ℚ) :=
  ⟨geometryCoord0 S K, geometryCoord1 S K, geometryCoord2 S K, geometryCoord3 S K,
    geometryCoord4 S K, geometryCoord5 S K, geometryCoord6 S K, geometryCoord7 S K,
    geometryCoord8 S K,
    nativeDegreeB S K 9 (by decide) _ (by simp only [geometryVec]),
    nativeDegreeB S K 10 (by decide) _ (by simp only [geometryVec]),
    nativeDegreeB S K 11 (by decide) _ (by simp only [geometryVec]),
    nativeDegreeB S K 12 (by decide) _ (by simp only [geometryVec]),
    nativeDegreeB S K 13 (by decide) _ (by simp only [geometryVec]),
    nativeDegreeB S K 14 (by decide) _ (by simp only [geometryVec]),
    nativeDegreeB S K 15 (by decide) _ (by simp only [geometryVec]),
    nativeDegreeB S K 16 (by decide) _ (by simp only [geometryVec]),
    nativeDegreeB S K 17 (by decide) _ (by simp only [geometryVec]),
    nativeDegreeB S K 18 (by decide) _ (by simp only [geometryVec]),
    nativeDegreeB S K 19 (by decide) _ (by simp only [geometryVec]),
    nativeDegreeB S K 20 (by decide) _ (by simp only [geometryVec]),
    geometryCoord9 S K⟩


/-- A caller that has already constructed the native K data can keep the same
K and hence the same degree coordinates in adjacent argument branches. -/
theorem realizeB_at {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S)
    (window : Window D) :
    (∀ i, 0 ≤ pointB S K i) ∧ ∀ row ∈ bRows, RowSatLe (pointB S K) row := by
  classical
  obtain ⟨c0,c1,L,hc0,hN,hd,hL,_,h1,h2,_,_⟩ := Ndom_decomp
  obtain ⟨br,hq,ho,x,hx,nn,_,_,_,_,_,_,_,_,_,_,ub,eq⟩ :=
    geometryFromData_vector S K c0 c1 L hc0 hN hd hL h1 h2
      5242874 1048575 28 5 0 1 1 1 (by decide) (by decide) (by decide) (by decide)
      Window.lower window.upper (by simpa using window.gapLo) (by omega)
  subst x
  refine ⟨nn, projectB br.rGt br.vCancel ⟨br.q1Case,hq⟩ ⟨br.odeCase,ho⟩ _ ?_ ?_⟩
  · intro row h
    exact (ub row h).2
  · intro row h
    exact (eq row h).2


end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
