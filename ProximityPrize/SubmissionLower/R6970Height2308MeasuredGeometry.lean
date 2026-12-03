import ProximityPrize.SubmissionLower.Z6969Pack0642
import ProximityPrize.SubmissionLower.R6970Height2313PairBounds

section ZMerged_R6970Height2308GeometryRank
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Research6969.Geometry2308

private theorem bank_checked (m b j u N P : ℕ)
    (jm : 2*j≤m) (mb : m+j≤b+1) (small : b<K1.p)
    (rows : 262144*P1_7_1_2.sixPerNode (m-2*j) j = 6*N)
    (pole : P1_7_1.groupedPoleMoment b j≤P) :
    P3_7_1.BankOK ⟨⟨m,b,j,u⟩,N,P⟩ := by
  let shape : K1_14.Shape := ⟨m,b,j,u⟩
  have actual := P1_7_1_2.six_nodeRows shape jm mb
  change 6*P1_7_1.nodeRows shape = 262144*P1_7_1_2.sixPerNode (m-2*j) j at actual
  rw [rows] at actual
  exact ⟨by change P1_7_1.nodeRows shape = N; omega, pole, small⟩


private theorem pole_4162_900 :
    P1_7_1.groupedPoleMoment 4162 900 ≤ 8229637344156 :=
  _root_.PoleAffine6970.certified 4162 900 8229637344156 (by decide) (by decide +kernel)


theorem bank_2987_4162_900 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨2987,4162,900,u⟩,800354147500032,8229637344156⟩ :=
  bank_checked 2987 4162 900 u 800354147500032 8229637344156
    (by decide) (by decide) (by decide) (by decide) pole_4162_900

end Research6970.Height2313.Research6969.Geometry2308

end ZMerged_R6970Height2308GeometryRank

section ZMerged_R6970Height2308MeasuredGeometry
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Research6969.Geometry2308

open _root_.Research6969 _root_.Research6969.PhysicalWindow

def src501 : Request :=
  ⟨⟨⟨2987, 4162, 900, 49307⟩, 800354147500032, 8229637344156⟩, 194, 2, 1, 257471, 129⟩

private theorem fit501 : TerminalWitness.Fits src501 2330 2335 SpreadCatalogue.shape := by
  refine ⟨bank_2987_4162_900 49307, ?_, by decide, by decide, by decide, by decide, by decide, ?_⟩
  · unfold Research6966.TerminalBanks.inside
    decide
  · unfold Lower6960.HelperSource.WidthGuard
    decide

private theorem at501_2308 : Triangular src501 2330 2330 :=
  triangular_of_fast src501 2330 2330 (by decide +kernel)

private theorem at501_2309 : Triangular src501 2331 2331 :=
  triangular_of_fast src501 2331 2331 (by decide +kernel)

private theorem at501_2310 : Triangular src501 2332 2332 :=
  triangular_of_fast src501 2332 2332 (by decide +kernel)

private theorem at501_2311 : Triangular src501 2333 2333 :=
  triangular_of_fast src501 2333 2333 (by decide +kernel)

private theorem at501_2312 : Triangular src501 2334 2334 :=
  triangular_of_fast src501 2334 2334 (by decide +kernel)

private theorem at501_2313 : Triangular src501 2335 2335 :=
  triangular_of_fast src501 2335 2335 (by decide +kernel)

private theorem cover501 : Cover (Triangular src501) 2335 2330 [2330, 2331, 2332, 2333, 2334, 2335] :=
  ⟨le_rfl, by decide, at501_2308, le_rfl, by decide, at501_2309, le_rfl, by decide, at501_2310, le_rfl, by decide, at501_2311, le_rfl, by decide, at501_2312, le_rfl, by decide, at501_2313, rfl⟩

def test501 : _root_.Research6970.Height2313.Research6969.MeasuredBound.Test :=
  ⟨src501, .triangle, fit501, [2330, 2331, 2332, 2333, 2334, 2335], cover501⟩

end Research6970.Height2313.Research6969.Geometry2308

end ZMerged_R6970Height2308MeasuredGeometry
