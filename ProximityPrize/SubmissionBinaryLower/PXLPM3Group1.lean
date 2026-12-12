import ProximityPrize.SubmissionBinaryLower.BetaKernelPM3_6410
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel6410.PM3.FullBGroup1
open BetaKernel6410
set_option maxHeartbeats 6400000
set_option maxRecDepth 12000
def extras : Array Row := #[
  ⟨[(863, -1)], false⟩,
  ⟨[(866, -1)], false⟩,
  ⟨[(867, -1)], false⟩,
  ⟨[(0, 1), (863, -1), (864, -1), (865, -1), (866, -1)], false⟩,
  ⟨[(863, -1), (864, -1), (865, -1), (866, -1), (882, 1), (883, 1), (889, -1), (900, 1)], false⟩,
  ⟨[(888, -1), (889, 1)], false⟩,
  ⟨[(0, -28), (911, 5)], false⟩,
  ⟨[(0, 1572849), (875, 1048576), (911, -524288)], false⟩,
  ⟨[(0, 2621425), (874, 1048576), (911, -524288)], false⟩,
  ⟨[(873, 2), (875, -1), (882, 1), (883, 1), (889, -1), (893, 1)], false⟩,
  ⟨[(865, 1), (866, 2), (867, 1), (873, -1), (882, -1), (883, -1), (888, 1)], false⟩,
  ⟨[(852, -1), (863, 2097152)], true⟩,
  ⟨[(853, -1), (866, 2097152)], true⟩,
  ⟨[(0, 1048561), (874, -1048576), (893, -1048576), (900, -1048576)], false⟩
]
def rows : Array Row := ProximityPrize.SubmissionBinaryLower.BetaKernel6410.PM3.rows ++ extras
private def part0Dual : Dual := [(97, 5), (124, 15), (253, -15), (254, 15), (700, 30), (765, 31457280), (766, 220200960), (767, 31457280), (768, 15728640), (769, 15728640), (770, 31457280), (771, 3145728), (772, 15), (773, 15)]
private def part0 : LinearForm := [(0, -11567674), (852, 30), (853, 90), (863, -62914560), (865, -31457280), (866, -251658240), (867, -31457280), (874, 15728640), (875, 15728640), (882, 15728640), (883, 15728640), (888, -31457280), (889, 15728640), (900, 15728640)]
private def part1Dual : Dual := [(774, 15728640), (775, 31457280), (776, 30), (777, 90), (778, 15)]
private def part1 : LinearForm := [(0, 15728415), (852, -30), (853, -90), (863, 62914560), (865, 31457280), (866, 251658240), (867, 31457280), (874, -15728640), (875, -15728640), (882, -15728640), (883, -15728640), (888, 31457280), (889, -15728640), (900, -15728640)]
private def part2 : LinearForm := [(0, 4160741)]

theorem infeasible (x : ℕ → ℚ) (one : x 0 = 1) (base : Satisfies rows x) : False := by
  apply positive_constant x one 4160741 (by decide)
  have hpart0 := checked_nonpos x rows part0Dual part0 base (by decide +kernel)
  have hpart1 := checked_nonpos x rows part1Dual part1 base (by decide +kernel)
  have hpart2 := checked_add x part0 part1 part2 hpart0 hpart1 (by decide +kernel)
  exact hpart2

end ProximityPrize.SubmissionBinaryLower.BetaKernel6410.PM3.FullBGroup1
