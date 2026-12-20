import ProximityPrize.SubmissionLower.AnchorRankGroup13
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup41
import ProximityPrize.SubmissionLower.AnchorRankGroup44
import ProximityPrize.SubmissionLower.AnchorRankGroup46
import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 62000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l
private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

private theorem baseStats_100_47 : tailBase 100 47 = (129600, 9091656, 7477312, 690510744) := by decide +kernel
private theorem plateStats_100_47 : tailPlate 100 47 = (2592, 172088) := by decide +kernel
theorem scalarA_305_100_47 : statsWU 305 100 47 = (663552, 117216936, 42927440, 24474067704) :=
  statsWU_of_cached (by decide) baseStats_100_47 plateStats_100_47 (by decide +kernel)
private theorem baseStats_101_46 : tailBase 101 46 = (132916, 9415980, 7723980, 722286600) := by decide +kernel
private theorem plateStats_101_46 : tailPlate 101 46 = (2632, 176156) := by decide +kernel
theorem scalarA_272_101_46 : statsWU 272 101 46 = (585620, 93845276, 38022812, 17584378840) :=
  statsWU_of_cached (by decide) baseStats_101_46 plateStats_101_46 (by decide +kernel)
theorem scalarA_351_101_46 : statsWU 351 101 46 = (793548, 158718812, 51939136, 37933044632) :=
  statsWU_of_cached (by decide) baseStats_101_46 plateStats_101_46 (by decide +kernel)
theorem scalarA_352_101_46 : statsWU 352 101 46 = (796180, 159645276, 52115292, 38259159960) :=
  statsWU_of_cached (by decide) baseStats_101_46 plateStats_101_46 (by decide +kernel)
private theorem baseStats_101_48 : tailBase 101 48 = (133623, 9469152, 7793156, 726437250) := by decide +kernel
private theorem plateStats_101_48 : tailPlate 101 48 = (2646, 177527) := by decide +kernel
theorem scalarA_259_101_48 : statsWU 259 101 48 = (554337, 85197672, 36019949, 15243875010) :=
  statsWU_of_cached (by decide) baseStats_101_48 plateStats_101_48 (by decide +kernel)
private theorem baseStats_103_47 : tailBase 103 47 = (140904, 10181568, 8353336, 796587768) := by decide +kernel
private theorem plateStats_103_47 : tailPlate 103 47 = (2736, 186776) := by decide +kernel
theorem scalarA_355_103_47 : statsWU 355 103 47 = (833112, 168697200, 55607664, 40788904968) :=
  statsWU_of_cached (by decide) baseStats_103_47 plateStats_103_47 (by decide +kernel)
private theorem baseStats_109_53 : tailBase 109 53 = (167751, 12839364, 10577214, 1063562886) := by decide +kernel
private theorem plateStats_109_53 : tailPlate 109 53 = (3078, 223083) := by decide +kernel
theorem scalarA_266_109_53 : statsWU 266 109 53 = (654075, 104025114, 45824328, 19172566512) :=
  statsWU_of_cached (by decide) baseStats_109_53 plateStats_109_53 (by decide +kernel)
theorem scalarA_371_109_53 : statsWU 371 109 53 = (977265, 207122724, 69248043, 52357607982) :=
  statsWU_of_cached (by decide) baseStats_109_53 plateStats_109_53 (by decide +kernel)

end Koala7000.Anchor25QCert
