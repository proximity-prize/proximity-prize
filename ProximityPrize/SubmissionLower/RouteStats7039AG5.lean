import ProximityPrize.SubmissionLower.AnchorRankGroup43
import ProximityPrize.SubmissionLower.AnchorRankGroup5
import ProximityPrize.SubmissionLower.AnchorRankGroup7
import ProximityPrize.SubmissionLower.AnchorRankGroup9
import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 62000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l
private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

private theorem baseStats_52_24 : tailBase 52 24 = (18850, 681500, 560250, 26745250) := by decide +kernel
private theorem plateStats_52_24 : tailPlate 52 24 = (725, 24950) := by decide +kernel
theorem scalarA_184_52_24 : statsWU 184 52 24 = (115275, 12059650, 3878600, 1511497400) :=
  statsWU_of_cached (by decide) baseStats_52_24 plateStats_52_24 (by decide +kernel)
theorem scalarA_185_52_24 : statsWU 185 52 24 = (116000, 12193775, 3903550, 1536310525) :=
  statsWU_of_cached (by decide) baseStats_52_24 plateStats_52_24 (by decide +kernel)
theorem scalarA_186_52_24 : statsWU 186 52 24 = (116725, 12328625, 3928500, 1561392625) :=
  statsWU_of_cached (by decide) baseStats_52_24 plateStats_52_24 (by decide +kernel)
private theorem baseStats_53_24 : tailBase 53 24 = (19875, 732500, 601100, 29305250) := by decide +kernel
private theorem plateStats_53_24 : tailPlate 53 24 = (750, 26275) := by decide +kernel
theorem scalarA_188_53_24 : statsWU 188 53 24 = (121875, 13023500, 4174500, 1667578250) :=
  statsWU_of_cached (by decide) baseStats_53_24 plateStats_53_24 (by decide +kernel)
theorem scalarA_189_53_24 : statsWU 189 53 24 = (122625, 13165250, 4200775, 1694369000) :=
  statsWU_of_cached (by decide) baseStats_53_24 plateStats_53_24 (by decide +kernel)
private theorem baseStats_55_25 : tailBase 55 25 = (22165, 848315, 696345, 35236305) := by decide +kernel
private theorem plateStats_55_25 : tailPlate 55 25 = (806, 29315) := by decide +kernel
theorem scalarA_191_55_25 : statsWU 191 55 25 = (132587, 14430221, 4712500, 1878510751) :=
  statsWU_of_cached (by decide) baseStats_55_25 plateStats_55_25 (by decide +kernel)
private theorem baseStats_57_26 : tailBase 57 26 = (24624, 977328, 802458, 42090048) := by decide +kernel
private theorem plateStats_57_26 : tailPlate 57 26 = (864, 32580) := by decide +kernel
theorem scalarA_182_57_26 : statsWU 182 57 26 = (133488, 13986576, 4907538, 1740713184) :=
  statsWU_of_cached (by decide) baseStats_57_26 plateStats_57_26 (by decide +kernel)
theorem scalarA_185_57_26 : statsWU 185 57 26 = (136080, 14463504, 5005278, 1828469664) :=
  statsWU_of_cached (by decide) baseStats_57_26 plateStats_57_26 (by decide +kernel)

end Koala7000.Anchor25QCert
