import ProximityPrize.SubmissionLower.AnchorRankGroup18
import ProximityPrize.SubmissionLower.AnchorRankGroup20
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

private theorem baseStats_53_24 : tailBase 53 24 = (19875, 732500, 601100, 29305250) := by decide +kernel
private theorem plateStats_53_24 : tailPlate 53 24 = (750, 26275) := by decide +kernel
theorem scalarA_189_53_24 : statsWU 189 53 24 = (122625, 13165250, 4200775, 1694369000) :=
  statsWU_of_cached (by decide) baseStats_53_24 plateStats_53_24 (by decide +kernel)
theorem scalarA_190_53_24 : statsWU 190 53 24 = (123375, 13307750, 4227050, 1721444000) :=
  statsWU_of_cached (by decide) baseStats_53_24 plateStats_53_24 (by decide +kernel)
private theorem baseStats_55_25 : tailBase 55 25 = (22165, 848315, 696345, 35236305) := by decide +kernel
private theorem plateStats_55_25 : tailPlate 55 25 = (806, 29315) := by decide +kernel
theorem scalarA_191_55_25 : statsWU 191 55 25 = (132587, 14430221, 4712500, 1878510751) :=
  statsWU_of_cached (by decide) baseStats_55_25 plateStats_55_25 (by decide +kernel)
private theorem baseStats_56_25 : tailBase 56 25 = (23296, 907920, 743860, 38404080) := by decide +kernel
private theorem plateStats_56_25 : tailPlate 56 25 = (832, 30771) := by decide +kernel
theorem scalarA_181_56_25 : statsWU 181 56 25 = (128128, 13330512, 4621006, 1649165232) :=
  statsWU_of_cached (by decide) baseStats_56_25 plateStats_56_25 (by decide +kernel)
private theorem baseStats_57_26 : tailBase 57 26 = (24624, 977328, 802458, 42090048) := by decide +kernel
private theorem plateStats_57_26 : tailPlate 57 26 = (864, 32580) := by decide +kernel
theorem scalarA_186_57_26 : statsWU 186 57 26 = (136944, 14624208, 5037858, 1858360608) :=
  statsWU_of_cached (by decide) baseStats_57_26 plateStats_57_26 (by decide +kernel)
private theorem baseStats_58_26 : tailBase 58 26 = (25839, 1043658, 855396, 45742158) := by decide +kernel
private theorem plateStats_58_26 : tailPlate 58 26 = (891, 34146) := by decide +kernel
theorem scalarA_189_58_26 : statsWU 189 58 26 = (143451, 15568740, 5362668, 2010352608) :=
  statsWU_of_cached (by decide) baseStats_58_26 plateStats_58_26 (by decide +kernel)

end Koala7000.Anchor25QCert
