import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularTail7040

open BTree renaming node → n, leaf → l
private abbrev quad (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

private theorem baseStats_105_53 : tailBase 105 53 = (150255, 11074986, 9127872, 883543284) := by decide +kernel
private theorem plateStats_105_53 : tailPlate 105 53 = (2862, 199863) := by decide +kernel
theorem groupStats_306_105_53 : statsWU 306 105 53 = (728379, 129879468, 49500198, 27263630466) :=
  statsWU_of_cached (by decide) baseStats_105_53 plateStats_105_53 (by decide +kernel)

private theorem baseStats_106_53 : tailBase 106 53 = (154548, 11500947, 9479421, 926322075) := by decide +kernel
private theorem plateStats_106_53 : tailPlate 106 53 = (2916, 205587) := by decide +kernel
theorem groupStats_307_106_53 : statsWU 307 106 53 = (743580, 133136055, 51007995, 28046827935) :=
  statsWU_of_cached (by decide) baseStats_106_53 plateStats_106_53 (by decide +kernel)

private theorem baseStats_107_53 : tailBase 107 53 = (158895, 11936925, 9838125, 970563825) := by decide +kernel
private theorem plateStats_107_53 : tailPlate 107 53 = (2970, 211365) := by decide +kernel
theorem groupStats_308_107_53 : statsWU 308 107 53 = (758835, 136424475, 52533855, 28841676435) :=
  statsWU_of_cached (by decide) baseStats_107_53 plateStats_107_53 (by decide +kernel)


end Koala7000.Anchor25QCert.RegularTail7040
