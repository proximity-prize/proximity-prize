import ProximityPrize.SubmissionLower.AnchorRankKernel

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l
private abbrev quad (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

theorem groupStats_174_48_21 : statsWU 174 48 21 = (93016, 9176090, 2876643, 1086852998) := by decide +kernel

theorem groupStats_151_52_22 : statsWU 151 52 22 = (89838, 7906457, 2980570, 820227357) := by decide +kernel
theorem groupStats_156_52_22 : statsWU 156 52 22 = (93403, 8455467, 3102355, 904782027) := by decide +kernel

theorem groupStats_151_52_23 : statsWU 151 52 23 = (90720, 7984500, 3023760, 828301500) := by decide +kernel

theorem groupStats_151_52_24 : statsWU 151 52 24 = (91350, 8040250, 3055250, 834069000) := by decide +kernel

theorem groupStats_152_53_23 : statsWU 152 53 23 = (94116, 8352268, 3190288, 872710264) := by decide +kernel

theorem groupStats_187_61_27 : statsWU 187 61 27 = (154350, 16703610, 6051990, 2139570300) := by decide +kernel

theorem groupStats_177_63_27 : statsWU 177 63 27 = (151774, 15729588, 6108816, 1915170838) := by decide +kernel
theorem groupStats_182_63_27 : statsWU 182 63 27 = (156954, 16661988, 6323646, 2083013198) := by decide +kernel

theorem groupStats_177_63_28 : statsWU 177 63 28 = (152946, 15851748, 6178508, 1930002954) := by decide +kernel

end Koala7000.Anchor25QCert
