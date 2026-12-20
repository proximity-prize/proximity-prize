import ProximityPrize.SubmissionLower.AnchorRankKernel

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l
private abbrev quad (a b c d : Nat) : BTree Nat := n (n (l a) (l b)) (n (l c) (l d))

theorem groupStats_283_89_42 : statsWU 283 89 42 = (494328, 80589224, 28492574, 15586384064) := by decide +kernel

theorem groupStats_286_90_42 : statsWU 286 90 42 = (509894, 84014518, 29702078, 16421342756) := by decide +kernel

theorem groupStats_272_91_44 : statsWU 272 91 44 = (491400, 77620320, 28937190, 14468376600) := by decide +kernel

theorem groupStats_272_91_45 : statsWU 272 91 45 = (491855, 77692551, 28978367, 14481805675) := by decide +kernel

theorem groupStats_272_91_46 : statsWU 272 91 46 = (491855, 77692551, 28978367, 14481805675) := by decide +kernel

theorem groupStats_288_92_43 : statsWU 288 92 43 = (534600, 88871750, 31824430, 17503060850) := by decide +kernel

theorem groupStats_287_92_44 : statsWU 287 92 44 = (533610, 88439610, 31799010, 17360032620) := by decide +kernel

theorem groupStats_287_92_45 : statsWU 287 92 45 = (534336, 88560488, 31865074, 17383701944) := by decide +kernel

end Koala7000.Anchor25QCert
