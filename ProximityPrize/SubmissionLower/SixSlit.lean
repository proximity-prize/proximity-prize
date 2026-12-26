import ProximityPrize.SubmissionLower.SixExcess
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
/- The part excluded by the degree of the complementary factor is never billed. -/
namespace LeanSix
theorem slit12 : coverI leanSix false 12 180 4 [⟨4,180,627,7160,11858355738,5,5⟩] = true := by decide +kernel
theorem slit13 : coverI leanSix false 13 180 5 [⟨5,180,693,7160,13124410393,5,5⟩] = true := by decide +kernel
theorem slit14 : coverI leanSix false 14 180 5 [⟨5,180,759,7160,14446632487,5,5⟩] = true := by decide +kernel
theorem slit15 : coverI leanSix false 15 180 5 [⟨5,180,825,7160,15827775869,5,5⟩] = true := by decide +kernel
theorem slit16 : coverI leanSix false 16 180 6 [⟨6,180,891,7160,17270288056,5,6⟩] = true := by decide +kernel
theorem slit17 : coverI leanSix false 17 180 6 [⟨6,180,957,7160,18776333427,5,6⟩] = true := by decide +kernel
theorem slit18 : coverI leanSix false 18 180 6 [⟨6,180,1023,7160,20347816831,5,6⟩] = true := by decide +kernel
theorem slit19 : coverI leanSix false 19 180 7 [⟨7,180,1089,7160,21986406965,5,7⟩] = true := by decide +kernel
theorem slit20 : coverI leanSix false 20 180 7 [⟨7,180,1155,7160,23693558970,5,7⟩] = true := by decide +kernel
theorem slit21 : coverI leanSix false 21 180 7 [⟨7,180,1221,7160,25470535899,5,8⟩] = true := by decide +kernel
theorem slit22 : coverI leanSix false 22 180 8 [⟨8,180,1287,7160,27318428766,5,8⟩] = true := by decide +kernel
theorem slit23 : coverI leanSix false 23 180 8 [⟨8,180,1353,7160,29238175056,5,9⟩] = true := by decide +kernel
theorem slit24 : coverI leanSix false 24 180 8 [⟨8,180,1419,7160,31230575640,5,9⟩] = true := by decide +kernel
theorem slit25 : coverI leanSix false 25 180 9 [⟨9,180,1485,7160,33296310074,5,10⟩] = true := by decide +kernel
theorem slit26 : coverI leanSix false 26 180 9 [⟨9,180,1551,7160,35435950378,5,10⟩] = true := by decide +kernel
theorem slit27 : coverI leanSix false 27 180 9 [⟨9,180,1617,7160,37649973342,5,11⟩] = true := by decide +kernel
theorem slit28 : coverI leanSix false 28 180 10 [⟨10,180,1683,7160,39938771482,5,12⟩] = true := by decide +kernel
theorem slit29 : coverI leanSix false 29 180 10 [⟨10,180,1749,7160,42302662755,5,12⟩] = true := by decide +kernel
theorem slit30 : coverI leanSix false 30 180 10 [⟨10,180,1815,7160,44741899149,5,12⟩] = true := by decide +kernel
theorem slit31 : coverI leanSix false 31 180 11 [⟨11,180,1881,7160,47256674254,5,12⟩] = true := by decide +kernel
theorem slit32 : coverI leanSix false 32 180 11 [⟨11,180,1947,7160,49847129930,5,12⟩] = true := by decide +kernel
theorem slit33 : coverI leanSix false 33 180 11 [⟨11,95,2013,3760,31265973936,5,9⟩,⟨96,180,3800,7160,44540386376,9,12⟩] = true := by decide +kernel
theorem slit34 : coverI leanSix false 34 180 12 [⟨12,96,2079,3800,32981207352,5,9⟩,⟨97,180,3840,7160,46866129557,9,12⟩] = true := by decide +kernel
theorem slit {b u : ℕ} (hl : 12 ≤ u) (hu : u ≤ 34) (he : u ≤ 3*b)
    (hb : b ≤ 180) :
    Afford b u leanSix.r leanSix.t leanSix.z (leanSix.price u) := by
  interval_cases u
  · exact covered (b:=b) slit12 (by decide) (by omega) hb
  · exact covered (b:=b) slit13 (by decide) (by omega) hb
  · exact covered (b:=b) slit14 (by decide) (by omega) hb
  · exact covered (b:=b) slit15 (by decide) (by omega) hb
  · exact covered (b:=b) slit16 (by decide) (by omega) hb
  · exact covered (b:=b) slit17 (by decide) (by omega) hb
  · exact covered (b:=b) slit18 (by decide) (by omega) hb
  · exact covered (b:=b) slit19 (by decide) (by omega) hb
  · exact covered (b:=b) slit20 (by decide) (by omega) hb
  · exact covered (b:=b) slit21 (by decide) (by omega) hb
  · exact covered (b:=b) slit22 (by decide) (by omega) hb
  · exact covered (b:=b) slit23 (by decide) (by omega) hb
  · exact covered (b:=b) slit24 (by decide) (by omega) hb
  · exact covered (b:=b) slit25 (by decide) (by omega) hb
  · exact covered (b:=b) slit26 (by decide) (by omega) hb
  · exact covered (b:=b) slit27 (by decide) (by omega) hb
  · exact covered (b:=b) slit28 (by decide) (by omega) hb
  · exact covered (b:=b) slit29 (by decide) (by omega) hb
  · exact covered (b:=b) slit30 (by decide) (by omega) hb
  · exact covered (b:=b) slit31 (by decide) (by omega) hb
  · exact covered (b:=b) slit32 (by decide) (by omega) hb
  · exact covered (b:=b) slit33 (by decide) (by omega) hb
  · exact covered (b:=b) slit34 (by decide) (by omega) hb
end LeanSix

end Aster71.Tests
end
