import ProximityPrize.SubmissionLower.Arc119
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 24000000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
theorem sail8_3 : Page 3 8 5404 1860 16000 60 10223688867978713 := by
  refine run_page (i:=151) (x:=497438) (xs:=[
    ⟨296,554331⟩,
    ⟨442,645625⟩,
    ⟨587,748130⟩,
    ⟨733,859017⟩,
    ⟨878,974630⟩,
    ⟨1024,1095134⟩,
    ⟨1169,1217881⟩,
    ⟨1315,1343837⟩,
    ⟨1461,1475086⟩,
    ⟨1606,1611314⟩,
    ⟨1752,1748495⟩,
    ⟨1897,1884747⟩,
    ⟨2043,2021947⟩,
    ⟨2188,2158213⟩,
    ⟨2334,2295423⟩,
    ⟨2480,2432638⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_3blk0 : Coverage 3 8 5404 1860 16000 60 10223688867978713 393213 1963061 :=
  agree (xs:=[
    ⟨4437,78,1015395,13614558902199⟩,
    ⟨4496,74,1212465,14199440151750⟩,
    ⟨4534,71,1359146,14647633673092⟩,
    ⟨4564,69,1475816,15010522987562⟩,
    ⟨4604,69,1577793,15333254018047⟩,
    ⟨4628,68,1663419,15602988005151⟩,
    ⟨4648,67,1741066,15846042961618⟩,
    ⟨4664,66,1810377,16062685886306⟩,
    ⟨4689,66,1876967,16272390032519⟩,
    ⟨4711,66,1935565,16458777921096⟩,
    ⟨4677,61,1997616,16637648673336⟩]) sail8_3 (by decide +kernel)
theorem sailPlan8_3 : Plan 3 8 :=
  assemble sail8_3 sail8_3blk0
end Aster71.Swell
end
