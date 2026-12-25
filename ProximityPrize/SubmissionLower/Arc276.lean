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
theorem sail8_22 : Page .std 22 8 7000 3114 31500 77 101673446480676716 := by
  refine run_page (i:=332) (x:=1076840) (xs:=[
    ⟨363,1079245⟩,
    ⟨458,1106285⟩,
    ⟨616,1180745⟩,
    ⟨837,1310155⟩,
    ⟨1121,1498450⟩,
    ⟨1468,1749704⟩,
    ⟨1878,2111138⟩,
    ⟨2352,2548324⟩,
    ⟨2889,3044208⟩,
    ⟨3489,3598624⟩,
    ⟨4152,4211479⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_22blk0 : Coverage 22 8 7000 3114 31500 77 101673446480676716 2883562 5352931 :=
  agree (xs:=[
    ⟨6894,89,3458609,102866183124336⟩,
    ⟨6931,83,3787630,108427068690124⟩,
    ⟨7003,80,4088272,113671383926329⟩,
    ⟨7059,77,4375439,118665280726756⟩,
    ⟨7178,77,4647661,123576404845177⟩,
    ⟨7279,77,4878706,127814532619931⟩,
    ⟨7358,77,5059424,131185445631949⟩,
    ⟨7416,77,5192104,133679510512207⟩,
    ⟨7458,77,5288182,135495451440317⟩,
    ⟨7487,77,5352930,136758395537989⟩]) sail8_22 (by decide +kernel)
theorem sail8_22Plan : ModePlan .std 22 8 :=
  assemble sail8_22 sail8_22blk0
end Aster71.Swell
end
