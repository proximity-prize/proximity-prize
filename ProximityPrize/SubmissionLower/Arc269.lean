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
theorem sail8_15 : Page .std 15 8 7000 2765 31500 77 58216395528689832 := by
  refine run_page (i:=262) (x:=857493) (xs:=[
    ⟨290,859986⟩,
    ⟨375,886255⟩,
    ⟨516,955949⟩,
    ⟨714,1075641⟩,
    ⟨969,1249215⟩,
    ⟨1280,1479771⟩,
    ⟨1648,1770550⟩,
    ⟨2073,2155913⟩,
    ⟨2554,2600424⟩,
    ⟨3091,3096866⟩,
    ⟨3686,3647038⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_15blk0 : Coverage 15 8 7000 2765 31500 77 58216395528689832 1966065 3899299 :=
  agree (xs:=[
    ⟨6424,93,2407503,66486485472994⟩,
    ⟨6463,89,2593928,68797028637155⟩,
    ⟨6510,87,2749256,70775363288783⟩,
    ⟨6546,85,2888985,72551013375774⟩,
    ⟨6574,83,3018375,74196275209395⟩,
    ⟨6615,82,3143453,75797527294680⟩,
    ⟨6651,81,3260701,77304427329172⟩,
    ⟨6685,80,3376438,78782541705692⟩,
    ⟨6695,78,3485702,80173644185755⟩,
    ⟨6743,78,3594116,81573463127285⟩,
    ⟨6770,77,3702566,82954796605294⟩,
    ⟨6815,77,3805507,84295930637698⟩,
    ⟨6856,77,3899298,85525419920320⟩]) sail8_15 (by decide +kernel)
theorem sail8_15blk13 : Coverage 15 8 7000 2765 31500 77 58216395528689832 3899299 4103914 :=
  agree (xs:=[
    ⟨6892,77,3981651,86610824094013⟩,
    ⟨6923,77,4052566,87549796482118⟩,
    ⟨6946,77,4103913,88249001782874⟩]) sail8_15 (by decide +kernel)
theorem sail8_15Plan : ModePlan .std 15 8 :=
  assemble sail8_15 (Coverage.join sail8_15blk0 sail8_15blk13)
end Aster71.Swell
end
