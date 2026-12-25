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
theorem sail9_19 : Page .std 19 9 7000 2764 31500 62 83861510275435599 := by
  refine run_page (i:=351) (x:=1126731) (xs:=[
    ⟨382,1129032⟩,
    ⟨476,1154758⟩,
    ⟨633,1226936⟩,
    ⟨852,1353152⟩,
    ⟨1135,1561984⟩,
    ⟨1480,1876063⟩,
    ⟨1887,2249450⟩,
    ⟨2358,2683130⟩,
    ⟨2891,3174811⟩,
    ⟨3487,3725168⟩,
    ⟨4146,4334057⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail9_19blk0 : Coverage 19 9 7000 2764 31500 62 83861510275435599 2490349 4792775 :=
  agree (xs:=[
    ⟨6516,80,3010628,78461259961564⟩,
    ⟨6545,76,3236686,81243978297716⟩,
    ⟨6587,74,3424182,83625356163640⟩,
    ⟨6638,73,3594068,85803120805468⟩,
    ⟨6659,71,3747261,87747305326160⟩,
    ⟨6696,70,3893691,89617884418342⟩,
    ⟨6729,69,4034110,91413034709380⟩,
    ⟨6758,68,4168254,93131629668056⟩,
    ⟨6784,67,4298472,94798143181673⟩,
    ⟨6833,67,4427047,96457026249005⟩,
    ⟨6855,66,4552419,98058682062745⟩,
    ⟨6874,65,4673479,99604214690623⟩,
    ⟨6891,64,4792774,101127541005632⟩]) sail9_19 (by decide +kernel)
theorem sail9_19blk13 : Coverage 19 9 7000 2764 31500 62 83861510275435599 4792775 4996069 :=
  agree (xs:=[
    ⟨6934,64,4910813,102652914531852⟩,
    ⟨6909,62,4996068,103741864070719⟩]) sail9_19 (by decide +kernel)
theorem sail9_19Plan : ModePlan .std 19 9 :=
  assemble sail9_19 (Coverage.join sail9_19blk0 sail9_19blk13)
end Aster71.Swell
end
