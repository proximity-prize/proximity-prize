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
theorem sail9_10 : Page .std 10 9 7000 2583 31500 62 53242184281235701 := by
  refine run_page (i:=266) (x:=872398) (xs:=[
    ⟨295,874991⟩,
    ⟨385,903282⟩,
    ⟨534,977878⟩,
    ⟨743,1105395⟩,
    ⟨1011,1289245⟩,
    ⟨1339,1547372⟩,
    ⟨1727,1905034⟩,
    ⟨2174,2317744⟩,
    ⟨2681,2786219⟩,
    ⟨3247,3309427⟩,
    ⟨3874,3889158⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail9_10blk0 : Coverage 10 9 7000 2583 31500 62 53242184281235701 1310710 3302148 :=
  agree (xs:=[
    ⟨6061,85,1875097,56292610070782⟩,
    ⟨6138,82,2110116,58779893221407⟩,
    ⟨6194,80,2286747,60653975237193⟩,
    ⟨6233,78,2433924,62209838370262⟩,
    ⟨6275,77,2561814,63579718559056⟩,
    ⟨6310,76,2676804,64805834164276⟩,
    ⟨6341,75,2785430,65959800786527⟩,
    ⟨6383,75,2884036,67026292579030⟩,
    ⟨6405,74,2975461,67998808681626⟩,
    ⟨6424,73,3062123,68921124860828⟩,
    ⟨6441,72,3146272,69813885639639⟩,
    ⟨6473,72,3224488,70656919008171⟩,
    ⟨6486,71,3302147,71477899821437⟩]) sail9_10 (by decide +kernel)
theorem sail9_10blk13 : Coverage 10 9 7000 2583 31500 62 53242184281235701 3302148 3390190 :=
  agree (xs:=[
    ⟨6515,71,3374015,72252573874348⟩,
    ⟨6349,62,3390189,72386800296138⟩]) sail9_10 (by decide +kernel)
theorem sail9_10Plan : ModePlan .std 10 9 :=
  assemble sail9_10 (Coverage.join sail9_10blk0 sail9_10blk13)
end Aster71.Swell
end
