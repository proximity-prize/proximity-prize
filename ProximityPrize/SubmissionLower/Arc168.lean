import ProximityPrize.SubmissionLower.Arc119
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 46000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical

theorem sail7_20 : Page 20 7 6485 3002 24000 67 66549944009075242 := by
  refine run_page (i:=285) (x:=916717) (xs:=[
    ⟨291,916820⟩,
    ⟨306,918030⟩,
    ⟨332,922703⟩,
    ⟨368,933039⟩,
    ⟨414,950610⟩,
    ⟨471,976806⟩,
    ⟨538,1011726⟩,
    ⟨615,1055642⟩,
    ⟨702,1108799⟩,
    ⟨800,1172124⟩,
    ⟨908,1245298⟩,
    ⟨1027,1329315⟩,
    ⟨1155,1423012⟩,
    ⟨1294,1528056⟩,
    ⟨1444,1655564⟩,
    ⟨1603,1803358⟩,
    ⟨1773,1961546⟩,
    ⟨1953,2129173⟩,
    ⟨2144,2307150⟩,
    ⟨2344,2493599⟩,
    ⟨2555,2690371⟩,
    ⟨2777,2897459⟩,
    ⟨3008,3112988⟩,
    ⟨3250,3338820⟩,
    ⟨3502,3574016⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem sail7_20blk0 : Coverage 20 7 6485 3002 24000 67 66549944009075242 2621420 4817368 :=
  agree (xs:=[
    ⟨6426,95,3069386,72858347203832⟩,
    ⟨6490,90,3366118,77029769241903⟩,
    ⟨6550,86,3646108,80994587095472⟩,
    ⟨6639,84,3919830,84943016412265⟩,
    ⟨6676,80,4197241,88847183483872⟩,
    ⟨6726,77,4474867,92804193738651⟩,
    ⟨6795,75,4755860,96834194025191⟩,
    ⟨6794,74,4817367,97701066225272⟩]) sail7_20 (by decide +kernel)

theorem sailPlan7_20 : Plan 20 7 :=
  assemble sail7_20 sail7_20blk0

end Aster71.Swell
end
