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
theorem sail8_14 : Page 14 8 5404 2106 16000 60 17096503464205891 := by
  refine run_page (i:=161) (x:=496780) (xs:=[
    ⟨175,497821⟩,
    ⟨216,508248⟩,
    ⟨283,536634⟩,
    ⟨378,587209⟩,
    ⟨499,660527⟩,
    ⟨648,759384⟩,
    ⟨823,883864⟩,
    ⟨1026,1036205⟩,
    ⟨1255,1215113⟩,
    ⟨1512,1421961⟩,
    ⟨1796,1669753⟩,
    ⟨2106,1940279⟩,
    ⟨2444,2235273⟩,
    ⟨2808,2552983⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_14blk0 : Coverage 14 8 5404 2106 16000 60 17096503464205891 1834994 3790860 :=
  agree (xs:=[
    ⟨4931,72,2328827,22639528491920⟩,
    ⟨4955,68,2528643,23479644299749⟩,
    ⟨5002,67,2689859,24191327460813⟩,
    ⟨5024,65,2832286,24808632178358⟩,
    ⟨5056,64,2964435,25389399064502⟩,
    ⟨5083,63,3086774,25927625936870⟩,
    ⟨5106,62,3201667,26431513588463⟩,
    ⟨5126,61,3311632,26912610232265⟩,
    ⟨5163,61,3418121,27385969774678⟩,
    ⟨5180,60,3524661,27850691815787⟩,
    ⟨5214,60,3624120,28295209511898⟩,
    ⟨5244,60,3711877,28689843819387⟩,
    ⟨5271,60,3790859,29046919090140⟩]) sail8_14 (by decide +kernel)
theorem sail8_14blk13 : Coverage 14 8 5404 2106 16000 60 17096503464205891 3790860 3925681 :=
  agree (xs:=[
    ⟨5294,60,3858139,29352497131618⟩,
    ⟨5313,60,3913719,29605892092105⟩,
    ⟨5318,60,3925680,29672718165562⟩]) sail8_14 (by decide +kernel)
theorem sailPlan8_14 : Plan 14 8 :=
  assemble sail8_14 (Coverage.join sail8_14blk0 sail8_14blk13)
end Aster71.Swell
end
