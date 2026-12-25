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

theorem sail6_19 : Page 19 6 8376 4171 31000 106 170345745646726873 := by
  refine run_page (i:=288) (x:=945039) (xs:=[
    ⟨295,945218⟩,
    ⟨313,946993⟩,
    ⟨344,953461⟩,
    ⟨388,967683⟩,
    ⟨444,991185⟩,
    ⟨512,1024792⟩,
    ⟨593,1069500⟩,
    ⟨686,1125126⟩,
    ⟨792,1192638⟩,
    ⟨910,1271804⟩,
    ⟨1040,1362989⟩,
    ⟨1183,1467276⟩,
    ⟨1338,1584258⟩,
    ⟨1506,1714926⟩,
    ⟨1686,1858654⟩,
    ⟨1879,2016307⟩,
    ⟨2084,2187067⟩,
    ⟨2301,2370860⟩,
    ⟨2531,2573244⟩,
    ⟨2774,2800052⟩,
    ⟨3028,3037159⟩,
    ⟨3295,3286427⟩,
    ⟨3575,3547852⟩,
    ⟨3867,3820498⟩,
    ⟨4171,4104363⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem sail6_19blk0 : Coverage 19 6 8376 4171 31000 106 170345745646726873 2490349 4460526 :=
  agree (xs:=[
    ⟨8541,143,2928905,218099501359296⟩,
    ⟨8661,135,3261409,233851852000684⟩,
    ⟨8749,127,3590871,249387524719980⟩,
    ⟨8857,121,3927746,265439357531059⟩,
    ⟨8948,115,4273323,281880224184286⟩,
    ⟨8994,112,4460525,290811857663371⟩]) sail6_19 (by decide +kernel)

theorem sailPlan6_19 : Plan 19 6 :=
  assemble sail6_19 sail6_19blk0

end Aster71.Swell
end
