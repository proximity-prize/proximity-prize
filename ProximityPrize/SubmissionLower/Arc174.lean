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
theorem sail9_16 : Page 16 9 6238 2366 17905 36 39008667296071392 := by
  refine run_page (i:=231) (x:=700432) (xs:=[
    ⟨248,701393⟩,
    ⟨299,712836⟩,
    ⟨384,746504⟩,
    ⟨502,806777⟩,
    ⟨655,913534⟩,
    ⟨841,1071641⟩,
    ⟨1061,1260979⟩,
    ⟨1315,1480916⟩,
    ⟨1603,1731096⟩,
    ⟨1924,2010443⟩,
    ⟨2280,2320578⟩,
    ⟨2669,2659683⟩,
    ⟨3092,3028581⟩,
    ⟨3549,3427242⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail9_16blk0 : Coverage 16 9 6238 2366 17905 36 39008667296071392 2097136 4205358 :=
  agree (xs:=[
    ⟨5682,72,2670708,43138956307301⟩,
    ⟨5707,68,2892930,44676951164529⟩,
    ⟨5759,67,3072624,45983989149989⟩,
    ⟨5798,66,3223059,47077052726568⟩,
    ⟨5811,64,3359376,48049370879282⟩,
    ⟨5837,63,3485097,48958060955880⟩,
    ⟨5879,63,3602199,49816480767240⟩,
    ⟨5899,62,3716776,50642129968227⟩,
    ⟨5915,61,3823537,51414006660190⟩,
    ⟨5950,61,3924269,52150778140687⟩,
    ⟨5961,60,4021556,52852087909770⟩,
    ⟨5993,60,4115164,53537912563839⟩,
    ⟨6000,59,4205357,54186555879514⟩]) sail9_16 (by decide +kernel)
theorem sail9_16blk13 : Coverage 16 9 6238 2366 17905 36 39008667296071392 4205358 4461001 :=
  agree (xs:=[
    ⟨6005,58,4292559,54818687916962⟩,
    ⟨6033,58,4377243,55433978762985⟩,
    ⟨6060,58,4458902,56032277397165⟩,
    ⟨6061,58,4461000,56054549983182⟩]) sail9_16 (by decide +kernel)
theorem sailPlan9_16 : Plan 16 9 :=
  assemble sail9_16 (Coverage.join sail9_16blk0 sail9_16blk13)
end Aster71.Swell
end
