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
theorem sail10_16 : Page .std 16 10 7000 2693 31500 62 88000212456834103 := by
  refine run_page (i:=372) (x:=1186523) (xs:=[
    ⟨406,1189223⟩,
    ⟨508,1217805⟩,
    ⟨678,1296889⟩,
    ⟨916,1435207⟩,
    ⟨1222,1695485⟩,
    ⟨1596,2035834⟩,
    ⟨2038,2441240⟩,
    ⟨2549,2911684⟩,
    ⟨3127,3444827⟩,
    ⟨3773,4041316⟩,
    ⟨4488,4701916⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail10_16blk0 : Coverage 16 10 7000 2693 31500 62 88000212456834103 2097136 4512520 :=
  agree (xs:=[
    ⟨6324,76,2719460,75236400172064⟩,
    ⟨6347,71,2968599,78037839341337⟩,
    ⟨6411,70,3171916,80475643050655⟩,
    ⟨6444,68,3350565,82581493188648⟩,
    ⟨6486,67,3510742,84496162322916⟩,
    ⟨6522,66,3659721,86274991484204⟩,
    ⟨6574,66,3798205,87948862671712⟩,
    ⟨6601,65,3929466,89511052589279⟩,
    ⟨6625,64,4056530,91022424396176⟩,
    ⟨6645,63,4176413,92448064581617⟩,
    ⟨6662,62,4291605,93819435844832⟩,
    ⟨6702,62,4404894,95183733859692⟩,
    ⟨6740,62,4512519,96487411597664⟩]) sail10_16 (by decide +kernel)
theorem sail10_16blk13 : Coverage 16 10 7000 2693 31500 62 88000212456834103 4512520 4639207 :=
  agree (xs:=[
    ⟨6774,62,4608816,97660955250593⟩,
    ⟨6785,62,4639206,98043894495482⟩]) sail10_16 (by decide +kernel)
theorem sail10_16Plan : ModePlan .std 16 10 :=
  assemble sail10_16 (Coverage.join sail10_16blk0 sail10_16blk13)
end Aster71.Swell
end
