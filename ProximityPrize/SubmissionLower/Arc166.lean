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

theorem sail7_19 : Page 19 7 6485 2918 24000 67 59073055324689245 := by
  refine run_page (i:=274) (x:=882400) (xs:=[
    ⟨280,882511⟩,
    ⟨295,883773⟩,
    ⟨320,888364⟩,
    ⟨355,898527⟩,
    ⟨400,915862⟩,
    ⟨455,941290⟩,
    ⟨520,975305⟩,
    ⟨595,1018221⟩,
    ⟨680,1070313⟩,
    ⟨775,1131865⟩,
    ⟨880,1203176⟩,
    ⟨996,1285261⟩,
    ⟨1121,1376967⟩,
    ⟨1256,1479205⟩,
    ⟨1401,1593192⟩,
    ⟨1557,1738245⟩,
    ⟨1722,1891821⟩,
    ⟨1897,2054825⟩,
    ⟨2082,2227239⟩,
    ⟨2278,2409983⟩,
    ⟨2483,2601181⟩,
    ⟨2698,2801757⟩,
    ⟨2924,3012637⟩,
    ⟨3159,3231950⟩,
    ⟨3404,3460625⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem sail7_19blk0 : Coverage 19 7 6485 2918 24000 67 59073055324689245 2490349 4638947 :=
  agree (xs:=[
    ⟨6345,96,2886912,66164920276571⟩,
    ⟨6393,91,3139473,69438603386182⟩,
    ⟨6474,89,3370870,72540309294131⟩,
    ⟨6508,85,3600395,75536702849487⟩,
    ⟨6575,83,3829558,78590078494780⟩,
    ⟨6590,79,4056858,81558811936557⟩,
    ⟨6645,77,4287903,84626338071910⟩,
    ⟨6722,76,4522626,87778785674770⟩,
    ⟨6720,74,4638946,89301384001596⟩]) sail7_19 (by decide +kernel)

theorem sailPlan7_19 : Plan 19 7 :=
  assemble sail7_19 sail7_19blk0

end Aster71.Swell
end
