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

theorem sail5_17 : Page 17 5 9464 4718 63000 126 121031931530720068 := by
  refine run_page (i:=218) (x:=735201) (xs:=[
    ⟨221,735244⟩,
    ⟨230,735820⟩,
    ⟨244,737842⟩,
    ⟨263,742283⟩,
    ⟨288,750289⟩,
    ⟨319,762600⟩,
    ⟨355,779171⟩,
    ⟨397,800650⟩,
    ⟨445,827219⟩,
    ⟨498,858417⟩,
    ⟨557,894936⟩,
    ⟨621,936278⟩,
    ⟨691,983221⟩,
    ⟨766,1035232⟩,
    ⟨847,1093137⟩,
    ⟨934,1157086⟩,
    ⟨1026,1226446⟩,
    ⟨1124,1302048⟩,
    ⟨1228,1383976⟩,
    ⟨1337,1471474⟩,
    ⟨1451,1564536⟩,
    ⟨1571,1663976⟩,
    ⟨1697,1769797⟩,
    ⟨1829,1881985⟩,
    ⟨1965,1998793⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 5≤q at hi
  interval_cases q <;> decide +kernel

theorem sail5_17blk0 : Coverage 17 5 9464 4718 63000 126 121031931530720068 2228207 3925263 :=
  agree (xs:=[
    ⟨9843,192,2636678,314056995890399⟩,
    ⟨9843,172,2946970,336702578976003⟩,
    ⟨9949,162,3246699,359934927033003⟩,
    ⟨10128,157,3553077,384152884170653⟩,
    ⟨10209,148,3867546,408438947273249⟩,
    ⟨10280,149,3925262,413341984636048⟩]) sail5_17 (by decide +kernel)

theorem sailPlan5_17 : Plan 17 5 :=
  assemble sail5_17 sail5_17blk0

end Aster71.Swell
end
