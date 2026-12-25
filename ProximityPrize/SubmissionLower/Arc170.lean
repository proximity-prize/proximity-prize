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

theorem sail6_20 : Page 20 6 8376 4306 31000 106 194834917629081813 := by
  refine run_page (i:=300) (x:=984158) (xs:=[
    ⟨307,984324⟩,
    ⟨326,986162⟩,
    ⟨358,992796⟩,
    ⟨403,1007240⟩,
    ⟨461,1031448⟩,
    ⟨531,1065904⟩,
    ⟨615,1112126⟩,
    ⟨711,1169410⟩,
    ⟨820,1238677⟩,
    ⟨941,1319669⟩,
    ⟨1076,1414159⟩,
    ⟨1223,1521153⟩,
    ⟨1384,1642444⟩,
    ⟨1557,1776782⟩,
    ⟨1743,1925073⟩,
    ⟨1941,2086575⟩,
    ⟨2153,2262926⟩,
    ⟨2377,2452420⟩,
    ⟨2614,2668288⟩,
    ⟨2864,2901619⟩,
    ⟨3127,3147117⟩,
    ⟨3403,3404779⟩,
    ⟨3691,3673666⟩,
    ⟨3992,3954709⟩,
    ⟨4306,4247906⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem sail6_20blk0 : Coverage 20 6 8376 4306 31000 106 194834917629081813 2621420 4638947 :=
  agree (xs:=[
    ⟨8673,141,3137603,244675785311404⟩,
    ⟨8727,128,3533255,264390834017731⟩,
    ⟨8881,122,3931308,285098963904130⟩,
    ⟨9012,116,4335112,306062210524164⟩,
    ⟨9080,111,4638946,321700439442378⟩]) sail6_20 (by decide +kernel)

theorem sailPlan6_20 : Plan 20 6 :=
  assemble sail6_20 sail6_20blk0

end Aster71.Swell
end
