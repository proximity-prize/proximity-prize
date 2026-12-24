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
theorem sail6_16 : Page 16 6 8376 3805 31000 118 116066538147418778 := by
  refine run_page (i:=252) (x:=834974) (xs:=[
    ⟨474,918963⟩,
    ⟨696,1054621⟩,
    ⟨918,1208288⟩,
    ⟨1140,1373581⟩,
    ⟨1362,1547385⟩,
    ⟨1584,1727639⟩,
    ⟨1806,1912858⟩,
    ⟨2028,2101944⟩,
    ⟨2250,2294078⟩,
    ⟨2472,2488640⟩,
    ⟨2694,2685160⟩,
    ⟨2916,2887717⟩,
    ⟨3138,3096339⟩,
    ⟨3360,3304971⟩,
    ⟨3582,3513610⟩,
    ⟨3805,3723194⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail6_16blk0 : Coverage 16 6 8376 3805 31000 118 116066538147418778 2097136 3926121 :=
  agree (xs:=[
    ⟨8082,145,2326635,155519928445994⟩,
    ⟨8185,141,2522955,162962988423955⟩,
    ⟨8275,137,2713845,170182856941376⟩,
    ⟨8319,131,2898842,177093788487475⟩,
    ⟨8407,128,3089099,184303990781405⟩,
    ⟨8492,125,3284167,191701302919345⟩,
    ⟨8552,121,3481166,199129371243569⟩,
    ⟨8669,120,3682888,206878551171678⟩,
    ⟨8759,118,3880551,214476329181789⟩,
    ⟨8877,118,4057512,221501946244476⟩]) sail6_16 (by decide +kernel)
theorem sailPlan6_16 : Plan 16 6 :=
  assemble sail6_16 sail6_16blk0
end Aster71.Swell
end
