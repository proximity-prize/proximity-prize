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
theorem sail8_16 : Page 16 8 5404 2178 16000 60 20366161276656411 := by
  refine run_page (i:=182) (x:=561758) (xs:=[
    ⟨205,563989⟩,
    ⟨272,585165⟩,
    ⟨385,640594⟩,
    ⟨542,733880⟩,
    ⟨745,869371⟩,
    ⟨992,1048526⟩,
    ⟨1285,1274160⟩,
    ⟨1622,1555033⟩,
    ⟨2005,1891441⟩,
    ⟨2432,2266600⟩,
    ⟨2904,2681361⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_16blk0 : Coverage 16 8 5404 2178 16000 60 20366161276656411 2097136 4272853 :=
  agree (xs:=[
    ⟨5041,72,2601981,25528603034233⟩,
    ⟨5068,68,2825395,26553893308150⟩,
    ⟨5089,65,3012755,27434049385955⟩,
    ⟨5135,64,3186122,28268787160932⟩,
    ⟨5174,63,3345388,29037002032081⟩,
    ⟨5208,62,3495548,29759705446673⟩,
    ⟨5239,61,3641917,30462825426318⟩,
    ⟨5267,60,3784309,31145612465212⟩,
    ⟨5312,60,3915952,31793074211892⟩,
    ⟨5351,60,4030043,32358489075171⟩,
    ⟨5384,60,4126582,32839959023007⟩,
    ⟨5412,60,4208493,33250625239142⟩,
    ⟨5434,60,4272852,33574651407260⟩]) sail8_16 (by decide +kernel)
theorem sail8_16blk13 : Coverage 16 8 5404 2178 16000 60 20366161276656411 4272853 4282801 :=
  agree (xs:=[
    ⟨5438,60,4282800,33633903096653⟩]) sail8_16 (by decide +kernel)
theorem sailPlan8_16 : Plan 16 8 :=
  assemble sail8_16 (Coverage.join sail8_16blk0 sail8_16blk13)
end Aster71.Swell
end
