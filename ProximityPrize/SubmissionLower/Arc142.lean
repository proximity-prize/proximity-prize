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
theorem sail8_11 : Page 11 8 5404 2022 16000 60 13905592160358386 := by
  refine run_page (i:=141) (x:=439815) (xs:=[
    ⟨155,440954⟩,
    ⟨194,451513⟩,
    ⟨259,480115⟩,
    ⟨350,529794⟩,
    ⟨467,602098⟩,
    ⟨611,699340⟩,
    ⟨780,821475⟩,
    ⟨976,970598⟩,
    ⟨1197,1145233⟩,
    ⟨1445,1346615⟩,
    ⟨1719,1581268⟩,
    ⟨2019,1843103⟩,
    ⟨2345,2127651⟩,
    ⟨2696,2434035⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_11blk0 : Coverage 11 8 5404 2022 16000 60 13905592160358386 1441781 3172900 :=
  agree (xs:=[
    ⟨4788,73,1946579,19378945785656⟩,
    ⟨4816,69,2131895,20078420138355⟩,
    ⟨4860,68,2277266,20653568436058⟩,
    ⟨4881,66,2402587,21140701188426⟩,
    ⟨4923,66,2514445,21586857172034⟩,
    ⟨4946,65,2615444,21983503298457⟩,
    ⟨4965,64,2708570,22349995568357⟩,
    ⟨4981,63,2796242,22693702995522⟩,
    ⟨4994,62,2878199,23015420304002⟩,
    ⟨5022,62,2957506,23328762216079⟩,
    ⟨5048,62,3031148,23622607743902⟩,
    ⟨5056,61,3103826,23906682223300⟩,
    ⟨5080,61,3172899,24180789622108⟩]) sail8_11 (by decide +kernel)
theorem sail8_11blk13 : Coverage 11 8 5404 2022 16000 60 13905592160358386 3172900 3390361 :=
  agree (xs:=[
    ⟨5084,60,3237392,24434210612665⟩,
    ⟨5106,60,3301747,24689550148769⟩,
    ⟨5126,60,3360252,24922660482299⟩,
    ⟨5137,60,3390360,25051266760112⟩]) sail8_11 (by decide +kernel)
theorem sailPlan8_11 : Plan 11 8 :=
  assemble sail8_11 (Coverage.join sail8_11blk0 sail8_11blk13)
end Aster71.Swell
end
