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

theorem sail7_17 : Page 17 7 6485 2765 24000 67 47029073334172162 := by
  refine run_page (i:=253) (x:=815635) (xs:=[
    ⟨258,815740⟩,
    ⟨273,817063⟩,
    ⟨296,821422⟩,
    ⟨330,831518⟩,
    ⟨372,847980⟩,
    ⟨425,872807⟩,
    ⟨487,905620⟩,
    ⟨558,946623⟩,
    ⟨639,996654⟩,
    ⟨729,1055376⟩,
    ⟨829,1123730⟩,
    ⟨938,1201314⟩,
    ⟨1057,1289091⟩,
    ⟨1186,1387297⟩,
    ⟨1323,1494520⟩,
    ⟨1471,1617261⟩,
    ⟨1628,1763466⟩,
    ⟨1794,1918151⟩,
    ⟨1970,2082232⟩,
    ⟨2156,2255699⟩,
    ⟨2351,2437610⟩,
    ⟨2555,2627959⟩,
    ⟨2769,2827672⟩,
    ⟨2992,3035812⟩,
    ⟨3225,3253310⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem sail7_17blk0 : Coverage 17 7 6485 2765 24000 67 47029073334172162 2228207 4208724 :=
  agree (xs:=[
    ⟨6152,97,2502916,54595121433374⟩,
    ⟨6187,93,2677871,56565338737550⟩,
    ⟨6223,90,2838298,58397222393052⟩,
    ⟨6269,88,2995362,60204481006992⟩,
    ⟨6309,86,3147342,61956484961712⟩,
    ⟨6382,86,3297051,63717475120751⟩,
    ⟨6416,84,3447111,65439250664240⟩,
    ⟨6447,82,3597954,67170936864372⟩,
    ⟨6475,80,3749638,68914024310137⟩,
    ⟨6522,79,3901923,70680853156966⟩,
    ⟨6545,77,4055798,72445467032918⟩,
    ⟨6588,76,4208723,74223831074610⟩]) sail7_17 (by decide +kernel)

theorem sail7_17blk12 : Coverage 17 7 6485 2765 24000 67 47029073334172162 4208724 4282105 :=
  agree (xs:=[
    ⟨6596,75,4282104,75079059607040⟩]) sail7_17 (by decide +kernel)

theorem sailPlan7_17 : Plan 17 7 :=
  assemble sail7_17 (Coverage.join sail7_17blk0 sail7_17blk12)

end Aster71.Swell
end
