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
theorem sail6_13_LM : Page .u6LinMix 13 6 10000 4094 60000 110 88160120573457991 := by
  refine run_page (i:=189) (x:=634181) (xs:=[
    ⟨204,635160⟩,
    ⟨250,646982⟩,
    ⟨327,681015⟩,
    ⟨434,740702⟩,
    ⟨572,828183⟩,
    ⟨741,945333⟩,
    ⟨941,1093969⟩,
    ⟨1171,1274511⟩,
    ⟨1432,1488173⟩,
    ⟨1724,1734849⟩,
    ⟨2047,2014096⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 5≤q at hi
  interval_cases q <;> decide +kernel
theorem sail6_13_LMblk0 : Coverage 13 6 10000 4094 60000 110 88160120573457991 1703923 3215635 :=
  agree (xs:=[
    ⟨9302,177,1923462,230925278780490⟩,
    ⟨9354,170,2058399,238632158624219⟩,
    ⟨9433,167,2179907,245733661730094⟩,
    ⟨9476,162,2295299,252394577423485⟩,
    ⟨9503,157,2399925,258463993627123⟩,
    ⟨9612,158,2506854,264816561189195⟩,
    ⟨9630,153,2610638,270805174061832⟩,
    ⟨9717,153,2711440,276799435380751⟩,
    ⟨9741,149,2813557,282696793500623⟩,
    ⟨9759,145,2913937,288527516794122⟩,
    ⟨9842,145,3015374,294525865325269⟩,
    ⟨9852,141,3114213,300266556995050⟩,
    ⟨9951,142,3215634,306280339207282⟩]) sail6_13_LM (by decide +kernel)
theorem sail6_13_LMblk13 : Coverage 13 6 10000 4094 60000 110 88160120573457991 3215635 3390190 :=
  agree (xs:=[
    ⟨9957,138,3317235,312156326389490⟩,
    ⟨9475,110,3390189,315962445131240⟩]) sail6_13_LM (by decide +kernel)
theorem sail6_13_LMPlan : ModePlan .u6LinMix 13 6 :=
  assemble sail6_13_LM (Coverage.join sail6_13_LMblk0 sail6_13_LMblk13)
end Aster71.Swell
end
