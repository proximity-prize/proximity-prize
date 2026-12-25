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
theorem sail6_15 : Page 15 6 8376 3700 31000 118 92835928844716127 := by
  refine run_page (i:=205) (x:=649758) (xs:=[
    ⟨234,652933⟩,
    ⟨321,682639⟩,
    ⟨465,756307⟩,
    ⟨668,880139⟩,
    ⟨928,1057295⟩,
    ⟨1245,1291192⟩,
    ⟨1621,1584775⟩,
    ⟨2054,1936134⟩,
    ⟨2545,2344827⟩,
    ⟨3094,2809959⟩,
    ⟨3700,3342584⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail6_15blk0 : Coverage 15 6 8376 3700 31000 118 92835928844716127 1966065 3747451 :=
  agree (xs:=[
    ⟨8040,148,2227122,143322774738045⟩,
    ⟨8116,143,2400280,149352982428279⟩,
    ⟨8191,139,2565811,155155369707268⟩,
    ⟨8258,135,2730583,160922368154369⟩,
    ⟨8319,131,2897229,166750635718233⟩,
    ⟨8372,127,3063137,172555694504909⟩,
    ⟨8438,124,3232011,178488262374774⟩,
    ⟨8500,121,3403340,184513794371722⟩,
    ⟨8558,118,3577308,190629237167062⟩,
    ⟨8669,118,3743762,196672971634830⟩,
    ⟨8672,118,3747450,196837445351970⟩]) sail6_15 (by decide +kernel)
theorem sailPlan6_15 : Plan 15 6 :=
  assemble sail6_15 sail6_15blk0
end Aster71.Swell
end
