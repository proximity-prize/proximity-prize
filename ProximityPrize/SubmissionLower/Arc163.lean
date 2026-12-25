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
theorem sail7_18 : Page 18 7 6485 2839 24000 67 47097596589569939 := by
  refine run_page (i:=223) (x:=692088) (xs:=[
    ⟨249,694509⟩,
    ⟨326,718029⟩,
    ⟨453,778845⟩,
    ⟨632,883118⟩,
    ⟨862,1033853⟩,
    ⟨1143,1234287⟩,
    ⟨1474,1485551⟩,
    ⟨1857,1809539⟩,
    ⟨2291,2190686⟩,
    ⟨2776,2616765⟩,
    ⟨3312,3087738⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail7_18blk0 : Coverage 18 7 6485 2839 24000 67 47097596589569939 2359278 4461251 :=
  agree (xs:=[
    ⟨6329,97,2828348,61783488254742⟩,
    ⟨6348,90,3086816,64811062140821⟩,
    ⟨6429,88,3319657,67711182929552⟩,
    ⟨6439,83,3541320,70379749342598⟩,
    ⟨6521,82,3760858,73125169999503⟩,
    ⟨6577,80,3978261,75813391648674⟩,
    ⟨6627,78,4193119,78473587174289⟩,
    ⟨6672,76,4407551,81127809729688⟩,
    ⟨6670,75,4461250,81774976164464⟩]) sail7_18 (by decide +kernel)
theorem sailPlan7_18 : Plan 18 7 :=
  assemble sail7_18 sail7_18blk0
end Aster71.Swell
end
